"""Generate Lean proofs of the finite ranges for shifts in the square tables.

The Python computation is untrusted. Every segment uses decide +kernel.
The proof for a shift is always for the full half-open interval [8, 10**6).
"""
from argparse import ArgumentParser
from math import factorial, prod
from pathlib import Path
import re

START, STOP = 8, 10**6
CHUNK, PER_FILE = 1024, 24
SHIFTS = (144, 9, 25, 121, 5041, 5184)


def table(root):
    text = (root / "BrocardKernel" / "Base.lean").read_text(encoding="utf8")
    fields = dict(re.findall(r"^def (bigM|mods) : Nat := (\d+)$", text, re.M))
    primes = [(int(fields["mods"]) >> (20*i)) % 2**20 for i in range(32)]
    if prod(primes) != int(fields["bigM"]) or any(p % 4 != 3 for p in primes):
        raise ValueError("unexpected prime table")
    return primes, prod(primes)


def join(names):
    if len(names) == 1:
        return names[0]
    h = len(names) // 2
    return f"(.join {join(names[:h])} {join(names[h:])})"


def write(path, lines):
    path.write_bytes(("\n".join(lines + ["end Erdos1108.Window", ""])).encode())


def generate(root, dest, c):
    primes, modulus = table(root)
    n, x = START, factorial(START) % modulus
    parts, imports = [], []
    prefix = f"Cert{c}"
    while n < STOP:
        name = f"{prefix}Part{len(parts):02d}"
        part_start, part_x = n, x
        lines = ["module", "public import ShiftKernel", "@[expose] public section",
                 "set_option maxHeartbeats 0", "set_option maxRecDepth 1000000",
                 "namespace Erdos1108.Window"]
        rows = []
        while len(rows) < PER_FILE and n < STOP:
            row = f"step{c}_{n}"
            k, left, start, w = min(CHUNK, STOP-n), x, n, 0
            for j in range(k):
                for i, p in enumerate(primes):
                    z = (x+c) % p
                    a = pow(-z, (p+1)//4, p)
                    if a != 0 and (z+a*a) % p == 0:
                        w |= (32*a+i) << (25*j)
                        break
                else:
                    raise ValueError(f"no witness at n={n}, c={c}")
                n += 1
                x = x*n % modulus
            lines += [f"private theorem {row} : Segments {c} {start} {n} {left} {x} :=",
                      f"  .chunk {start} {k} {left} {x} 0x{w:x} (by decide +kernel)"]
            rows.append(row)
        lines += [f"theorem block{name} : Segments {c} {part_start} {n} {part_x} {x} :=",
                  f"  {join(rows)}"]
        write(dest / f"{name}.lean", lines)
        parts.append(f"block{name}")
        imports.append(f"import {name}")
    lines = ["module", "public import ShiftSound", *imports, "@[expose] public section",
             "namespace Erdos1108.Window",
             f"theorem finite{c} {{n y : ℕ}} (lo : {START} ≤ n) (hi : n < {STOP}) :",
             f"    n.factorial + {c} ≠ y^2 := by",
             f"  have h : Segments {c} {START} {STOP} {factorial(START)} {x} :=",
             f"    {join(parts)}", "  exact (h.sound (by decide)).2 lo hi",
             f"#print axioms finite{c}"]
    write(dest / f"{prefix}.lean", lines)
    print(f"shift {c} generated {len(parts)} parts for {STOP-START} indices", flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path)
    parser.add_argument("dest", type=Path)
    parser.add_argument("shifts", nargs="*", type=int)
    args = parser.parse_args()
    args.dest.mkdir(parents=True, exist_ok=True)
    for shift in args.shifts or SHIFTS:
        generate(args.upstream, args.dest, shift)
