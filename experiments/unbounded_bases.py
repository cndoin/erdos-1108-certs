"""Certify an empty set of exponent classes without any upper exponent bound."""
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from json import dumps, loads
from pathlib import Path
from replay_base_powers import TABLE, CUT, period, small
from base_powers import lift, coprime_part, digits
from math import lcm


def empty_classes(y):
    states = [CUT]
    step, unit, count = 1, 1, 0
    for b, (place, _) in enumerate(TABLE, 2):
        unit *= coprime_part(b, y)
        new, size = lift(y, b, unit, step)
        nxt = []
        modulus = b*place
        ratio = pow(y, step, modulus)
        for a in states:
            value = pow(y, a, modulus)
            for i in range(size):
                count += 1
                if value < 2*place:
                    nxt.append(a+i*step)
                value = value*ratio % modulus
        states, step = nxt, new
        if not states:
            return y, b, count, small(y)
    raise ArithmeticError((y, "no closure", len(states)))


def local_empty(y):
    states = [(0, 0)]
    step, count = 1, 0
    for b, (place, changed) in enumerate(TABLE, 2):
        mod, new = 1, step
        for p, pe in changed:
            new = lcm(new, period(y, p, pe))
            mod *= pe
        nxt = []
        # Use the zero-based representative. Move into the stable range
        # by adding the same multiple of the new period to every exponent.
        bias = ((CUT+new-1)//new)*new
        ratio = pow(y, step, mod)
        for a, prev in states:
            v = pow(y, a+bias, mod)
            for k in range(a, new, step):
                count += 1
                if (prev-v) % mod == 0:
                    nxt.append((k, prev))
                elif (prev+place-v) % mod == 0:
                    nxt.append((k, prev+place))
                v = v*ratio % mod
        states, step = nxt, new
        if not states:
            hits = [[y, k, d] for k in range(2, CUT)
                    if (d := digits(y**k)) is not None]
            return y, b, count, hits
    raise ArithmeticError((y, "no local closure", len(states)))


def selected(y):
    return any(y % p == 0 for p in range(2, 101))


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--last", type=int, default=10000)
    cli.add_argument("--jobs", type=int, default=1)
    cli.add_argument("--local", action="store_true")
    cli.add_argument("--out", type=Path)
    cli.add_argument("--check", action="store_true")
    args = cli.parse_args()
    method = local_empty if args.local else empty_classes
    bases = [y for y in range(2, args.last+1) if selected(y)]
    if args.jobs == 1:
        rows = list(map(method, bases))
    else:
        with ProcessPoolExecutor(args.jobs) as ex:
            rows = list(ex.map(method, bases, chunksize=10))
    hits = [item for _, _, _, hh in rows for item in hh]
    obj = dict(count=len(rows), cutoff=CUT,
               max_radix=max(b for _, b, _, _ in rows),
               tests=sum(t for _, _, t, _ in rows), hits=hits)
    print(obj)
    obj["closures"] = [list(r[:3]) for r in rows]
    if args.check:
        data = loads(Path(__file__).with_name("unbounded_bases_10000.json").read_text("utf8"))
        if not (2 <= args.last <= 10000):
            raise ValueError("--check is for the ledger through 10000")
        for key in ("closures", "hits"):
            if obj[key] != [r for r in data[key] if r[0] <= args.last]:
                raise ArithmeticError(key)
        if args.last == 10000 and obj != data:
            raise ArithmeticError("summary")
    if args.out:
        args.out.write_text(dumps(obj, separators=(",", ":"))+"\n", encoding="utf8")


if __name__ == "__main__":
    main()
