# The exact factorial at 192H for d = 143

For $H=2^{44}$ and $Y=(14!+17!+24!+143!)/959920164403200$, write
$F_i=(iH)!$ and do all arithmetic modulo $Y$. The
[full factorial table](min14_exact143_factorials.csv) gives residues and
inverses at four additional indices, **32H, 64H, 96H and 192H**.
Removing just these insertions recovers the
[144H table](min14_peak143_factorials.csv) byte for byte. The last
entry gives $\gcd((3377699720527872)!,Y)=1$. It confirms the
[existing prime bound and order counts](min14_weight143.md).
The question at 143 remains open.

## Two odd intervals

The [two product streams](min14_exact143.csv) supply

$$
 O_{a,b}=\prod_{j=aH}^{bH-1}(2j+1)
$$

for $(a,b)=(15,16),(30,32)$. Split the interval $(2aH,2bH]$
into its odd and even terms to obtain

$$
 F_{2b} F_a= F_{2a} O_{a,b} 2^{(b-a)H} F_b .
$$

The first stream gives $F_{32}$, which is needed for the second
identity at $b=32$. At this stage $F_{96}$ is also available.
The second stream gives $F_{64}$, completing the inputs for $F_{192}$.

## Restoring multiples of 2 and 3

Let $U_{6i}$ be the [unit record](min14_weight143_units.csv) at $6iH$.
This consists of $F_{30}$ times all terms coprime to 6 in $(30H,6iH]$.
Insert the even terms and the multiples of 3, dividing once by the
common multiples of 6. This gives

$$
 F_{6i} F_{15} F_{10} F_i =
 U_{6i} 12^{(i-5)H} F_{3i} F_{2i} F_5 .
$$

For $i=16$ we need $F_{48},F_{32},F_{16}$. For $i=32$ we need
$F_{96},F_{64},F_{32}$. The two identities use only units with
checked inverses. Other intermediate unit records, including 186H,
are not individual factorial residues.

## Reproduction

First follow the [unit product replay](min14_weight143.md#replay).
Keep the same directories r and w and the original long.csv.
From experiments run

    set -eu
    for a in 15 30
    do
      b=$((a*16/15))
      "$w/run" 2 1 "$a" "$b" --small > "$w/small.2.1.$a.$b"
      "$w/run" 2 1 "$a" "$b" > "$w/x.2.1.$a.$b"
    done
    python3 -SO min14_exact143.py long.csv "$r" "$w"
    python3 -SO min14_exact143_tests.py

Without arguments the [checker](min14_exact143.py) verifies archives
only. The [second check](min14_exact143_tests.py) requires Node.js.
It feeds the combined streams to the [BigInt audit](min14_wheel143_audit.cjs),
which takes quotients of consecutive products and uses the preceding
available multiple of 6 for each factorial step. It also tests
truncation, duplication and changed fields in the odd intervals.
The product computations themselves are shared.
