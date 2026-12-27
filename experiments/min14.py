"""Four distinct factorials, minimum index 14. Run with Python 3.11+.

    python -m pip install python-flint==0.9.0
    python min14.py
    python -m pip install cypari==2.5.7
    python min14.py --pari

The 66 previous candidates are checked against a fresh recursive enumeration.
If a prefix sum has valuation one at p, the next index must be below 2*p:
all factorials from (2*p)! onward vanish modulo p^2. This bounds every
branch below without assuming any external upper bound on the last index.
At a full tuple a valuation-one prime disproves powerfulness. A missing
witness leaves the tuple open. No assumption about search completeness
for primes beyond 2000 is required. The two modes independently check
primality and use exact factorials vs modular products respectively.
"""
from math import factorial, isqrt
import sys

INITIAL = (50, 54, 57, 61, 64, 66, 68, 69, 71, 74, 77, 80, 89, 100, 105, 109, 115, 116, 117, 118, 119, 128, 129, 132, 134, 136, 142, 143, 146, 149, 154, 161, 162, 168, 172, 173, 178, 179, 181, 185, 190, 194, 199, 200, 201, 205, 210, 216, 219, 224, 226, 230, 232, 233, 235, 238, 240, 241, 244, 253, 261, 266, 267, 269, 272, 279)
OPEN = (89, 117, 129, 132, 143, 149, 172, 173, 181, 185, 200, 210, 230, 232, 261, 272)
# Last index -> prime for (14,17,24,d), including the earlier d=47 case.
WITNESS = {
    26: 3823,
    27: 108271,
    29: 23033137,
    32: 4481,
    34: 71456821,
    35: 2399,
    36: 737053,
    39: 2335481,
    40: 1034953,
    41: 2153,
    43: 5449,
    44: 196929529,
    45: 86467,
    46: 2579,
    47: 269421615569414567736256451262912922246354171,
    50: 43845168487,
    52: 75323,
    54: 15809906173,
    56: 5903,
    57: 226144153623106129,
    58: 2909,
    59: 108127,
    61: 50486398797719002879869294449,
    64: 1683871261,
    66: 591713455687,
    67: 11549,
    68: 3047287739,
    69: 178267379698739096262943732962415326408149798263592232170015810723512320000646354171,
    71: 885988877102733308426830352823204172248504497370053393884978579295856230400000646354171,
    72: 2441,
    73: 15319,
    74: 344600057815845503912765104748468323571022333225098047231199108545647505676697600000646354171,
    77: 3117208814912131,
    79: 16007,
    80: 6055327969343,
    81: 9935711,
    82: 4969,
    86: 174389,
    87: 7481,
    88: 144018421,
    90: 9311,
    92: 69549719,
    93: 3137,
    100: 204593534422446256767971,
    102: 1198973,
    104: 249964157,
    105: 5867259347,
    107: 75337,
    108: 2617,
    109: 2165176009,
    110: 3761,
    111: 31248947,
    113: 7177,
    115: 3930756858703,
    116: 35347821728085649726197883021324620906909658798800098207216597745074071705157414137552241887218151238640414689290896492781686798735337477450381614120960000000000000000646354171,
    118: 10270664867,
    119: 437674366763,
    120: 554969,
    121: 82507219,
    122: 15053,
    123: 845753,
    126: 2213,
    128: 1534704164850487,
    134: 24319466953,
    135: 18521,
    136: 3814633847,
    137: 25693,
    139: 27996191,
    140: 33181,
    142: 7483347383785540447494971,
    144: 846259,
    145: 18181,
    146: 8341057494680021,
    147: 332039,
    148: 636673,
    151: 32917,
    154: 1769360784855893279,
    155: 138113,
    158: 67805873,
    161: 312538216849,
    162: 124813015825973,
    164: 1219957,
    166: 230827,
    167: 3707149,
    168: 41056510543,
    169: 10204871,
    170: 294751,
    176: 749939,
    178: 13799374368607883057,
    179: 39149521697863,
    182: 3259,
    183: 9043,
    184: 682151,
    186: 14071,
    187: 81749,
    188: 66947,
    189: 335104243,
    190: 1602895102526689,
    191: 507827,
    194: 55934895319,
    196: 547957,
    197: 81842681,
    199: 19862608009267,
    201: 153974354620621,
    202: 204361,
    203: 72647,
    204: 761399,
    205: 734839576471309,
    206: 3307,
    208: 2991619,
    209: 4023353,
    211: 788387,
    214: 20143,
    216: 14363452273,
    218: 1180961,
    219: 35110926588383,
    221: 10259,
    222: 4793,
    224: 11486743277557,
    226: 1965993329,
    228: 12637,
    229: 58141519,
    231: 5443,
    233: 366632739641837,
    234: 3209,
    235: 854442637519,
    236: 3121333,
    237: 189391,
    238: 55177247747,
    240: 27587739397,
    241: 6045452711,
    242: 525649,
    244: 3693105089,
    249: 1153967,
    250: 2377,
    252: 16871,
    253: 3545786371,
    254: 5471,
    255: 39397,
    257: 8503489,
    263: 2837,
    265: 406561,
    266: 244987500287953979,
    267: 17551483997,
    269: 2197172011,
    273: 3167,
    274: 2381,
    275: 3209,
    279: 18870392119,
    281: 23357,
    282: 32653,
}


def require(ok, context):
    if not ok:
        raise ValueError(context)


def verify(use_pari):
    if use_pari:
        from cypari import pari
        def prime(p):
            return bool(pari(f"isprime({p})"))
        def residue(indices, p):
            total = 0
            for n in indices:
                value = 1
                for k in range(2, n + 1):
                    value = value * k % (p*p)
                total += value
            return total % (p*p)
    else:
        from flint import fmpz
        def prime(p):
            return bool(fmpz(p).is_prime())
        def residue(indices, p):
            return sum(factorial(n) for n in indices) % (p*p)

    small = [p for p in range(2, 2001)
             if all(p % j for j in range(2, isqrt(p)+1))]
    leaves = set()

    def visit(indices, value):
        for p in small:
            if value % p == 0 and value % (p*p):
                if len(indices) < 4:
                    for n in range(indices[-1]+1, 2*p):
                        visit(indices+(n,), value+factorial(n))
                return
        require(len(indices) == 4 and indices[:3] == (14,17,24), indices)
        leaves.add(indices[3])

    visit((14,), factorial(14))
    require(len(leaves) == 167, len(leaves))
    require(len(INITIAL) == len(set(INITIAL)) == 66, INITIAL)
    require(set(INITIAL) <= leaves, INITIAL)
    require(set(OPEN) <= set(INITIAL) and len(set(OPEN)) == len(OPEN), OPEN)
    require(set(WITNESS) == leaves - set(OPEN), 'witness coverage')
    for d in OPEN:
        for p, exponent in ((2,11), (3,5)):
            r = residue((14,17,24,d), p**(exponent+1))
            require(r % p**exponent == 0 and r % p**(exponent+1) != 0, (d,p))
    for d, p in WITNESS.items():
        require(p > 2000 and prime(p), ('not prime', d, p))
        r = residue((14,17,24,d), p)
        require(r != 0 and r % p == 0, ('wrong valuation', d, p))
    require({d for d,p in WITNESS.items() if p <= 10**9} | {47} == leaves - set(INITIAL), "original baseline")
    print('Verified witnesses:', len(WITNESS))
    print('Excluded from previous 66:', len(INITIAL)-len(OPEN))
    print('Unresolved:', len(OPEN), OPEN)


if __name__ == '__main__':
    require(sys.argv[1:] in ([], ['--pari']), 'expected no option or --pari')
    verify(bool(sys.argv[1:]))
