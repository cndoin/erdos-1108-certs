"""Validate the archived d=143 run. A separate C++ replay establishes residues."""
from pathlib import Path
from sys import argv
from hashlib import sha256
from min14_factorial143 import BLOCK, SMALL, ROOT, verify_rows, require

ARCHIVE = ROOT/'min14_long143.csv'
DIGEST21 = '8a2a25532959df1d750699d6bc6e663b9e585d50c65b1130b3195a446929f123'
DIGEST27 = '50c7367bcf8577865a62f6894430006007eaca45ced6706c3150aada87c1594a'


def prefix(data, n):
    return b''.join(data.splitlines(keepends=True)[:1+len(SMALL)+n])


def validate(path=ARCHIVE, replay=None):
    data = path.read_bytes()
    n = data.count(b'\n') - len(SMALL) - 1
    require(n == 27 and data.endswith(b'\n'), 'incomplete archive')
    require(prefix(data, 4) == (ROOT/'min14_factorial143.csv').read_bytes(), 'old prefix')
    require(sha256(prefix(data, 21)).hexdigest() == DIGEST21, 'recovered run')
    require(sha256(data).hexdigest() == DIGEST27, 'full run')
    keys = SMALL + tuple(i*BLOCK for i in range(1, n+1))
    require(verify_rows(path, keys) == n*BLOCK, 'last checkpoint')
    if replay is not None:
        require(replay.read_bytes() == data, 'factorial replay mismatch')
    return n


if __name__ == '__main__':
    require(len(argv) in (1, 2), 'optional argument: path to C++ --long output')
    n = validate(replay=Path(argv[1]) if len(argv)==2 else None)
    print('Checked small controls, prefix and inverses through', n, '* 2^44')
    print('Compared C++ replay' if len(argv)==2 else 'No separate C++ replay supplied')
