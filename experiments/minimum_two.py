"""Exact dyadic order bound at minimum 2 and checks for the even-base argument."""
from math import factorial, isqrt


def require(ok, data):
    if not ok:
        raise ArithmeticError(data)


def check_two():
    # Carry the divided prefix rather than the full factorial sum.
    # At step i its denominator is the 2-part of i!.
    states = [(1, (2,))]
    odd = 3
    for i in range(3, 256):
        step = (i+1) & -(i+1)
        nxt = [(v//step, chosen+extra) for a, chosen in states
               for v, extra in ((a, ()), (a+odd, (i,))) if v % step == 0]
        if i == 255:
            require(not nxt, "surviving multiple of 2^255")
            for a, chosen in states:
                for v, extra in ((a, ()), (a+odd, (i,))):
                    if v % 256 == 128:
                        indices = chosen + extra
                        value = sum(map(factorial, indices))
                        if value % (2**255) == 2**254:
                            return indices
            raise ArithmeticError("sharpness witness missing")
        odd *= (i+1)//step
        states = nxt
    raise ArithmeticError("incomplete traversal")


def small_obstructions():
    tests = 0
    for m in range(3, 1001):
        # Primes exceeding m never divide the prescribed part.
        div = 1
        for j in range(1, 5):
            n = m+j
            if any(n % p == 0 for p in range(2, 1+isqrt(n))):
                div *= n
        for mask in range(8):
            d = f = 1
            for j in range(1, 4):
                f *= m+j
                if (mask >> (j-1)) & 1:
                    d += f
            require(d % div != 0, (m, div, mask, d))
            tests += 1
    return tests


if __name__ == "__main__":
    witness = check_two()
    print("minimum 2, exact order 254, indices:", witness)
    print("four-step checks:", small_obstructions())
