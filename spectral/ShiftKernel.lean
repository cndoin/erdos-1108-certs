/-
Adapted from BrocardKernel/Base.lean by Florent Tariolle, copyright 2026.
Apache-2.0, see LICENSE and NOTICE in this directory.
The scan takes an arbitrary additive shift c, fixed across all segments.
-/
module
public import BrocardKernel.Base

@[expose] public section
namespace Erdos1108.Window
open BrocardKernel

def checkDigit (c x w : Nat) : Bool :=
  let a := (w >>> 5) % 1048576
  let p := primeFor w
  (x + c + a*a) % p == 0 && (0 < a && a < p)

def window (c : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, x, _, y => x == y
  | k+1, n, x, w, y =>
    checkDigit c x w && window c k (n+1) (x*(n+1) % bigM) (w >>> 25) y

inductive Segments (c : Nat) : Nat → Nat → Nat → Nat → Prop
  | chunk (n k x y w : Nat) (ok : window c k n x w y = true) : Segments c n (n+k) x y
  | join {n j k x y z : Nat} :
    Segments c n j x y → Segments c j k y z → Segments c n k x z

end Erdos1108.Window
