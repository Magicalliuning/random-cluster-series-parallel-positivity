import HubSevenKernel

namespace RC.Hub.Seven

def bit (m i : Nat) : Nat := (m >>> i) &&& 1

def degOk3 (m : Nat) : Bool :=
  let d3 := bit m 3 + bit m 4 + bit m 5 + bit m 9
  let d4 := bit m 6 + bit m 7 + bit m 8 + bit m 9
  !(d3 == 1 || d3 == 2 || d4 == 1 || d4 == 2)

def degOk6 (m : Nat) : Bool :=
  let d4 := bit m 6 + bit m 7 + bit m 8 + bit m 9 + bit m 14
  let d5 := bit m 10 + bit m 11 + bit m 12 + bit m 13 + bit m 14
  !(d4 == 1 || d4 == 2 || d5 == 1 || d5 == 2)

def degOkG0 (m : Nat) : Bool :=
  let d4 := bit m 0 + bit m 1 + bit m 2 + bit m 3 + bit m 12 + bit m 13
  let d5 := bit m 4 + bit m 5 + bit m 6 + bit m 7 + bit m 12 + bit m 14
  let d6 := bit m 8 + bit m 9 + bit m 10 + bit m 11 + bit m 13 + bit m 14
  3 <= d4 && 3 <= d5 && 3 <= d6

def reachPair (es : List (Nat × Nat)) (mask s t : Nat) : Bool :=
  let rec step (active : Nat) : Nat → List (Nat × Nat) → Nat
    | _, [] => active
    | idx, (u, v) :: rest =>
      if (mask >>> idx) &&& 1 == 1 then
        let hu := (active >>> u) &&& 1 == 1
        let hv := (active >>> v) &&& 1 == 1
        let na := if hu then active ||| (1 <<< v) else if hv then active ||| (1 <<< u) else active
        step na (idx + 1) rest
      else step active (idx + 1) rest
  let r0 := 1 <<< s
  let r1 := step r0 0 es
  let r2 := step r1 0 es
  let r3 := step r2 0 es
  let r4 := step r3 0 es
  let r5 := step r4 0 es
  let r6 := step r5 0 es
  ((r6 >>> t) &&& 1) == 1

def reachOk3 (m : Nat) : Bool := reachPair edgesK5 m 0 1 && reachPair edgesK5 m 0 2
def reachOk6 (m : Nat) : Bool := reachPair edgesK6 m 0 1 && reachPair edgesK6 m 2 3 && reachPair edgesK6 m 0 2
def reachOkG0 (m : Nat) : Bool := reachPair edgesG0 m 0 1 && reachPair edgesG0 m 2 3 && reachPair edgesG0 m 0 2

def isCanon (eps : List (List Nat)) (m : Nat) : Bool :=
  eps.all fun ep => m <= applyEPerm ep m

-- O(1) sorted-cursor check: scans [lo, lo + count) and verifies that every mask satisfying
-- `degOk && isCanon && reachOk` equals the head of `orbs` (popping it)! Zero bitmaps, zero list search!
def scanCanon (degOk reachOk : Nat → Bool) (eps : List (List Nat)) (lo count : Nat) (orbs : List Nat) : Bool :=
  let rec go : Nat → Nat → List Nat → Bool
    | 0, _, rem => rem.isEmpty
    | n + 1, m, rem =>
      if degOk m && isCanon eps m && reachOk m then
        match rem with
        | h :: tl => if h == m then go n (m + 1) tl else false
        | [] => false
      else go n (m + 1) rem
  go count lo orbs

def compEPerm (ep1 ep2 : List Nat) : List Nat := ep1.map fun i => ep2[i]?.getD 0

end RC.Hub.Seven
