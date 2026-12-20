module

@[expose] public section

set_option genInjectivity false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-! Bit-parallel verifier for the ordinary-point partition. A bit in a
    selection lane records a necessary condition, never a count or a hash. -/
namespace Prism

abbrev bit (i : Nat) := Nat.shiftLeft 1 i
abbrev ones (n : Nat) := Nat.sub (bit n) 1
abbrev lo (a n : Nat) := Nat.land a (ones n)
abbrev atOff (a i n : Nat) := lo (Nat.shiftRight a i) n
abbrev on (a i : Nat) := Nat.beq (Nat.land (Nat.shiftRight a i) 1) 1
abbrev eqn := Nat.beq
abbrev union := Nat.lor
abbrev inter := Nat.land
abbrev ins (w a i : Nat) := Nat.shiftLeft a (Nat.mul w i)
abbrev put2 (w a x y : Nat) := union (ins w a x) (ins w a y)
abbrev put3 (w a x y z : Nat) := union (put2 w a x y) (ins w a z)

def binom : Nat → Nat → Nat
  | 0, k => if eqn k 0 then 1 else 0
  | n+1, k => if eqn k 0 then 1 else binom n k + binom n (k-1)

/-- One bit per k-subset of [0,n), in colex order. -/
def choices : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, k, i => if eqn k 0 then 0 else
      union (choices n k i) (Nat.shiftLeft
        (if eqn i n then ones (binom n (k-1)) else choices n (k-1) i) (binom n k))

structure Tr where
  x : Nat
  y : Nat
  z : Nat

def cover (w : Nat) (f : Nat → Nat) : List Tr → Nat → Nat
  | [], _ => 0
  | a::ts, i => union (put3 w (f i) a.x a.y a.z) (cover w f ts (i+1))

abbrev allAt (w v : Nat) := inter v (Nat.shiftRight v w)

def meet (w v : Nat) := lo (allAt (8*w) (allAt (4*w) (allAt (2*w) (allAt w v)))) w

def pairMask (w b p : Nat) := put2 w (ones w) (atOff b (8*p) 4) (atOff b (8*p+4) 4)

def available (w b c p q : Nat) := meet w (union (union c (pairMask w b p)) (pairMask w b q))

def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, f => f n && allBelow n f

def oneTr (w : Nat) : List Tr → Nat → Nat
  | [], _ => 0
  | a::ts, t => if eqn t 0 then put3 w (ones w) a.x a.y a.z else oneTr w ts (t-1)

def miss (b : Nat) (ts : List Tr) (t : Nat) :=
  let c := union (cover 2024 (choices 24 3) ts 0) (oneTr 2024 ts t)
  Nat.ble t 23 && allBelow 6 fun p => allBelow p fun q => eqn (available 2024 b c p q) 0

def deficient (b : Nat) (ts : List Tr) (p r : Nat) :=
  let c := cover 10626 (choices 24 4) ts 0
  Nat.ble p 5 && allBelow 6 fun q => eqn q p || eqn q r || eqn (available 10626 b c p q) 0

def joinBelow : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => union (f n) (joinBelow n f)

abbrev subMask (s u : Nat) := eqn (inter s u) s

def nbr (b c p q : Nat) := joinBelow 6 fun r =>
  if eqn r p || eqn r q then 0 else available 10626 b c p r

def sel (u i : Nat) := choices 24 4 (atOff u (5*i) 5)

/-- A four-triangle set hit by every alternative at one endpoint.
    Any selection containing this set has no disjoint partner there. -/
def blocked (b c p q u : Nat) :=
  let a := sel u 0
  let d := sel u 1
  let e := sel u 2
  let f := sel u 3
  let n := if on u 20 then nbr b c q p else nbr b c p q
  if subMask n (union (union a d) (union e f)) then inter (inter a d) (inter e f) else 0

def chord (b c p q u : Nat) :=
  let v := available 10626 b c p q
  eqn v 0 || subMask v (union (blocked b c p q u) (blocked b c p q (Nat.shiftRight u 21)))

def countBits (s : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => countBits s n + (on s n).toNat

def unbalanced (b : Nat) (ts : List Tr) (u : Nat) :=
  let c := cover 10626 (choices 24 4) ts 0
  eqn (countBits u 6) 4 && allBelow 6 fun p => allBelow p fun q =>
    (on u p != on u q) || chord b c p q (Nat.shiftRight u (6 + 42 * (6*p + q)))

def terminal (b : Nat) (ts : List Tr) (c : Nat) :=
  let j := lo c 5
  if Nat.ble j 23 then miss b ts j
  else if eqn j 24 then deficient b ts (atOff c 5 3) (atOff c 8 3)
  else unbalanced b ts (Nat.shiftRight c 5)

def graphRow (a x : Nat) := atOff a (16*x) 16

def sides (x y z : Nat) := union (ins 16 (union (bit y) (bit z)) x)
  (union (ins 16 (union (bit x) (bit z)) y) (ins 16 (union (bit x) (bit y)) z))

def common (a x y : Nat) := lo (inter (Nat.shiftRight a (16*x)) (Nat.shiftRight a (16*y))) 16

/-- Each branch has a 4-bit neighbour. A nonlast child is prefixed by
    the bit length of its subtree. The cover must consume all candidates. -/
def kids (f : Nat → Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n+1, m, c =>
    let z := lo c 4
    let r := Nat.xor m (bit z)
    if eqn r 0 then f z (Nat.shiftRight c 4) else
      let len := atOff c 4 24
      f z (atOff c 28 len) && kids f n r (Nat.shiftRight c (28+len))

/-- Every common neighbour is considered, including all labellings of twins. -/
def tree (b : Nat) : Nat → Nat → List Tr → Nat → Bool
  | 0, _, ts, c => terminal b ts c
  | k+1, a, ts, c =>
    let x := lo c 4
    let y := atOff c 4 4
    let m := common a x y
    on a (16*x+y) && (eqn m 0 || kids (fun z r =>
      tree b k (Nat.xor a (sides x y z)) (⟨x,y,z⟩ :: ts) r) 16 m (Nat.shiftRight c 8))

structure Graph where
  adj : Nat
  pairs : Nat

def tested (g : Graph) (h : Nat) := tree g.pairs 24 g.adj [] h

def batch : List Graph → List Nat → Bool
  | [], [] => true
  | g::gs, c::cs => tested g c && batch gs cs
  | _, _ => false

def Sealed (gs : List Graph) : Prop := ∀ g, g ∈ gs → ∃ c, tested g c = true

theorem attest {gs : List Graph} (cs : List Nat) (h : batch gs cs = true) : Sealed gs := by
  induction gs generalizing cs with
  | nil => intro _ hg; cases hg
  | cons g gs ih =>
    cases cs with
    | nil => cases h
    | cons c cs =>
      change (tested g c && batch gs cs) = true at h
      rw [Bool.and_eq_true] at h
      intro v hv
      rcases List.mem_cons.mp hv with rfl | ht
      · exact ⟨c,h.1⟩
      · exact ih cs h.2 _ ht

theorem merge {gs hs : List Graph} (a : Sealed gs) (b : Sealed hs) : Sealed (gs ++ hs) := by
  intro g h
  exact (List.mem_append.mp h).elim (a g) (b g)

end Prism

/-! ## Projection onto pair graphs -/

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Prism

/-- One byte per ordinary point. The low seven bits label the all-ordinary
    quadruples that contain the point. -/
def support (w x : Nat) := atOff w (8*x) 8

def mark (n : Nat) (p : Nat → Bool) := joinBelow n (fun i => if p i then bit i else 0)

def compatible (w x y : Nat) := eqn (inter (support w x) (support w y)) 0

def adjacency (w : Nat) := joinBelow 16 fun x => ins 16 (mark 16 (compatible w x)) x

def degrees (w i : Nat) := mark 16 fun x => on (countBits (support w x) 7 - 1) i

def top (v : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if on v n then n else top v n

def endpoints (x y : Nat) := union (bit x) (bit y)

def side (x y : Nat) := union (ins 16 (bit y) x) (ins 16 (bit x) y)

def fieldAt (b i : Nat) := atOff b (4*i) 4

def store (b i v : Nat) := union (ins 4 v i) b

def putPair (b i x y : Nat) := store (store b (2*i+1) y) (2*i) x

def collect (v : Nat) (f : Nat → List Graph) : Nat → List Graph
  | 0 => []
  | n+1 => if on v n then collect v f n ++ f n else collect v f n

/-- The two masks l,h are the low and high bits of the residual degrees.
    A solution supplies a neighbour of any positive-degree pivot. -/
def grow : Nat → Nat → Nat → Nat → Nat → List Graph
  | 0, a, _, _, b => [⟨a,b⟩]
  | k+1, a, l, h, b =>
    let pos := union l h
    let x := top pos 16
    collect (inter (graphRow a x) pos) (fun y =>
      let r := endpoints x y
      grow k (Nat.xor a (side x y)) (Nat.xor l r) (Nat.xor h (inter r (Nat.xor r l)))
        (putPair b k x y)) 16

def projection (w : Nat) := grow 6 (adjacency w) (degrees w 0) (degrees w 1) 0

def same : List Graph → List Graph → Bool
  | [], [] => true
  | g::gs, v::vs => eqn g.adj v.adj && eqn g.pairs v.pairs && same gs vs
  | _, _ => false

theorem same_eq {gs vs : List Graph} (h : same gs vs = true) : gs = vs := by
  induction gs generalizing vs with
  | nil => cases vs with
    | nil => rfl
    | cons => cases h
  | cons g gs ih =>
    cases vs with
    | nil => cases h
    | cons v vs =>
      simp only [same,Bool.and_eq_true,eqn,Nat.beq_eq] at h
      have a := ih h.2
      have b := h.1.1; have c := h.1.2
      cases g; cases v; simp only at b c; rw [a,b,c]

def Checked (w : Nat) := Sealed (projection w)

theorem certify {w : Nat} {gs : List Graph} (s : Sealed gs) (h : same (projection w) gs = true) :
    Checked w := by unfold Checked; rw [same_eq h]; exact s

end Prism
