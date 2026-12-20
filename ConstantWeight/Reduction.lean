module

public import ConstantWeight.Engine

/-! # Incidence reduction, grid exclusion and soundness of the prism search -/

@[expose] public section

/-! ## Finite sums and cancellation -/

section
/- Small finite sums over half-open intervals. The cancellation and distributivity
   lemmas below are proved directly, so their dependencies stay minimal. -/
set_option genInjectivity false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace PackingBound

theorem cancelR {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.le_of_succ_le_succ h)

theorem cancelL {a b c : Nat} (h : c + a ≤ c + b) : a ≤ b := by
  rw [Nat.add_comm c a, Nat.add_comm c b] at h
  exact cancelR h

theorem eqCancelL {a b c : Nat} (h : c + a = c + b) : a = b :=
  Nat.le_antisymm (cancelL (Nat.le_of_eq h)) (cancelL (Nat.le_of_eq h.symm))

theorem rightDist (a b c : Nat) : (a+b)*c = a*c + b*c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem product (a b c : Nat) : (a*b)*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ b, Nat.mul_add, ih]

theorem exchange (a b c : Nat) : a*(b*c) = b*(a*c) := by
  rw [← product, Nat.mul_comm a b, product]

theorem rearrange (a b c d : Nat) : (a+b)+(c+d) = (a+c)+(b+d) := by
  rw [Nat.add_assoc, Nat.add_left_comm b c, ← Nat.add_assoc]

theorem leftTight {a b c d : Nat} (lo : a ≤ c) (hi : b ≤ d) (e : a+b = c+d) : a = c := by
  apply Nat.le_antisymm lo
  apply cancelR (c := d)
  rw [← e]
  exact Nat.add_le_add_left hi a

theorem rightTight {a b c d : Nat} (lo : a ≤ c) (hi : b ≤ d) (e : a+b = c+d) : b = d := by
  apply Nat.le_antisymm hi
  apply cancelL (c := c)
  rw [← e]
  exact Nat.add_le_add_right lo b

theorem leOne {x : Nat} (h : x ≤ 1) : x = 0 ∨ x = 1 := by
  cases x with
  | zero => exact Or.inl rfl
  | succ k => exact Or.inr (congrArg Nat.succ (Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ h)))

def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => total n f + f n

theorem congrTotal {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total n f + f n = total n g + g n
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem mono {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    total n f ≤ total n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem tight {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i)
    (e : total n f = total n g) (i : Nat) (hi : i < n) : f i = g i := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    have h' : ∀ j, j < n → f j ≤ g j := fun j hj => h j (Nat.lt_succ_of_lt hj)
    have tail := h n (Nat.lt_succ_self n)
    change total n f + f n = total n g + g n at e
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
    | inl same => subst i; exact rightTight (mono h') tail e
    | inr lt => exact ih h' (leftTight (mono h') tail e) lt

theorem pointLe {n : Nat} (f : Nat → Nat) {i : Nat} (hi : i < n) : f i ≤ total n f := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
    | inl same => subst i; exact Nat.le_add_left _ _
    | inr lt => exact Nat.le_trans (ih lt) (Nat.le_add_right _ _)

theorem flat (n c : Nat) : total n (fun _ => c) = c*n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun k => k+c) ih

theorem sumZero (n : Nat) : total n (fun _ => 0) = 0 := by rw [flat, Nat.zero_mul]

theorem sumPositive {n : Nat} {f : Nat → Nat} (h : 0 < total n f) :
    ∃ i, i < n ∧ 0 < f i := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    cases Nat.eq_zero_or_pos (f n) with
    | inr pos => exact ⟨n, Nat.lt_succ_self n, pos⟩
    | inl z =>
      change 0 < total n f + f n at h
      rw [z] at h
      obtain ⟨i, hi, p⟩ := ih h
      exact ⟨i, Nat.lt_succ_of_lt hi, p⟩

theorem addTotal (n : Nat) (f g : Nat → Nat) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total n (fun i => f i + g i) + (f n + g n) = (total n f + f n) + (total n g + g n)
    rw [ih, rearrange]

theorem scale (n c : Nat) (f : Nat → Nat) : total n (fun i => c*f i) = c*total n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total n (fun i => c*f i) + c*f n = c*(total n f + f n)
    rw [ih, Nat.mul_add]

theorem scaleRight (n c : Nat) (f : Nat → Nat) : total n (fun i => f i*c) = total n f*c := by
  rw [Nat.mul_comm (total n f) c, ← scale]
  exact congrTotal (fun i _ => Nat.mul_comm _ _)

theorem transpose (n m : Nat) (f : Nat → Nat → Nat) :
    total n (fun i => total m (f i)) = total m (fun j => total n (fun i => f i j)) := by
  induction n with
  | zero => exact (sumZero m).symm
  | succ n ih =>
    change total n (fun i => total m (f i)) + total m (f n) = total m (fun j => total n (fun i => f i j) + f n j)
    rw [ih, addTotal]

def unitAt (i j : Nat) := if i = j then 1 else 0

theorem atSame (i : Nat) : unitAt i i = 1 := ite_eq_left rfl

theorem atOther {i j : Nat} (h : i ≠ j) : unitAt i j = 0 := ite_eq_right h

theorem totalUnit {i n : Nat} (h : i < n) : total n (unitAt i) = 1 := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    change total n (unitAt i) + unitAt i n = 1
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl same =>
      subst i
      have ht : total n (unitAt n) = total n (fun _ => 0) := congrTotal (fun j hj => atOther (Nat.ne_of_gt hj))
      rw [ht, sumZero, atSame]
    | inr lt => rw [ih lt, atOther (Nat.ne_of_lt lt)]

theorem uniqueEntry {n i j : Nat} {f : Nat → Nat} (hi : i < n) (hj : j < n)
    (cap : total n f ≤ 1) (fi : 0 < f i) (fj : 0 < f j) : i = j := by
  have lo : ∀ k, k < n → unitAt i k ≤ f k := by
    intro k _
    by_cases eq : i = k
    · subst k; rw [atSame]; exact fi
    · rw [atOther eq]; exact Nat.zero_le _
  have e := Nat.le_antisymm (mono lo) (by rw [totalUnit hi]; exact cap)
  by_cases eq : i = j
  · exact eq
  · have hj' := tight lo e j hj
    rw [atOther eq] at hj'
    exact False.elim (Nat.ne_of_lt fj hj')

end PackingBound
end

/-! ## Incidence -/

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace PackingBound

abbrev Mat := Nat → Nat → Nat

def cover (X : Mat) (x y : Nat) := total 39 (fun i => X x i * X y i)

/-- Rows are codewords. No hypotheses about column sizes, uncovered pairs,
    the non-four blocks or their symmetries. -/
structure Packing (X : Mat) : Prop where
  bit : ∀ x, x < 22 → ∀ i, i < 39 → X x i ≤ 1
  row : ∀ x, x < 22 → total 39 (X x) = 7
  pair : ∀ x, x < 22 → ∀ y, y < 22 → x ≠ y → cover X x y ≤ 1

def col (X : Mat) (i : Nat) := total 22 (fun x => X x i)
def meet (X : Mat) (i j : Nat) := total 22 (fun x => X x i * X x j)
def wt (X : Mat) (v : Nat → Nat) (x : Nat) := total 39 (fun i => X x i * v i)
def gap (X : Mat) (x y : Nat) := if x = y then 0 else if cover X x y = 0 then 1 else 0
def leave (X : Mat) (x : Nat) := total 22 (gap X x)

variable {X : Mat}

theorem gapIff {x y : Nat} : 0 < gap X x y ↔ x ≠ y ∧ cover X x y = 0 := by
  unfold gap
  by_cases e : x = y
  · rw [ite_eq_left e]
    exact ⟨fun h => False.elim (Nat.not_lt_zero _ h), fun h => False.elim (h.1 e)⟩
  · rw [ite_eq_right e]
    by_cases m : cover X x y = 0
    · rw [ite_eq_left m]; exact ⟨fun _ => ⟨e,m⟩, fun _ => Nat.succ_pos 0⟩
    · rw [ite_eq_right m]
      exact ⟨fun h => False.elim (Nat.not_lt_zero _ h), fun h => False.elim (m h.2)⟩

theorem gapFlip {x y : Nat} (h : 0 < gap X x y) : 0 < gap X y x := by
  obtain ⟨d,e⟩ := gapIff.mp h
  apply gapIff.mpr
  refine ⟨Ne.symm d, Eq.trans ?_ e⟩
  unfold cover
  exact congrTotal (fun _ _ => Nat.mul_comm _ _)

theorem posBoth {a b : Nat} (h : 0 < a*b) : 0 < a ∧ 0 < b := by
  constructor
  · cases Nat.eq_zero_or_pos a with
    | inr hp => exact hp
    | inl z => rw [z,Nat.zero_mul] at h; exact False.elim (Nat.not_lt_zero _ h)
  · cases Nat.eq_zero_or_pos b with
    | inr hp => exact hp
    | inl z => rw [z] at h; exact False.elim (Nat.not_lt_zero _ h)

theorem capOne {n : Nat} {f : Nat → Nat} (cap : ∀ x, x < n → f x ≤ 1)
    (uniq : ∀ x, x < n → 0 < f x → ∀ y, y < n → 0 < f y → x = y) : total n f ≤ 1 := by
  cases Nat.eq_zero_or_pos (total n f) with
  | inl z => rw [z]; exact Nat.zero_le _
  | inr pos =>
    obtain ⟨x,hx,fx⟩ := sumPositive pos
    refine Nat.le_trans ?_ (Nat.le_of_eq (totalUnit hx))
    apply mono
    intro y hy
    cases Nat.eq_zero_or_pos (f y) with
    | inl z => rw [z]; exact Nat.zero_le _
    | inr fy => rw [uniq x hx fx y hy fy,atSame]; exact cap y hy

theorem columnLinear (p : Packing X) {i j : Nat} (hi : i < 39) (hj : j < 39) (ne : i ≠ j) :
    meet X i j ≤ 1 := by
  apply capOne
  · intro x hx; exact Nat.mul_le_mul (p.bit x hx i hi) (p.bit x hx j hj)
  intro x hx xi y hy yi
  by_cases h : x = y
  · exact h
  · have a := posBoth xi
    have b := posBoth yi
    exact False.elim (ne (uniqueEntry hi hj (p.pair x hx y hy h) (Nat.mul_pos a.1 b.1) (Nat.mul_pos a.2 b.2)))

theorem sumCol (p : Packing X) : total 39 (col X) = 154 := by
  have t := transpose 22 39 X
  have e : total 22 (fun x => total 39 (X x)) = total 22 (fun _ => 7) := congrTotal p.row
  rw [flat, t] at e
  exact e

theorem sumWt (X : Mat) (v : Nat → Nat) :
    total 22 (wt X v) = total 39 (fun i => col X i * v i) := by
  apply Eq.trans (transpose 22 39 (fun x i => X x i * v i))
  exact congrTotal (fun i _ => scaleRight 22 (v i) (fun x => X x i))

theorem inside (X : Mat) (v : Nat → Nat) (i : Nat) :
    total 22 (fun x => X x i * wt X v x) = total 39 (fun j => meet X i j * v j) := by
  have h : total 22 (fun x => X x i * wt X v x) = total 22 (fun x => total 39 (fun j => (X x i * X x j)*v j)) := by
    apply congrTotal
    intro x _
    unfold wt
    rw [← scale]
    exact congrTotal (fun _ _ => (product _ _ _).symm)
  apply Eq.trans h
  apply Eq.trans (transpose 22 39 (fun x j => (X x i * X x j) * v j))
  exact congrTotal (fun j _ => scaleRight 22 (v j) (fun x => X x i * X x j))

theorem diagonal (p : Packing X) {x : Nat} (hx : x < 22) : cover X x x = 7 := by
  apply Eq.trans _ (p.row x hx)
  apply congrTotal
  intro i hi
  cases leOne (p.bit x hx i hi) with
  | inl e => rw [e]
  | inr e => rw [e]

theorem slots (p : Packing X) {x y : Nat} (hx : x < 22) (hy : y < 22) :
    gap X x y + cover X x y = 1 + 6*unitAt x y := by
  unfold gap
  by_cases e : x = y
  · subst y; rw [ite_eq_left rfl,diagonal p hx,atSame]
  · rw [ite_eq_right e,atOther e]
    cases leOne (p.pair x hx y hy e) with
    | inl z => rw [z,ite_eq_left rfl]
    | inr o => rw [o,ite_eq_right (Nat.ne_of_gt (Nat.succ_pos 0))]

theorem load (p : Packing X) {x : Nat} (hx : x < 22) :
    leave X x + wt X (col X) x = 28 := by
  have a := congrTotal (fun y hy => slots p hx (y := y) hy)
  rw [addTotal,addTotal,scale,totalUnit hx,flat] at a
  have b : total 22 (cover X x) = wt X (col X) x := by
    apply Eq.trans (transpose 22 39 (fun y i => X x i * X y i))
    exact congrTotal (fun i _ => scale 22 (X x i) (fun y => X y i))
  rw [b] at a
  exact a

theorem squareIdentity (p : Packing X) :
    total 22 (leave X) + total 39 (fun i => col X i * col X i) = 616 := by
  have a := congrTotal (fun x hx => load p (x := x) hx)
  rw [addTotal, sumWt, flat] at a
  exact a

end PackingBound
end

/-! ## Column sizes and uncovered pairs -/

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace PackingBound

def loss : Nat → Nat
  | 0 => 4
  | 1 => 3
  | 2 => 2
  | 3 => 1
  | _+4 => 0

def gain (c : Nat) := c - 4

theorem lossGain : ∀ c, c + loss c = 4 + gain c
  | 0 | 1 | 2 | 3 => rfl
  | k+4 => Nat.add_comm k 4

theorem high : ∀ c, 0 < gain c → 5 ≤ c ∧ loss c = 0
  | 0 | 1 | 2 | 3 | 4 => fun e => False.elim (Nat.not_lt_zero _ e)
  | k+5 => fun _ => ⟨Nat.le_add_left 5 k,rfl⟩

theorem smallSizes : ∀ c, gain c = 0 → loss c ≤ 1 → c = 3 ∨ c = 4
  | 0 | 1 | 2 => by decide
  | 3 => fun _ _ => Or.inl rfl
  | 4 => fun _ _ => Or.inr rfl
  | k+5 => fun eq _ => False.elim (Nat.ne_of_gt (Nat.succ_pos k) eq)

def cost (c : Nat) := 7*c + 2*gain c

theorem stepCost (k : Nat) : cost (k+6) = cost (k+5) + 9 := by
  change 7*(k+5+1) + 2*(k+1+1) = (7*(k+5) + 2*(k+1)) + (7+2)
  rw [Nat.mul_succ, Nat.mul_succ 2 (k+1), rearrange]

theorem stepSquare (n : Nat) : (n+1)*(n+1)+12 = n*n+12 + (n+(n+1)) := by
  rw [Nat.succ_mul, Nat.mul_succ, Nat.add_assoc (n*n) n, Nat.add_right_comm]

theorem strictCost (k : Nat) : cost (k+6) < (k+6)*(k+6) + 12 := by
  have go (j : Nat) (h : cost (j+5) ≤ (j+5)*(j+5)+12) :
      cost (j+6) < (j+6)*(j+6)+12 := by
    rw [stepCost,stepSquare (j+5)]
    have inc : 10 ≤ (j+5)+(j+5+1) := Nat.le_trans (by decide : 10 ≤ 5+6)
      (Nat.add_le_add (Nat.le_add_left 5 j) (Nat.le_add_left 6 j))
    exact Nat.add_le_add h inc
  induction k with
  | zero => exact go 0 (Nat.le_refl _)
  | succ k ih => exact go (k+1) (Nat.le_of_lt ih)

theorem tangent : ∀ n, cost n ≤ n*n+12
  | 0 | 1 | 2 | 3 | 4 | 5 => by decide
  | k+6 => Nat.le_of_lt (strictCost k)

theorem equalitySizes : ∀ n, cost n = n*n+12 → n=3 ∨ n=4 ∨ n=5
  | 0 | 1 | 2 => by decide
  | 3 => fun _ => Or.inl rfl
  | 4 => fun _ => Or.inr (Or.inl rfl)
  | 5 => fun _ => Or.inr (Or.inr rfl)
  | k+6 => fun e => False.elim (Nat.ne_of_lt (strictCost k) e)

def low (X : Mat) (i : Nat) := loss (col X i)
def over (X : Mat) (i : Nat) := gain (col X i)
def short (X : Mat) := total 39 (low X)
def excess (X : Mat) := total 39 (over X)

variable {X : Mat}

theorem mass (p : Packing X) : short X = 2 + excess X := by
  have a : total 39 (fun i => col X i + low X i) = total 39 (fun i => 4 + over X i) :=
    congrTotal (fun i _ => lossGain (col X i))
  rw [addTotal, addTotal,sumCol p,flat] at a
  apply eqCancelL (c := 154)
  rw [← Nat.add_assoc]
  exact a

theorem balance (p : Packing X) {x : Nat} (hx : x < 22) :
    leave X x + wt X (over X) x = wt X (low X) x := by
  have a : total 39 (fun i => X x i * col X i + X x i * low X i) =
      total 39 (fun i => X x i * 4 + X x i * over X i) := by
    apply congrTotal
    intro i _
    rw [← Nat.mul_add,← Nat.mul_add]
    exact congrArg (fun c => X x i * c) (lossGain (col X i))
  rw [addTotal,addTotal,scaleRight,p.row x hx] at a
  change wt X (col X) x + wt X (low X) x = 28 + wt X (over X) x at a
  rw [← load p hx,Nat.add_comm (leave X x),Nat.add_assoc] at a
  exact (eqCancelL a).symm

theorem costSum (p : Packing X) :
    total 39 (fun i => cost (col X i)) = 1078 + 2*excess X := by
  unfold cost
  rw [addTotal,scale,scale,sumCol p]
  rfl

theorem expense (p : Packing X) :
    total 22 (leave X) + total 39 (fun i => col X i * col X i + 12) = 1084 := by
  rw [addTotal,flat,← Nat.add_assoc,squareIdentity p]

theorem ceilingCost (p : Packing X) : total 39 (fun i => col X i * col X i + 12) ≤ 1084 :=
  Nat.le_trans (Nat.le_add_left _ (total 22 (leave X))) (Nat.le_of_eq (expense p))

theorem excessBound (p : Packing X) : excess X ≤ 3 := by
  have a := mono (n := 39) (fun i _ => tangent (col X i))
  rw [costSum p] at a
  cases Nat.lt_or_ge (excess X) 4 with
  | inl lt => exact Nat.le_of_lt_succ lt
  | inr ge =>
    have im := Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 ge) 1078) (Nat.le_trans a (ceilingCost p))
    exact False.elim ((by decide : ¬ (1078 + 2*4 ≤ 1084)) im)

theorem saturated (p : Packing X) (eq : excess X = 3) :
    (∀ i, i < 39 → col X i = 3 ∨ col X i = 4 ∨ col X i = 5) ∧
    (∀ x, x < 22 → leave X x = 0) := by
  have a := costSum p
  rw [eq] at a
  have b := ceilingCost p
  have lo := mono (n := 39) (fun i _ => tangent (col X i))
  have e := Nat.le_antisymm lo (Nat.le_trans b (Nat.le_of_eq a.symm))
  constructor
  · intro i hi
    exact equalitySizes _ (tight (fun j _ => tangent (col X j)) e i hi)
  · have c := expense p
    rw [← e,a] at c
    have h : total 22 (leave X) ≤ 0 := cancelR (c := 1084) (Nat.le_of_eq c)
    exact fun x hx => Nat.eq_zero_of_le_zero (Nat.le_trans (pointLe (leave X) hx) h)

end PackingBound
end

/-! ## Classification of the leave -/

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace PackingBound

def mark (X : Mat) (k i : Nat) := unitAt k (col X i)
def count (X : Mat) (k : Nat) := total 39 (mark X k)
def incidence (X : Mat) (k : Nat) := wt X (mark X k)

/-- In the first branch the two triples are disjoint. Their union is precisely
    the set of vertices of leave degree one, and all leave edges cross. -/
structure Prism (X : Mat) : Prop where
  size : ∀ i, i < 39 → col X i = 3 ∨ col X i = 4
  triples : count X 3 = 2
  fours : count X 4 = 37
  disjoint : ∀ x, x < 22 → incidence X 3 x ≤ 1
  matching : ∀ x, x < 22 → leave X x = incidence X 3 x
  cross : ∀ x, x < 22 → ∀ y, y < 22 → 0 < gap X x y →
    ∃ i, i < 39 ∧ col X i = 3 ∧ X x i = 1 ∧
    ∃ j, j < 39 ∧ col X j = 3 ∧ X y j = 1 ∧ i ≠ j

/-- The three rows and five columns are two partitions of the same set;
    each row meets each column in exactly one point. -/
structure Grid (X : Mat) : Prop where
  size : ∀ i, i < 39 → col X i = 3 ∨ col X i = 4 ∨ col X i = 5
  triples : count X 3 = 5
  fours : count X 4 = 31
  fives : count X 5 = 3
  none : ∀ x, x < 22 → leave X x = 0
  multiplicity : ∀ x, x < 22 → incidence X 3 x = incidence X 5 x ∧ incidence X 3 x ≤ 1
  cells : ∀ i, i < 39 → col X i = 5 → ∀ j, j < 39 → col X j = 3 → meet X i j = 1

variable {X : Mat}

theorem noCommon {x y : Nat} (e : cover X x y = 0) {i : Nat} (hi : i < 39) : X x i * X y i = 0 :=
  Nat.eq_zero_of_le_zero (Nat.le_trans (pointLe (fun j => X x j * X y j) hi) (Nat.le_of_eq e))

theorem uncoveredBudget (p : Packing X) {x y : Nat} (hx : x < 22) (hy : y < 22)
    (g : 0 < gap X x y) : wt X (low X) x + wt X (low X) y ≤ short X := by
  unfold wt short
  rw [← addTotal]
  apply mono
  intro i hi
  rw [← rightDist]
  have c : X x i + X y i ≤ 1 := by
    have e := noCommon (gapIff.mp g).2 hi
    cases leOne (p.bit x hx i hi) with
    | inl z => rw [z,Nat.zero_add]; exact p.bit y hy i hi
    | inr o => rw [o,Nat.one_mul] at e; rw [o,e]; exact Nat.le_refl _
  exact Nat.le_trans (Nat.mul_le_mul_right _ c) (Nat.le_of_eq (Nat.one_mul _))

theorem emptyExcess (z : excess X = 0) {i : Nat} (hi : i < 39) : over X i = 0 :=
  Nat.eq_zero_of_le_zero (Nat.le_trans (pointLe (over X) hi) (Nat.le_of_eq z))

theorem leaveLow (p : Packing X) (z : excess X = 0) {x : Nat} (hx : x < 22) :
    leave X x = wt X (low X) x := by
  have e : wt X (over X) x = total 39 (fun _ => 0) := by
    apply congrTotal
    intro i hi
    rw [emptyExcess z hi,Nat.mul_zero]
  have a := balance p hx
  rw [e,sumZero] at a
  exact a

theorem lowAtMostOne (p : Packing X) (z : excess X = 0) {x : Nat} (hx : x < 22) :
    wt X (low X) x ≤ 1 := by
  rw [← leaveLow p z hx]
  cases Nat.eq_zero_or_pos (leave X x) with
  | inl h => rw [h]; exact Nat.zero_le _
  | inr h =>
    obtain ⟨y,hy,g⟩ := sumPositive h
    have b := uncoveredBudget p hx hy g
    rw [mass p,z,← leaveLow p z hx,← leaveLow p z hy] at b
    have t : 1 ≤ leave X y := Nat.le_trans (gapFlip g) (pointLe (gap X y) hx)
    exact cancelR (c := 1) (Nat.le_trans (Nat.add_le_add_left t _) b)

theorem sizeNoLarge (p : Packing X) (z : excess X = 0) {i : Nat} (hi : i < 39) :
    col X i = 3 ∨ col X i = 4 := by
  apply smallSizes _ (emptyExcess z hi)
  cases Nat.eq_zero_or_pos (col X i) with
  | inl e =>
    have b := pointLe (low X) hi
    change loss (col X i) ≤ short X at b
    rw [e,mass p,z] at b
    exact False.elim ((by decide : ¬ (loss 0 ≤ 2 + 0)) b)
  | inr pos =>
    obtain ⟨x,hx,h⟩ := sumPositive pos
    have o := Nat.le_antisymm (p.bit x hx i hi) h
    have b := pointLe (fun j => X x j * low X j) hi
    rw [o,Nat.one_mul] at b
    exact Nat.le_trans b (lowAtMostOne p z hx)

theorem atTriple (p : Packing X) (z : excess X = 0) {x : Nat} (hx : x < 22)
    (h : 0 < leave X x) : ∃ i, i < 39 ∧ col X i = 3 ∧ X x i = 1 := by
  rw [leaveLow p z hx] at h
  obtain ⟨i,hi,hp⟩ := sumPositive h
  have a := posBoth hp
  refine ⟨i,hi,?_,Nat.le_antisymm (p.bit x hx i hi) a.1⟩
  cases sizeNoLarge p z hi with
  | inl e => exact e
  | inr e =>
    have b : 0 < loss (col X i) := a.2
    rw [e] at b
    exact False.elim (Nat.not_lt_zero _ b)

theorem lowMark (s : ∀ i, i < 39 → col X i = 3 ∨ col X i = 4 ∨ col X i = 5)
    {i : Nat} (hi : i < 39) : low X i = mark X 3 i := by
  unfold low mark
  rcases s i hi with e|e|e <;> rw [e] <;> rfl

theorem overMark (s : ∀ i, i < 39 → col X i = 3 ∨ col X i = 4 ∨ col X i = 5)
    {i : Nat} (hi : i < 39) : over X i = mark X 5 i := by
  unfold over mark
  rcases s i hi with e|e|e <;> rw [e] <;> rfl

theorem marks (s : ∀ i, i < 39 → col X i = 3 ∨ col X i = 4 ∨ col X i = 5) :
    count X 3 = short X ∧ count X 5 = excess X ∧
    (∀ x, incidence X 3 x = wt X (low X) x) ∧ (∀ x, incidence X 5 x = wt X (over X) x) ∧
    count X 3 + count X 5 + count X 4 = 39 := by
  refine ⟨congrTotal (fun _ hi => (lowMark s hi).symm), congrTotal (fun _ hi => (overMark s hi).symm), ?_, ?_, ?_⟩
  · intro x; apply congrTotal; intro i hi; rw [lowMark s hi]
  · intro x; apply congrTotal; intro i hi; rw [overMark s hi]
  · unfold count
    rw [← addTotal,← addTotal]
    refine Eq.trans ?_ (flat 39 1)
    apply congrTotal
    intro i hi
    unfold mark
    rcases s i hi with e|e|e <;> rw [e] <;> rfl

theorem noLarge (p : Packing X) (z : excess X = 0) : Prism X := by
  have s : ∀ i, i < 39 → col X i = 3 ∨ col X i = 4 ∨ col X i = 5 := by
    intro i hi
    cases sizeNoLarge p z hi with
    | inl e => exact Or.inl e
    | inr e => exact Or.inr (Or.inl e)
  obtain ⟨t,f,a,_,n⟩ := marks s
  rw [mass p,z] at t
  rw [t,f,z] at n
  refine ⟨fun _ hi => sizeNoLarge p z hi,t,eqCancelL (c := 2) n,?_,?_,?_⟩
  · intro x hx; rw [a]; exact lowAtMostOne p z hx
  · intro x hx; rw [a]; exact leaveLow p z hx
  · intro x hx y hy g
    obtain ⟨i,hi,ci,xi⟩ := atTriple p z hx (Nat.lt_of_lt_of_le g (pointLe (gap X x) hy))
    obtain ⟨j,hj,cj,yj⟩ := atTriple p z hy (Nat.lt_of_lt_of_le (gapFlip g) (pointLe (gap X y) hx))
    refine ⟨i,hi,ci,xi,j,hj,cj,yj,?_⟩
    intro e
    subst j
    have b := noCommon (gapIff.mp g).2 hi
    rw [xi,yj] at b
    exact Nat.ne_of_gt (Nat.succ_pos 0) b

/- A large column forces at least its size in total deficit. The two local
   inequalities separately retain the equality cases needed for the grid. -/
theorem rowCharge (p : Packing X) {i : Nat} (hi : i < 39) (big : 0 < over X i)
    (x : Nat) (hx : x < 22) : X x i ≤ X x i * wt X (low X) x := by
  cases leOne (p.bit x hx i hi) with
  | inl z => rw [z]; exact Nat.zero_le _
  | inr o =>
    have b := pointLe (fun j => X x j * over X j) hi
    rw [o,Nat.one_mul] at b
    rw [o,Nat.one_mul,← balance p hx]
    exact Nat.le_trans big (Nat.le_trans b (Nat.le_add_left _ _))

theorem colCharge (p : Packing X) {i : Nat} (hi : i < 39) (big : 0 < over X i)
    (j : Nat) (hj : j < 39) : meet X i j * low X j ≤ low X j := by
  by_cases e : i = j
  · subst j
    have z : low X i = 0 := (high _ big).2
    rw [z]; exact Nat.le_refl _
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (columnLinear p hi hj e)) (Nat.le_of_eq (Nat.one_mul _))

theorem chargeBound (p : Packing X) {i : Nat} (hi : i < 39) (big : 0 < over X i) :
    col X i ≤ short X := by
  have a := mono (rowCharge p hi big)
  rw [inside] at a
  exact Nat.le_trans a (mono (colCharge p hi big))

theorem sharpExcess (p : Packing X) (nz : excess X ≠ 0) : excess X = 3 := by
  obtain ⟨i,hi,big⟩ := sumPositive (Nat.pos_of_ne_zero nz)
  have e := Nat.le_trans (high _ big).1 (chargeBound p hi big)
  rw [mass p] at e
  exact Nat.le_antisymm (excessBound p) (cancelL (c := 2) e)

theorem chargeEquality (p : Packing X) (eq : excess X = 3) {i : Nat} (hi : i < 39)
    (big : 0 < over X i) :
    (∀ x, x < 22 → X x i = X x i * wt X (low X) x) ∧
    (∀ j, j < 39 → meet X i j * low X j = low X j) := by
  have a := mono (rowCharge p hi big)
  have b := mono (colCharge p hi big)
  have z : short X ≤ col X i := by rw [mass p,eq]; exact (high _ big).1
  rw [inside] at a
  have m := Nat.le_antisymm b (Nat.le_trans z a)
  have r := Nat.le_antisymm a (Nat.le_trans b z)
  rw [← inside] at r
  exact ⟨tight (rowCharge p hi big) r, tight (colCharge p hi big) m⟩

theorem withLarge (p : Packing X) (nz : excess X ≠ 0) : Grid X := by
  have eq := sharpExcess p nz
  obtain ⟨s,g⟩ := saturated p eq
  obtain ⟨t,f,a,b,n⟩ := marks s
  rw [mass p,eq] at t
  rw [eq] at f
  rw [t,f] at n
  refine ⟨s,t,eqCancelL (c := 8) n,f,g,?_,?_⟩
  · intro x hx
    have e := balance p hx
    rw [g x hx,Nat.zero_add] at e
    rw [a,b,← e]
    refine ⟨rfl,?_⟩
    cases Nat.eq_zero_or_pos (wt X (over X) x) with
    | inl z => rw [z]; exact Nat.zero_le _
    | inr h =>
      obtain ⟨i,hi,ip⟩ := sumPositive h
      obtain ⟨xp,big⟩ := posBoth ip
      have o := Nat.le_antisymm (p.bit x hx i hi) xp
      have u := (chargeEquality p eq hi big).1 x hx
      rw [o,Nat.one_mul,← e] at u
      exact Nat.le_of_eq u.symm
  · intro i hi ci j hj cj
    have big : 0 < over X i := by unfold over; rw [ci]; exact Nat.succ_pos _
    have u := (chargeEquality p eq hi big).2 j hj
    have l : low X j = 1 := by unfold low; rw [cj]; rfl
    rw [l,Nat.mul_one] at u
    exact u

inductive Branch (X : Mat) : Type where
  | prism (cert : Prism X)
  | grid (cert : Grid X)

def classify {X : Mat} (p : Packing X) : Branch X :=
  if z : excess X = 0 then .prism (noLarge p z) else .grid (withLarge p z)

theorem dichotomy (p : Packing X) : Prism X ∨ Grid X := by
  cases classify p with
  | prism h => exact Or.inl h
  | grid h => exact Or.inr h

theorem exclusive (a : Prism X) (b : Grid X) : False := by
  have e := a.triples.symm.trans b.triples
  exact (by decide : 2 ≠ 5) e
end PackingBound
end

/-! ## Enumeration -/

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace PackingBound

/-- Explicit finite selection. Bounds are half-open; no global selection principle. -/
def pick : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => if 0 < f n then n else pick n f

theorem pickGood {n : Nat} {f : Nat → Nat} (h : 0 < total n f) :
    pick n f < n ∧ 0 < f (pick n f) := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    change 0 < total n f + f n at h
    cases Nat.eq_zero_or_pos (f n) with
    | inl z =>
      have no : ¬ 0 < f n := by rw [z]; exact Nat.not_lt_zero _
      rw [z] at h
      rw [pick,ite_eq_right no]
      exact ⟨Nat.lt_succ_of_lt (ih h).1,(ih h).2⟩
    | inr pos => rw [pick,ite_eq_left pos]; exact ⟨Nat.lt_succ_self _,pos⟩

def ranked (f : Nat → Nat) (k i : Nat) := f i * unitAt k (total i f)
def select (n : Nat) (f : Nat → Nat) (k : Nat) := pick n (ranked f k)

theorem rankPositive {n : Nat} {f : Nat → Nat} (cap : ∀ i, i < n → f i ≤ 1)
    {k : Nat} (hk : k < total n f) : 0 < total n (ranked f k) := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hk)
  | succ n ih =>
    change k < total n f + f n at hk
    cases Nat.lt_or_ge k (total n f) with
    | inl lt =>
      have a := ih (fun i hi => cap i (Nat.lt_succ_of_lt hi)) lt
      exact Nat.lt_of_lt_of_le a (Nat.le_add_right _ _)
    | inr ge =>
      have u : k ≤ total n f := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hk (Nat.add_le_add_left (cap n (Nat.lt_succ_self _)) _))
      have e := Nat.le_antisymm u ge
      have pf : 0 < f n := by
        cases Nat.eq_zero_or_pos (f n) with
        | inr p => exact p
        | inl z => rw [z] at hk; exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt ge hk))
      have v : 0 < ranked f k n := by unfold ranked; rw [e, atSame, Nat.mul_one]; exact pf
      exact Nat.lt_of_lt_of_le v (pointLe _ (Nat.lt_succ_self n))

theorem positiveUnit {i j : Nat} (p : 0 < unitAt i j) : i = j := by
  by_cases e : i = j
  · exact e
  · rw [atOther e] at p; exact False.elim (Nat.not_lt_zero _ p)

theorem selectGood {n : Nat} {f : Nat → Nat} (cap : ∀ i, i < n → f i ≤ 1)
    {k : Nat} (hk : k < total n f) :
    select n f k < n ∧ f (select n f k) = 1 ∧ k = total (select n f k) f := by
  obtain ⟨hi,p⟩ := pickGood (rankPositive cap hk)
  have a := posBoth p
  exact ⟨hi, Nat.le_antisymm (cap _ hi) a.1, positiveUnit a.2⟩

structure Injects (m n : Nat) (r : Nat → Nat) : Prop where
  bound : ∀ i, i < m → r i < n
  inj : ∀ i, i < m → ∀ j, j < m → r i = r j → i = j

theorem selectInj {n m : Nat} {f : Nat → Nat} (cap : ∀ i, i < n → f i ≤ 1) (e : total n f = m) :
    Injects m n (select n f) := by
  subst m
  refine ⟨fun i hi => (selectGood cap hi).1,?_⟩
  intro i hi j hj h
  have a := (selectGood cap hi).2.2
  rw [h] at a
  exact a.trans (selectGood cap hj).2.2.symm

theorem unitLe (i j : Nat) : unitAt i j ≤ 1 := by
  by_cases e : i = j
  · subst j; rw [atSame]; exact Nat.le_refl _
  · rw [atOther e]; exact Nat.zero_le _

def hits (m : Nat) (r : Nat → Nat) (i : Nat) := total m (fun k => unitAt (r k) i)

theorem hitCount {m n : Nat} {r f : Nat → Nat} (inj : Injects m n r)
    (v : ∀ k, k < m → f (r k) = 1) (size : total n f = m) :
    ∀ i, i < n → hits m r i = f i := by
  apply tight
  · intro i _
    cases Nat.eq_zero_or_pos (hits m r i) with
    | inl z => rw [z]; exact Nat.zero_le _
    | inr p =>
      obtain ⟨k,hk,g⟩ := sumPositive p
      have e := positiveUnit g
      subst i
      rw [v k hk]
      exact capOne (fun _ _ => unitLe _ _) (fun a ha pa b hb pb => inj.inj a ha b hb ((positiveUnit pa).trans (positiveUnit pb).symm))
  · have a := transpose m n (fun k i => unitAt (r k) i)
    have b : total m (fun k => total n (unitAt (r k))) = total m (fun _ => 1) :=
      congrTotal (fun k hk => totalUnit (inj.bound k hk))
    rw [flat,Nat.one_mul] at b
    exact a.symm.trans (b.trans size.symm)

theorem unitSum {n i : Nat} (h : i < n) (v : Nat → Nat) :
    total n (fun j => unitAt i j * v j) = v i := by
  have e : total n (fun j => unitAt i j * v j) = total n (fun j => unitAt i j * v i) := by
    apply congrTotal
    intro j _
    by_cases same : i = j
    · subst i; rfl
    · rw [atOther same,Nat.zero_mul,Nat.zero_mul]
  rw [e,scaleRight,totalUnit h,Nat.one_mul]

theorem reindex {m n : Nat} {r f : Nat → Nat} (inj : Injects m n r)
    (v : ∀ k, k < m → f (r k) = 1) (size : total n f = m) (w : Nat → Nat) :
    total m (fun k => w (r k)) = total n (fun i => f i * w i) := by
  have b : total m (fun k => w (r k)) = total m (fun k => total n (fun i => unitAt (r k) i * w i)) :=
    congrTotal (fun k hk => (unitSum (inj.bound k hk) w).symm)
  apply Eq.trans b
  apply Eq.trans (transpose m n (fun k i => unitAt (r k) i * w i))
  apply congrTotal
  intro i hi
  exact (scaleRight m (w i) (fun j => unitAt (r j) i)).trans
    (congrArg (fun x => x * w i) (hitCount inj v size i hi))

theorem relabel {n : Nat} {r : Nat → Nat} (inj : Injects n n r) (w : Nat → Nat) :
    total n (fun k => w (r k)) = total n w := by
  have eq : total n (fun _ => 1) = n := (flat n 1).trans (Nat.one_mul _)
  apply Eq.trans (reindex inj (fun _ _ => rfl) eq w)
  exact congrTotal (fun _ _ => Nat.one_mul _)

variable {X : Mat}

theorem markCap (X : Mat) (k i : Nat) (_ : i < 39) : mark X k i ≤ 1 := unitLe _ _

theorem markEq {i k : Nat} (e : col X i = k) : mark X k i = 1 := by
  unfold mark; rw [e,atSame]

def block (X : Mat) (k : Nat) := select 39 (mark X k)

theorem blockGood {k m : Nat} (e : count X k = m) {i : Nat} (hi : i < m) :
    block X k i < 39 ∧ col X (block X k i) = k := by
  subst m
  have a := selectGood (markCap X k) hi
  have v : 0 < mark X k (block X k i) := Nat.le_of_eq a.2.1.symm
  exact ⟨a.1,(positiveUnit v).symm⟩

theorem blockInj {k m : Nat} (e : count X k = m) : Injects m 39 (block X k) :=
  selectInj (markCap X k) e

theorem incTotal (X : Mat) (k : Nat) : total 22 (incidence X k) = k * count X k := by
  unfold incidence count
  rw [sumWt,← scale]
  apply congrTotal
  intro i _
  by_cases e : k = col X i
  · rw [e]
  · unfold mark; rw [atOther e,Nat.mul_zero,Nat.mul_zero]

def outside (X : Mat) (x : Nat) := unitAt 0 (incidence X 3 x)

theorem outsideCount (cap : ∀ x, x < 22 → incidence X 3 x ≤ 1) :
    3 * count X 3 + total 22 (outside X) = 22 := by
  rw [← incTotal,← addTotal]
  refine Eq.trans ?_ (flat 22 1)
  apply congrTotal
  intro x hx
  unfold outside
  cases leOne (cap x hx) with
  | inl z => rw [z]; rfl
  | inr o => rw [o]; rfl

def extPoint (X : Mat) := select 22 (outside X)

theorem extInj {m : Nat} (eq : total 22 (outside X) = m) : Injects m 22 (extPoint X) :=
  selectInj (fun _ _ => unitLe _ _) eq

theorem extZero {m i : Nat} (eq : total 22 (outside X) = m) (hi : i < m) :
    incidence X 3 (extPoint X i) = 0 := by
  subst m
  have a := selectGood (f := outside X) (fun _ _ => unitLe _ _) hi
  have v : 0 < outside X (extPoint X i) := Nat.le_of_eq a.2.1.symm
  exact (positiveUnit v).symm

end PackingBound
end

/-! ## Residual -/

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace PackingBound

def Member (X : Mat) (x k i : Nat) : Prop := i < 39 ∧ col X i = k ∧ X x i = 1
def Linked (X : Mat) (x y : Nat) : Prop :=
  ∃ k, k ≠ 4 ∧ ∃ i, Member X x k i ∧ Member X y k i
def forbidden (X : Mat) (x y : Nat) : Prop := 0 < gap X x y ∨ Linked X x y

def fourPairs (X : Mat) (x y : Nat) := total 39 (fun i => mark X 4 i * (X x i * X y i))

def multiplicity (m : Nat) (Y : Mat) (x y : Nat) := total m (fun i => Y x i * Y y i)

/-- Each block is a four-element column. Exactly the non-banned pairs occur once. -/
structure Cover4 (m : Nat) (ban : Nat → Nat → Prop) (Y : Mat) : Prop where
  bit : ∀ x, x < 22 → ∀ i, i < m → Y x i ≤ 1
  size : ∀ i, i < m → col Y i = 4
  edge : ∀ x, x < 22 → ∀ y, y < 22 → x ≠ y →
    multiplicity m Y x y ≤ 1 ∧ (multiplicity m Y x y = 0 ↔ ban x y)

def pull (X : Mat) (r : Nat → Nat) : Mat := fun x i => X (r x) (block X 4 i)

variable {X : Mat} {x y i j k : Nat}

theorem blockOnto {m : Nat} (e : count X k = m) (hi : i < 39) (ci : col X i = k) :
    ∃ a, a < m ∧ block X k a = i := by
  have t := hitCount (blockInj e) (fun _ h => markEq (blockGood e h).2) e i hi
  rw [markEq ci] at t
  have p : 0 < hits m (block X k) i := Nat.le_of_eq t.symm
  obtain ⟨a,ha,v⟩ := sumPositive p
  exact ⟨a,ha,positiveUnit v⟩

theorem atTerm (a : Member X x k i) : 0 < X x i * mark X k i := by
  rw [markEq a.2.1,a.2.2]; exact Nat.succ_pos _

theorem incPos (a : Member X x k i) : 0 < incidence X k x :=
  Nat.lt_of_lt_of_le (atTerm a) (pointLe (fun j => X x j * mark X k j) a.1)

theorem memUniq (cap : incidence X k x ≤ 1) (a : Member X x k i) (b : Member X x k j) : i = j :=
  uniqueEntry a.1 b.1 cap (atTerm a) (atTerm b)

theorem forbiddenSym (a : forbidden X x y) : forbidden X y x := by
  rcases a with g | ⟨v,e,b,h,t⟩
  · exact Or.inl (gapFlip g)
  · exact Or.inr ⟨v,e,b,t,h⟩

theorem flipIff {t : Prop} (a : forbidden X x y ↔ t) : forbidden X y x ↔ t :=
  ⟨fun b => a.mp (forbiddenSym b),fun b => forbiddenSym (a.mpr b)⟩

theorem zeroLeave {x : Nat} (e : leave X x = 0) (hy : y < 22) (h : 0 < gap X x y) : False :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le h (pointLe (gap X x) hy)) e.symm

theorem fourBound (X : Mat) (x y : Nat) : fourPairs X x y ≤ cover X x y := by
  apply mono
  intro i _
  exact Nat.le_trans (Nat.mul_le_mul_right _ (unitLe 4 (col X i))) (Nat.le_of_eq (Nat.one_mul _))

theorem fourZero (p : Packing X) (hx : x < 22) (hy : y < 22) (d : x ≠ y) :
    fourPairs X x y = 0 ↔ forbidden X x y := by
  constructor
  · intro z
    cases Nat.eq_zero_or_pos (cover X x y) with
    | inl h => exact Or.inl (gapIff.mpr ⟨d,h⟩)
    | inr h =>
      obtain ⟨a,ha,t⟩ := sumPositive h
      have xi := Nat.le_antisymm (p.bit x hx a ha) (posBoth t).1
      have yi := Nat.le_antisymm (p.bit y hy a ha) (posBoth t).2
      refine Or.inr ⟨col X a,?_,a,⟨ha,rfl,xi⟩,⟨ha,rfl,yi⟩⟩
      intro e
      have r := pointLe (fun b => mark X 4 b * (X x b * X y b)) ha
      change mark X 4 a * (X x a * X y a) ≤ fourPairs X x y at r
      rw [markEq e,xi,yi,z] at r
      exact Nat.not_lt_zero _ r
  · intro b
    rcases b with g | ⟨v,e,a,xa,ya⟩
    · exact Nat.eq_zero_of_le_zero (Nat.le_trans (fourBound X x y) (Nat.le_of_eq (gapIff.mp g).2))
    cases Nat.eq_zero_or_pos (fourPairs X x y) with
    | inl z => exact z
    | inr h =>
      obtain ⟨b,hb,u⟩ := sumPositive h
      have c := posBoth u
      have t : 0 < X x a * X y a := by rw [xa.2.2,ya.2.2]; exact Nat.succ_pos _
      have eq := uniqueEntry xa.1 hb (p.pair x hx y hy d) t c.2
      have cb : col X b = 4 := (positiveUnit c.1).symm
      exact False.elim (e (xa.2.1.symm.trans ((congrArg (col X) eq).trans cb)))

theorem pullEdge {m : Nat} (e : count X 4 = m) (r : Nat → Nat) (a b : Nat) :
    multiplicity m (pull X r) a b = fourPairs X (r a) (r b) :=
  reindex (blockInj e) (fun _ h => markEq (blockGood e h).2) e (fun i => X (r a) i * X (r b) i)

theorem pullCover {m : Nat} {r : Nat → Nat} {ban : Nat → Nat → Prop} (p : Packing X)
    (e : count X 4 = m) (inj : Injects 22 22 r)
    (law : ∀ a, a < 22 → ∀ b, b < 22 → (forbidden X (r a) (r b) ↔ ban a b)) :
    Cover4 m ban (pull X r) := by
  refine ⟨fun a ha _ hi => p.bit _ (inj.bound a ha) _ (blockGood e hi).1,?_,?_⟩
  · intro i hi
    exact (relabel inj (fun x => X x (block X 4 i))).trans (blockGood e hi).2
  · intro a ha b hb d
    have l := inj.bound a ha
    have h := inj.bound b hb
    have n : r a ≠ r b := fun eq => d (inj.inj a ha b hb eq)
    rw [pullEdge e]
    exact ⟨Nat.le_trans (fourBound _ _ _) (p.pair _ l _ h n), (fourZero p l h n).trans (law a ha b hb)⟩

end PackingBound
end

/-! ## Labelling the grid -/

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace PackingBound
namespace G

inductive Label : Type where
  | cell (row column : Nat)
  | ext (k : Nat)

open Label

def tag : Nat → Label
  | 0 => cell 0 0 | 1 => cell 0 1 | 2 => cell 0 2 | 3 => cell 0 3 | 4 => cell 0 4
  | 5 => cell 1 0 | 6 => cell 1 1 | 7 => cell 1 2 | 8 => cell 1 3 | 9 => cell 1 4
  | 10 => cell 2 0 | 11 => cell 2 1 | 12 => cell 2 2 | 13 => cell 2 3 | 14 => cell 2 4
  | k+15 => ext k

def number : Label → Nat
  | cell i j => 5*i+j
  | ext k => k+15

def valid : Label → Prop
  | cell i j => i < 3 ∧ j < 5
  | ext k => k < 7

theorem tagCorrect : ∀ n, n < 22 → number (tag n) = n ∧ valid (tag n)
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 => fun _ => ⟨rfl, by unfold tag valid; decide⟩
  | k+15 => fun h => ⟨rfl, cancelR (c := 15) h⟩

/-- Non-edges on distinct vertices: a common grid row or column only. -/
def same (a b : Label) : Prop :=
  Label.casesOn (motive := fun _ => Prop) a
    (fun i j => Label.casesOn (motive := fun _ => Prop) b (fun r s => i = r ∨ j = s) (fun _ => False))
    (fun _ => False)

def ban (a b : Nat) := same (tag a) (tag b)

def cellPoint (X : Mat) (i j : Nat) :=
  pick 22 (fun x => X x (block X 5 i) * X x (block X 3 j))

def place (X : Mat) : Label → Nat
  | cell i j => cellPoint X i j
  | ext k => extPoint X k

def perm (X : Mat) (a : Nat) := place X (tag a)

variable {X : Mat} {i j r s k x y : Nat}

theorem outer (g : Grid X) : total 22 (outside X) = 7 := by
  have a := outsideCount (fun x hx => (g.multiplicity x hx).2)
  rw [g.triples] at a
  exact eqCancelL (c := 15) a

theorem cellGood (p : Packing X) (g : Grid X) (hi : i < 3) (hj : j < 5) :
    cellPoint X i j < 22 ∧ Member X (cellPoint X i j) 5 (block X 5 i) ∧
    Member X (cellPoint X i j) 3 (block X 3 j) := by
  have a := blockGood g.fives hi
  have b := blockGood g.triples hj
  have e := g.cells _ a.1 a.2 _ b.1 b.2
  have h : 0 < meet X (block X 5 i) (block X 3 j) := Nat.le_of_eq e.symm
  obtain ⟨hx,v⟩ := pickGood h
  have t := posBoth v
  exact ⟨hx,⟨a.1,a.2,Nat.le_antisymm (p.bit _ hx _ a.1) t.1⟩,
    ⟨b.1,b.2,Nat.le_antisymm (p.bit _ hx _ b.1) t.2⟩⟩

theorem bound (p : Packing X) (g : Grid X) {a : Label} (ha : valid a) : place X a < 22 := by
  cases a with
  | ext k => exact (extInj (outer g)).bound k ha
  | cell i j => exact (cellGood p g ha.1 ha.2).1

theorem cellNotExt (p : Packing X) (g : Grid X) (hi : i < 3) (hj : j < 5) (hk : k < 7) :
    cellPoint X i j ≠ extPoint X k := by
  intro e
  have h := incPos (cellGood p g hi hj).2.2
  rw [e,extZero (outer g) hk] at h
  exact Nat.not_lt_zero _ h

theorem cap5 (g : Grid X) (hx : x < 22) : incidence X 5 x ≤ 1 := by
  have a := g.multiplicity x hx
  rw [← a.1]; exact a.2

theorem injLabel (p : Packing X) (g : Grid X) {a b : Label} (ha : valid a) (hb : valid b)
    (e : place X a = place X b) : a = b := by
  cases a with
  | ext k =>
    cases b with
    | ext l => exact congrArg ext ((extInj (outer g)).inj k ha l hb e)
    | cell r s => exact False.elim (cellNotExt p g hb.1 hb.2 ha e.symm)
  | cell i j =>
    cases b with
    | ext k => exact False.elim (cellNotExt p g ha.1 ha.2 hb e)
    | cell r s =>
      change cellPoint X i j = cellPoint X r s at e
      obtain ⟨_,mi,mj⟩ := cellGood p g ha.1 ha.2
      obtain ⟨hy,mr,ms⟩ := cellGood p g hb.1 hb.2
      rw [e] at mi mj
      have l := (blockInj g.fives).inj i ha.1 r hb.1 (memUniq (cap5 g hy) mi mr)
      have t := (blockInj g.triples).inj j ha.2 s hb.2 (memUniq (g.multiplicity _ hy).2 mj ms)
      rw [l,t]

theorem injection (p : Packing X) (g : Grid X) : Injects 22 22 (perm X) := by
  refine ⟨fun a ha => bound p g (tagCorrect a ha).2,?_⟩
  intro a ha b hb e
  have l := tagCorrect a ha
  have r := tagCorrect b hb
  exact l.1.symm.trans ((congrArg number (injLabel p g l.2 r.2 e)).trans r.1)

theorem extClear (g : Grid X) (hk : k < 7) (hy : y < 22) : ¬ forbidden X (extPoint X k) y := by
  have hx := (extInj (outer g)).bound k hk
  intro f
  rcases f with h | ⟨v,d,b,mb,_⟩
  · exact zeroLeave (g.none _ hx) hy h
  have a := incPos mb
  have eq := extZero (outer g) hk
  have ve := g.size b mb.1
  rw [mb.2.1] at ve
  rcases ve with z|z|z
  · rw [z,eq] at a; exact Nat.not_lt_zero _ a
  · exact d z
  · rw [z,← (g.multiplicity _ hx).1,eq] at a; exact Nat.not_lt_zero _ a

theorem pairLaw (p : Packing X) (g : Grid X) (hi : i < 3) (hj : j < 5) (hr : r < 3) (hs : s < 5) :
    forbidden X (cellPoint X i j) (cellPoint X r s) ↔ i = r ∨ j = s := by
  obtain ⟨hx,mi,mj⟩ := cellGood p g hi hj
  obtain ⟨hy,mr,ms⟩ := cellGood p g hr hs
  constructor
  · rintro (h | ⟨v,d,b,xm,ym⟩)
    · exact False.elim (zeroLeave (g.none _ hx) hy h)
    have ve := g.size b xm.1
    rw [xm.2.1] at ve
    rcases ve with z|z|z
    · subst v
      exact Or.inr ((blockInj g.triples).inj _ hj _ hs
        ((memUniq (g.multiplicity _ hx).2 mj xm).trans (memUniq (g.multiplicity _ hy).2 ym ms)))
    · exact False.elim (d z)
    · subst v
      exact Or.inl ((blockInj g.fives).inj _ hi _ hr
        ((memUniq (cap5 g hx) mi xm).trans (memUniq (cap5 g hy) ym mr)))
  · intro h
    cases h with
    | inl e => subst r; exact Or.inr ⟨5,by decide,_,mi,mr⟩
    | inr e => subst s; exact Or.inr ⟨3,by decide,_,mj,ms⟩

theorem law (p : Packing X) (g : Grid X) {a b : Label} (ha : valid a) (hb : valid b) :
    forbidden X (place X a) (place X b) ↔ same a b := by
  cases a with
  | ext k =>
    cases b with
    | ext l => exact iff_false_intro (extClear g ha (bound p g (a := ext l) hb))
    | cell i j => exact iff_false_intro (extClear g ha (bound p g (a := cell i j) hb))
  | cell i j =>
    cases b with
    | ext k => exact flipIff (iff_false_intro (extClear g hb (bound p g (a := cell i j) ha)))
    | cell r s => exact pairLaw p g ha.1 ha.2 hb.1 hb.2

theorem canonical (p : Packing X) (g : Grid X) : Cover4 31 ban (pull X (perm X)) :=
  pullCover p g.fours (injection p g) (fun a ha b hb => law p g (tagCorrect a ha).2 (tagCorrect b hb).2)

end G
end PackingBound
end

/-! ## Labelling the prism -/

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace PackingBound
namespace P

inductive Label : Type where
  | a (i : Nat)
  | b (i : Nat)
  | ext (i : Nat)
open Label

def tag : Nat → Label
  | 0 => a 0 | 1 => a 1 | 2 => a 2
  | 3 => b 0 | 4 => b 1 | 5 => b 2
  | i+6 => ext i

def number : Label → Nat
  | a i => i | b i => i+3 | ext i => i+6

def valid : Label → Prop
  | a i => i < 3 | b i => i < 3 | ext i => i < 16

theorem tagCorrect : ∀ n, n < 22 → number (tag n) = n ∧ valid (tag n)
  | 0 | 1 | 2 | 3 | 4 | 5 => fun _ => ⟨rfl, by unfold tag valid; decide⟩
  | k+6 => fun h => ⟨rfl, cancelR (c := 6) h⟩

/-- Non-edges on distinct vertices: the two triples and their matching. -/
def same (l r : Label) : Prop :=
  Label.casesOn (motive := fun _ => Prop) l
    (fun i => Label.casesOn (motive := fun _ => Prop) r (fun _ => True) (fun j => i = j) (fun _ => False))
    (fun j => Label.casesOn (motive := fun _ => Prop) r (fun i => i = j) (fun _ => True) (fun _ => False))
    (fun _ => False)

def ban (i j : Nat) := same (tag i) (tag j)

def A (X : Mat) := block X 3 0
def B (X : Mat) := block X 3 1
def left (X : Mat) := select 22 (fun x => X x (A X))
def right (X : Mat) (i : Nat) := pick 22 (gap X (left X i))
def place (X : Mat) : Label → Nat
  | a i => left X i
  | b i => right X i
  | ext i => extPoint X i

def perm (X : Mat) (i : Nat) := place X (tag i)

variable {X : Mat} {i j k x y : Nat}

theorem outer (t : Prism X) : total 22 (outside X) = 16 := by
  have e := outsideCount t.disjoint
  rw [t.triples] at e
  exact eqCancelL (c := 6) e

theorem distinct (t : Prism X) : A X ≠ B X := fun e =>
  (by decide : 0 ≠ 1) ((blockInj t.triples).inj 0 (by decide) 1 (by decide) e)

theorem sideB (t : Prism X) (hi : i < 39) (ci : col X i = 3) (ne : A X ≠ i) : B X = i := by
  obtain ⟨s,hs,h⟩ := blockOnto t.triples hi ci
  cases leOne (Nat.le_of_lt_succ hs) with
  | inl z => subst s; exact False.elim (ne h)
  | inr o => subst s; exact h

theorem leftGood (p : Packing X) (t : Prism X) (hi : i < 3) :
    left X i < 22 ∧ Member X (left X i) 3 (A X) := by
  have e := blockGood t.triples (by decide : 0 < 2)
  have h : i < col X (A X) := by unfold A; rw [e.2]; exact hi
  have u := selectGood (fun x hx => p.bit x hx _ e.1) h
  exact ⟨u.1,e.1,e.2,u.2.1⟩

theorem leftInj (p : Packing X) (t : Prism X) : Injects 3 22 (left X) := by
  have e := blockGood t.triples (by decide : 0 < 2)
  exact selectInj (fun x hx => p.bit x hx _ e.1) e.2

theorem rightGood (p : Packing X) (t : Prism X) (hi : i < 3) :
    right X i < 22 ∧ 0 < gap X (left X i) (right X i) ∧ Member X (right X i) 3 (B X) := by
  obtain ⟨hx,mx⟩ := leftGood p t hi
  have h : 0 < leave X (left X i) := by rw [t.matching _ hx]; exact incPos mx
  obtain ⟨hy,g⟩ := pickGood h
  refine ⟨hy,g,?_⟩
  obtain ⟨u,hu,cu,xu,v,hv,cv,yv,d⟩ := t.cross _ hx _ hy g
  have e := memUniq (t.disjoint _ hx) mx (j := u) ⟨hu,cu,xu⟩
  have s := sideB t hv cv (fun eq => d (e.symm.trans eq))
  rw [s]
  exact ⟨hv,cv,yv⟩

theorem gapUnique (t : Prism X) (hx : x < 22) (hi : i < 22) (hj : j < 22)
    (a : 0 < gap X x i) (b : 0 < gap X x j) : i = j := by
  have l : leave X x ≤ 1 := by rw [t.matching _ hx]; exact t.disjoint _ hx
  exact uniqueEntry hi hj l a b

theorem rightInj (p : Packing X) (t : Prism X) : Injects 3 22 (right X) := by
  refine ⟨fun _ h => (rightGood p t h).1,?_⟩
  intro i hi j hj e
  obtain ⟨_,gi,_⟩ := rightGood p t hi
  obtain ⟨hj',gj,_⟩ := rightGood p t hj
  rw [e] at gi
  exact (leftInj p t).inj _ hi _ hj (gapUnique t hj' (leftGood p t hi).1 (leftGood p t hj).1 (gapFlip gi) (gapFlip gj))

theorem bound (p : Packing X) (t : Prism X) {l : Label} (h : valid l) : place X l < 22 := by
  cases l with
  | a i => exact (leftGood p t h).1
  | b i => exact (rightGood p t h).1
  | ext i => exact (extInj (outer t)).bound i h

theorem extOther (t : Prism X) (hk : k < 16) (mem : Member X x 3 i) : extPoint X k ≠ x := by
  intro e
  have s := incPos mem
  rw [← e,extZero (outer t) hk] at s
  exact Nat.not_lt_zero _ s

theorem lrOther (p : Packing X) (t : Prism X) (hi : i < 3) (hj : j < 3) : left X i ≠ right X j := by
  intro e
  have m := (leftGood p t hi).2
  rw [e] at m
  exact distinct t (memUniq (t.disjoint _ (rightGood p t hj).1) m (rightGood p t hj).2.2)

theorem injLabel (p : Packing X) (t : Prism X) {l r : Label} (hl : valid l) (hr : valid r)
    (e : place X l = place X r) : l = r := by
  cases l with
  | a i =>
    cases r with
    | a j => exact congrArg a ((leftInj p t).inj i hl j hr e)
    | b j => exact False.elim (lrOther p t hl hr e)
    | ext j => exact False.elim (extOther t hr (leftGood p t hl).2 e.symm)
  | b i =>
    cases r with
    | a j => exact False.elim (lrOther p t hr hl e.symm)
    | b j => exact congrArg b ((rightInj p t).inj i hl j hr e)
    | ext j => exact False.elim (extOther t hr (rightGood p t hl).2.2 e.symm)
  | ext i =>
    cases r with
    | a j => exact False.elim (extOther t hl (leftGood p t hr).2 e)
    | b j => exact False.elim (extOther t hl (rightGood p t hr).2.2 e)
    | ext j => exact congrArg ext ((extInj (outer t)).inj i hl j hr e)

theorem injection (p : Packing X) (t : Prism X) : Injects 22 22 (perm X) := by
  refine ⟨fun l hl => bound p t (tagCorrect l hl).2,?_⟩
  intro l hl r hr e
  have u := tagCorrect l hl
  have v := tagCorrect r hr
  exact u.1.symm.trans ((congrArg number (injLabel p t u.2 v.2 e)).trans v.1)

theorem linkTriple (t : Prism X) (h : Linked X x y) :
    ∃ m, Member X x 3 m ∧ Member X y 3 m := by
  obtain ⟨k,d,m,mx,my⟩ := h
  have c := t.size m mx.1
  rw [mx.2.1] at c
  cases c with
  | inl e => subst k; exact ⟨m,mx,my⟩
  | inr e => exact False.elim (d e)

theorem extClear (t : Prism X) (hk : k < 16) (hy : y < 22) : ¬ forbidden X (extPoint X k) y := by
  have hx := (extInj (outer t)).bound k hk
  have e := extZero (outer t) hk
  intro f
  cases f with
  | inl g => exact zeroLeave ((t.matching _ hx).trans e) hy g
  | inr h =>
    obtain ⟨_,m,_⟩ := linkTriple t h
    exact Nat.ne_of_lt (incPos m) e.symm

theorem crossLaw (p : Packing X) (t : Prism X) (hi : i < 3) (hj : j < 3) :
    forbidden X (left X i) (right X j) ↔ i = j := by
  obtain ⟨hx,mx⟩ := leftGood p t hi
  obtain ⟨hy,_,my⟩ := rightGood p t hj
  constructor
  · intro f
    cases f with
    | inl g =>
      have v := rightGood p t hi
      exact (rightInj p t).inj i hi j hj (gapUnique t hx v.1 hy v.2.1 g)
    | inr h =>
      obtain ⟨_,ma,mb⟩ := linkTriple t h
      exact False.elim (distinct t ((memUniq (t.disjoint _ hx) mx ma).trans (memUniq (t.disjoint _ hy) mb my)))
  · intro e; subst j; exact Or.inl (rightGood p t hi).2.1

theorem law (p : Packing X) (t : Prism X) {l r : Label} (hl : valid l) (hr : valid r) :
    forbidden X (place X l) (place X r) ↔ same l r := by
  cases l with
  | ext k => exact iff_false_intro (extClear t hl (bound p t hr))
  | a i =>
    cases r with
    | ext k => exact flipIff (iff_false_intro (extClear t hr (leftGood p t hl).1))
    | a j => exact iff_true_intro (Or.inr ⟨3,by decide,_,(leftGood p t hl).2,(leftGood p t hr).2⟩)
    | b j => exact crossLaw p t hl hr
  | b i =>
    cases r with
    | ext k => exact flipIff (iff_false_intro (extClear t hr (rightGood p t hl).1))
    | a j => exact flipIff (crossLaw p t hr hl)
    | b j => exact iff_true_intro (Or.inr ⟨3,by decide,_,(rightGood p t hl).2.2,(rightGood p t hr).2.2⟩)

theorem canonical (p : Packing X) (t : Prism X) : Cover4 37 ban (pull X (perm X)) :=
  pullCover p t.fours (injection p t) (fun l hl r hr => law p t (tagCorrect l hl).2 (tagCorrect r hr).2)

end P
end PackingBound
end

/-! ## The 21-word construction -/

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace WordTable
open PackingBound

/-- A binary incidence matrix, indexed from zero; rows are the codewords.
    For weight seven the off-diagonal scalar product bound is distance ≥ 12. -/
structure Code (m : Nat) (X : Mat) : Prop where
  bit : ∀ x, x < m → ∀ i, i < 39 → X x i ≤ 1
  row : ∀ x, x < m → total 39 (X x) = 7
  pair : ∀ x, x < m → ∀ y, y < m → x ≠ y → cover X x y ≤ 1

def Hits (m : Nat) : Prop := ∃ X, Code m X

def Maximum (m : Nat) : Prop := Hits m ∧ ∀ n, Hits n → n ≤ m

def every : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, f => f n && every n f

theorem both {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> exact (by first | exact ⟨rfl,rfl⟩ | cases h)

theorem every_ok {n i : Nat} {f : Nat → Bool} (h : every n f = true) (hi : i < n) : f i = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih =>
    have a : (f n && every n f) = true := h
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
    | inl e => subst i; exact (both a).1
    | inr e => exact ih (both a).2 e

def check (n : Nat) (X : Mat) := every n fun x =>
  every 39 (fun i => Nat.ble (X x i) 1) &&
  (Nat.ble (total 39 (X x)) 7 && Nat.ble 7 (total 39 (X x))) &&
  every x (fun y => Nat.ble (cover X x y) 1)

theorem sound {n : Nat} {X : Mat} (h : check n X = true) : Code n X := by
  unfold check at h
  have low : ∀ x, x < n → ∀ y, y < x → cover X x y ≤ 1 := by
    intro x hx y hy
    have a := every_ok (both (every_ok h hx)).2 hy
    exact Nat.le_of_ble_eq_true a
  constructor
  · intro x hx i hi
    have a := every_ok (both (both (every_ok h hx)).1).1 hi
    exact Nat.le_of_ble_eq_true a
  · intro x hx
    have p := both (both (both (every_ok h hx)).1).2
    exact Nat.le_antisymm (Nat.le_of_ble_eq_true p.1) (Nat.le_of_ble_eq_true p.2)
  · intro x hx y hy ne
    cases Nat.lt_or_ge y x with
    | inl e => exact low x hx y e
    | inr e =>
      have eq : cover X x y = cover X y x := congrTotal (fun _ _ => Nat.mul_comm _ _)
      rw [eq]; exact low y hy x (Nat.lt_of_le_of_ne e ne)

/-- Row-major, with the first position in the low bit. Source: the file
    a39.12.7.21 in Brouwer's table. -/
def packed21 : Nat :=
  0x12492400009249200000924920000002a00c900010a02c80001420648000101418120080141890008084509004210018c02021001c4021010054402040a001910040a005810044200c88080900c240080900c24040090282400a00880e000a00c02a004204406

def unpack (z : Nat) : Mat := fun x i => Nat.shiftRight z (39*x+i) % 2

def words21 : Mat := unpack packed21

theorem checked21 : check 21 words21 = true := rfl

theorem lower21 : Hits 21 := ⟨words21, sound checked21⟩

theorem truncate22 {n : Nat} {X : Mat} (p : Code n X) (h : 22 ≤ n) : Packing X :=
  ⟨fun x hx => p.bit x (Nat.lt_of_lt_of_le hx h), fun x hx => p.row x (Nat.lt_of_lt_of_le hx h),
   fun x hx y hy => p.pair x (Nat.lt_of_lt_of_le hx h) y (Nat.lt_of_lt_of_le hy h)⟩

theorem exactOfNo22 (no22 : ∀ X, Packing X → False) : Maximum 21 := by
  refine ⟨lower21, ?_⟩
  intro n cert
  obtain ⟨X,p⟩ := cert
  exact Nat.le_of_not_lt (fun h => no22 X (truncate22 p h))

end WordTable
end

/-! ## Reduction to the two residual graphs -/

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace PackingBound

/-- Direct Hamming formulation, so the weight/overlap reduction is checked too. -/
def diff (a b : Nat) := if a = b then 0 else 1
def distance (X : Mat) (x y : Nat) := total 39 (fun i => diff (X x i) (X y i))

structure Binary (m : Nat) (X : Mat) : Prop where
  bit : ∀ x, x < m → ∀ i, i < 39 → X x i ≤ 1
  weight : ∀ x, x < m → total 39 (X x) = 7
  far : ∀ x, x < m → ∀ y, y < m → x ≠ y → 12 ≤ distance X x y

def Attains (m : Nat) : Prop := ∃ X, Binary m X

theorem bitIdentity {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) : diff a b + 2*(a*b) = a+b := by
  rcases leOne ha with e|e <;> rcases leOne hb with f|f <;> rw [e,f] <;> rfl

theorem distanceLaw {X : Mat} {x y : Nat} (bx : ∀ i, i < 39 → X x i ≤ 1)
    (by' : ∀ i, i < 39 → X y i ≤ 1) (sx : total 39 (X x) = 7) (sy : total 39 (X y) = 7) :
    12 ≤ distance X x y ↔ cover X x y ≤ 1 := by
  have a := congrTotal (fun i hi => bitIdentity (bx i hi) (by' i hi))
  rw [addTotal,scale,addTotal,sx,sy] at a
  change distance X x y + 2 * cover X x y = 14 at a
  constructor
  · intro d
    cases Nat.lt_or_ge (cover X x y) 2 with
    | inl l => exact Nat.le_of_lt_succ l
    | inr h =>
      have r := Nat.add_le_add d (Nat.mul_le_mul_left 2 h)
      rw [a] at r
      exact False.elim ((by decide : ¬ (12 + 2*2 ≤ 14)) r)
  · intro h
    have r := Nat.add_le_add_left (Nat.mul_le_mul_left 2 h) (distance X x y)
    rw [a] at r
    exact cancelR (c := 2) r

theorem binaryEquiv {m : Nat} {X : Mat} : Binary m X ↔ WordTable.Code m X := by
  constructor
  · intro b
    exact ⟨b.bit,b.weight,fun x hx y hy d =>
      (distanceLaw (b.bit x hx) (b.bit y hy) (b.weight x hx) (b.weight y hy)).mp (b.far x hx y hy d)⟩
  · intro b
    exact ⟨b.bit,b.row,fun x hx y hy d =>
      (distanceLaw (b.bit x hx) (b.bit y hy) (b.row x hx) (b.row y hy)).mpr (b.pair x hx y hy d)⟩

theorem lower : Attains 21 := ⟨WordTable.words21,binaryEquiv.mpr (WordTable.sound WordTable.checked21)⟩

/-- A genuinely matrix-valued operator, returning the extracted K4 partition
    with canonical point labels, not just an existential disjunction. -/
inductive Residual : Type where
  | prism (Y : Mat) (check : Cover4 37 P.ban Y)
  | grid (Y : Mat) (check : Cover4 31 G.ban Y)

def extract {X : Mat} (p : Packing X) : Residual :=
  match classify p with
  | .prism t => .prism _ (P.canonical p t)
  | .grid g => .grid _ (G.canonical p g)

def fromCode {m : Nat} {X : Mat} (p : Binary m X) (h : 22 ≤ m) : Residual :=
  extract (WordTable.truncate22 (binaryEquiv.mp p) h)

theorem reduction {m : Nat} (b : Attains m) (h : 22 ≤ m) :
    (∃ Y, Cover4 37 P.ban Y) ∨ (∃ Y, Cover4 31 G.ban Y) := by
  obtain ⟨X,c⟩ := b
  cases fromCode c h with
  | prism Y e => exact Or.inl ⟨Y,e⟩
  | grid Y e => exact Or.inr ⟨Y,e⟩

/-- Combine the lower witness with the two graph exclusions. -/
theorem exactGivenExclusions (noP : ∀ Y, Cover4 37 P.ban Y → False)
    (noG : ∀ Y, Cover4 31 G.ban Y → False) : Attains 21 ∧ ∀ n, Attains n → n ≤ 21 := by
  refine ⟨lower,?_⟩
  intro n b
  apply Nat.le_of_not_lt
  intro h
  rcases reduction b h with ⟨y,e⟩|⟨y,e⟩
  · exact noP y e
  · exact noG y e

end PackingBound
end

/-! ## Reconstructing an incidence matrix -/

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace PackingBound

/- The inverse construction. Column append and the graph degree identity are
   generic; the two short prefixes are checked over all vertex pairs. -/
theorem splitTotal (b m : Nat) (f : Nat → Nat) :
    total (b+m) f = total b f + total m (fun i => f (i+b)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change total (b+m) f + f (b+m) = total b f + (total m (fun i => f (i+b)) + f (m+b))
    rw [ih,Nat.add_assoc,Nat.add_comm m b]

theorem offset (b i : Nat) (h : b ≤ i) : ∃ j, i = j+b := by
  induction b generalizing i with
  | zero => exact ⟨i,rfl⟩
  | succ b ih =>
    cases i with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ i =>
      obtain ⟨j,e⟩ := ih i (Nat.le_of_succ_le_succ h)
      exact ⟨j,congrArg Nat.succ e⟩

def strip : Nat → Nat → Nat
  | 0, i => i
  | b+1, i => strip b i.pred

theorem unshift (i b : Nat) : strip b (i+b) = i := by
  induction b with
  | zero => rfl
  | succ b ih => exact ih

def prepend (b : Nat) (R Y : Mat) : Mat := fun x i => if i < b then R x i else Y x (strip b i)

theorem before {i b : Nat} (e : i < b) (R Y : Mat) (x : Nat) : prepend b R Y x i = R x i := ite_eq_left e

theorem after (i b : Nat) (R Y : Mat) (x : Nat) : prepend b R Y x (i+b) = Y x i := by
  have n : ¬ i+b < b := fun h => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_add_left b i) h)
  unfold prepend; rw [ite_eq_right n, unshift]

theorem rowSplit (b m : Nat) (R Y : Mat) (x : Nat) :
    total (b+m) (prepend b R Y x) = total b (R x) + total m (Y x) := by
  rw [splitTotal]
  have l : total b (prepend b R Y x) = total b (R x) := congrTotal (fun _ hi => before hi R Y x)
  have r : total m (fun i => prepend b R Y x (i+b)) = total m (Y x) := congrTotal (fun i _ => after i b R Y x)
  rw [l,r]

theorem pairSplit (b m : Nat) (R Y : Mat) (x y : Nat) :
    multiplicity (b+m) (prepend b R Y) x y = multiplicity b R x y + multiplicity m Y x y := by
  unfold multiplicity
  rw [splitTotal]
  have l : total b (fun i => prepend b R Y x i * prepend b R Y y i) = total b (fun i => R x i * R y i) := by
    apply congrTotal; intro i hi; rw [before hi,before hi]
  have r : total m (fun i => prepend b R Y x (i+b) * prepend b R Y y (i+b)) = total m (fun i => Y x i * Y y i) := by
    apply congrTotal; intro i _; rw [after,after]
  rw [l,r]

def active (ban : Nat → Nat → Prop) [DecidableRel ban] (x y : Nat) : Nat :=
  if x = y then 0 else if ban x y then 0 else 1

variable {m b : Nat} {R Y : Mat} {ban : Nat → Nat → Prop} [DecidableRel ban]

theorem offEdge (c : Cover4 m ban Y) {x y : Nat} (hx : x < 22) (hy : y < 22) (d : x ≠ y) :
    multiplicity m Y x y = active ban x y := by
  have h := c.edge x hx y hy d
  unfold active
  rw [ite_eq_right d]
  by_cases a : ban x y
  · rw [ite_eq_left a]; exact h.2.mpr a
  · rw [ite_eq_right a]
    cases leOne h.1 with
    | inl z => exact False.elim (a (h.2.mp z))
    | inr o => exact o

theorem degree (c : Cover4 m ban Y) {x : Nat} (hx : x < 22) :
    total 22 (active ban x) = 3 * total m (Y x) := by
  have a : ∀ y, y < 22 → multiplicity m Y x y = active ban x y + unitAt x y * total m (Y x) := by
    intro y hy
    by_cases e : x = y
    · subst y
      unfold active
      rw [ite_eq_left rfl, atSame,Nat.one_mul,Nat.zero_add]
      apply congrTotal
      intro i hi
      cases leOne (c.bit x hx i hi) with
      | inl z => rw [z]
      | inr o => rw [o]
    · rw [atOther e,Nat.zero_mul,offEdge c hx hy e,Nat.add_zero]
  have h := congrTotal a
  rw [addTotal,scaleRight,totalUnit hx,Nat.one_mul] at h
  have l : total 22 (multiplicity m Y x) = total m (Y x) * 4 := by
    apply Eq.trans (transpose 22 m (fun y i => Y x i * Y y i))
    rw [← scaleRight]
    apply congrTotal
    intro i hi
    rw [scale];exact congrArg (fun u => Y x i * u) (c.size i hi)
  rw [l,Nat.mul_succ (total m (Y x)) 3,Nat.mul_comm (total m (Y x)) 3] at h
  exact eqCancelL (c := total m (Y x)) ((Nat.add_comm _ _).trans (h.symm.trans (Nat.add_comm _ _)))

structure Prefix (b : Nat) (ban : Nat → Nat → Prop) [DecidableRel ban] (R : Mat) : Prop where
  bit : ∀ x, x < 22 → ∀ i, i < b → R x i ≤ 1
  quota : ∀ x, x < 22 → 3 * total b (R x) + total 22 (active ban x) = 21
  simple : ∀ x, x < 22 → ∀ y, y < 22 → x ≠ y → multiplicity b R x y + active ban x y ≤ 1

theorem cancelThree {a : Nat} (e : 3*a = 21) : a = 7 := by
  apply Nat.le_antisymm
  · cases Nat.lt_or_ge a 8 with
    | inl l => exact Nat.le_of_lt_succ l
    | inr h =>
      have f := Nat.mul_le_mul_left 3 h
      rw [e] at f
      exact False.elim ((by decide : ¬ (3*8 ≤ 21)) f)
  · cases Nat.lt_or_ge a 7 with
    | inr h => exact h
    | inl l =>
      have f := Nat.mul_le_mul_left 3 (Nat.le_of_lt_succ l)
      rw [e] at f
      exact False.elim ((by decide : ¬ (21 ≤ 3*6)) f)

theorem restore (len : b+m=39) (pre : Prefix b ban R) (c : Cover4 m ban Y) : Packing (prepend b R Y) := by
  constructor
  · intro x hx i hi
    cases Nat.lt_or_ge i b with
    | inl e => rw [before e]; exact pre.bit x hx i e
    | inr ge =>
      obtain ⟨j,eq⟩ := offset b i ge
      subst i
      rw [← len,Nat.add_comm b] at hi
      rw [after]
      have hj : j.succ + b ≤ m+b := by rw [Nat.succ_add]; exact hi
      exact c.bit x hx j (cancelR (c := b) hj)
  · intro x hx
    rw [← len,rowSplit]
    apply cancelThree
    rw [Nat.mul_add,← degree c hx]
    exact pre.quota x hx
  · intro x hx y hy d
    change multiplicity 39 _ _ _ ≤ 1
    rw [← len,pairSplit,offEdge c hx hy d]
    exact pre.simple x hx y hy d

def prefixCheck (b : Nat) (ban : Nat → Nat → Prop) [DecidableRel ban] (R : Mat) : Bool :=
  WordTable.every 22 fun x =>
    let q := 3 * total b (R x) + total 22 (active ban x)
    WordTable.every b (fun i => Nat.ble (R x i) 1) &&
    (Nat.ble q 21 && Nat.ble 21 q) &&
    WordTable.every 22 (fun y => if x=y then true else Nat.ble (multiplicity b R x y + active ban x y) 1)

theorem checkedPrefix (h : prefixCheck b ban R = true) : Prefix b ban R := by
  unfold prefixCheck at h
  constructor
  · intro x hx i hi
    have bi := WordTable.every_ok (WordTable.both (WordTable.both (WordTable.every_ok h hx)).1).1 hi
    exact Nat.le_of_ble_eq_true bi
  · intro x hx
    have q := WordTable.both (WordTable.both (WordTable.both (WordTable.every_ok h hx)).1).2
    exact Nat.le_antisymm (Nat.le_of_ble_eq_true q.1) (Nat.le_of_ble_eq_true q.2)
  · intro x hx y hy d
    have a := WordTable.every_ok (WordTable.both (WordTable.every_ok h hx)).2 hy
    rw [ite_eq_right d] at a
    exact Nat.le_of_ble_eq_true a

namespace P

def extra (x k : Nat) : Nat := Label.casesOn (motive := fun _ => Nat) (tag x)
  (fun _ => unitAt 0 k) (fun _ => unitAt 1 k) (fun _ => 0)

def test (l r : Label) : Decidable (same l r) := by
  cases l <;> cases r <;> unfold same <;> change Decidable _ <;> exact inferInstance

instance : DecidableRel P.ban := fun i j => test (tag i) (tag j)

theorem prefixOK : Prefix 2 P.ban extra := checkedPrefix (by rfl)

theorem lift (c : Cover4 37 P.ban Y) : Packing (prepend 2 extra Y) := restore rfl prefixOK c
end P

namespace G

def extra (x k : Nat) : Nat := Label.casesOn (motive := fun _ => Nat) (tag x)
  (fun r j => unitAt r k + unitAt (j+3) k) (fun _ => 0)

def test (l r : Label) : Decidable (same l r) := by
  cases l <;> cases r <;> unfold same <;> change Decidable _ <;> exact inferInstance

instance : DecidableRel G.ban := fun i j => test (tag i) (tag j)

theorem prefixOK : Prefix 8 G.ban extra := checkedPrefix (by rfl)

theorem lift (c : Cover4 31 G.ban Y) : Packing (prepend 8 extra Y) := restore rfl prefixOK c
end G

def restoreCode : Residual → { X : Mat // Packing X }
  | .prism Y h => ⟨prepend 2 P.extra Y, P.lift h⟩
  | .grid Y h => ⟨prepend 8 G.extra Y, G.lift h⟩

theorem attainsFrom (e : Residual) : Attains 22 := by
  obtain ⟨X,p⟩ := restoreCode e
  exact ⟨X,binaryEquiv.mpr ⟨p.bit,p.row,p.pair⟩⟩

theorem equivalence : Attains 22 ↔ (∃ Y, Cover4 37 P.ban Y) ∨ (∃ Y, Cover4 31 G.ban Y) := by
  refine ⟨fun h => reduction h (Nat.le_refl _),?_⟩
  rintro (⟨Y,c⟩ | ⟨Y,c⟩)
  · exact attainsFrom (.prism Y c)
  · exact attainsFrom (.grid Y c)
end PackingBound
end

/-! ## Factors -/

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace PackingBound.Factors

/- A factor joining two of the six pair edges covers four triangles. Here we
   prove the rejection rule for any symmetric family, without even needing
   its cardinalities. Numeric factor IDs may encode the 24-bit triangle masks. -/
structure Family where
  edge : Nat → Nat → Nat → Prop
  uses : Nat → Nat → Prop
  flip : ∀ p q f, edge p q f → edge q p f

def disjoint (F : Family) (f g : Nat) := ∀ t, F.uses f t → F.uses g t → False

def partner (F : Family) (p q f : Nat) :=
  ∃ r, r < 6 ∧ r ≠ p ∧ r ≠ q ∧ ∃ g, F.edge p r g ∧ disjoint F f g

def viable (F : Family) (p q : Nat) :=
  ∃ f, F.edge p q f ∧ partner F p q f ∧ partner F q p f

def next : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | _+5 => 0

def prev : Nat → Nat
  | 0 => 5 | i+1 => i

theorem clock : ∀ i, i < 6 → prev i < 6 ∧ next i < 6 ∧ next (prev i) = i ∧ prev (next i) = i ∧
    prev i ≠ i ∧ i ≠ next i ∧ prev i ≠ next i
  | 0 | 1 | 2 | 3 | 4 | 5 => fun _ => by decide
  | k+6 => fun h => False.elim (Nat.lt_irrefl 6 (Nat.lt_of_le_of_lt (Nat.le_add_left 6 k) h))

theorem shift : Injects 6 6 next := by
  refine ⟨fun i hi => (clock i hi).2.1,?_⟩
  intro i hi j hj e
  exact (clock i hi).2.2.2.1.symm.trans ((congrArg prev e).trans (clock j hj).2.2.2.1)

structure Cycle (F : Family) (p f : Nat → Nat) : Prop where
  order : Injects 6 6 p
  member : ∀ i, i < 6 → F.edge (p i) (p (next i)) (f i)
  split : ∀ i, i < 6 → ∀ j, j < 6 → i ≠ j → disjoint F (f i) (f j)
  full : ∀ t, t < 24 → ∃ i, i < 6 ∧ F.uses (f i) t

inductive Obstruction (F : Family) : Prop where
  | missing (t : Nat) (ht : t < 24)
      (absent : ∀ p, p < 6 → ∀ q, q < 6 → ∀ f, F.edge p q f → F.uses f t → False)
  | deficient (p : Nat) (hp : p < 6)
      (cap : ∀ q, q < 6 → ∀ r, r < 6 → ∀ f g, F.edge p q f → F.edge p r g → q = r)
  | unbalanced (part : Nat → Nat) (four : total 6 part = 4)
      (across : ∀ p, p < 6 → ∀ q, q < 6 → viable F p q → part p + part q = 1)

variable {F : Family} {p f : Nat → Nat}

theorem step (c : Cycle F p f) (i : Nat) (hi : i < 6) : viable F (p i) (p (next i)) := by
  obtain ⟨hp,hn,hpn,hnp,d1,d2,d3⟩ := clock i hi
  have h := F.flip _ _ _ (c.member (prev i) hp)
  rw [hpn] at h
  obtain ⟨_,hnn,_,_,_,d4,d5⟩ := clock (next i) hn
  rw [hnp] at d5
  refine ⟨f i,c.member i hi,?_,?_⟩
  · exact ⟨p (prev i),c.order.bound _ hp,fun e => d1 (c.order.inj _ hp _ hi e),
      fun e => d3 (c.order.inj _ hp _ hn e),f (prev i),h,c.split i hi _ hp (Ne.symm d1)⟩
  · exact ⟨p (next (next i)),c.order.bound _ hnn,fun e => d4 (c.order.inj _ hn _ hnn e.symm),
      fun e => d5 (c.order.inj _ hi _ hnn e.symm),f (next i),c.member _ hn,c.split i hi _ hn d2⟩

theorem reject (bad : Obstruction F) (c : Cycle F p f) : False := by
  cases bad with
  | missing t ht h =>
    obtain ⟨i,hi,u⟩ := c.full t ht
    exact h _ (c.order.bound i hi) _ (c.order.bound _ (clock i hi).2.1) _ (c.member i hi) u
  | deficient x hx cap =>
    have n : total 6 (fun _ => 1) = 6 := rfl
    have e := hitCount c.order (fun _ _ => rfl) n x hx
    have v : 0 < hits 6 p x := Nat.le_of_eq e.symm
    obtain ⟨i,hi,t⟩ := sumPositive v
    have eq := positiveUnit t
    subst x
    obtain ⟨g,h,hp,_⟩ := step c i hi
    obtain ⟨r,hr,_,d,w,hw,_⟩ := hp
    exact d (cap r hr _ (c.order.bound _ (clock i hi).2.1) w g hw h)
  | unbalanced part four across =>
    have e := congrTotal (n := 6) (fun i hi => across _ (c.order.bound i hi)
      _ (c.order.bound _ (clock i hi).2.1) (step c i hi))
    have r := relabel shift (fun i => part (p i))
    rw [addTotal, r,relabel c.order, four,flat] at e
    exact (by decide : 4+4 ≠ 1*6) e
end PackingBound.Factors
end

/-! ## Ordinary points and their incidence conditions -/

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace PackingBound.Scan
open Factors

/-- The uncoloured input to the finite prism certificate. Rows correspond
    to ordinary points. Columns are, respectively, four-sets, pairs, triples. -/
structure Data where
  Q : Mat
  B : Mat
  T : Mat

def Columns (A : Mat) (n k : Nat) :=
  (∀ x, x < 16 → ∀ j, j < n → A x j ≤ 1) ∧ (∀ j, j < n → total 16 (fun x => A x j) = k)

structure Valid (d : Data) : Prop where
  quads : Columns d.Q 7 4
  pairs : Columns d.B 6 2
  triangles : Columns d.T 24 3
  row : ∀ x, x < 16 → total 7 (d.Q x) = 1 + total 6 (d.B x) ∧ total 6 (d.B x) ≤ 3
  partition : ∀ x, x < 16 → ∀ y, y < 16 → x ≠ y →
    multiplicity 7 d.Q x y + multiplicity 6 d.B x y + multiplicity 24 d.T x y = 1

/-- A factor is a binary selection of triangles forming a partition of the
    ordinary points together with two distinct pairs. -/
def Eligible (d : Data) (p q : Nat) (v : Nat → Nat) :=
  p ≠ q ∧ (∀ t, t < 24 → v t ≤ 1) ∧ ∀ x, x < 16 →
    d.B x p + d.B x q + total 24 (fun t => d.T x t * v t) = 1

def family (d : Data) (u : Mat) : Family where
  edge p q i := i < 6 ∧ Eligible d p q (u i)
  uses i t := t < 24 ∧ u i t = 1
  flip p q _ e := by
    refine ⟨e.1,Ne.symm e.2.1,e.2.2.1,?_⟩
    intro x hx
    rw [Nat.add_comm (d.B x q)]; exact e.2.2.2 x hx

def special (Y : Mat) (j : Nat) := total 6 (fun x => Y x j)
def kind (Y : Mat) (k j : Nat) := unitAt k (special Y j)
def index (Y : Mat) (k : Nat) := select 37 (kind Y k)
def A (Y : Mat) (k : Nat) : Mat := fun x j => Y (x+6) (index Y k j)

def rotation : Nat → Nat
  | 0 => 0 | 1 => 4 | 2 => 2 | 3 => 3 | 4 => 1 | _+5 => 5

theorem rot : ∀ i, i < 6 → rotation i < 6 ∧ rotation (rotation i) = i ∧
    active P.ban (rotation (prev i)) (rotation i) = 1
  | 0 | 1 | 2 | 3 | 4 | 5 => fun _ => ⟨by decide,rfl,rfl⟩
  | k+6 => fun h => False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_add_left 6 k) h))

theorem rotInj : Injects 6 6 rotation := by
  refine ⟨fun i hi => (rot i hi).1,?_⟩
  intro i hi j hj e
  exact (rot i hi).2.1.symm.trans ((congrArg rotation e).trans (rot j hj).2.1)

def cycleIndex (Y : Mat) (i : Nat) :=
  pick 37 (fun j => Y (rotation (prev i)) j * Y (rotation i) j)

def data (Y : Mat) : Data where
  Q := A Y 0
  B x i := Y (x+6) (cycleIndex Y i)
  T := A Y 1

def flags (Y : Mat) : Mat := fun i j => Y (rotation i) (index Y 1 j)

theorem idInj (n : Nat) : Injects n n id := ⟨fun _ h => h, fun _ _ _ _ e => e⟩

theorem ordinary {i : Nat} (hi : i < 16) : i+6 < 22 := Nat.add_lt_add_right hi 6

theorem specialPt {i : Nat} (hi : i < 6) : i < 22 := Nat.lt_trans hi (by decide)

theorem pointDegree : ∀ i, i < 6 → total 22 (active P.ban i) = 18
  | 0 | 1 | 2 | 3 | 4 | 5 => fun _ => rfl
  | k+6 => fun h => False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_add_left 6 k) h))

theorem clear {i x : Nat} (_hi : i < 6) : ¬ P.ban (x+6) i := fun h => h

theorem unbanned {i j : Nat} (e : active P.ban i j = 1) : i ≠ j := by
  intro s; subst i
  unfold active at e; rw [ite_eq_left rfl] at e
  exact Nat.ne_of_lt (Nat.succ_pos _) e

theorem scaleInj {a b : Nat} (e : 3*a = 3*b) : a = b := by
  have cancel {i j : Nat} (h : 3*i = 3*j) : i ≤ j := by
    cases Nat.lt_or_ge j i with
    | inr ge => exact ge
    | inl lt =>
      have v := Nat.mul_le_mul_left 3 lt
      rw [Nat.mul_succ,h] at v
      have im : 3 ≤ 0 := cancelL (c := 3*j) v
      exact False.elim (Nat.not_lt_zero _ im)
  exact Nat.le_antisymm (cancel e) (cancel e.symm)

variable {Y : Mat} (c : Cover4 37 P.ban Y)
include c

theorem spRow {i : Nat} (hi : i < 6) : total 37 (Y i) = 6 := by
  have e := degree c (specialPt hi)
  rw [pointDegree i hi] at e
  exact scaleInj e.symm

theorem ordRow {x : Nat} (hx : x < 16) : total 37 (Y (x+6)) = 7 := by
  have q := P.prefixOK.quota _ (ordinary hx)
  have z : total 2 (P.extra (x+6)) = 0 := rfl
  rw [z,degree c (ordinary hx),Nat.zero_add] at q
  exact cancelThree q

theorem ordEdge {x y : Nat} (hx : x < 16) (hy : y < 16) (ne : x ≠ y) :
    multiplicity 37 Y (x+6) (y+6) = 1 := by
  have d : x+6 ≠ y+6 := by
    intro e
    rw [Nat.add_comm x,Nat.add_comm y] at e
    exact ne (eqCancelL e)
  rw [offEdge c (ordinary hx) (ordinary hy) d]
  unfold active
  rw [ite_eq_right d,ite_eq_right (show ¬ P.ban (x+6) (y+6) from fun g => g)]

theorem mixed {x i : Nat} (hx : x < 16) (hi : i < 6) : multiplicity 37 Y (x+6) i = 1 := by
  have d : x+6 ≠ i := Nat.ne_of_gt (Nat.lt_of_lt_of_le hi (Nat.le_add_left 6 x))
  rw [offEdge c (ordinary hx) (specialPt hi) d]
  unfold active;rw [ite_eq_right d,ite_eq_right (clear hi)]

theorem specialCap {j : Nat} (hj : j < 37) : special Y j ≤ 2 := by
  have side (r : Nat → Nat) (bounds : ∀ i, i < 3 → r i < 6)
      (inj : Injects 3 6 r) (forbid : ∀ i, i < 3 → ∀ k, k < 3 → P.ban (r i) (r k)) :
      total 3 (fun x => Y (r x) j) ≤ 1 := by
    apply capOne (fun _ hi => c.bit _ (specialPt (bounds _ hi)) _ hj)
    intro i hi a k hk b
    by_cases e : i = k
    · exact e
    have d : r i ≠ r k := fun z => e (inj.inj i hi k hk z)
    have z := (c.edge _ (specialPt (bounds _ hi)) _ (specialPt (bounds _ hk)) d).2.mpr (forbid _ hi _ hk)
    exact False.elim (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.mul_pos a b)
      (pointLe (fun u => Y (r i) u * Y (r k) u) hj)) z.symm)
  have l : ∀ i, i < 3 → i < 6 := fun _ h => Nat.lt_trans h (by decide)
  have r : ∀ i, i < 3 → i+3 < 6 := fun _ h => Nat.add_lt_add_right h 3
  have leftTag : ∀ i, i < 3 → P.tag i = P.Label.a i := by
    intro i h
    match i with
    | 0 | 1 | 2 => rfl
    | k+3 => exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_add_left 3 k) h))
  have rightTag : ∀ i, i < 3 → P.tag (i+3) = P.Label.b i := by
    intro i h
    match i with
    | 0 | 1 | 2 => rfl
    | k+3 => exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_add_left 3 k) h))
  have lu := side (fun i => i) l ⟨l,fun _ _ _ _ e => e⟩ (by
    intro i hi k hk; unfold P.ban; rw [leftTag _ hi,leftTag _ hk]; exact True.intro)
  have ru := side (fun i => i+3) r ⟨r,by
    intro i _ k _ e; rw [Nat.add_comm i,Nat.add_comm k] at e; exact eqCancelL e⟩ (by
    intro i hi k hk; unfold P.ban; rw [rightTag _ hi,rightTag _ hk]; exact True.intro)
  unfold special
  rw [splitTotal 3 3]
  exact Nat.add_le_add lu ru

theorem mass : total 37 (special Y) = 36 := by
  have h : total 6 (fun i => total 37 (Y i)) = total 6 (fun _ => 6) := congrTotal (fun _ hi => spRow c hi)
  rw [transpose 6 37 Y,flat] at h
  exact h
end PackingBound.Scan
end

/-! ## Counting the three kinds of residual block -/

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace PackingBound.Scan
open Factors

theorem inner (Y : Mat) (x : Nat) : total 6 (multiplicity 37 Y x) = total 37 (fun j => Y x j * special Y j) := by
  apply Eq.trans (transpose 6 37 (fun i j => Y x j * Y i j))
  exact congrTotal (fun j _ => scale 6 (Y x j) (fun i => Y i j))

theorem spDegree : ∀ i, i < 6 → total 6 (active P.ban i) = 2
  | 0 | 1 | 2 | 3 | 4 | 5 => fun _ => rfl
  | k+6 => fun h => False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_add_left 6 k) h))

theorem smallLemma {v : Nat} (h : v ≤ 2) :
    v*v = v+2*unitAt 2 v ∧ v = 2*unitAt 2 v + unitAt 1 v ∧ unitAt 2 v + unitAt 1 v + unitAt 0 v = 1 := by
  cases Nat.eq_or_lt_of_le h with
  | inl e => rw [e]; exact ⟨rfl,rfl,rfl⟩
  | inr l => rcases leOne (Nat.le_of_lt_succ l) with e|e <;> rw [e] <;> exact ⟨rfl,rfl,rfl⟩

theorem indexGood {Y : Mat} {k n i : Nat} (e : total 37 (kind Y k) = n) (hi : i < n) :
    index Y k i < 37 ∧ special Y (index Y k i) = k := by
  subst n
  have a := selectGood (f := kind Y k) (fun _ _ => unitLe _ _) hi
  have v : 0 < kind Y k (index Y k i) := Nat.le_of_eq a.2.1.symm
  exact ⟨a.1,(positiveUnit v).symm⟩

theorem twoSix {a : Nat} (h : 2*a = 12) : a = 6 := by
  apply Nat.le_antisymm
  · cases Nat.lt_or_ge a 7 with
    | inl l => exact Nat.le_of_lt_succ l
    | inr g =>
      have v := Nat.mul_le_mul_left 2 g
      rw [h] at v
      exact False.elim ((by decide : ¬ (2*7 ≤ 12)) v)
  · cases Nat.lt_or_ge a 6 with
    | inr g => exact g
    | inl l =>
      have v := Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ l)
      rw [h] at v
      exact False.elim ((by decide : ¬ (12 ≤ 2*5)) v)

variable {Y : Mat} (c : Cover4 37 P.ban Y)
include c

theorem rowInner {i : Nat} (hi : i < 6) : total 6 (multiplicity 37 Y i) = 8 := by
  have v : ∀ j, j < 6 → multiplicity 37 Y i j = active P.ban i j + unitAt i j * 6 := by
    intro j hj
    by_cases e : i = j
    · subst j
      unfold active
      rw [ite_eq_left rfl,atSame,Nat.one_mul,Nat.zero_add]
      apply Eq.trans _ (spRow c hi)
      apply congrTotal
      intro k hk
      rcases leOne (c.bit i (specialPt hi) k hk) with z|z <;> rw [z]
    · rw [offEdge c (specialPt hi) (specialPt hj) e,atOther e,Nat.zero_mul,Nat.add_zero]
  have u := congrTotal v
  rw [addTotal,scaleRight,totalUnit hi,spDegree i hi] at u
  exact u

theorem second : total 37 (fun j => special Y j * special Y j) = 48 := by
  have h : total 6 (fun i => total 37 (fun j => Y i j * special Y j)) = total 6 (fun _ => 8) :=
    congrTotal (fun i hi => (inner Y i).symm.trans (rowInner c hi))
  rw [transpose 6 37 (fun i j => Y i j * special Y j), flat] at h
  refine Eq.trans ?_ h
  exact congrTotal (fun j _ => (scaleRight 6 (special Y j) (fun i => Y i j)).symm)

theorem doubles : total 37 (kind Y 2) = 6 := by
  have a : total 37 (fun j => special Y j * special Y j) =
      total 37 (fun j => special Y j + 2*kind Y 2 j) :=
    congrTotal (fun _ hj => (smallLemma (specialCap c hj)).1)
  rw [second c,addTotal,scale,mass c] at a
  exact twoSix (eqCancelL (c := 36) a.symm)

theorem singles : total 37 (kind Y 1) = 24 := by
  have a : total 37 (special Y) = total 37 (fun j => 2*kind Y 2 j + kind Y 1 j) :=
    congrTotal (fun _ hj => (smallLemma (specialCap c hj)).2.1)
  rw [mass c,addTotal,scale,doubles c] at a
  exact eqCancelL (c := 12) a.symm

theorem plain : total 37 (kind Y 0) = 7 := by
  have a : total 37 (fun j => kind Y 2 j + kind Y 1 j + kind Y 0 j) = total 37 (fun _ => 1) :=
    congrTotal (fun _ hj => (smallLemma (specialCap c hj)).2.2)
  rw [addTotal,addTotal,doubles c,singles c,flat] at a
  exact eqCancelL (c := 30) a

theorem endpoints {i : Nat} (hi : i < 6) :
    cycleIndex Y i < 37 ∧ Y (rotation (prev i)) (cycleIndex Y i) = 1 ∧ Y (rotation i) (cycleIndex Y i) = 1 := by
  have a := specialPt (rot _ (clock i hi).1).1
  have b := specialPt (rot _ hi).1
  have e := (rot i hi).2.2
  have h : 0 < multiplicity 37 Y (rotation (prev i)) (rotation i) := by
    rw [offEdge c a b (unbanned e),e]; exact Nat.succ_pos _
  obtain ⟨j,t⟩ := pickGood h
  have k := posBoth t
  exact ⟨j,Nat.le_antisymm (c.bit _ a _ j) k.1,Nat.le_antisymm (c.bit _ b _ j) k.2⟩

theorem twoEntries {i : Nat} (hi : i < 6) :
    special Y (cycleIndex Y i) = 2 ∧
    ∀ x, x < 6 → unitAt (rotation (prev i)) x + unitAt (rotation i) x = Y x (cycleIndex Y i) := by
  obtain ⟨hj,l,r⟩ := endpoints c hi
  have a := (rot _ (clock i hi).1).1
  have b := (rot _ hi).1
  have d := unbanned (rot i hi).2.2
  have lo : ∀ x, x < 6 → unitAt (rotation (prev i)) x + unitAt (rotation i) x ≤ Y x (cycleIndex Y i) := by
    intro x _
    by_cases e : rotation (prev i) = x
    · subst x; rw [atSame,atOther (Ne.symm d),l]; exact Nat.le_refl _
    rw [atOther e,Nat.zero_add]
    by_cases u : rotation i = x
    · subst x; rw [atSame,r]; exact Nat.le_refl _
    rw [atOther u]; exact Nat.zero_le _
  have sum : total 6 (fun x => unitAt (rotation (prev i)) x + unitAt (rotation i) x) = 2 := by
    rw [addTotal,totalUnit a,totalUnit b]
  have eq := Nat.le_antisymm (specialCap c hj) (Nat.le_trans (Nat.le_of_eq sum.symm) (mono lo))
  exact ⟨eq,tight lo (sum.trans eq.symm)⟩

theorem endpointOnly {i j : Nat} (hi : i < 6) (hj : j < 6)
    (eq : Y (rotation i) (cycleIndex Y j) = 1) : i = prev j ∨ i = j := by
  have a := (twoEntries c hj).2 _ (rot i hi).1
  rw [eq] at a
  by_cases l : rotation (prev j) = rotation i
  · exact Or.inl (rotInj.inj i hi _ (clock j hj).1 l.symm)
  by_cases r : rotation j = rotation i
  · exact Or.inr (rotInj.inj i hi _ hj r.symm)
  rw [atOther l,atOther r] at a
  exact False.elim (Nat.ne_of_lt (Nat.succ_pos _) a)

theorem cyclicInj : Injects 6 37 (cycleIndex Y) := by
  refine ⟨fun _ h => (endpoints c h).1,?_⟩
  intro i hi j hj eq
  obtain ⟨_,a,b⟩ := endpoints c hi
  rw [eq] at a b
  rcases endpointOnly c hi hj b with u|u
  · rcases endpointOnly c (clock i hi).1 hj a with v|v
    · exact False.elim ((clock i hi).2.2.2.2.1 (v.trans u.symm))
    · have n := congrArg next u
      rw [(clock j hj).2.2.1] at n
      exact False.elim ((clock i hi).2.2.2.2.2.2 (v.trans n.symm))
  · exact u

end PackingBound.Scan
end

/-! ## Extracting the ordinary partition -/

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace PackingBound.Scan

theorem eqCancelR {a b c : Nat} (e : a+c=b+c) : a=b :=
  Nat.le_antisymm (cancelR (Nat.le_of_eq e)) (cancelR (Nat.le_of_eq e.symm))

theorem kindCap (Y : Mat) (k i : Nat) (_hi : i < 37) : kind Y k i ≤ 1 := unitLe _ _

theorem kindSum {n k : Nat} {Y : Mat} (e : total 37 (kind Y k) = n) (w : Nat → Nat) :
    total n (fun i => w (index Y k i)) = total 37 (fun j => kind Y k j * w j) := by
  refine reindex (selectInj (kindCap Y k) e) ?_ e w
  intro i hi
  unfold kind
  change unitAt k (special Y (index Y k i)) = 1
  rw [(indexGood e hi).2,atSame]

variable {Y : Mat} (c : Cover4 37 P.ban Y)
include c

theorem decompose (w : Nat → Nat) :
    total 7 (fun i => w (index Y 0 i)) + total 6 (fun i => w (cycleIndex Y i)) +
    total 24 (fun i => w (index Y 1 i)) = total 37 w := by
  have ec : total 6 (fun i => w (cycleIndex Y i)) = total 37 (fun j => kind Y 2 j * w j) := by
    refine reindex (cyclicInj c) ?_ (doubles c) w
    intro i hi
    unfold kind
    rw [(twoEntries c hi).1,atSame]
  rw [kindSum (plain c),kindSum (singles c),ec,← addTotal,← addTotal]
  apply congrTotal
  intro j hj
  rw [← rightDist,← rightDist,Nat.add_assoc, Nat.add_comm (kind Y 0 j)]
  have u : kind Y 2 j + kind Y 1 j + kind Y 0 j = 1 := (smallLemma (specialCap c hj)).2.2
  rw [u,Nat.one_mul]

theorem columns {n k l : Nat} {r : Nat → Nat} (sz : k+l=4)
    (v : ∀ i, i < n → r i < 37 ∧ special Y (r i) = k) :
    Columns (fun x i => Y (x+6) (r i)) n l := by
  refine ⟨fun _ hx _ hi => c.bit _ (ordinary hx) _ (v _ hi).1,?_⟩
  intro i hi
  have h := c.size _ (v _ hi).1
  unfold col at h
  rw [splitTotal 6 16] at h
  change special Y (r i) + total 16 (fun x => Y (x+6) (r i)) = 4 at h
  rw [(v _ hi).2] at h
  exact eqCancelL (h.trans sz.symm)

theorem rowTotal {x : Nat} (hx : x < 16) :
    total 7 ((data Y).Q x) + total 6 ((data Y).B x) + total 24 ((data Y).T x) = 7 :=
  (decompose c (Y (x+6))).trans (ordRow c hx)

theorem pairTotal {x y : Nat} (hx : x < 16) (hy : y < 16) (d : x ≠ y) :
    multiplicity 7 (data Y).Q x y + multiplicity 6 (data Y).B x y + multiplicity 24 (data Y).T x y = 1 :=
  (decompose c (fun j => Y (x+6) j * Y (y+6) j)).trans (ordEdge c hx hy d)

theorem specialContacts {x : Nat} (hx : x < 16) :
    total 6 ((data Y).B x) + total 6 ((data Y).B x) + total 24 ((data Y).T x) = 6 := by
  let w := fun j => Y (x+6) j * special Y j
  have h : total 6 (multiplicity 37 Y (x+6)) = total 6 (fun _ => 1) := congrTotal (fun _ hi => mixed c hx hi)
  rw [inner,flat] at h
  have main : total 37 w = 6 := h
  have q : total 7 (fun i => w (index Y 0 i)) = total 7 (fun _ => 0) := by
    apply congrTotal
    intro i hi; unfold w
    rw [(indexGood (plain c) hi).2,Nat.mul_zero]
  have b : total 6 (fun i => w (cycleIndex Y i)) = total 6 (fun i => (data Y).B x i + (data Y).B x i) := by
    apply congrTotal
    intro i hi; unfold w
    rw [(twoEntries c hi).1,Nat.mul_succ _ 1,Nat.mul_one]; rfl
  have t : total 24 (fun i => w (index Y 1 i)) = total 24 ((data Y).T x) := by
    apply congrTotal
    intro i hi; unfold w
    rw [(indexGood (singles c) hi).2,Nat.mul_one]; rfl
  rw [← decompose c w,q,b,t,sumZero,Nat.zero_add,addTotal] at main
  exact main

theorem rowLaw {x : Nat} (hx : x < 16) :
    total 7 ((data Y).Q x) = 1 + total 6 ((data Y).B x) ∧ total 6 ((data Y).B x) ≤ 3 := by
  have a := rowTotal c hx
  have b := specialContacts c hx
  constructor
  · apply eqCancelR (c := total 6 ((data Y).B x))
    apply eqCancelR (c := total 24 ((data Y).T x))
    rw [a,Nat.add_assoc 1,Nat.add_assoc 1,b]
  · cases Nat.lt_or_ge (total 6 ((data Y).B x)) 4 with
    | inl l => exact Nat.le_of_lt_succ l
    | inr g =>
      have e := Nat.le_trans (Nat.add_le_add g g) (Nat.le_add_right _ (total 24 ((data Y).T x)))
      rw [b] at e
      exact False.elim ((by decide : ¬ (4+4 ≤ 6)) e)

theorem dataValid : Valid (data Y) := by
  refine ⟨?_,?_,?_,fun _ h => rowLaw c h,fun _ hx _ hy d => pairTotal c hx hy d⟩
  · exact columns c (k := 0) (r := index Y 0) rfl (fun _ h => indexGood (plain c) h)
  · exact columns c (k := 2) (r := cycleIndex Y) rfl (fun _ h => ⟨(endpoints c h).1,(twoEntries c h).1⟩)
  · exact columns c (k := 1) (r := index Y 1) rfl (fun _ h => indexGood (singles c) h)
end PackingBound.Scan
end

/-! ## Factors at the special points -/

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace PackingBound.Scan
open Factors

variable {Y : Mat} (c : Cover4 37 P.ban Y)
include c

theorem twoPositions {i j : Nat} (hi : i < 6) (hj : j < 6) :
    Y (rotation i) (cycleIndex Y j) = unitAt i j + unitAt (next i) j := by
  obtain ⟨_,hn,_,hnp,_,d,_⟩ := clock i hi
  by_cases e : i = j
  · subst j; rw [(endpoints c hi).2.2,atSame,atOther (Ne.symm d)]
  rw [atOther e,Nat.zero_add]
  by_cases n : next i = j
  · subst j
    have a := (endpoints c hn).2.1
    rw [hnp] at a
    rw [atSame,a]
  rw [atOther n]
  rcases leOne (c.bit _ (specialPt (rot i hi).1) _ (endpoints c hj).1) with z | z
  · exact z
  rcases endpointOnly c hi hj z with a | a
  · exact False.elim (n ((congrArg next a).trans (clock j hj).2.2.1))
  · exact False.elim (e a)

theorem quadEmpty {i j : Nat} (hi : i < 6) (hj : j < 7) : Y (rotation i) (index Y 0 j) = 0 := by
  have h := pointLe (fun x => Y x (index Y 0 j)) (rot i hi).1
  exact Nat.eq_zero_of_le_zero (Nat.le_trans h (Nat.le_of_eq (indexGood (plain c) hj).2))

theorem oneColour {i x : Nat} (hi : i < 6) (hx : x < 16) :
    (data Y).B x i + (data Y).B x (next i) + total 24 (fun t => (data Y).T x t * flags Y i t) = 1 := by
  let w := fun j => Y (x+6) j * Y (rotation i) j
  have m : total 37 w = 1 := mixed c hx (rot i hi).1
  have q : total 7 (fun k => w (index Y 0 k)) = total 7 (fun _ => 0) := by
    apply congrTotal
    intro k hk; unfold w; rw [quadEmpty c hi hk,Nat.mul_zero]
  have b : total 6 (fun k => w (cycleIndex Y k)) = total 6 (fun k =>
      unitAt i k * (data Y).B x k + unitAt (next i) k * (data Y).B x k) := by
    apply congrTotal
    intro k hk; unfold w
    rw [twoPositions c hi hk,Nat.mul_comm, rightDist]; rfl
  rw [← decompose c w,q,sumZero,Nat.zero_add,b,addTotal,unitSum hi,unitSum (clock i hi).2.1] at m
  exact m

theorem flagCap {i j : Nat} (hi : i < 6) (hj : j < 24) : flags Y i j ≤ 1 :=
  c.bit _ (specialPt (rot i hi).1) _ (indexGood (singles c) hj).1

theorem flagSum {j : Nat} (hj : j < 24) : total 6 (fun i => flags Y i j) = 1 :=
  (relabel rotInj (fun x => Y x (index Y 1 j))).trans (indexGood (singles c) hj).2

/-- The two-special columns are initially ordered by their actual cycle
    positions. The obstruction test below puts no restriction on the order. -/
theorem cycleOf : Cycle (family (data Y) (flags Y)) id id := by
  refine ⟨idInj 6,?_,?_,?_⟩
  · intro i hi
    exact ⟨hi,(clock i hi).2.2.2.2.2.1,fun _ hj => flagCap c hi hj,fun _ hx => oneColour c hi hx⟩
  · intro i hi j hj d t a b
    have v : 0 < flags Y i t := Nat.le_of_eq a.2.symm
    have w : 0 < flags Y j t := Nat.le_of_eq b.2.symm
    exact d (uniqueEntry hi hj (Nat.le_of_eq (flagSum c a.1)) v w)
  · intro t ht
    have a : 0 < total 6 (fun i => flags Y i t) := Nat.le_of_eq (flagSum c ht).symm
    obtain ⟨i,hi,p⟩ := sumPositive a
    exact ⟨i,hi,ht,Nat.le_antisymm (flagCap c hi ht) p⟩
end PackingBound.Scan
end

/-! ## Terminal -/

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace PackingBound.Scan
open Factors

/-- The exact finite rejection test uses arbitrary binary selections of the
    24 triangles, no preassigned colours or restricted automorphisms. -/
def Separate (v w : Nat → Nat) := ∀ t, t < 24 → v t = 1 → w t = 1 → False

def Adjacent (d : Data) (p q : Nat) (v : Nat → Nat) :=
  ∃ r, r < 6 ∧ r ≠ p ∧ r ≠ q ∧ ∃ w, Eligible d p r w ∧ Separate v w

def Supported (d : Data) (p q : Nat) :=
  ∃ v, Eligible d p q v ∧ Adjacent d p q v ∧ Adjacent d q p v

inductive Cut (d : Data) : Prop where
  | missing (t : Nat) (ht : t < 24)
      (absent : ∀ p, p < 6 → ∀ q, q < 6 → ∀ v, Eligible d p q v → v t = 1 → False)
  | deficient (p : Nat) (hp : p < 6)
      (cap : ∀ q, q < 6 → ∀ r, r < 6 → ∀ v w, Eligible d p q v → Eligible d p r w → q = r)
  | unbalanced (part : Nat → Nat) (four : total 6 part = 4)
      (across : ∀ p, p < 6 → ∀ q, q < 6 → Supported d p q → part p + part q = 1)

variable {d : Data} {u : Mat}

theorem subPartner {p q i : Nat} (a : partner (family d u) p q i) : Adjacent d p q (u i) := by
  obtain ⟨r,hr,dp,dq,j,e,sp⟩ := a
  exact ⟨r,hr,dp,dq,u j,e.2,fun t ht h k => sp t ⟨ht,h⟩ ⟨ht,k⟩⟩

theorem subfamily (a : Cut d) (w : Mat) : Obstruction (family d w) := by
  cases a with
  | missing t ht absent =>
    exact .missing t ht (fun p hp q hq i e use => absent p hp q hq (w i) e.2 use.2)
  | deficient p hp cap =>
    exact .deficient p hp (fun q hq r hr i j e f => cap q hq r hr (w i) (w j) e.2 f.2)
  | unbalanced part four across =>
    apply Obstruction.unbalanced part four
    intro p hp q hq v
    obtain ⟨i,e,l,r⟩ := v
    exact across p hp q hq ⟨w i,e.2,subPartner l,subPartner r⟩

theorem columnTotals {A : Mat} {n k : Nat} (h : Columns A n k) :
    total 16 (fun x => total n (A x)) = k*n := by
  rw [transpose]
  exact (congrTotal h.2).trans (flat n k)

theorem budget (v : Valid d) : total 16 (fun x => total 6 (d.B x)) = 12 := columnTotals v.pairs

theorem supportSize (v : Valid d) {x : Nat} (hx : x < 16) :
    1 ≤ total 7 (d.Q x) ∧ total 7 (d.Q x) ≤ 4 := by
  have a := v.row x hx
  rw [a.1]
  exact ⟨Nat.le_add_right _ _,Nat.add_le_add_left a.2 1⟩

theorem supportLinear (v : Valid d) {x y : Nat} (hx : x < 16) (hy : y < 16) (ne : x ≠ y) :
    multiplicity 7 d.Q x y ≤ 1 := by
  rw [← v.partition _ hx _ hy ne]
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

theorem factorSize (v : Valid d) {p q : Nat} (hp : p < 6) (hq : q < 6)
    {s : Nat → Nat} (h : Eligible d p q s) : total 24 s = 4 := by
  have a := congrTotal h.2.2
  have b : total 16 (fun x => total 24 (fun t => d.T x t * s t)) = 3 * total 24 s := by
    rw [transpose 16 24 (fun x t => d.T x t * s t),← scale]
    apply congrTotal
    intro t ht
    rw [scaleRight,v.triangles.2 t ht]
  rw [addTotal,addTotal, v.pairs.2 _ hp,v.pairs.2 _ hq,b,flat] at a
  exact scaleInj (a := total 24 s) (b := 4) (eqCancelL (c := 4) a)

/-- Universal test on uncoloured arrays. The test is invariant
    under arbitrary permutations of the 16 points and the three kinds of columns. -/
def Census : Prop := ∀ d : Data, Valid d → Cut d

theorem rejectValid (a : Cut d) {p f : Nat → Nat} (h : Cycle (family d u) p f) : False :=
  reject (subfamily a u) h

theorem rejectCover (allCuts : Census) (Y : Mat) (c : Cover4 37 P.ban Y) : False :=
  rejectValid (allCuts _ (dataValid c)) (cycleOf c)

/-- Necessary finite data for any counterexample. No existential search in
    this operator: it reads the columns returned by the extractor. -/
structure Survivor : Type where
  skeleton : Data
  valid : Valid skeleton
  notCut : Cut skeleton → False

def counterexample {Y : Mat} (c : Cover4 37 P.ban Y) : Survivor :=
  ⟨data Y, dataValid c, fun h => rejectValid h (cycleOf c)⟩
end PackingBound.Scan
end

/-! ## Orbit -/

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace PackingBound.Scan

/-- A tested representative s and a target d. Maps point from s to d for
    points and triangles and from d to s for pairs, avoiding inverse choice.
    Q is not needed for rejection once B and T are known. -/
structure Relabels (s d : Data) where
  pt : Nat → Nat
  pair : Nat → Nat
  tri : Nat → Nat
  rows : Injects 16 16 pt
  pairs : Injects 6 6 pair
  triangles : Injects 24 24 tri
  B : ∀ x, x < 16 → ∀ p, p < 6 → d.B (pt x) p = s.B x (pair p)
  T : ∀ x, x < 16 → ∀ t, t < 24 → d.T (pt x) (tri t) = s.T x t

variable {s d : Data} (e : Relabels s d) {p q : Nat} {v : Nat → Nat}

theorem transportFactor (hp : p < 6) (hq : q < 6) (ok : Eligible d p q v) :
    Eligible s (e.pair p) (e.pair q) (fun i => v (e.tri i)) := by
  refine ⟨fun a => ok.1 (e.pairs.inj _ hp _ hq a),
    fun i hi => ok.2.1 _ (e.triangles.bound i hi),?_⟩
  intro x hx
  have law := ok.2.2 _ (e.rows.bound x hx)
  have z := relabel e.triangles (fun t => d.T (e.pt x) t * v t)
  have r : total 24 (fun i => s.T x i * v (e.tri i)) = total 24 (fun i => d.T (e.pt x) (e.tri i) * v (e.tri i)) := by
    apply congrTotal
    intro i hi; rw [e.T _ hx _ hi]
  rw [r,z,← e.B _ hx _ hp,← e.B _ hx _ hq]
  exact law

theorem transportPartner (hp : p < 6) (hq : q < 6) (a : Adjacent d p q v) :
    Adjacent s (e.pair p) (e.pair q) (fun i => v (e.tri i)) := by
  obtain ⟨r,hr,dp,dq,w,b,u⟩ := a
  exact ⟨e.pair r,e.pairs.bound _ hr,fun h => dp (e.pairs.inj _ hr _ hp h),
    fun h => dq (e.pairs.inj _ hr _ hq h),fun i => w (e.tri i),transportFactor e hp hr b,
    fun i hi => u _ (e.triangles.bound i hi)⟩

theorem transportEdge (hp : p < 6) (hq : q < 6) (a : Supported d p q) :
    Supported s (e.pair p) (e.pair q) := by
  obtain ⟨w,b,k,l⟩ := a
  exact ⟨fun i => w (e.tri i),transportFactor e hp hq b,
    transportPartner e hp hq k,transportPartner e hq hp l⟩

theorem onto {r : Nat → Nat} (h : Injects 6 6 r) (hp : p < 6) : ∃ i, i < 6 ∧ r i = p := by
  have a := hitCount h (fun _ _ => rfl) (show total 6 (fun _ => 1) = 6 from rfl) p hp
  have b : 0 < hits 6 r p := Nat.le_of_eq a.symm
  obtain ⟨i,hi,z⟩ := sumPositive b
  exact ⟨i,hi,positiveUnit z⟩

include e in
theorem transportCut (cut : Cut s) : Cut d := by
  cases cut with
  | missing t ht absent =>
    apply Cut.missing (e.tri t) (e.triangles.bound _ ht)
    intro i hi j hj w h a
    exact absent _ (e.pairs.bound _ hi) _ (e.pairs.bound _ hj) _ (transportFactor e hi hj h) a
  | deficient z hz cap =>
    obtain ⟨i,hi,eq⟩ := onto e.pairs hz
    subst z
    apply Cut.deficient i hi
    intro j hj k hk w v a b
    exact e.pairs.inj _ hj _ hk (cap _ (e.pairs.bound _ hj) _ (e.pairs.bound _ hk) _ _
      (transportFactor e hi hj a) (transportFactor e hi hk b))
  | unbalanced part four across =>
    exact .unbalanced (fun i => part (e.pair i)) ((relabel e.pairs part).trans four)
      (fun _ hi _ hj h => across _ (e.pairs.bound _ hi) _ (e.pairs.bound _ hj) (transportEdge e hi hj h))

/-- For a census up to labels it suffices
    to exhibit one rejected representative of each admissible orbit. -/
def OrbitCensus := ∀ d, Valid d → ∃ s, Nonempty (Relabels s d) ∧ Cut s

theorem fromOrbits (h : OrbitCensus) : Census := by
  intro target ok
  obtain ⟨source,⟨r⟩,cut⟩ := h target ok
  exact transportCut r cut
end PackingBound.Scan
end

/-! ## Grid arithmetic -/

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace GridProof
open PackingBound

abbrev Vec := Nat → Nat
abbrev Mat := Nat → Vec

theorem cancel {a b c : Nat} (e : a + c = b + c) : a = b :=
  Nat.le_antisymm (cancelR (Nat.le_of_eq e)) (cancelR (Nat.le_of_eq e.symm))

theorem times {a b c : Nat} (hc : 0 < c) (e : a * c = b * c) : a = b := by
  cases Nat.lt_or_ge a b with
  | inl lt => exact False.elim (Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_right lt hc) e)
  | inr le =>
    cases Nat.eq_or_lt_of_le le with
    | inl z => exact z.symm
    | inr lt => exact False.elim (Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_right lt hc) e.symm)

theorem sq {a : Nat} (h : a ≤ 1) : a*a = a := by
  rcases leOne h with e | e <;> rw [e]

theorem posProd {a b : Nat} (p : 0 < a*b) : 0 < a ∧ 0 < b := by
  constructor
  · rcases Nat.eq_zero_or_pos a with e | e
    · rw [e,Nat.zero_mul] at p; exact False.elim (Nat.not_lt_zero _ p)
    · exact e
  · rcases Nat.eq_zero_or_pos b with e | e
    · rw [e] at p; exact False.elim (Nat.not_lt_zero _ p)
    · exact e

theorem pos1 {a : Nat} (h : a ≤ 1) (p : 0 < a) : a = 1 := Nat.le_antisymm h p

theorem twoPos {a b : Nat} (ha : a=1) (hb : b=1) : 0 < a*b := by
  rw [ha,hb]; exact Nat.succ_pos _

theorem unitPos {i j : Nat} (p : 0 < unitAt i j) : i = j := by
  by_cases e : i = j
  · exact e
  · rw [atOther e] at p; exact False.elim (Nat.not_lt_zero _ p)

theorem unitCap (i j : Nat) : unitAt i j ≤ 1 := by
  by_cases e : i = j
  · subst j; rw [atSame]; exact Nat.le_refl _
  · rw [atOther e]; exact Nat.zero_le _

theorem comp {a : Nat} (h : a ≤ 1) : a + unitAt a 0 = 1 := by
  rcases leOne h with e | e <;> rw [e] <;> rfl

theorem occupied {a : Nat} (h : a ≤ 1) (m : unitAt a 0 = 0) : a = 1 := by
  have e := comp h; rw [m] at e; exact e

theorem oneNZ {n : Nat} {v : Vec} (cap : ∀ i, i<n → v i ≤ 1)
    (uniq : ∀ i, i<n → 0 < v i → ∀ j, j<n → 0 < v j → i=j) : total n v ≤ 1 := by
  rcases Nat.eq_zero_or_pos (total n v) with z | p
  · rw [z]; exact Nat.zero_le _
  obtain ⟨i,h,u⟩ := sumPositive p
  refine Nat.le_trans ?_ (Nat.le_of_eq (totalUnit h))
  apply mono
  intro j k
  rcases Nat.eq_zero_or_pos (v j) with e | w
  · rw [e]; exact Nat.zero_le _
  rw [uniq i h u j k w, atSame]; exact cap j k

/-- In a two-slot fibre a third distinct occupant is impossible. -/
theorem atMostTwo {n : Nat} {v : Vec} (cap : total n v ≤ 2)
    {i j k : Nat} (hi : i<n) (hj : j<n) (hk : k<n)
    (u : 0 < v i) (w : 0 < v j) (x : 0 < v k)
    (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) : False := by
  have h : ∀ t, t<n → unitAt i t + unitAt j t + unitAt k t ≤ v t := by
    intro t _
    by_cases e : i = t
    · subst t; rw [atSame, atOther (Ne.symm a), atOther (Ne.symm b)]; exact u
    rw [atOther e,Nat.zero_add]
    by_cases f : j = t
    · subst t; rw [atSame,atOther (Ne.symm c)]; exact w
    rw [atOther f,Nat.zero_add]
    by_cases g : k = t
    · subst t; rw [atSame]; exact x
    rw [atOther g]; exact Nat.zero_le _
  have z := Nat.le_trans (mono h) cap
  rw [addTotal,addTotal,totalUnit hi,totalUnit hj,totalUnit hk] at z
  exact Nat.lt_irrefl 2 z

/-- Deterministic finite choice, also used to attach a name to a line. -/
def last : Nat → Vec → Nat
  | 0, _ => 0
  | n+1, v => if 0 < v n then n else last n v

theorem found {n : Nat} {v : Vec} (h : 0 < total n v) :
    last n v < n ∧ 0 < v (last n v) := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    change 0 < total n v + v n at h
    rcases Nat.eq_zero_or_pos (v n) with e | p
    · have no : ¬0 < v n := by rw [e]; exact Nat.not_lt_zero _
      rw [e] at h
      rw [last,ite_eq_right no]
      exact ⟨Nat.lt_succ_of_lt (ih h).1,(ih h).2⟩
    · rw [last,ite_eq_left p]; exact ⟨Nat.lt_succ_self _,p⟩

theorem foundOf {n i : Nat} {v : Vec} (h : i<n) (p : 0<v i) :
    last n v < n ∧ 0 < v (last n v) := found (Nat.lt_of_lt_of_le p (pointLe v h))

theorem splitTotal (m n : Nat) (f : Vec) :
    total (m+n) f = total m f + total n (fun i => f (m+i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total (m+n) f + f (m+n) = total m f + (total n (fun i => f (m+i)) + f (m+n))
    rw [ih,Nat.add_assoc]

inductive Row where | A | B | C
open Row

def rot : Row → Row | A => B | B => C | C => A
def back : Row → Row | A => C | B => A | C => B

theorem rn (r : Row) : r ≠ rot r := by cases r <;> intro h <;> cases h
theorem bn (r : Row) : r ≠ back r := by cases r <;> intro h <;> cases h
theorem rb (r : Row) : rot r ≠ back r := by cases r <;> intro h <;> cases h

theorem cycleAdd (f : Row → Nat) (r : Row) :
    f A + f B + f C = f r + f (rot r) + f (back r) := by
  cases r with
  | A => rfl
  | B => exact (Nat.add_assoc _ _ _).trans (Nat.add_comm _ _)
  | C => exact (Nat.add_comm _ _).trans (Nat.add_assoc _ _ _).symm

end GridProof
end

/-! ## The three rows and the exterior -/

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace GridProof
open PackingBound Row

def dot (u v : Vec) := total 31 (fun i => u i * v i)

theorem flip (u v : Vec) : dot u v = dot v u := congrTotal fun _ _ => Nat.mul_comm _ _

theorem across (n : Nat) (u : Vec) (f : Mat) :
    total n (fun x => dot u (f x)) = dot u (fun l => total n (fun x => f x l)) := by
  apply Eq.trans (transpose n 31 (fun x l => u l * f x l))
  exact congrTotal fun i _ => scale n (u i) (fun x => f x i)

theorem dotAdd (u v w : Vec) :
    dot u (fun l => v l + w l) = dot u v + dot u w := by
  refine Eq.trans (congrTotal (n:=31) (fun i _ => Nat.mul_add (u i) (v i) (w i))) ?_
  exact addTotal _ _ _

theorem dotFlat {u v : Vec} {k : Nat} (h : ∀ l, l<31 → v l=k) : dot u v = total 31 u * k := by
  exact (congrTotal fun i hi => congrArg (fun a => u i*a) (h i hi)).trans (scaleRight _ _ _)

theorem dotSelf {u : Vec} (bit : ∀ l, l<31 → u l ≤ 1) : dot u u = total 31 u :=
  congrTotal fun i hi => sq (bit i hi)

theorem onePair {u v : Vec} {l k : Nat} (cap : dot u v ≤ 1) (hl : l<31) (hk : k<31)
    (ul : u l = 1) (vl : v l = 1) (uk : u k = 1) (vk : v k = 1) : l = k :=
  uniqueEntry hl hk cap (twoPos ul vl) (twoPos uk vk)

/-- Incidence matrix split into three rows and the exterior. -/
structure Table where
  x : Row → Mat
  z : Mat

def cells (g : Table) (r : Row) (l : Nat) := total 5 (fun x => g.x r x l)
def marks (g : Table) (l : Nat) := total 7 (fun z => g.z z l)
def miss (g : Table) (r : Row) (l : Nat) := unitAt (cells g r l) 0

/-- A relaxation: AB, BC and CA may miss independent perfect matchings. -/
structure Net (g : Table) : Prop where
  bit : ∀ r x, x<5 → ∀ l, l<31 → g.x r x l ≤ 1
  ebit : ∀ z, z<7 → ∀ l, l<31 → g.z z l ≤ 1
  four : ∀ l, l<31 → cells g A l + cells g B l + cells g C l + marks g l = 4
  row : ∀ r x, x<5 → ∀ y, y<5 → x≠y → dot (g.x r x) (g.x r y) = 0
  simple : ∀ r s, r≠s → ∀ x, x<5 → ∀ y, y<5 → dot (g.x r x) (g.x s y) ≤ 1
  degree : ∀ r s, r≠s → ∀ x, x<5 → total 5 (fun y => dot (g.x r x) (g.x s y)) = 4
  cross : ∀ r x, x<5 → ∀ z, z<7 → dot (g.x r x) (g.z z) = 1
  clique : ∀ u, u<7 → ∀ v, v<7 → u≠v → dot (g.z u) (g.z v) = 1

variable {g : Table} (p : Net g)
include p

theorem rowCap (r : Row) {l : Nat} (hl : l<31) : cells g r l ≤ 1 := by
  apply oneNZ (fun i h => p.bit r i h l hl)
  intro x hx vx y hy vy
  by_cases e : x=y
  · exact e
  have a := p.row r x hx y hy e
  have b := Nat.lt_of_lt_of_le (Nat.mul_pos vx vy) (pointLe (fun i => g.x r x i * g.x r y i) hl)
  exact False.elim (Nat.ne_of_lt b a.symm)

theorem rowPlus (r : Row) {l : Nat} (hl : l<31) : cells g r l + miss g r l = 1 :=
  comp (rowCap p r hl)

theorem countFull (r : Row) {l : Nat} (hl : l<31) :
    cells g r l + cells g (rot r) l + cells g (back r) l + marks g l = 4 := by
  have e := p.four l hl
  rw [cycleAdd (fun i => cells g i l) r] at e
  exact e

theorem markCount {l : Nat} (hl : l<31) :
    marks g l = miss g A l + miss g B l + miss g C l + 1 := by
  apply eqCancelL (c := cells g A l + cells g B l + cells g C l)
  rw [p.four l hl,← Nat.add_assoc,rearrange,rearrange (cells g A l),
    rowPlus p A hl,rowPlus p B hl,rowPlus p C hl]

theorem mass (u : Vec) (r : Row) :
    dot u (cells g r) + dot u (cells g (rot r)) + dot u (cells g (back r)) + dot u (marks g)
    = total 31 u * 4 := by
  rw [← dotAdd,← dotAdd,← dotAdd]
  exact dotFlat fun _ hi => countFull p r hi

theorem cellSelf (r : Row) {x : Nat} (hx : x<5) :
    dot (g.x r x) (cells g r) = total 31 (g.x r x) := by
  apply Eq.trans (across 5 (g.x r x) (g.x r)).symm
  have e : ∀ y, y<5 → dot (g.x r x) (g.x r y) = unitAt x y * total 31 (g.x r x) := by
    intro y hy
    by_cases h : x=y
    · subst y; rw [atSame, Nat.one_mul]; exact dotSelf (p.bit r x hx)
    rw [atOther h,Nat.zero_mul,p.row r x hx y hy h]
  rw [congrTotal e,scaleRight,totalUnit hx,Nat.one_mul]

theorem cellOther (r s : Row) (h : r≠s) {x : Nat} (hx : x<5) :
    dot (g.x r x) (cells g s) = 4 :=
  (across 5 _ (g.x s)).symm.trans (p.degree r s h x hx)

theorem cellMass (r : Row) {x : Nat} (hx : x<5) : total 31 (g.x r x) = 5 := by
  have a := mass p (g.x r x) r
  have v : dot (g.x r x) (marks g) = 7 := (across 7 _ g.z).symm.trans
    ((congrTotal (p.cross r x hx)).trans (flat 7 1))
  rw [cellSelf p r hx,cellOther p r _ (rn r) hx,cellOther p r _ (bn r) hx,v,
      Nat.add_assoc,Nat.add_assoc,Nat.mul_succ,Nat.add_comm (_ * _)] at a
  apply times (c:=3) (by decide)
  exact (eqCancelL a).symm

theorem markSelf {z : Nat} (hz : z<7) :
    dot (g.z z) (marks g) = total 31 (g.z z) + 6 := by
  have e : ∀ y, y<7 → dot (g.z z) (g.z y) + unitAt z y = unitAt z y * total 31 (g.z z) + 1 := by
    intro y hy
    by_cases h : z=y
    · subst y; rw [atSame, Nat.one_mul,dotSelf (p.ebit z hz)]
    rw [atOther h,Nat.zero_mul,p.clique z hz y hy h]
  have a := congrTotal e
  rw [addTotal,addTotal,totalUnit hz,scaleRight,totalUnit hz,Nat.one_mul,flat,across] at a
  exact Nat.succ.inj a

theorem markRow (r : Row) {z : Nat} (hz : z<7) : dot (g.z z) (cells g r) = 5 :=
  (across 5 _ (g.x r)).symm.trans ((congrTotal (fun x hx => (flip _ _).trans (p.cross r x hx z hz))).trans (flat 5 1))

theorem markMass {z : Nat} (hz : z<7) : total 31 (g.z z) = 7 := by
  have a := mass p (g.z z) A
  rw [markRow p _ hz,markRow p _ hz,markRow p _ hz,markSelf p hz,
      Nat.add_comm (total _ _),← Nat.add_assoc,Nat.mul_succ] at a
  apply times (c:=3) (by decide)
  exact (cancel a).symm

theorem partitionRow (v : Vec) (r : Row) : dot v (cells g r) + dot v (miss g r) = total 31 v := by
  rw [← dotAdd, dotFlat (fun _ hi => rowPlus p r hi),Nat.mul_one]

/-- A grid vertex occurs exactly once on a line omitting either specified other row. -/
theorem cellQuota (r s : Row) (h : r≠s) {x : Nat} (hx : x<5) :
    dot (g.x r x) (miss g s) = 1 := by
  have e := partitionRow p (g.x r x) s
  rw [cellOther p r s h hx,cellMass p r hx] at e
  exact eqCancelL (b:=1) e

/-- Every exterior point occurs twice on lines omitting a given row. -/
theorem markQuota (r : Row) {z : Nat} (hz : z<7) : dot (g.z z) (miss g r) = 2 := by
  have e := partitionRow p (g.z z) r
  rw [markRow p r hz,markMass p hz] at e
  exact eqCancelL (b:=2) e

theorem missMass (r : Row) : total 31 (miss g r) = 6 := by
  have h := congrTotal (n:=31) (fun _ hi => rowPlus p r hi)
  have e : total 31 (cells g r) = 25 :=
    (transpose 5 31 (g.x r)).symm.trans ((congrTotal (fun _ hx => cellMass p r hx)).trans (flat 5 5))
  rw [addTotal,flat,e] at h
  exact eqCancelL (b:=6) h

theorem missEquation (r : Row) :
    dot (miss g r) (miss g (rot r)) + dot (miss g r) (miss g (back r)) = 2 := by
  have e : dot (miss g r) (marks g) = 14 :=
    (across 7 _ g.z).symm.trans ((congrTotal (fun _ hz => (flip _ _).trans (markQuota p r hz))).trans (flat 7 2))
  have a : ∀ l, l<31 → marks g l = miss g r l + (miss g (rot r) l + miss g (back r) l) + 1 := by
    intro l hl; rw [markCount p hl,cycleAdd (fun i => miss g i l) r,Nat.add_assoc (miss g r l) (miss g (rot r) l)]
  have b : dot (miss g r) (marks g) = dot (miss g r) (fun l => miss g r l + (miss g (rot r) l + miss g (back r) l) + 1) :=
    congrTotal fun i hi => congrArg (fun x => miss g r i * x) (a i hi)
  rw [e,dotAdd,dotAdd,dotAdd,dotSelf (u:=miss g r) (fun _ _ => unitCap _ _),dotFlat (v:=fun _ => 1) (fun _ _ => rfl),Nat.mul_one,missMass p r] at b
  exact eqCancelL (a:=2) (cancel (a:=6+2) (c:=6) b) |>.symm

/-- The three equations a+b=b+c=c+a=2 force each double omission to be unique. -/
theorem jointCount (r : Row) : dot (miss g (rot r)) (miss g (back r)) = 1 := by
  have a := missEquation p A
  have b := missEquation p B
  have c := missEquation p C
  let x := miss g A; let y := miss g B; let z := miss g C
  change dot x y + dot x z = 2 at a
  change dot y z + dot y x = 2 at b
  change dot z x + dot z y = 2 at c
  rw [flip y x,Nat.add_comm] at b
  rw [flip z x,flip z y] at c
  have yz := eqCancelL (a.trans b.symm)
  have xy := cancel (b.trans c.symm)
  rw [xy] at a
  have one : dot x z = 1 := times (c:=2) (by decide) (by rw [Nat.mul_succ,Nat.mul_one]; exact a)
  cases r
  · exact yz.symm.trans one
  · exact (flip z x).trans one
  · exact xy.trans one

end GridProof
end

/-! ## Omissions and row quotas -/

section
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace GridProof
open PackingBound Row

/-- Seven explicit entries so that equality is first order. -/
structure Seven where
  i0 : Nat
  i1 : Nat
  i2 : Nat
  i3 : Nat
  i4 : Nat
  i5 : Nat
  i6 : Nat

def tab (f : Vec) : Seven := ⟨f 0,f 1,f 2,f 3,f 4,f 5,f 6⟩

def Seven.get (v : Seven) : Vec
  | 0 => v.i0 | 1 => v.i1 | 2 => v.i2 | 3 => v.i3
  | 4 => v.i4 | 5 => v.i5 | _ => v.i6

theorem sevenCases {P : Nat → Prop} {i : Nat} (hi : i<7)
    (a : P 0) (b : P 1) (c : P 2) (d : P 3) (e : P 4) (f : P 5) (g : P 6) : P i := by
  cases i with | zero => exact a | succ i =>
  cases i with | zero => exact b | succ i =>
  cases i with | zero => exact c | succ i =>
  cases i with | zero => exact d | succ i =>
  cases i with | zero => exact e | succ i =>
  cases i with | zero => exact f | succ i =>
  cases i with | zero => exact g | succ i =>
  exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))))))) hi)

theorem tabGet (f : Vec) {i : Nat} (hi : i<7) : (tab f).get i = f i :=
  sevenCases (P:=fun i => (tab f).get i = f i) hi rfl rfl rfl rfl rfl rfl rfl

theorem tabEq {v : Seven} {f : Vec} (h : ∀ i, i<7 → f i = v.get i) : tab f = v := by
  cases v
  unfold tab; rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide),h 6 (by decide)]
  rfl

/-- A snapshot records omissions and the precise exterior footprint, but no grid coordinates. -/
structure Tile where
  a : Nat
  b : Nat
  c : Nat
  z : Seven

def Tile.m (t : Tile) : Row → Nat | A => t.a | B => t.b | C => t.c

def snap (g : Table) (l : Nat) : Tile :=
  ⟨miss g A l,miss g B l,miss g C l,tab (fun j => g.z j l)⟩

theorem mSnap (g : Table) (l : Nat) (r : Row) : (snap g l).m r = miss g r l := by cases r <;> rfl

theorem zSnap (g : Table) (l : Nat) {j : Nat} (hj : j<7) : (snap g l).z.get j = g.z j l := tabGet _ hj

/-- Numeric checksums are used only to prove *inequality*. -/
def Seven.sig (z : Seven) := z.i0 + 2*(z.i1 + 2*(z.i2 + 2*(z.i3 + 2*(z.i4 + 2*(z.i5 + 2*z.i6)))))
def Tile.sig (t : Tile) := t.a + 2*(t.b + 2*(t.c + 2*t.z.sig))

def Hit (g : Table) (t : Tile) := ∃ l, l<31 ∧ snap g l = t

def face (g : Table) (r : Row) := last 31 (fun l => miss g (rot r) l * miss g (back r) l)

def big (g : Table) (r : Row) := snap g (face g r)

def joint (g : Table) (x y : Nat) := last 31 (fun l => g.z x l * g.z y l)

def duo (u v : Nat) := tab (fun i => unitAt i u + unitAt i v)

def pair : Row → Nat → Nat → Tile
  | A,u,v => ⟨1,0,0,duo u v⟩
  | B,u,v => ⟨0,1,0,duo u v⟩
  | C,u,v => ⟨0,0,1,duo u v⟩

variable {g : Table} (p : Net g)
include p

theorem faceOk (r : Row) : face g r < 31 ∧ miss g (rot r) (face g r) = 1 ∧ miss g (back r) (face g r) = 1 := by
  obtain ⟨b,h⟩ := found (Nat.le_of_eq (jointCount p r).symm)
  have a := posProd h
  exact ⟨b,pos1 (unitCap _ _) a.1,pos1 (unitCap _ _) a.2⟩

theorem faceUnique (r : Row) {l : Nat} (hl : l<31) (u : miss g (rot r) l = 1) (v : miss g (back r) l = 1) :
    l = face g r :=
  onePair (Nat.le_of_eq (jointCount p r)) hl (faceOk p r).1 u v (faceOk p r).2.1 (faceOk p r).2.2

theorem bigHit (r : Row) : Hit g (big g r) := ⟨_,(faceOk p r).1,rfl⟩

theorem jointOk {u v : Nat} (hu : u<7) (hv : v<7) (ne : u≠v) :
    joint g u v < 31 ∧ g.z u (joint g u v) = 1 ∧ g.z v (joint g u v) = 1 := by
  obtain ⟨b,h⟩ := found (Nat.le_of_eq (p.clique u hu v hv ne).symm)
  have a := posProd h
  exact ⟨b,pos1 (p.ebit u hu _ b) a.1,pos1 (p.ebit v hv _ b) a.2⟩

theorem jointUnique {u v l : Nat} (hu : u<7) (hv : v<7) (ne : u≠v) (hl : l<31)
    (a : g.z u l = 1) (b : g.z v l = 1) : l = joint g u v :=
  onePair (Nat.le_of_eq (p.clique u hu v hv ne)) hl (jointOk p hu hv ne).1 a b
    (jointOk p hu hv ne).2.1 (jointOk p hu hv ne).2.2

omit p in
theorem twoMarks {l u v : Nat} (hu : u<7) (hv : v<7) (n : u≠v)
    (a : g.z u l = 1) (b : g.z v l = 1) : 2 ≤ marks g l := by
  have h : ∀ i, i<7 → unitAt u i + unitAt v i ≤ g.z i l := by
    intro i _
    by_cases e : u=i
    · subst i; rw [a,atSame,atOther (Ne.symm n)]; exact Nat.le_refl _
    rw [atOther e,Nat.zero_add]
    by_cases f : v=i
    · subst i; rw [b,atSame]; exact Nat.le_refl _
    rw [atOther f]; exact Nat.zero_le _
  have k := mono h
  rw [addTotal,totalUnit hu,totalUnit hv] at k
  exact k

omit p in
theorem exactDuo {l u v : Nat} (hu : u<7) (hv : v<7) (n : u≠v)
    (a : g.z u l = 1) (b : g.z v l = 1) (m : marks g l = 2) :
    tab (fun i => g.z i l) = duo u v := by
  apply tabEq
  intro i hi
  unfold duo; rw [tabGet _ hi]
  by_cases e : i=u
  · subst i; rw [a,atSame,atOther n]
  rw [atOther e,Nat.zero_add]
  by_cases f : i=v
  · subst i; rw [b,atSame]
  rw [atOther f]
  rcases Nat.eq_zero_or_pos (g.z i l) with z | k
  · exact z
  exact False.elim (atMostTwo (v:=fun j => g.z j l) (Nat.le_of_eq m) hu hv hi
    (Nat.le_of_eq a.symm) (Nat.le_of_eq b.symm) k n (Ne.symm e) (Ne.symm f))

theorem onlyOne {l u v : Nat} (hl : l<31) (hu : u<7) (hv : v<7) (n : u≠v)
    (a : g.z u l = 1) (b : g.z v l = 1) (free : ∀ r, l ≠ face g r) :
    snap g l = pair A u v ∨ snap g l = pair B u v ∨ snap g l = pair C u v := by
  have m := markCount p hl
  have k := twoMarks hu hv n a b
  have d := exactDuo hu hv n a b
  unfold snap
  rcases leOne (show miss g A l ≤ 1 from unitCap _ _) with x|x <;>
    rcases leOne (show miss g B l ≤ 1 from unitCap _ _) with y|y <;>
    rcases leOne (show miss g C l ≤ 1 from unitCap _ _) with z|z <;> rw [x,y,z] at m ⊢
  · rw [m] at k; exact False.elim (Nat.lt_irrefl 1 k)
  · rw [d m]; exact Or.inr (Or.inr rfl)
  · rw [d m]; exact Or.inr (Or.inl rfl)
  · exact False.elim (free A (faceUnique p A hl y z))
  · rw [d m]; exact Or.inl rfl
  · exact False.elim (free B (faceUnique p B hl z x))
  · exact False.elim (free C (faceUnique p C hl x y))
  · exact False.elim (free A (faceUnique p A hl y z))

omit p in
def freeOn (t : Tile) (u v : Nat) := unitAt (t.z.get u * t.z.get v) 0

/-- Only ZZ edges not already consumed by a distinguished line are coloured. -/
structure Tops (g : Table) (a b c : Tile) : Prop where
  x : big g A = a
  y : big g B = b
  z : big g C = c

omit p in
theorem Tops.unused {a b c : Tile} (t : Tops g a b c) {u v : Nat}
    (h : freeOn a u v + freeOn b u v + freeOn c u v = 3) :
    ∀ r, freeOn (big g r) u v = 1 := by
  have f : ∀ w, freeOn w u v ≤ 1 := fun _ => unitCap _ _
  have ab := leftTight (Nat.add_le_add (f a) (f b)) (f c) h
  intro r
  cases r
  · rw [t.x]; exact leftTight (f a) (f b) ab
  · rw [t.y]; exact rightTight (f a) (f b) ab
  · rw [t.z]; exact rightTight (Nat.add_le_add (f a) (f b)) (f c) h

theorem paint {a b c : Tile} (t : Tops g a b c) (u v : Nat)
    (hu : u<7) (hv : v<7) (n : u≠v) (free : freeOn a u v + freeOn b u v + freeOn c u v = 3) :
    snap g (joint g u v) = pair A u v ∨ snap g (joint g u v) = pair B u v ∨ snap g (joint g u v) = pair C u v := by
  obtain ⟨hl,x,y⟩ := jointOk p hu hv n
  apply onlyOne p hl hu hv n x y
  intro r he
  have e := t.unused free r
  unfold freeOn big at e
  rw [← he,zSnap g _ hu,zSnap g _ hv,x,y] at e
  exact Nat.ne_of_lt (Nat.succ_pos 0) e

/-- Single clash rule for the entire edge-colouring proof. -/
theorem clash {a b c : Tile} (ha : Hit g a) (hb : Hit g b) (hc : Hit g c) (r : Row) (z : Nat)
    (hz : z<7) (wa : a.z.get z * a.m r = 1) (wb : b.z.get z * b.m r = 1) (wc : c.z.get z * c.m r = 1)
    (ab : a.sig ≠ b.sig) (ac : a.sig ≠ c.sig) (bc : b.sig ≠ c.sig) : False := by
  obtain ⟨i,hi,rfl⟩ := ha
  obtain ⟨j,hj,rfl⟩ := hb
  obtain ⟨k,hk,rfl⟩ := hc
  rw [zSnap g i hz,mSnap] at wa
  rw [zSnap g j hz,mSnap] at wb
  rw [zSnap g k hz,mSnap] at wc
  apply atMostTwo (Nat.le_of_eq (markQuota p r hz)) hi hj hk (Nat.le_of_eq wa.symm) (Nat.le_of_eq wb.symm) (Nat.le_of_eq wc.symm)
  · exact fun e => ab (congrArg (fun q => (snap g q).sig) e)
  · exact fun e => ac (congrArg (fun q => (snap g q).sig) e)
  · exact fun e => bc (congrArg (fun q => (snap g q).sig) e)

end GridProof
end

/-! ## Renaming exterior points -/

section
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace GridProof
open PackingBound Row

/-- Injective coordinates, without any sorting hypothesis on the design. -/
structure Inj (n m : Nat) (v : Vec) : Prop where
  into : ∀ i, i<n → v i < m
  uniq : ∀ i, i<n → ∀ j, j<n → v i = v j → i=j

def column (v : Vec) (a i : Nat) := unitAt (v i) a
def freq (v : Vec) (a : Nat) := total 7 (column v a)

theorem sample (f v : Vec) (n m : Nat) (h : ∀ i, i<n → v i < m) :
    total n (fun i => f (v i)) = total m (fun j => total n (column v j) * f j) := by
  have e : ∀ i, i<n → f (v i) = total m (fun j => unitAt (v i) j * f j) := by
    intro i hi
    have a : ∀ j, j<m → unitAt (v i) j * f j = unitAt (v i) j * f (v i) := by
      intro j _; by_cases q : v i=j
      · rw [q]
      rw [atOther q,Nat.zero_mul,Nat.zero_mul]
    rw [congrTotal a,scaleRight,totalUnit (h i hi),Nat.one_mul]
  rw [congrTotal e,transpose]
  exact congrTotal fun j _ => scaleRight n (f j) (column v j)

theorem injCovers {n : Nat} {v : Vec} (h : Inj n n v) : ∀ j, j<n → total n (column v j) = 1 := by
  have a := sample (fun _ => 1) v n n h.into
  rw [flat] at a
  have b : ∀ j, j<n → total n (column v j) ≤ 1 := by
    intro j _
    apply oneNZ (fun _ _ => unitCap _ _)
    exact fun i hi p k hk q => h.uniq i hi k hk ((unitPos p).trans (unitPos q).symm)
  have e : ∀ j, j<n → total n (column v j)*1 = total n (column v j) := fun _ _ => Nat.mul_one _
  rw [congrTotal e] at a
  exact tight b (a.symm.trans (flat n 1).symm)

theorem onto {n : Nat} {v : Vec} (h : Inj n n v) {j : Nat} (hj : j<n) : ∃ i, i<n ∧ v i = j := by
  obtain ⟨i,hi,p⟩ := sumPositive (Nat.le_of_eq (injCovers h j hj).symm)
  exact ⟨i,hi,unitPos p⟩

theorem changeIndex {n : Nat} {v : Vec} (h : Inj n n v) (f : Vec) :
    total n (fun i => f (v i)) = total n f := by
  rw [sample f v n n h.into]
  apply congrTotal
  intro i hi; rw [injCovers h i hi,Nat.one_mul]

theorem subtotal {i n : Nat} (v : Vec) (h : i≤n) : total i v ≤ total n v := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem prefixLt {i n : Nat} {v : Vec} (h : i<n) (p : 0<v i) : total i v < total n v :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right p) (subtotal (i:=i+1) v h)

def nth (v : Vec) (k : Nat) := last 7 (fun i => v i * unitAt (total i v) k)

theorem nthOk {v : Vec} (cap : ∀ i, i<7 → v i ≤ 1) {k : Nat} (hk : k<total 7 v) :
    nth v k < 7 ∧ 0 < v (nth v k) ∧ total (nth v k) v = k := by
  have ex : ∀ n, n≤7 → k<total n v → ∃ i, i<n ∧ 0<v i ∧ total i v = k := by
    intro n; induction n with
    | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
    | succ n ih =>
      intro hn e
      change k < total n v + v n at e
      rcases Nat.lt_or_ge k (total n v) with lt | ge
      · obtain ⟨i,hi,p,q⟩ := ih (Nat.le_of_lt hn) lt
        exact ⟨i,Nat.lt_succ_of_lt hi,p,q⟩
      have le := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le e (Nat.add_le_add_left (cap n hn) _))
      refine ⟨n,Nat.lt_succ_self _,?_,Nat.le_antisymm ge le⟩
      rcases Nat.eq_zero_or_pos (v n) with z | p
      · rw [z] at e; exact False.elim (Nat.not_le_of_lt e ge)
      exact p
  obtain ⟨i,hi,p,q⟩ := ex 7 (Nat.le_refl _) hk
  have a : 0 < v i * unitAt (total i v) k := by rw [q,atSame,Nat.mul_one]; exact p
  have b := foundOf (v:=fun j => v j * unitAt (total j v) k) hi a
  exact ⟨b.1,(posProd b.2).1,unitPos (posProd b.2).2⟩

/-- Match the kth occurrence of each requested class with the kth actual one. -/
def arrange (v w : Vec) (i : Nat) := nth (column v (w i)) (total i (column w (w i)))

theorem arranged {v w : Vec} (h : ∀ a, freq v a = freq w a) :
    Inj 7 7 (arrange v w) ∧ ∀ i, i<7 → v (arrange v w i) = w i := by
  have pick : ∀ i, i<7 → arrange v w i < 7 ∧ v (arrange v w i) = w i ∧
      total (arrange v w i) (column v (w i)) = total i (column w (w i)) := by
    intro i hi
    have a : total i (column w (w i)) < freq v (w i) := by
      rw [h]; exact prefixLt hi (Nat.le_of_eq (atSame (w i)).symm)
    obtain ⟨b,c,d⟩ := nthOk (v:=column v (w i)) (fun _ _ => unitCap _ _) a
    exact ⟨b,unitPos c,d⟩
  refine ⟨⟨fun i hi => (pick i hi).1,?_⟩,fun i hi => (pick i hi).2.1⟩
  intro i hi j hj e
  have a := (pick i hi).2
  have b := (pick j hj).2
  rw [e] at a
  have c := a.1.symm.trans b.1
  have t := a.2; rw [c,b.2] at t
  rcases Nat.lt_or_ge i j with lt | ge
  · have p : 0<column w (w j) i := by unfold column; rw [c,atSame]; exact Nat.succ_pos _
    exact False.elim (Nat.ne_of_lt (prefixLt lt p) t.symm)
  rcases Nat.eq_or_lt_of_le ge with eq | lt
  · exact eq.symm
  exact False.elim (Nat.ne_of_lt (prefixLt lt (v:=column w (w j)) (Nat.le_of_eq (atSame _).symm)) t)

def rename (g : Table) (v : Vec) : Table := ⟨g.x,fun i => g.z (v i)⟩

theorem renamed {g : Table} (p : Net g) {v : Vec} (h : Inj 7 7 v) : Net (rename g v) := by
  refine ⟨p.bit,fun i hi => p.ebit _ (h.into i hi),?_,p.row,p.simple,p.degree,
    fun r x hx i hi => p.cross r x hx _ (h.into i hi),?_⟩
  · intro l hl
    have e : marks (rename g v) l = marks g l := changeIndex h (fun i => g.z i l)
    rw [e]; exact p.four l hl
  intro i hi j hj ne
  exact p.clique _ (h.into i hi) _ (h.into j hj) (fun eq => ne (h.uniq i hi j hj eq))

/-- Counts alone suffice to transport the exterior to a named word. -/
theorem equalHist {n : Nat} {v w : Vec} (hv : ∀ i, i<7 → v i<n) (hw : ∀ i, i<7 → w i<n)
    (h : ∀ i, i<n → freq v i = freq w i) : ∀ i, freq v i = freq w i := by
  intro i
  rcases Nat.lt_or_ge i n with lt | ge
  · exact h i lt
  apply congrTotal
  intro j hj; unfold column
  rw [atOther (Nat.ne_of_lt (Nat.lt_of_lt_of_le (hv j hj) ge)),atOther (Nat.ne_of_lt (Nat.lt_of_lt_of_le (hw j hj) ge))]

end GridProof
end

/-! ## Patterns -/

section
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 3000000
namespace GridProof
open PackingBound Row

def t0 : Seven := ⟨5,4,4,3,2,2,1⟩
def t1 : Seven := ⟨6,4,4,3,2,1,1⟩
def t2 : Seven := ⟨6,5,4,2,2,1,1⟩
def t3 : Seven := ⟨6,5,4,3,2,1,0⟩
def t4 : Seven := ⟨7,4,4,2,2,1,1⟩
def q0 : Seven := ⟨0,1,2,3,3,4,5⟩
def q1 : Seven := ⟨0,1,2,2,3,4,6⟩
def q2 : Seven := ⟨0,1,1,2,3,5,6⟩
def q3 : Seven := ⟨0,1,1,2,2,6,6⟩
def q4 : Seven := ⟨0,1,1,3,3,5,5⟩
def q5 : Seven := ⟨0,2,2,3,3,4,4⟩

/-- A catalogue is used only when the exact eight frequency checks have succeeded. -/
def Same (v : Vec) (w : Seven) := ∀ i, freq v i = freq w.get i

def small (w : Seven) (n : Nat) := w.i0 < n ∧ w.i1 < n ∧ w.i2 < n ∧ w.i3 < n ∧ w.i4 < n ∧ w.i5 < n ∧ w.i6 < n

theorem smallGet {w : Seven} {n : Nat} (h : small w n) : ∀ i, i<7 → w.get i<n := by
  obtain ⟨a,b,c,d,e,f,g⟩ := h
  exact fun _ hi => sevenCases (P:=fun i => w.get i<n) hi a b c d e f g

theorem eight {P : Nat → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) (e : P 4) (f : P 5) (g : P 6) (h : P 7) :
    ∀ i, i<8 → P i := by
  intro i hi
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he | lt
  · subst i; exact h
  exact sevenCases lt a b c d e f g

/-- Linear frequency accounting; all other counts are fixed once the four
    multiple-membership atoms are known. -/
structure TEq (v : Vec) : Prop where
  a : freq v 7 + freq v 6 + freq v 5 + freq v 4 = 3
  b : freq v 7 + freq v 6 + freq v 3 + freq v 2 = 3
  c : freq v 7 + freq v 5 + freq v 3 + freq v 1 = 3
  all : freq v 7 + freq v 6 + freq v 5 + freq v 4 + freq v 3 + freq v 2 + freq v 1 + freq v 0 = 7

theorem triIdentify {v : Vec} (h : TEq v) (b : ∀ i, i<7 → v i<8) (w : Seven)
    (s : small w 8) (k : TEq w.get) (x : freq v 7 = freq w.get 7) (y : freq v 6 = freq w.get 6)
    (z : freq v 5 = freq w.get 5) (t : freq v 3 = freq w.get 3) : Same v w := by
  have a := h.a.trans k.a.symm
  have d := h.b.trans k.b.symm
  have e := h.c.trans k.c.symm
  rw [x,y,z] at a
  rw [x,y,t] at d
  rw [x,z,t] at e
  have f := h.all.trans k.all.symm
  rw [x,y,z,t,eqCancelL a,eqCancelL d,eqCancelL e] at f
  exact equalHist b (smallGet s) (eight (P:=fun i => freq v i = freq w.get i)
    (eqCancelL f) (eqCancelL e) (eqCancelL d) t (eqCancelL a) z y x)

theorem triExcess {v : Vec} (h : TEq v)
    (x : freq v 7 = 0) (y : freq v 6 + freq v 5 + freq v 3 < 2) : False := by
  have k := h.all
  have b := h.b; have c := h.c
  rw [h.a] at k
  rw [x,Nat.zero_add] at b c
  have u := Nat.le_trans (Nat.le_add_right _ (freq v 0)) (Nat.le_of_eq k)
  have d := Nat.add_le_add u y
  change (_ + _ + _ + _) + (_ + _ + _ + 1) ≤ 7 + 2 at d
  have e : (3 + freq v 3 + freq v 2 + freq v 1) + (freq v 6 + freq v 5 + freq v 3 + 1) = 10 := by
    rw [← Nat.add_assoc, Nat.add_assoc (3 + freq v 3 + freq v 2), Nat.add_comm (freq v 1),
        Nat.add_assoc (freq v 6), Nat.add_assoc (freq v 6), c,
        ← Nat.add_assoc, Nat.add_assoc 3 (freq v 3), Nat.add_assoc 3 (freq v 3 + freq v 2),
        Nat.add_comm (freq v 3 + _), ← Nat.add_assoc (freq v 6), b]
  rw [e] at d
  exact Nat.lt_irrefl 9 d

/-- Five intersection types with the rows kept in their original order. -/
theorem tCases {v : Vec} (h : TEq v) (b : ∀ i, i<7 → v i<8)
    (ab : freq v 7 + freq v 6 ≤ 1) (ac : freq v 7 + freq v 5 ≤ 1) (bc : freq v 7 + freq v 3 ≤ 1) :
    Same v t0 ∨ Same v t1 ∨ Same v t2 ∨ Same v t3 ∨ Same v t4 := by
  rcases leOne (Nat.le_trans (Nat.le_add_right _ _) ab) with x|x
  · rw [x,Nat.zero_add] at ab ac bc
    rcases leOne ab with y|y <;> rcases leOne ac with z|z <;> rcases leOne bc with t|t
    · exact False.elim (triExcess h x (by rw [y,z,t]; decide))
    · exact False.elim (triExcess h x (by rw [y,z,t]; decide))
    · exact False.elim (triExcess h x (by rw [y,z,t]; decide))
    · exact Or.inl (triIdentify h b t0 (by unfold small; decide) ⟨rfl,rfl,rfl,rfl⟩ x y z t)
    · exact False.elim (triExcess h x (by rw [y,z,t]; decide))
    · exact Or.inr (Or.inl (triIdentify h b t1 (by unfold small; decide) ⟨rfl,rfl,rfl,rfl⟩ x y z t))
    · exact Or.inr (Or.inr (Or.inl (triIdentify h b t2 (by unfold small; decide) ⟨rfl,rfl,rfl,rfl⟩ x y z t)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (triIdentify h b t3 (by unfold small; decide) ⟨rfl,rfl,rfl,rfl⟩ x y z t))))
  rw [x] at ab ac bc
  have z : ∀ i, 1+i ≤ 1 → i=0 := fun _ hi => Nat.eq_zero_of_le_zero (cancelL (b:=0) hi)
  exact Or.inr (Or.inr (Or.inr (Or.inr (triIdentify h b t4 (by unfold small; decide)
    ⟨rfl,rfl,rfl,rfl⟩ x (z _ ab) (z _ ac) (z _ bc)))))

structure QEq (v : Vec) : Prop where
  start : freq v 0 = 1
  a : freq v 4 + freq v 1 = 2
  b : freq v 5 + freq v 2 = 2
  c : freq v 6 + freq v 3 = 2
  outside : freq v 4 + freq v 5 + freq v 6 = 2

theorem quadIdentify {v : Vec} (h : QEq v) (b : ∀ i, i<7 → v i<7) (w : Seven)
    (s : small w 7) (k : QEq w.get) (x : freq v 4 = freq w.get 4) (y : freq v 5 = freq w.get 5)
    (z : freq v 6 = freq w.get 6) : Same v w := by
  have a := h.a.trans k.a.symm
  have d := h.b.trans k.b.symm
  have e := h.c.trans k.c.symm
  rw [x] at a; rw [y] at d; rw [z] at e
  exact equalHist b (smallGet s) (fun _ hi => sevenCases (P:=fun i => freq v i = freq w.get i)
    hi (h.start.trans k.start.symm) (eqCancelL a) (eqCancelL d) (eqCancelL e) x y z)

theorem sum1 {x y : Nat} (h : x+y=1) : (x=0 ∧ y=1) ∨ (x=1 ∧ y=0) := by
  rcases leOne (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h)) with e|e
  · rw [e,Nat.zero_add] at h; exact Or.inl ⟨e,h⟩
  · rw [e] at h; exact Or.inr ⟨e,eqCancelL (b:=0) h⟩

theorem sum2 {x y : Nat} (h : x+y=2) : (x=0 ∧ y=2) ∨ (x=1 ∧ y=1) ∨ (x=2 ∧ y=0) := by
  cases x with
  | zero => rw [Nat.zero_add] at h; exact Or.inl ⟨rfl,h⟩
  | succ n =>
    rw [Nat.succ_add] at h
    rcases sum1 (Nat.succ.inj h) with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inr (Or.inl ⟨congrArg Nat.succ a,b⟩)
    exact Or.inr (Or.inr ⟨congrArg Nat.succ a,b⟩)

theorem sum0 {x y : Nat} (h : x+y=0) : x=0 ∧ y=0 :=
  ⟨Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h)),
   Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq h))⟩

/-- Pivot is slot zero. Within each side of the quartet sort by missing row. -/
theorem qCases {v : Vec} (h : QEq v) (b : ∀ i, i<7 → v i<7) :
    Same v q0 ∨ Same v q1 ∨ Same v q2 ∨ Same v q3 ∨ Same v q4 ∨ Same v q5 := by
  rcases sum2 h.outside with ⟨u,z⟩|⟨u,z⟩|⟨u,z⟩
  · obtain ⟨x,y⟩ := sum0 u
    exact .inr (.inr (.inr (.inl (quadIdentify h b q3 (by unfold small; decide) ⟨rfl,rfl,rfl,rfl,rfl⟩ x y z))))
  · rcases sum1 u with ⟨x,y⟩|⟨x,y⟩
    · exact .inr (.inr (.inl (quadIdentify h b q2 (by unfold small; decide) ⟨rfl,rfl,rfl,rfl,rfl⟩ x y z)))
    exact .inr (.inl (quadIdentify h b q1 (by unfold small; decide) ⟨rfl,rfl,rfl,rfl,rfl⟩ x y z))
  rcases sum2 u with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
  · exact .inr (.inr (.inr (.inr (.inl (quadIdentify h b q4 (by unfold small; decide) ⟨rfl,rfl,rfl,rfl,rfl⟩ x y z)))))
  · exact .inl (quadIdentify h b q0 (by unfold small; decide) ⟨rfl,rfl,rfl,rfl,rfl⟩ x y z)
  exact .inr (.inr (.inr (.inr (.inr (quadIdentify h b q5 (by unfold small; decide) ⟨rfl,rfl,rfl,rfl,rfl⟩ x y z)))))

end GridProof
end

/-! ## Triples -/

section
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 4000000
namespace GridProof
open PackingBound Row

structure Quartet (g : Table) (l : Nat) : Prop where
  bound : l<31
  a : miss g A l=1
  b : miss g B l=1
  c : miss g C l=1

def Triples (g : Table) := ∀ r, miss g r (face g r) = 0

theorem fork {g : Table} (p : Net g) : (∃ l, Quartet g l) ∨ Triples g := by
  rcases leOne (show miss g A (face g A) ≤ 1 from unitCap _ _) with a|a
  · rcases leOne (show miss g B (face g B) ≤ 1 from unitCap _ _) with b|b
    · rcases leOne (show miss g C (face g C) ≤ 1 from unitCap _ _) with c|c
      · exact .inr (by intro r; cases r; exact a; exact b; exact c)
      exact .inl ⟨_,(faceOk p C).1,(faceOk p C).2.1,(faceOk p C).2.2,c⟩
    exact .inl ⟨_,(faceOk p B).1,(faceOk p B).2.2,b,(faceOk p B).2.1⟩
  exact .inl ⟨_,(faceOk p A).1,a,(faceOk p A).2.1,(faceOk p A).2.2⟩

theorem overlap {g : Table} (p : Net g) {l k : Nat} (hl : l<31) (hk : k<31) (diff : l≠k) :
    total 7 (fun i => g.z i l * g.z i k) ≤ 1 := by
  apply oneNZ (fun i hi => Nat.mul_le_mul (p.ebit i hi _ hl) (p.ebit i hi _ hk))
  intro i hi a j hj b
  by_cases e : i=j
  · exact e
  have s := posProd a; have t := posProd b
  exact False.elim (diff (uniqueEntry hl hk (Nat.le_of_eq (p.clique i hi j hj e))
    (Nat.mul_pos s.1 t.1) (Nat.mul_pos s.2 t.2)))

def code (a b c : Nat) := 4*a+2*b+c
def triKey (g : Table) (i : Nat) := code (g.z i (face g A)) (g.z i (face g B)) (g.z i (face g C))

def readA (k : Nat) := unitAt k 7 + unitAt k 6 + unitAt k 5 + unitAt k 4
def readB (k : Nat) := unitAt k 7 + unitAt k 6 + unitAt k 3 + unitAt k 2
def readC (k : Nat) := unitAt k 7 + unitAt k 5 + unitAt k 3 + unitAt k 1

structure Truth (k a b c : Nat) : Prop where
  cap : k<8
  x : readA k = a
  y : readB k = b
  z : readC k = c
  ab : unitAt k 7 + unitAt k 6 = a*b
  ac : unitAt k 7 + unitAt k 5 = a*c
  bc : unitAt k 7 + unitAt k 3 = b*c
  all : readA k + unitAt k 3 + unitAt k 2 + unitAt k 1 + unitAt k 0 = 1

theorem bits3 {a b c : Nat} (p : a≤1) (q : b≤1) (r : c≤1) : Truth (code a b c) a b c := by
  rcases leOne p with x|x <;> rcases leOne q with y|y <;> rcases leOne r with z|z <;>
    rw [x,y,z] <;> exact ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def ta (w : Seven) : Tile := ⟨0,1,1,tab (fun i => readA (w.get i))⟩
def tb (w : Seven) : Tile := ⟨1,0,1,tab (fun i => readB (w.get i))⟩
def tc (w : Seven) : Tile := ⟨1,1,0,tab (fun i => readC (w.get i))⟩

def DenyT (w : Seven) := ∀ {g : Table}, Net g → Tops g (ta w) (tb w) (tc w) → False

variable {g : Table} (p : Net g) (t : Triples g)
include p

theorem triBit (i : Nat) (hi : i<7) : Truth (triKey g i)
    (g.z i (face g A)) (g.z i (face g B)) (g.z i (face g C)) :=
  bits3 (p.ebit i hi _ (faceOk p A).1) (p.ebit i hi _ (faceOk p B).1) (p.ebit i hi _ (faceOk p C).1)

include t

theorem three (r : Row) : marks g (face g r) = 3 := by
  have h := markCount p (faceOk p r).1
  rw [cycleAdd (fun i => miss g i (face g r)) r,t r,(faceOk p r).2.1,(faceOk p r).2.2] at h
  exact h

theorem triEq : TEq (triKey g) := by
  constructor
  · have e := congrTotal (fun i hi => (triBit p i hi).x)
    unfold readA at e; rw [addTotal,addTotal,addTotal] at e
    exact e.trans (three p t A)
  · have e := congrTotal (fun i hi => (triBit p i hi).y)
    unfold readB at e; rw [addTotal,addTotal,addTotal] at e
    exact e.trans (three p t B)
  · have e := congrTotal (fun i hi => (triBit p i hi).z)
    unfold readC at e; rw [addTotal,addTotal,addTotal] at e
    exact e.trans (three p t C)
  · have e := congrTotal (fun i hi => (triBit p i hi).all)
    unfold readA at e; rw [addTotal,addTotal,addTotal,addTotal,addTotal,addTotal,addTotal,flat] at e
    exact e

theorem triShapes : Same (triKey g) t0 ∨ Same (triKey g) t1 ∨ Same (triKey g) t2 ∨
    Same (triKey g) t3 ∨ Same (triKey g) t4 := by
  apply tCases (triEq p t) (fun i hi => (triBit p i hi).cap)
  · have e := congrTotal (fun i hi => (triBit p i hi).ab)
    rw [addTotal] at e
    refine Nat.le_trans (Nat.le_of_eq e) (overlap p (faceOk p A).1 (faceOk p B).1 ?_)
    intro u; have a := t A; rw [u] at a
    exact Nat.ne_of_lt (Nat.succ_pos _) (a.symm.trans (faceOk p B).2.2)
  · have e := congrTotal (fun i hi => (triBit p i hi).ac)
    rw [addTotal] at e
    refine Nat.le_trans (Nat.le_of_eq e) (overlap p (faceOk p A).1 (faceOk p C).1 ?_)
    intro u; have a := t A; rw [u] at a
    exact Nat.ne_of_lt (Nat.succ_pos _) (a.symm.trans (faceOk p C).2.1)
  · have e := congrTotal (fun i hi => (triBit p i hi).bc)
    rw [addTotal] at e
    refine Nat.le_trans (Nat.le_of_eq e) (overlap p (faceOk p B).1 (faceOk p C).1 ?_)
    intro u; have a := t B; rw [u] at a
    exact Nat.ne_of_lt (Nat.succ_pos _) (a.symm.trans (faceOk p C).2.2)

theorem refuteT {w : Seven} (s : Same (triKey g) w) (d : DenyT w) : False := by
  obtain ⟨h,e⟩ := arranged s
  let v := arrange (triKey g) w.get
  have r : ∀ i, i<7 → Truth (w.get i) (g.z (v i) (face g A)) (g.z (v i) (face g B)) (g.z (v i) (face g C)) := by
    intro i hi; rw [← e i hi]; exact triBit p _ (h.into i hi)
  apply d (renamed p h)
  constructor
  · have a : tab (fun i => g.z (v i) (face g A)) = (ta w).z := by
      apply tabEq; intro i hi; exact (r i hi).x.symm.trans (tabGet (fun j => readA (w.get j)) hi).symm
    exact congrArg (fun z => Tile.mk (miss g A (face g A)) (miss g B (face g A)) (miss g C (face g A)) z) a |>.trans
      (by rw [t A,show miss g B _ = 1 from (faceOk p A).2.1,show miss g C _ = 1 from (faceOk p A).2.2]; rfl)
  · have a : tab (fun i => g.z (v i) (face g B)) = (tb w).z := by
      apply tabEq; intro i hi; exact (r i hi).y.symm.trans (tabGet (fun j => readB (w.get j)) hi).symm
    exact congrArg (fun z => Tile.mk (miss g A (face g B)) (miss g B (face g B)) (miss g C (face g B)) z) a |>.trans
      (by rw [t B,show miss g A _ = 1 from (faceOk p B).2.2,show miss g C _ = 1 from (faceOk p B).2.1]; rfl)
  · have a : tab (fun i => g.z (v i) (face g C)) = (tc w).z := by
      apply tabEq; intro i hi; exact (r i hi).z.symm.trans (tabGet (fun j => readC (w.get j)) hi).symm
    exact congrArg (fun z => Tile.mk (miss g A (face g C)) (miss g B (face g C)) (miss g C (face g C)) z) a |>.trans
      (by rw [t C,show miss g A _ = 1 from (faceOk p C).2.1,show miss g B _ = 1 from (faceOk p C).2.2]; rfl)

theorem fiveTriples (a : DenyT t0) (b : DenyT t1) (c : DenyT t2) (d : DenyT t3) (e : DenyT t4) : False := by
  rcases triShapes p t with s|s|s|s|s
  · exact refuteT p t s a
  · exact refuteT p t s b
  · exact refuteT p t s c
  · exact refuteT p t s d
  exact refuteT p t s e

end GridProof
end

/-! ## Quad -/

section
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 3500000
namespace GridProof
open PackingBound Row

theorem twoNZ {v : Vec} (cap : ∀ i, i<7 → v i≤1)
    (cl : ∀ i, i<7 → 0<v i → ∀ j, j<7 → 0<v j → ∀ k, k<7 → 0<v k →
       i≠j → i≠k → j≠k → False) : total 7 v ≤ 2 := by
  rcases Nat.lt_or_ge 2 (total 7 v) with h|h
  · have a := nthOk cap (k:=0) (Nat.lt_trans (by decide) h)
    have b := nthOk cap (k:=1) (Nat.lt_trans (by decide) h)
    have c := nthOk cap h
    have d : ∀ i j, i≠j → total (nth v i) v = i → total (nth v j) v = j → nth v i ≠ nth v j := by
      intro i j ne x y z; rw [z,y] at x; exact ne x.symm
    exact False.elim (cl _ a.1 a.2.1 _ b.1 b.2.1 _ c.1 c.2.1 (d 0 1 (by decide) a.2.2 b.2.2)
      (d 0 2 (by decide) a.2.2 c.2.2) (d 1 2 (by decide) b.2.2 c.2.2))
  exact h

def tone (g : Table) (w i : Nat) : Row :=
  if miss g A (joint g w i) = 1 then A else if miss g B (joint g w i) = 1 then B else C

def rank : Row → Nat | A => 1 | B => 2 | C => 3
def atom (b : Nat) (r : Row) := if b=1 then rank r else rank r + 3
def decode : Nat → Row | 1 | 4 => A | 2 | 5 => B | _ => C
def quadKey (g : Table) (l w i : Nat) := if i=w then 0 else atom (g.z i l) (tone g w i)
def inner (k : Nat) := unitAt k 1 + unitAt k 2 + unitAt k 3
def outer (k : Nat) := unitAt k 4 + unitAt k 5 + unitAt k 6

def countCol (k : Nat) (r : Row) := unitAt k (rank r + 3) + unitAt k (rank r)

theorem atomInfo {b : Nat} (hb : b≤1) (r : Row) :
    atom b r < 7 ∧ unitAt (atom b r) 0 = 0 ∧ decode (atom b r) = r ∧
    inner (atom b r) = b ∧ inner (atom b r) + outer (atom b r) = 1 ∧
    countCol (atom b r) A + countCol (atom b r) B + countCol (atom b r) C = 1 := by
  rcases leOne hb with e|e <;> rw [e] <;> cases r <;> exact ⟨by decide,rfl,rfl,rfl,rfl,rfl⟩

theorem atomCount {b : Nat} (hb : b≤1) (r s : Row) : countCol (atom b r) s ≤ 1 ∧
    (0 < countCol (atom b r) s → r=s) := by
  rcases leOne hb with e|e <;> rw [e] <;> cases r <;> cases s <;> constructor
  all_goals first | exact Nat.le_refl _ | exact Nat.zero_le _ | exact fun _ => rfl | exact fun h => False.elim (Nat.not_lt_zero _ h)

structure Pivot (g : Table) (l w : Nat) : Prop extends Quartet g l where
  small : w<7
  off : g.z w l=0

def quadTile (u : Seven) : Tile := ⟨1,1,1,tab (fun i => inner (u.get i))⟩
def DenyQ (u : Seven) := ∀ {g : Table}, Net g → Tops g (quadTile u) (quadTile u) (quadTile u) →
  (∀ i, 0<i → i<7 → Hit g (pair (decode (u.get i)) 0 i)) → False

variable {g : Table} {l w : Nat} (p : Net g) (t : Pivot g l w)
include p

theorem pickPivot (q : Quartet g l) : ∃ u, Pivot g l u := by
  have m := markCount p q.bound
  rw [q.a,q.b,q.c] at m
  have a := congrTotal (fun i hi => comp (p.ebit i hi l q.bound))
  rw [addTotal,flat] at a
  change marks g l + _ = _ at a
  rw [m] at a
  have b := eqCancelL (b:=3) a
  obtain ⟨i,hi,e⟩ := sumPositive (Nat.lt_of_lt_of_eq (Nat.succ_pos 2) b.symm)
  exact ⟨i,q,hi,unitPos e⟩

theorem uniqueQ (q : Quartet g l) : ∀ r, face g r = l := by
  intro r; cases r
  · exact (faceUnique p A q.bound q.b q.c).symm
  · exact (faceUnique p B q.bound q.c q.a).symm
  exact (faceUnique p C q.bound q.a q.b).symm

include t

theorem spoke {i : Nat} (hi : i<7) (ne : i≠w) :
    snap g (joint g w i) = pair (tone g w i) w i := by
  obtain ⟨hl,a,b⟩ := jointOk p t.small hi (Ne.symm ne)
  have h : ∀ r, joint g w i ≠ face g r := by
    intro r e; rw [uniqueQ p t.toQuartet r] at e; rw [e,t.off] at a
    exact Nat.ne_of_lt (Nat.succ_pos _) a
  rcases onlyOne p hl t.small hi (Ne.symm ne) a b h with e|e|e
  · have x := congrArg Tile.a e
    change miss g A _ = 1 at x
    unfold tone; rw [ite_eq_left x]; exact e
  · have x := congrArg Tile.a e; have y := congrArg Tile.b e
    change miss g A _ = 0 at x; change miss g B _ = 1 at y
    unfold tone; rw [x,ite_eq_left y]; exact e
  have x := congrArg Tile.a e; have y := congrArg Tile.b e
  change miss g A _ = 0 at x; change miss g B _ = 0 at y
  unfold tone; rw [x,y]; exact e

theorem spokeNe {i j : Nat} (hi : i<7) (hj : j<7) (u : i≠w) (v : j≠w) (n : i≠j) :
    joint g w i ≠ joint g w j := by
  intro e
  have m := spoke p t hi u
  rw [e] at m
  have a := (jointOk p t.small hj (Ne.symm v)).2.2
  rw [← zSnap g _ hj,m] at a
  have z : (pair (tone g w i) w i).z = duo w i := by cases tone g w i <;> rfl
  rw [z,duo,tabGet _ hj,atOther v,atOther (Ne.symm n)] at a
  exact Nat.ne_of_lt (Nat.succ_pos _) a

theorem quota (r : Row) : total 7 (fun i => countCol (quadKey g l w i) r) ≤ 2 := by
  have cap : ∀ i, i<7 → countCol (quadKey g l w i) r ≤ 1 ∧
      (0 < countCol (quadKey g l w i) r → i≠w ∧ tone g w i = r) := by
    intro i hi; unfold quadKey
    by_cases eq : i=w
    · rw [ite_eq_left eq]; cases r <;> exact ⟨Nat.zero_le _,fun k => False.elim (Nat.not_lt_zero _ k)⟩
    rw [ite_eq_right eq]
    have a := atomCount (p.ebit i hi _ t.bound) (tone g w i) r
    exact ⟨a.1,fun u => ⟨eq,a.2 u⟩⟩
  have yes : ∀ i, i<7 → 0 < countCol (quadKey g l w i) r → 0 < g.z w (joint g w i) * miss g r (joint g w i) := by
    intro i hi a
    obtain ⟨u,v⟩ := (cap i hi).2 a
    refine twoPos (jointOk p t.small hi (Ne.symm u)).2.1 ?_
    rw [← mSnap,spoke p t hi u,v]; cases r <;> rfl
  apply twoNZ (fun i hi => (cap i hi).1)
  intro i hi a j hj b k hk c ab ac bc
  have x := ((cap i hi).2 a).1
  have y := ((cap j hj).2 b).1
  have z := ((cap k hk).2 c).1
  exact atMostTwo (Nat.le_of_eq (markQuota p r t.small)) (jointOk p t.small hi (Ne.symm x)).1
    (jointOk p t.small hj (Ne.symm y)).1 (jointOk p t.small hk (Ne.symm z)).1
    (yes i hi a) (yes j hj b) (yes k hk c) (spokeNe p t hi hj x y ab)
    (spokeNe p t hi hk x z ac) (spokeNe p t hj hk y z bc)

theorem quadInfo (i : Nat) (hi : i<7) :
    let k := quadKey g l w i
    k < 7 ∧ unitAt k 0 = unitAt w i ∧ inner k = g.z i l ∧
    inner k + outer k + unitAt w i = 1 ∧
    countCol k A + countCol k B + countCol k C + unitAt w i = 1 := by
  unfold quadKey
  by_cases e : i=w
  · subst i; rw [ite_eq_left rfl,atSame,t.off]
    exact ⟨by decide,rfl,rfl,rfl,rfl⟩
  rw [ite_eq_right e,atOther (Ne.symm e)]
  obtain ⟨a,b,_,d,x,y⟩ := atomInfo (p.ebit i hi _ t.bound) (tone g w i)
  exact ⟨a,b,d,x,y⟩

theorem quadEq : QEq (quadKey g l w) := by
  have a := congrTotal (fun i hi => (quadInfo p t i hi).2.1)
  have b := congrTotal (fun i hi => (quadInfo p t i hi).2.2.1)
  have c := congrTotal (fun i hi => (quadInfo p t i hi).2.2.2.1)
  have d := congrTotal (fun i hi => (quadInfo p t i hi).2.2.2.2)
  rw [totalUnit t.small] at a
  have m := markCount p t.bound
  rw [t.a,t.b,t.c] at m
  rw [addTotal,addTotal,totalUnit t.small,flat,b] at c
  change marks g l + _ + 1 = _ at c
  rw [m] at c
  have out := eqCancelL (b:=2) (Nat.succ.inj c)
  unfold outer at out; rw [addTotal,addTotal] at out
  rw [addTotal,addTotal,addTotal,totalUnit t.small,flat] at d
  have u := Nat.add_le_add (quota p t A) (quota p t B)
  have ab := leftTight u (quota p t C) (Nat.succ.inj d)
  have x := leftTight (quota p t A) (quota p t B) ab
  have y := rightTight (quota p t A) (quota p t B) ab
  have z := rightTight u (quota p t C) (Nat.succ.inj d)
  unfold countCol at x y z; rw [addTotal] at x y z
  exact ⟨a,x,y,z,out⟩

theorem refuteQ {u : Seven} (s : Same (quadKey g l w) u) (zero : u.get 0 = 0) (d : DenyQ u) : False := by
  obtain ⟨h,e⟩ := arranged s
  let v := arrange (quadKey g l w) u.get
  have at0 : v 0 = w := by
    have k := (quadInfo p t _ (h.into 0 (by decide))).2.1
    rw [e 0 (by decide),zero,atSame] at k
    exact (unitPos (Nat.le_of_eq k)).symm
  have cv : tab (fun i => g.z (v i) l) = (quadTile u).z := by
    apply tabEq; intro i hi
    have a := (quadInfo p t _ (h.into i hi)).2.2.1
    rw [e i hi] at a
    exact a.symm.trans (tabGet (fun j => inner (u.get j)) hi).symm
  have f : ∀ r, big (rename g v) r = quadTile u := by
    intro r
    change Tile.mk (miss g A (face g r)) (miss g B (face g r)) (miss g C (face g r))
      (tab fun i => g.z (v i) (face g r)) = _
    rw [uniqueQ p t.toQuartet r,t.a,t.b,t.c,cv]; rfl
  apply d (renamed p h) ⟨f A,f B,f C⟩
  intro i hi lt
  have ne : v i ≠ w := by
    intro u; exact Nat.ne_of_gt hi (h.uniq i lt 0 (by decide) (u.trans at0.symm))
  have x := e i lt
  change quadKey g l w (v i) = _ at x
  unfold quadKey at x; rw [ite_eq_right ne] at x
  have rr := (atomInfo (p.ebit _ (h.into i lt) _ t.bound) (tone g w (v i))).2.2.1
  rw [x] at rr
  have pt : Pivot (rename g v) l 0 := ⟨⟨t.bound,t.a,t.b,t.c⟩,by decide,by change g.z (v 0) l=0; rw [at0,t.off]⟩
  have r : tone (rename g v) 0 i = decode (u.get i) := by
    change tone g (v 0) (v i) = _; rw [at0]; exact rr.symm
  rw [← r]
  exact ⟨_,(jointOk (renamed p h) pt.small lt (Nat.ne_of_lt hi)).1,spoke (renamed p h) pt lt (Nat.ne_of_gt hi)⟩

omit t in
theorem sixQuartets (q : Quartet g l) (a : DenyQ q0) (b : DenyQ q1) (c : DenyQ q2)
    (d : DenyQ q3) (e : DenyQ q4) (f : DenyQ q5) : False := by
  obtain ⟨i,h⟩ := pickPivot p q
  rcases qCases (quadEq p h) (fun j hj => (quadInfo p h j hj).1) with s|s|s|s|s|s
  · exact refuteQ p h s rfl a
  · exact refuteQ p h s rfl b
  · exact refuteQ p h s rfl c
  · exact refuteQ p h s rfl d
  · exact refuteQ p h s rfl e
  exact refuteQ p h s rfl f

end GridProof
end

/-! ## Hands -/

section
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 3000000
namespace GridProof
open PackingBound Row

deriving instance DecidableEq for Row
deriving instance DecidableEq for Seven
deriving instance DecidableEq for Tile

theorem peel {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | cases h

theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by rw [ha,hb]; rfl

theorem pass {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a <;> cases b <;> first | exact .inl rfl | exact .inr rfl | cases h

theorem same {i j : Nat} (h : (i == j) = true) : i=j := of_decide_eq_true h

theorem yes {i j : Nat} (h : i=j) : (i == j) = true := decide_eq_true h

theorem no {i j : Nat} (h : i≠j) : (i != j) = true := by
  change (!(i == j)) = true
  cases e : i == j
  · rfl
  exact False.elim (h (same e))

theorem differ {i j : Nat} (h : (i != j) = true) : i≠j := by
  intro e; change (!(i == j)) = true at h; rw [yes e] at h; cases h

structure Five (α : Type) where
  a : α
  b : α
  c : α
  d : α
  e : α

def Five.get {α : Type} (w : Five α) : Nat → α
  | 0 => w.a | 1 => w.b | 2 => w.c | 3 => w.d | _ => w.e

theorem fiveCases {P : Nat → Prop} {i : Nat} (h : i<5) (a : P 0) (b : P 1) (c : P 2) (d : P 3) (e : P 4) : P i := by
  cases i with | zero => exact a | succ i =>
  cases i with | zero => exact b | succ i =>
  cases i with | zero => exact c | succ i =>
  cases i with | zero => exact d | succ i =>
  cases i with | zero => exact e | succ i =>
  exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))))) h)

def every (f : Nat → Bool) := f 0 && (f 1 && (f 2 && (f 3 && f 4)))

theorem take5 {f : Nat → Bool} (e : every f = true) {i : Nat} (h : i<5) : f i = true := by
  obtain ⟨a,u⟩ := peel e
  obtain ⟨b,v⟩ := peel u
  obtain ⟨c,w⟩ := peel v
  obtain ⟨d,z⟩ := peel w
  exact fiveCases (P:=fun j => f j = true) h a b c d z

abbrev Hand := Five Tile
abbrev Perm := Five Nat

def loc (g : Table) (t : Tile) (i : Nat) := if snap g i = t then 1 else 0
def line (g : Table) (t : Tile) := last 31 (loc g t)

theorem atLine {g : Table} {t : Tile} (h : Hit g t) : line g t < 31 ∧ snap g (line g t) = t := by
  obtain ⟨i,hi,e⟩ := h
  have a : 0 < loc g t i := by unfold loc; rw [ite_eq_left e]; exact Nat.succ_pos _
  have b := foundOf hi a
  refine ⟨b.1,?_⟩
  by_cases u : snap g (line g t) = t
  · exact u
  have k : 0 < loc g t (line g t) := b.2
  unfold loc at k; rw [ite_eq_right u] at k
  exact False.elim (Nat.not_lt_zero _ k)

def spot (g : Table) (r : Row) (t : Tile) := last 5 (fun x => g.x r x (line g t))

structure Card (g : Table) (r s : Row) (t : Tile) : Prop where
  hit : Hit g t
  has : t.m r = 0
  off : t.m s = 1

structure HandOK (g : Table) (r s : Row) (h : Hand) : Prop where
  card : ∀ i, i<5 → Card g r s (h.get i)
  diff : ∀ i, i<5 → ∀ j, j<5 → h.get i = h.get j → i=j

def checkHand (r s : Row) (h : Hand) := every fun i =>
  ((h.get i).m r == 0) && (((h.get i).m s == 1) &&
    every fun j => (i == j) || ((h.get i).sig != (h.get j).sig))

theorem hand {g : Table} (r s : Row) (h : Hand) (a : Hit g h.a) (b : Hit g h.b)
    (c : Hit g h.c) (d : Hit g h.d) (e : Hit g h.e) (ok : checkHand r s h = true) : HandOK g r s h := by
  constructor
  · intro i hi
    obtain ⟨x,y⟩ := peel (take5 ok hi)
    exact ⟨fiveCases (P:=fun j => Hit g (h.get j)) hi a b c d e,same x,same (peel y).1⟩
  intro i hi j hj eq
  rcases pass (take5 (peel (peel (take5 ok hi)).2).2 hj) with a|a
  · exact same a
  exact False.elim (differ a (congrArg Tile.sig eq))

def index (g : Table) (r : Row) (h : Hand) (i : Nat) := spot g r (h.get i)

variable {g : Table} {t u : Tile} {r s : Row} {h : Hand} (p : Net g)

theorem atM (a : Hit g t) (k : Row) : miss g k (line g t) = t.m k :=
  (mSnap g _ k).symm.trans (congrArg (fun q => q.m k) (atLine a).2)

theorem atZ (a : Hit g t) {z : Nat} (hz : z<7) : g.z z (line g t) = t.z.get z :=
  (zSnap g _ hz).symm.trans (congrArg (fun q => q.z.get z) (atLine a).2)

include p

theorem atSpot (a : Card g r s t) : spot g r t < 5 ∧ g.x r (spot g r t) (line g t) = 1 := by
  have e := occupied (rowCap p r (atLine a.hit).1) ((atM a.hit r).trans a.has)
  have b := found (Nat.le_of_eq e.symm)
  exact ⟨b.1,pos1 (p.bit _ _ b.1 _ (atLine a.hit).1) b.2⟩

theorem bij (a : HandOK g r s h) (ne : r≠s) : Inj 5 5 (index g r h) := by
  refine ⟨fun i hi => (atSpot p (a.card i hi)).1,?_⟩
  intro i hi j hj e
  have x := a.card i hi; have y := a.card j hj
  have b := (atSpot p x).2
  change g.x r (index g r h i) (line g (h.get i)) = 1 at b
  rw [e] at b
  have f := onePair (Nat.le_of_eq (cellQuota p r s ne (atSpot p y).1)) (atLine x.hit).1 (atLine y.hit).1
    b ((atM x.hit s).trans x.off) (atSpot p y).2 ((atM y.hit s).trans y.off)
  apply a.diff i hi j hj
  exact (atLine x.hit).2.symm.trans ((congrArg (snap g) f).trans (atLine y.hit).2)

/-- Matching at a cell is permitted only for a repeated triple or disjoint exterior footprints. -/
def fits (a b : Tile) := (a.sig == b.sig) ||
  ((a.a*b.a + a.b*b.b + a.c*b.c == 0) &&
    (total 7 (fun i => a.z.get i * b.z.get i) == 0))

theorem fit {s' : Row} (a : Card g r s t) (b : Card g r s' u) (e : spot g r t=spot g r u) :
    fits t u = true := by
  unfold fits
  by_cases eq : t.sig = u.sig
  · rw [yes eq]; rfl
  have missing : ∀ j, t.m j * u.m j = 0 := by
    intro j
    by_cases h : r=j
    · subst j; rw [a.has,Nat.zero_mul]
    rcases Nat.eq_zero_or_pos (t.m j * u.m j) with z|z
    · exact z
    rw [← atM a.hit,← atM b.hit] at z
    have x := (atSpot p a).2; rw [e] at x
    have k := onePair (Nat.le_of_eq (cellQuota p r j h (atSpot p b).1)) (atLine a.hit).1 (atLine b.hit).1
      x (pos1 (unitCap _ _) (posProd z).1) (atSpot p b).2 (pos1 (unitCap _ _) (posProd z).2)
    exact False.elim (eq (congrArg Tile.sig ((atLine a.hit).2.symm.trans
      ((congrArg (snap g) k).trans (atLine b.hit).2))))
  have ma : t.a*u.a + t.b*u.b + t.c*u.c = 0 := by
    change t.m A*u.m A + t.m B*u.m B + t.m C*u.m C = _; rw [missing,missing,missing]
  have zero : ∀ i, i<7 → t.z.get i * u.z.get i = 0 := by
    intro i hi
    rcases Nat.eq_zero_or_pos (t.z.get i * u.z.get i) with z|z
    · exact z
    rw [← atZ a.hit hi,← atZ b.hit hi] at z
    have x := (atSpot p a).2; rw [e] at x
    have k := onePair (Nat.le_of_eq (p.cross r _ (atSpot p b).1 i hi)) (atLine a.hit).1 (atLine b.hit).1
      x (pos1 (p.ebit _ hi _ (atLine a.hit).1) (posProd z).1) (atSpot p b).2
      (pos1 (p.ebit _ hi _ (atLine b.hit).1) (posProd z).2)
    have w := (atLine a.hit).2.symm.trans ((congrArg (snap g) k).trans (atLine b.hit).2)
    exact False.elim (eq (congrArg Tile.sig w))
  rw [ma,congrTotal zero,sumZero,yes (Eq.refl 0)]
  cases t.sig == u.sig <;> rfl

end GridProof
end

/-! ## Match -/

section
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 2500000
namespace GridProof
open PackingBound Row

/-- Short-circuit universal branching over the five positions. -/
def choices (ok f : Nat → Bool) : Bool := every fun i => if ok i then f i else true

theorem follow {ok f : Nat → Bool} (h : choices ok f = true) {i : Nat} (hi : i<5) (good : ok i=true) : f i=true := by
  have e := take5 h hi
  rw [ite_eq_left good] at e; exact e

def equal5 (x y : Perm) := (x.a == y.a) && ((x.b == y.b) && ((x.c == y.c) && ((x.d == y.d) && (x.e == y.e))))

theorem same5 {x y : Perm} (h : equal5 x y = true) : x=y := by
  cases x; cases y
  obtain ⟨a,u⟩ := peel h; obtain ⟨b,v⟩ := peel u; obtain ⟨c,w⟩ := peel v; obtain ⟨d,e⟩ := peel w
  have t := same a; have j := same b; have k := same c; have l := same d; have m := same e
  cases t; cases j; cases k; cases l; cases m; rfl

/-- The list of at most two matchings contains every possibility. -/
def checkMatch (x y : Hand) (u v : Perm) : Bool :=
  let ok := fun i j => fits (x.get i) (y.get j)
  choices (ok 0) fun a =>
  choices (fun j => (a != j) && ok 1 j) fun b =>
  choices (fun j => (a != j) && ((b != j) && ok 2 j)) fun c =>
  choices (fun j => (a != j) && ((b != j) && ((c != j) && ok 3 j))) fun d =>
  choices (fun j => (a != j) && ((b != j) && ((c != j) && ((d != j) && ok 4 j)))) fun e =>
  equal5 ⟨a,b,c,d,e⟩ u || equal5 ⟨a,b,c,d,e⟩ v

structure Layout where
  x : Hand
  y : Hand
  w : Perm

def Layout.left (l : Layout) (i : Nat) := l.x.get i
def Layout.right (l : Layout) (i : Nat) := l.y.get (l.w.get i)

structure Tied (g : Table) (r : Row) (l : Layout) : Prop where
  left : HandOK g r (rot r) l.x
  right : HandOK g r (back r) l.y
  cap : ∀ i, i<5 → l.w.get i < 5
  tie : ∀ i, i<5 → spot g r (l.left i) = spot g r (l.right i)

variable {g : Table} {r : Row} {x y : Hand} {w u v : Perm} {l : Layout} (p : Net g)
include p

theorem obtainTie (a : HandOK g r (rot r) x) (b : HandOK g r (back r) y) :
    ∃ q : Perm, Tied g r ⟨x,y,q⟩ := by
  have all := fun i hi => onto (bij p b (bn r)) ((bij p a (rn r)).into i hi)
  obtain ⟨i,hi,ei⟩ := all 0 (by decide); obtain ⟨j,hj,ej⟩ := all 1 (by decide)
  obtain ⟨k,hk,ek⟩ := all 2 (by decide); obtain ⟨m,hm,em⟩ := all 3 (by decide)
  obtain ⟨n,hn,en⟩ := all 4 (by decide)
  let q : Perm := ⟨i,j,k,m,n⟩
  exact ⟨q,a,b,fun _ h => fiveCases (P:=fun s => q.get s < 5) h hi hj hk hm hn,
    fun _ h => fiveCases (P:=fun s => index g r x s = index g r y (q.get s)) h ei.symm ej.symm ek.symm em.symm en.symm⟩

theorem mateOk (h : Tied g r l) {i : Nat} (hi : i<5) : fits (l.left i) (l.right i) = true :=
  fit p (h.left.card i hi) (h.right.card _ (h.cap i hi)) (h.tie i hi)

theorem diffMate (h : Tied g r l) {i j : Nat} (hi : i<5) (hj : j<5) (d : i≠j) : (l.w.get i != l.w.get j)=true := by
  apply no; intro e
  apply d; apply (bij p h.left (rn r)).uniq i hi j hj
  exact (h.tie i hi).trans ((congrArg (index g r l.y) e).trans (h.tie j hj).symm)

theorem eitherMatch (h : Tied g r ⟨x,y,w⟩) (c : checkMatch x y u v = true) : w=u ∨ w=v := by
  have a : 0<5 := by decide
  have b : 1<5 := by decide
  have d : 2<5 := by decide
  have e : 3<5 := by decide
  have f : 4<5 := by decide
  have z := follow c (h.cap _ a) (mateOk p h a)
  have z := follow z (h.cap _ b) (both (diffMate p h a b (by decide)) (mateOk p h b))
  have z := follow z (h.cap _ d) (both (diffMate p h a d (by decide))
    (both (diffMate p h b d (by decide)) (mateOk p h d)))
  have z := follow z (h.cap _ e) (both (diffMate p h a e (by decide))
    (both (diffMate p h b e (by decide)) (both (diffMate p h d e (by decide)) (mateOk p h e))))
  have z := follow z (h.cap _ f) (both (diffMate p h a f (by decide))
    (both (diffMate p h b f (by decide)) (both (diffMate p h d f (by decide))
    (both (diffMate p h e f (by decide)) (mateOk p h f)))))
  rcases pass z with z|z
  · exact Or.inl (same5 z)
  exact Or.inr (same5 z)

theorem ties (a : HandOK g r (rot r) x) (b : HandOK g r (back r) y) (u v : Perm)
    (ok : checkMatch x y u v = true) : Tied g r ⟨x,y,u⟩ ∨ Tied g r ⟨x,y,v⟩ := by
  obtain ⟨w,h⟩ := obtainTie p a b
  rcases eitherMatch p h ok with e|e
  · subst w; exact Or.inl h
  subst w; exact Or.inr h

theorem forcedTie (a : HandOK g r (rot r) x) (b : HandOK g r (back r) y) (u : Perm)
    (ok : checkMatch x y u u = true) : Tied g r ⟨x,y,u⟩ :=
  Or.elim (ties p a b u u ok) (fun h => h) (fun h => h)

end GridProof
end

/-! ## Endgame -/

section
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 3500000
namespace GridProof
open PackingBound Row

/-- After the hands have been matched, an unfilled cell-mark pair must
    belong to a line meeting all three rows. -/
def free (a : Layout) (i z : Nat) := ((a.left i).z.get z + (a.right i).z.get z == 0)

def clear (a b : Layout) (i j : Nat) := decide (a.right i ≠ b.left j)

def Full (g : Table) (l : Nat) := ∀ r, miss g r l = 0

structure Uses (g : Table) (r : Row) (a : Layout) (i l : Nat) : Prop where
  small : i<5
  touch : g.x r (index g r a.x i) l = 1

structure Box where
  i : Nat
  j : Nat
  k : Nat
  z : Nat

structure Real (g : Table) (a b c : Layout) (s : Box) (l : Nat) : Prop where
  bound : l<31
  full : Full g l
  x : Uses g A a s.i l
  y : Uses g B b s.j l
  w : Uses g C c s.k l
  small : s.z<7
  star : g.z s.z l = 1

variable {g : Table} {r s : Row} {l m i j k z : Nat} {a b c : Layout} {u v : Box} (p : Net g)
include p

theorem getCell (h : Tied g r a) (hl : l<31) (f : Full g l) : ∃ i, Uses g r a i l := by
  have e := occupied (rowCap p r hl) (f r)
  obtain ⟨x,hx,y⟩ := sumPositive (Nat.le_of_eq e.symm)
  obtain ⟨i,hi,w⟩ := onto (bij p h.left (rn r)) hx
  exact ⟨i,hi,by rw [w]; exact pos1 (p.bit r x hx l hl) y⟩

theorem vacate {t : Tile} (d : Card g r s t) (hl : l<31) (f : Full g l) (hz : z<7)
    (x : g.x r (spot g r t) l = 1) (v : g.z z l=1) : t.z.get z = 0 := by
  rw [← atZ d.hit hz]
  rcases Nat.eq_zero_or_pos (g.z z (line g t)) with e|e
  · exact e
  have h := atSpot p d
  have eq := onePair (Nat.le_of_eq (p.cross r _ h.1 z hz)) hl (atLine d.hit).1 x v h.2
    (pos1 (p.ebit _ hz _ (atLine d.hit).1) e)
  have a := f s; rw [eq,atM d.hit,d.off] at a
  exact False.elim (Nat.ne_of_lt (Nat.succ_pos _) a.symm)

theorem emptyPair (h : Tied g r a) (hl : l<31) (f : Full g l) (hz : z<7)
    (x : Uses g r a i l) (v : g.z z l=1) : free a i z = true := by
  have y : g.x r (spot g r (a.right i)) l=1 := by rw [← h.tie _ x.small]; exact x.touch
  have e : (a.left i).z.get z=0 := vacate p (h.left.card _ x.small) hl f hz x.touch v
  have d : (a.right i).z.get z=0 := vacate p (h.right.card _ (h.cap _ x.small)) hl f hz y v
  unfold free; rw [e,d]; rfl

theorem noRepeat (h : Tied g r a) (t : Tied g s b) (n : r≠s) (hl : l<31) (f : Full g l)
    (x : Uses g r a i l) (y : Uses g s b j l) : clear a b i j = true := by
  apply decide_eq_true
  intro e
  have d : Card g r (back r) (a.right i) := h.right.card _ (h.cap _ x.small)
  have u := atSpot p d
  have w : g.x s (index g s b.x j) (line g (a.right i))=1 := by
    rw [e]; exact (atSpot p (t.left.card _ y.small)).2
  have v : g.x r (index g r a.x i) (line g (a.right i))=1 := by
    change g.x r (spot g r (a.left i)) _ = _; rw [h.tie _ x.small]; exact u.2
  have eq := onePair (p.simple r s n _ ((bij p h.left (rn r)).into i x.small) _
    ((bij p t.left (rn s)).into j y.small)) hl (atLine d.hit).1 x.touch y.touch v w
  have q := f (back r); rw [eq,atM d.hit,d.off] at q
  exact Nat.ne_of_lt (Nat.succ_pos _) q.symm

theorem present {t : Tile} (d : Card g r s t) (n : r≠s) (hl : l<31) (hz : z<7)
    (x : g.x r (spot g r t) l=1) (v : g.z z l=1) (e : t.z.get z=0) : miss g s l=0 := by
  rcases leOne (show miss g s l≤1 from unitCap _ _) with a|a
  · exact a
  have u := atSpot p d
  have eq := onePair (Nat.le_of_eq (cellQuota p r s n u.1)) hl (atLine d.hit).1 x a u.2 ((atM d.hit _).trans d.off)
  rw [eq,atZ d.hit hz,e] at v
  exact False.elim (Nat.ne_of_lt (Nat.succ_pos _) v)

theorem demand (ha : Tied g A a) (hb : Tied g B b) (hc : Tied g C c)
    (hi : i<5) (hz : z<7) (e : free a i z = true) : ∃ j k l, Real g a b c ⟨i,j,k,z⟩ l := by
  have d : Card g A B (a.left i) := ha.left.card i hi
  have y : Card g A C (a.right i) := ha.right.card _ (ha.cap i hi)
  have u := atSpot p d
  obtain ⟨l,hl,w⟩ := sumPositive (Nat.le_of_eq (p.cross A _ u.1 z hz).symm)
  have x := pos1 (p.bit _ _ u.1 _ hl) (posProd w).1
  have v := pos1 (p.ebit _ hz _ hl) (posProd w).2
  have r : g.x A (spot g A (a.right i)) l=1 := by rw [← ha.tie i hi]; exact x
  have pair := sum0 (same e)
  have f : Full g l := by
    intro s; cases s
    · have k := pos1 (rowCap p A hl) (Nat.le_trans (Nat.le_of_eq x.symm)
        (pointLe (fun j => g.x A j l) u.1))
      unfold miss; rw [k]; rfl
    · exact present p d (rn A) hl hz x v pair.1
    exact present p y (bn A) hl hz r v pair.2
  obtain ⟨j,hj⟩ := getCell p hb hl f
  obtain ⟨k,hk⟩ := getCell p hc hl f
  exact ⟨j,k,l,hl,f,⟨hi,x⟩,hj,hk,hz,v⟩

/-- A repeated demand causes no conflict; otherwise no edge can occur twice. -/
def compatible (u v : Box) :=
  ((u.i == v.i) && (u.z == v.z)) ||
  (((u.i != v.i) || (u.j != v.j)) &&
  (((u.i != v.i) || (u.k != v.k)) &&
  (((u.j != v.j) || (u.k != v.k)) &&
  (((u.j != v.j) || (u.z != v.z)) && ((u.k != v.k) || (u.z != v.z))))))

omit p in
theorem disjoint {i j k l : Nat} (h : i=j → k=l → False) : ((i != j) || (k != l))=true := by
  by_cases eq : i=j
  · rw [no (h eq)]; cases i != j <;> rfl
  rw [no eq]; rfl

theorem twoRows (h : Tied g r a) (t : Tied g s b) (n : r≠s) (hl : l<31) (hm : m<31) (d : l≠m)
    {i' j' : Nat} (x : Uses g r a i l) (y : Uses g s b j l) (x' : Uses g r a i' m) (y' : Uses g s b j' m) :
    ((i != i') || (j != j'))=true := by
  apply disjoint; intro e w; subst i'; subst j'
  exact d (onePair (p.simple _ _ n _ ((bij p h.left (rn r)).into _ x.small) _
    ((bij p t.left (rn s)).into _ y.small)) hl hm x.touch y.touch x'.touch y'.touch)

theorem oneRow (h : Tied g r a) (hl : l<31) (hm : m<31) (d : l≠m)
    {i' z' : Nat} (x : Uses g r a i l) (x' : Uses g r a i' m) (hz : z<7)
    (v : g.z z l = 1) (v' : g.z z' m=1) : ((i != i') || (z != z'))=true := by
  apply disjoint; intro e w; subst i'; subst z'
  exact d (onePair (Nat.le_of_eq (p.cross r _ ((bij p h.left (rn r)).into _ x.small) z hz)) hl hm
    x.touch v x'.touch v')

theorem harmony (ha : Tied g A a) (hb : Tied g B b) (hc : Tied g C c)
    (x : Real g a b c u l) (y : Real g a b c v m) : compatible u v = true := by
  unfold compatible
  by_cases e : l=m
  · subst m
    have q := markCount p x.bound
    rw [x.full A,x.full B,x.full C] at q
    have z : u.z=v.z := uniqueEntry (f:=fun i => g.z i l) x.small y.small (Nat.le_of_eq q)
      (Nat.le_of_eq x.star.symm) (Nat.le_of_eq y.star.symm)
    have h := bij p ha.left (rn A)
    have i : u.i=v.i := h.uniq _ x.x.small _ y.x.small (uniqueEntry (f:=fun j => g.x A j l)
      (h.into _ x.x.small) (h.into _ y.x.small) (rowCap p A x.bound)
      (Nat.le_of_eq x.x.touch.symm) (Nat.le_of_eq y.x.touch.symm))
    rw [yes i,yes z]; rfl
  have ab := twoRows p ha hb (rn A) x.bound y.bound e x.x x.y y.x y.y
  have ac := twoRows p ha hc (bn A) x.bound y.bound e x.x x.w y.x y.w
  have bc := twoRows p hb hc (rn B) x.bound y.bound e x.y x.w y.y y.w
  have bz := oneRow p hb x.bound y.bound e x.y y.y x.small x.star y.star
  have cz := oneRow p hc x.bound y.bound e x.w y.w x.small x.star y.star
  rw [both ab (both ac (both bc (both bz cz)))]
  cases ((u.i == v.i) && (u.z == v.z)) <;> rfl

def safe (v : Box) : List Box → Bool
  | [] => true
  | x::xs => compatible v x && safe v xs

def history (g : Table) (a b c : Layout) : List Box → Prop
  | [] => True
  | x::xs => (∃ m, Real g a b c x m) ∧ history g a b c xs

theorem safeOf (ha : Tied g A a) (hb : Tied g B b) (hc : Tied g C c) {xs : List Box}
    (h : Real g a b c u l) (hs : history g a b c xs) : safe u xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (∃ m, Real g a b c x m) ∧ history g a b c xs at hs
    obtain ⟨⟨m,q⟩,f⟩ := hs
    exact both (harmony p ha hb hc h q) (ih f)

/-- A certificate lists only demands to retain. Sound even if demands are
    repeated, omitted, out of range, or chosen adversarially. -/
def dead (a b c : Layout) : List (Nat × Nat) → List Box → Bool
  | [], _ => false
  | (i,z)::rest, used =>
    decide (i<5) && (decide (z<7) && (free a i z &&
      choices (fun j => free b j z && clear a b i j) fun j =>
        choices (fun k => free c k z && (clear b c j k && (clear c a k i && safe ⟨i,j,k,z⟩ used))) fun k =>
          dead a b c rest (⟨i,j,k,z⟩::used)))

theorem replay (ha : Tied g A a) (hb : Tied g B b) (hc : Tied g C c)
    (todo : List (Nat × Nat)) (used : List Box) (hs : history g a b c used)
    (check : dead a b c todo used = true) : False := by
  induction todo generalizing used with
  | nil => cases check
  | cons w rest ih =>
    obtain ⟨i,z⟩ := w
    rw [dead] at check
    obtain ⟨hi,d⟩ := peel check
    obtain ⟨hz,d⟩ := peel d
    obtain ⟨f,d⟩ := peel d
    obtain ⟨j,k,l,q⟩ := demand p ha hb hc (of_decide_eq_true hi) (of_decide_eq_true hz) f
    have y := emptyPair p hb q.bound q.full q.small q.y q.star
    have t := emptyPair p hc q.bound q.full q.small q.w q.star
    have ab := noRepeat p ha hb (rn A) q.bound q.full q.x q.y
    have bc := noRepeat p hb hc (rn B) q.bound q.full q.y q.w
    have ca := noRepeat p hc ha (rn C) q.bound q.full q.w q.x
    have step := follow d q.y.small (both y ab)
    have last := follow step q.w.small (both t (both bc (both ca (safeOf p ha hb hc q hs))))
    exact ih (⟨i,j,k,z⟩::used) ⟨⟨l,q⟩,hs⟩ last

theorem reject (ha : Tied g A a) (hb : Tied g B b) (hc : Tied g C c)
    (todo : List (Nat × Nat)) (check : dead a b c todo [] = true) : False :=
  replay p ha hb hc todo [] True.intro check

end GridProof
end

/-! ## Incompatible contacts in the four diagrams -/

section
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
namespace GridProof
open Row

theorem end0 {g : Table} (p : Net g)
    (tA : Hit g ⟨0,1,1,⟨1,1,1,0,0,0,0⟩⟩)
    (tB : Hit g ⟨1,0,1,⟨1,0,0,1,1,0,0⟩⟩)
    (tC : Hit g ⟨1,1,0,⟨0,1,0,1,0,1,0⟩⟩)
    (h14 : Hit g (pair A 1 4))
    (h25 : Hit g (pair A 2 5))
    (h06 : Hit g (pair A 0 6))
    (h26 : Hit g (pair A 2 6))
    (h24 : Hit g (pair B 2 4))
    (h05 : Hit g (pair B 0 5))
    (h36 : Hit g (pair B 3 6))
    (h46 : Hit g (pair B 4 6))
    (h23 : Hit g (pair C 2 3))
    (h45 : Hit g (pair C 4 5))
    (h16 : Hit g (pair C 1 6))
    (h56 : Hit g (pair C 5 6))
    : False := by
  have a1 := hand A B ⟨pair B 2 4,pair B 0 5,pair B 3 6,pair B 4 6,⟨0,1,1,⟨1,1,1,0,0,0,0⟩⟩⟩
    h24 h05 h36 h46 tA rfl
  have a2 := hand A C ⟨pair C 2 3,pair C 4 5,pair C 1 6,pair C 5 6,⟨0,1,1,⟨1,1,1,0,0,0,0⟩⟩⟩
    h23 h45 h16 h56 tA rfl
  have a := forcedTie p a1 a2 ⟨3,2,1,0,4⟩ rfl
  have b1 := hand B C ⟨pair C 2 3,pair C 4 5,pair C 1 6,pair C 5 6,⟨1,0,1,⟨1,0,0,1,1,0,0⟩⟩⟩
    h23 h45 h16 h56 tB rfl
  have b2 := hand B A ⟨pair A 1 4,pair A 2 5,pair A 0 6,pair A 2 6,⟨1,0,1,⟨1,0,0,1,1,0,0⟩⟩⟩
    h14 h25 h06 h26 tB rfl
  have b := forcedTie p b1 b2 ⟨2,3,1,0,4⟩ rfl
  have c1 := hand C A ⟨pair A 1 4,pair A 2 5,pair A 0 6,pair A 2 6,⟨1,1,0,⟨0,1,0,1,0,1,0⟩⟩⟩
    h14 h25 h06 h26 tC rfl
  have c2 := hand C B ⟨pair B 2 4,pair B 0 5,pair B 3 6,pair B 4 6,⟨1,1,0,⟨0,1,0,1,0,1,0⟩⟩⟩
    h24 h05 h36 h46 tC rfl
  have c := forcedTie p c1 c2 ⟨2,3,0,1,4⟩ rfl
  exact reject p a b c [(4,6),(2,2),(2,0)] rfl

theorem end1 {g : Table} (p : Net g)
    (tA : Hit g ⟨0,1,1,⟨1,1,1,0,0,0,0⟩⟩)
    (tB : Hit g ⟨1,0,1,⟨1,0,0,1,1,0,0⟩⟩)
    (tC : Hit g ⟨1,1,0,⟨1,0,0,0,0,1,1⟩⟩)
    (h23 : Hit g (pair A 2 3))
    (h14 : Hit g (pair A 1 4))
    (h25 : Hit g (pair A 2 5))
    (h16 : Hit g (pair A 1 6))
    (h13 : Hit g (pair B 1 3))
    (h24 : Hit g (pair B 2 4))
    (h45 : Hit g (pair B 4 5))
    (h36 : Hit g (pair B 3 6))
    (h15 : Hit g (pair C 1 5))
    (h35 : Hit g (pair C 3 5))
    (h26 : Hit g (pair C 2 6))
    (h46 : Hit g (pair C 4 6))
    : False := by
  have a1 := hand A B ⟨pair B 1 3,pair B 2 4,pair B 4 5,pair B 3 6,⟨0,1,1,⟨1,1,1,0,0,0,0⟩⟩⟩
    h13 h24 h45 h36 tA rfl
  have a2 := hand A C ⟨pair C 1 5,pair C 3 5,pair C 2 6,pair C 4 6,⟨0,1,1,⟨1,1,1,0,0,0,0⟩⟩⟩
    h15 h35 h26 h46 tA rfl
  have a := forcedTie p a1 a2 ⟨3,1,2,0,4⟩ rfl
  have b1 := hand B C ⟨pair C 1 5,pair C 3 5,pair C 2 6,pair C 4 6,⟨1,0,1,⟨1,0,0,1,1,0,0⟩⟩⟩
    h15 h35 h26 h46 tB rfl
  have b2 := hand B A ⟨pair A 2 3,pair A 1 4,pair A 2 5,pair A 1 6,⟨1,0,1,⟨1,0,0,1,1,0,0⟩⟩⟩
    h23 h14 h25 h16 tB rfl
  have b := forcedTie p b1 b2 ⟨0,3,1,2,4⟩ rfl
  have c1 := hand C A ⟨pair A 2 3,pair A 1 4,pair A 2 5,pair A 1 6,⟨1,1,0,⟨1,0,0,0,0,1,1⟩⟩⟩
    h23 h14 h25 h16 tC rfl
  have c2 := hand C B ⟨pair B 1 3,pair B 2 4,pair B 4 5,pair B 3 6,⟨1,1,0,⟨1,0,0,0,0,1,1⟩⟩⟩
    h13 h24 h45 h36 tC rfl
  have c := forcedTie p c1 c2 ⟨2,3,0,1,4⟩ rfl
  exact reject p a b c [(2,1),(3,2),(2,3),(3,4)] rfl

theorem end2 {g : Table} (p : Net g)
    (h34 : Hit g (pair A 3 4))
    (h25 : Hit g (pair A 2 5))
    (h45 : Hit g (pair A 4 5))
    (h06 : Hit g (pair A 0 6))
    (h16 : Hit g (pair A 1 6))
    (h14 : Hit g (pair B 1 4))
    (h05 : Hit g (pair B 0 5))
    (h35 : Hit g (pair B 3 5))
    (h26 : Hit g (pair B 2 6))
    (h46 : Hit g (pair B 4 6))
    (h04 : Hit g (pair C 0 4))
    (h24 : Hit g (pair C 2 4))
    (h15 : Hit g (pair C 1 5))
    (h36 : Hit g (pair C 3 6))
    (h56 : Hit g (pair C 5 6))
    : False := by
  have a1 := hand A B ⟨pair B 1 4,pair B 0 5,pair B 3 5,pair B 2 6,pair B 4 6⟩
    h14 h05 h35 h26 h46 rfl
  have a2 := hand A C ⟨pair C 0 4,pair C 2 4,pair C 1 5,pair C 3 6,pair C 5 6⟩
    h04 h24 h15 h36 h56 rfl
  have a := forcedTie p a1 a2 ⟨4,3,1,0,2⟩ rfl
  have b1 := hand B C ⟨pair C 0 4,pair C 2 4,pair C 1 5,pair C 3 6,pair C 5 6⟩
    h04 h24 h15 h36 h56 rfl
  have b2 := hand B A ⟨pair A 3 4,pair A 2 5,pair A 4 5,pair A 0 6,pair A 1 6⟩
    h34 h25 h45 h06 h16 rfl
  have b := forcedTie p b1 b2 ⟨1,4,3,2,0⟩ rfl
  have c1 := hand C A ⟨pair A 3 4,pair A 2 5,pair A 4 5,pair A 0 6,pair A 1 6⟩
    h34 h25 h45 h06 h16 rfl
  have c2 := hand C B ⟨pair B 1 4,pair B 0 5,pair B 3 5,pair B 2 6,pair B 4 6⟩
    h14 h05 h35 h26 h46 rfl
  have c := forcedTie p c1 c2 ⟨1,4,3,0,2⟩ rfl
  exact reject p a b c [(2,6),(2,0),(1,1),(3,1),(2,1)] rfl

theorem end3 {g : Table} (p : Net g)
    (h34 : Hit g (pair A 3 4))
    (h25 : Hit g (pair A 2 5))
    (h45 : Hit g (pair A 4 5))
    (h06 : Hit g (pair A 0 6))
    (h16 : Hit g (pair A 1 6))
    (h24 : Hit g (pair B 2 4))
    (h05 : Hit g (pair B 0 5))
    (h15 : Hit g (pair B 1 5))
    (h36 : Hit g (pair B 3 6))
    (h46 : Hit g (pair B 4 6))
    (h04 : Hit g (pair C 0 4))
    (h14 : Hit g (pair C 1 4))
    (h35 : Hit g (pair C 3 5))
    (h26 : Hit g (pair C 2 6))
    (h56 : Hit g (pair C 5 6))
    : False := by
  have a1 := hand A B ⟨pair B 2 4,pair B 0 5,pair B 1 5,pair B 3 6,pair B 4 6⟩
    h24 h05 h15 h36 h46 rfl
  have a2 := hand A C ⟨pair C 0 4,pair C 1 4,pair C 3 5,pair C 2 6,pair C 5 6⟩
    h04 h14 h35 h26 h56 rfl
  have a := ties p a1 a2 ⟨4,1,3,0,2⟩ ⟨4,3,0,1,2⟩ rfl
  have b1 := hand B C ⟨pair C 0 4,pair C 1 4,pair C 3 5,pair C 2 6,pair C 5 6⟩
    h04 h14 h35 h26 h56 rfl
  have b2 := hand B A ⟨pair A 3 4,pair A 2 5,pair A 4 5,pair A 0 6,pair A 1 6⟩
    h34 h25 h45 h06 h16 rfl
  have b := ties p b1 b2 ⟨1,3,4,2,0⟩ ⟨4,1,3,2,0⟩ rfl
  have c1 := hand C A ⟨pair A 3 4,pair A 2 5,pair A 4 5,pair A 0 6,pair A 1 6⟩
    h34 h25 h45 h06 h16 rfl
  have c2 := hand C B ⟨pair B 2 4,pair B 0 5,pair B 1 5,pair B 3 6,pair B 4 6⟩
    h24 h05 h15 h36 h46 rfl
  have c := ties p c1 c2 ⟨1,4,3,2,0⟩ ⟨2,4,3,0,1⟩ rfl
  rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c
  · exact reject p a b c [(2,4)] rfl
  · exact reject p a b c [(2,4)] rfl
  · exact reject p a b c [(2,4)] rfl
  · exact reject p a b c [(3,5)] rfl
  · exact reject p a b c [(3,5)] rfl
  · exact reject p a b c [(1,4)] rfl
  · exact reject p a b c [(1,4)] rfl
  · exact reject p a b c [(1,4)] rfl

end GridProof
end

/-! ## Rules -/

section
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace GridProof
open PackingBound Row

/-- Rules for the small, untrusted colouring transcript. Every action either
    branches over all three possible colours or supplies a local obstruction. -/
def available (a b c : Tile) (u v : Nat) :=
  decide (u<7) && (decide (v<7) && ((u != v) && (freeOn a u v + freeOn b u v + freeOn c u v == 3)))

def tooMany (a b c : Tile) (r : Row) (z : Nat) :=
  decide (z<7) && ((a.z.get z * a.m r == 1) && ((b.z.get z * b.m r == 1) &&
   ((c.z.get z * c.m r == 1) && ((a.sig != b.sig) && ((a.sig != c.sig) && (b.sig != c.sig))))))

theorem fan {g : Table} (p : Net g) {a b c : Tile} (t : Tops g a b c) (u v : Nat)
    (ok : available a b c u v = true)
    (x : Hit g (pair A u v) → False) (y : Hit g (pair B u v) → False) (z : Hit g (pair C u v) → False) : False := by
  obtain ⟨h,f⟩ := peel ok; obtain ⟨i,f⟩ := peel f; obtain ⟨n,j⟩ := peel f
  have hu := of_decide_eq_true h; have hv := of_decide_eq_true i
  have k := (jointOk p hu hv (differ n)).1
  rcases paint p t u v hu hv (differ n) (same j) with l|l|l
  · exact x ⟨_,k,l⟩
  · exact y ⟨_,k,l⟩
  exact z ⟨_,k,l⟩

theorem stop {g : Table} (p : Net g) (r : Row) (z : Nat) {a b c : Tile}
    (x : Hit g a) (y : Hit g b) (w : Hit g c) (ok : tooMany a b c r z = true) : False := by
  obtain ⟨h,e⟩ := peel ok; obtain ⟨u,e⟩ := peel e; obtain ⟨v,e⟩ := peel e; obtain ⟨s,e⟩ := peel e
  obtain ⟨d,e⟩ := peel e; obtain ⟨f,k⟩ := peel e
  exact clash p x y w r z (of_decide_eq_true h) (same u) (same v) (same s) (differ d) (differ f) (differ k)

theorem topHit {g : Table} (p : Net g) {t : Tile} {r : Row} (h : big g r = t) : Hit g t := by
  rw [← h]; exact bigHit p r

/-- The only change of rows used at the leaves is interchanging B and C. -/
def sw : Row → Row | A => A | B => C | C => B

theorem swNe {r s : Row} (h : r≠s) : sw r ≠ sw s := by
  have x : ∀ r, sw (sw r) = r := by intro i; cases i <;> rfl
  intro e; apply h; exact (x r).symm.trans ((congrArg sw e).trans (x s))

def swap (g : Table) : Table := ⟨fun r => g.x (sw r),g.z⟩

theorem swapped {g : Table} (p : Net g) : Net (swap g) := by
  refine ⟨fun r => p.bit (sw r),p.ebit,?_,fun r => p.row (sw r),
    fun _ _ h => p.simple _ _ (swNe h),fun _ _ h => p.degree _ _ (swNe h),
    fun r => p.cross (sw r),p.clique⟩
  intro l hl
  change cells g A l + cells g C l + cells g B l + marks g l = _
  rw [Nat.add_assoc (cells g A l) (cells g C l),Nat.add_comm (cells g C l),← Nat.add_assoc,p.four l hl]

def switch (t : Tile) : Tile := ⟨t.a,t.c,t.b,t.z⟩

theorem swapHit {g : Table} {t : Tile} (h : Hit g t) : Hit (swap g) (switch t) := by
  obtain ⟨l,hl,rfl⟩ := h; exact ⟨l,hl,rfl⟩

def each7 (f : Nat → Bool) := every f && (f 5 && f 6)

theorem take7 {f : Nat → Bool} (p : each7 f = true) {i : Nat} (h : i<7) : f i = true := by
  obtain ⟨a,b⟩ := peel p
  have z := @take5 f a
  exact sevenCases (P:=fun j => f j = true) h (z (i:=0) (by decide)) (z (i:=1) (by decide))
    (z (i:=2) (by decide)) (z (i:=3) (by decide)) (z (i:=4) (by decide)) (peel b).1 (peel b).2

def permutes (v : Seven) := each7 fun i => decide (v.get i<7) &&
  each7 fun j => (i == j) || (v.get i != v.get j)

theorem permOK (v : Seven) (h : permutes v = true) : Inj 7 7 v.get := by
  refine ⟨fun _ hi => of_decide_eq_true (peel (take7 h hi)).1,?_⟩
  intro i hi j hj e
  rcases pass (take7 (peel (take7 h hi)).2 hj) with x|x
  · exact same x
  exact False.elim (differ x e)

def image (v : Seven) (t : Tile) : Tile := ⟨t.a,t.b,t.c,tab (fun i => t.z.get (v.get i))⟩

theorem im {g : Table} {v : Seven} (h : Inj 7 7 v.get) {t : Tile} (a : Hit g t) :
    Hit (rename g v.get) (image v t) := by
  obtain ⟨l,hl,rfl⟩ := a
  refine ⟨l,hl,?_⟩
  have b : tab (fun i => g.z (v.get i) l) = (image v (snap g l)).z := by
    apply tabEq; intro i hi
    exact (zSnap g l (h.into i hi)).symm.trans (tabGet (fun j => (snap g l).z.get (v.get j)) hi).symm
  exact congrArg (fun w => Tile.mk (miss g A l) (miss g B l) (miss g C l) w) b

end GridProof
end

/-! ## Colour -/

section
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 10000000
set_option maxRecDepth 4096
namespace GridProof
open Row

theorem caseq0 : DenyQ q0 := by
  intro g p t spokes
  have tA := topHit p t.x
  have h01 := spokes 1 (by decide) (by decide)
  have h02 := spokes 2 (by decide) (by decide)
  have h03 := spokes 3 (by decide) (by decide)
  have h04 := spokes 4 (by decide) (by decide)
  have h05 := spokes 5 (by decide) (by decide)
  have h06 := spokes 6 (by decide) (by decide)
  exact
    fan p t 1 5 rfl (fun h15 => stop p A 1 tA h01 h15 rfl) (fun h15 =>
    fan p t 1 6 rfl (fun h16 => stop p A 1 tA h01 h16 rfl) (fun h16 => stop p B 1 tA h15 h16 rfl) (fun h16 =>
    fan p t 2 5 rfl (fun h25 =>
    fan p t 2 6 rfl (fun h26 => stop p A 2 tA h25 h26 rfl) (fun h26 => stop p B 2 tA h02 h26 rfl) (fun h26 =>
    fan p t 3 5 rfl (fun h35 => stop p A 5 h05 h25 h35 rfl) (fun h35 =>
    fan p t 4 5 rfl (fun h45 => stop p A 5 h05 h25 h45 rfl) (fun h45 => stop p B 5 h15 h35 h45 rfl) (fun h45 => stop p C 4 tA h04 h45 rfl)) (fun h35 => stop p C 3 tA h03 h35 rfl))) (fun h25 => stop p B 2 tA h02 h25 rfl) (fun h25 =>
    fan p t 2 6 rfl (fun h26 =>
    fan p t 3 5 rfl (fun h35 =>
    fan p t 3 6 rfl (fun h36 => stop p A 3 tA h35 h36 rfl) (fun h36 =>
    fan p t 4 5 rfl (fun h45 => stop p A 5 h05 h35 h45 rfl) (fun h45 =>
    fan p t 4 6 rfl (fun h46 =>
    fan p t 5 6 rfl (fun h56 => stop p A 5 h05 h35 h56 rfl) (fun h56 => stop p B 5 h15 h45 h56 rfl) (fun h56 =>
    let sx := permOK ⟨4,2,3,1,0,5,6⟩ rfl; end2 (renamed p sx) (im sx h01) (im sx h35) (im sx h05) (im sx h46) (im sx h26) (im sx h02) (im sx h45) (im sx h15) (im sx h36) (im sx h06) (im sx h04) (im sx h03) (im sx h25) (im sx h16) (im sx h56))) (fun h46 => stop p B 4 tA h45 h46 rfl) (fun h46 => stop p C 4 tA h04 h46 rfl)) (fun h45 => stop p C 4 tA h04 h45 rfl)) (fun h36 => stop p C 3 tA h03 h36 rfl)) (fun h35 =>
    fan p t 3 6 rfl (fun h36 =>
    fan p t 4 5 rfl (fun h45 =>
    fan p t 4 6 rfl (fun h46 => stop p A 4 tA h45 h46 rfl) (fun h46 =>
    fan p t 5 6 rfl (fun h56 => stop p A 5 h05 h45 h56 rfl) (fun h56 => stop p B 5 h15 h35 h56 rfl) (fun h56 =>
    let sx := permOK ⟨3,2,4,1,0,5,6⟩ rfl; end2 (renamed p sx) (im sx h01) (im sx h45) (im sx h05) (im sx h36) (im sx h26) (im sx h02) (im sx h35) (im sx h15) (im sx h46) (im sx h06) (im sx h03) (im sx h04) (im sx h25) (im sx h16) (im sx h56))) (fun h46 => stop p C 4 tA h04 h46 rfl)) (fun h45 => stop p B 5 h15 h35 h45 rfl) (fun h45 => stop p C 4 tA h04 h45 rfl)) (fun h36 => stop p B 3 tA h35 h36 rfl) (fun h36 => stop p C 3 tA h03 h36 rfl)) (fun h35 => stop p C 3 tA h03 h35 rfl)) (fun h26 => stop p B 2 tA h02 h26 rfl) (fun h26 => stop p C 2 tA h25 h26 rfl)))) (fun h15 =>
    fan p t 1 6 rfl (fun h16 => stop p A 1 tA h01 h16 rfl) (fun h16 =>
    fan p t 3 6 rfl (fun h36 =>
    fan p t 3 5 rfl (fun h35 => stop p A 3 tA h36 h35 rfl) (fun h35 =>
    fan p t 4 6 rfl (fun h46 =>
    fan p t 2 6 rfl (fun h26 => stop p A 6 h36 h46 h26 rfl) (fun h26 => stop p B 2 tA h02 h26 rfl) (fun h26 =>
    fan p t 2 5 rfl (fun h25 =>
    fan p t 4 5 rfl (fun h45 => stop p A 4 tA h46 h45 rfl) (fun h45 =>
    fan p t 5 6 rfl (fun h56 => stop p A 5 h05 h25 h56 rfl) (fun h56 => stop p B 5 h35 h45 h56 rfl) (fun h56 =>
    let sx := permOK ⟨3,4,2,1,0,5,6⟩ rfl; end3 (renamed p sx) (im sx h01) (im sx h25) (im sx h05) (im sx h36) (im sx h46) (im sx h02) (im sx h35) (im sx h45) (im sx h16) (im sx h06) (im sx h03) (im sx h04) (im sx h15) (im sx h26) (im sx h56))) (fun h45 => stop p C 4 tA h04 h45 rfl)) (fun h25 => stop p B 2 tA h02 h25 rfl) (fun h25 => stop p C 2 tA h26 h25 rfl))) (fun h46 => stop p B 6 h06 h16 h46 rfl) (fun h46 => stop p C 4 tA h04 h46 rfl)) (fun h35 => stop p C 3 tA h03 h35 rfl)) (fun h36 => stop p B 6 h06 h16 h36 rfl) (fun h36 => stop p C 3 tA h03 h36 rfl)) (fun h16 => stop p C 1 tA h15 h16 rfl))

theorem caseq1 : DenyQ q1 := by
  intro g p t spokes
  have tA := topHit p t.x
  have h01 := spokes 1 (by decide) (by decide)
  have h02 := spokes 2 (by decide) (by decide)
  have h03 := spokes 3 (by decide) (by decide)
  have h04 := spokes 4 (by decide) (by decide)
  have h05 := spokes 5 (by decide) (by decide)
  have h06 := spokes 6 (by decide) (by decide)
  exact
    fan p t 1 5 rfl (fun h15 => stop p A 1 tA h01 h15 rfl) (fun h15 =>
    fan p t 1 6 rfl (fun h16 => stop p A 1 tA h01 h16 rfl) (fun h16 => stop p B 1 tA h15 h16 rfl) (fun h16 =>
    fan p t 2 6 rfl (fun h26 =>
    fan p t 2 5 rfl (fun h25 => stop p A 2 tA h26 h25 rfl) (fun h25 => stop p B 2 tA h02 h25 rfl) (fun h25 =>
    fan p t 3 6 rfl (fun h36 =>
    fan p t 3 5 rfl (fun h35 => stop p A 3 tA h36 h35 rfl) (fun h35 => stop p B 3 tA h03 h35 rfl) (fun h35 =>
    fan p t 4 6 rfl (fun h46 => stop p A 6 h26 h36 h46 rfl) (fun h46 =>
    fan p t 4 5 rfl (fun h45 =>
    fan p t 5 6 rfl (fun h56 => stop p A 5 h05 h45 h56 rfl) (fun h56 =>
    let sx := permOK ⟨2,3,1,4,5,0,6⟩ rfl; end3 (renamed p sx) (im sx h45) (im sx h01) (im sx h05) (im sx h26) (im sx h36) (im sx h15) (im sx h02) (im sx h03) (im sx h46) (im sx h56) (im sx h25) (im sx h35) (im sx h04) (im sx h16) (im sx h06)) (fun h56 => stop p C 5 h25 h35 h56 rfl)) (fun h45 => stop p B 4 tA h46 h45 rfl) (fun h45 => stop p C 4 tA h04 h45 rfl)) (fun h46 => stop p C 4 tA h04 h46 rfl))) (fun h36 => stop p B 3 tA h03 h36 rfl) (fun h36 => stop p C 6 h06 h16 h36 rfl))) (fun h26 => stop p B 2 tA h02 h26 rfl) (fun h26 => stop p C 6 h06 h16 h26 rfl))) (fun h15 =>
    fan p t 1 6 rfl (fun h16 => stop p A 1 tA h01 h16 rfl) (fun h16 =>
    fan p t 2 5 rfl (fun h25 =>
    fan p t 2 6 rfl (fun h26 => stop p A 2 tA h25 h26 rfl) (fun h26 => stop p B 2 tA h02 h26 rfl) (fun h26 =>
    fan p t 3 5 rfl (fun h35 => stop p A 5 h05 h25 h35 rfl) (fun h35 => stop p B 3 tA h03 h35 rfl) (fun h35 =>
    fan p t 3 6 rfl (fun h36 =>
    fan p t 4 5 rfl (fun h45 => stop p A 5 h05 h25 h45 rfl) (fun h45 =>
    fan p t 4 6 rfl (fun h46 =>
    fan p t 5 6 rfl (fun h56 => stop p A 5 h05 h25 h56 rfl) (fun h56 =>
    let sx := permOK ⟨3,4,1,2,5,0,6⟩ rfl; end2 (renamed p sx) (im sx h25) (im sx h01) (im sx h05) (im sx h36) (im sx h46) (im sx h45) (im sx h03) (im sx h02) (im sx h16) (im sx h56) (im sx h35) (im sx h15) (im sx h04) (im sx h26) (im sx h06)) (fun h56 => stop p C 5 h15 h35 h56 rfl)) (fun h46 => stop p B 4 tA h45 h46 rfl) (fun h46 => stop p C 4 tA h04 h46 rfl)) (fun h45 => stop p C 4 tA h04 h45 rfl)) (fun h36 => stop p B 3 tA h03 h36 rfl) (fun h36 => stop p C 3 tA h35 h36 rfl)))) (fun h25 => stop p B 2 tA h02 h25 rfl) (fun h25 =>
    fan p t 2 6 rfl (fun h26 =>
    fan p t 3 5 rfl (fun h35 =>
    fan p t 3 6 rfl (fun h36 => stop p A 3 tA h35 h36 rfl) (fun h36 => stop p B 3 tA h03 h36 rfl) (fun h36 =>
    fan p t 4 5 rfl (fun h45 => stop p A 5 h05 h35 h45 rfl) (fun h45 =>
    fan p t 4 6 rfl (fun h46 =>
    fan p t 5 6 rfl (fun h56 => stop p A 5 h05 h35 h56 rfl) (fun h56 =>
    let sx := permOK ⟨2,4,1,3,5,0,6⟩ rfl; end2 (renamed p sx) (im sx h35) (im sx h01) (im sx h05) (im sx h26) (im sx h46) (im sx h45) (im sx h02) (im sx h03) (im sx h16) (im sx h56) (im sx h25) (im sx h15) (im sx h04) (im sx h36) (im sx h06)) (fun h56 => stop p C 5 h15 h25 h56 rfl)) (fun h46 => stop p B 4 tA h45 h46 rfl) (fun h46 => stop p C 4 tA h04 h46 rfl)) (fun h45 => stop p C 4 tA h04 h45 rfl))) (fun h35 => stop p B 3 tA h03 h35 rfl) (fun h35 => stop p C 5 h15 h25 h35 rfl)) (fun h26 => stop p B 2 tA h02 h26 rfl) (fun h26 => stop p C 2 tA h25 h26 rfl))) (fun h16 => stop p C 1 tA h15 h16 rfl))

theorem caseq2 : DenyQ q2 := by
  intro g p t spokes
  have tA := topHit p t.x
  have h01 := spokes 1 (by decide) (by decide)
  have h02 := spokes 2 (by decide) (by decide)
  have h03 := spokes 3 (by decide) (by decide)
  have h04 := spokes 4 (by decide) (by decide)
  have h05 := spokes 5 (by decide) (by decide)
  have h06 := spokes 6 (by decide) (by decide)
  exact
    fan p t 1 5 rfl (fun h15 => stop p A 1 tA h01 h15 rfl) (fun h15 =>
    fan p t 1 6 rfl (fun h16 => stop p A 1 tA h01 h16 rfl) (fun h16 => stop p B 1 tA h15 h16 rfl) (fun h16 =>
    fan p t 2 5 rfl (fun h25 => stop p A 2 tA h02 h25 rfl) (fun h25 => stop p B 5 h05 h15 h25 rfl) (fun h25 =>
    fan p t 2 6 rfl (fun h26 => stop p A 2 tA h02 h26 rfl) (fun h26 =>
    fan p t 3 6 rfl (fun h36 =>
    fan p t 3 5 rfl (fun h35 => stop p A 3 tA h36 h35 rfl) (fun h35 => stop p B 3 tA h03 h35 rfl) (fun h35 =>
    fan p t 4 5 rfl (fun h45 =>
    fan p t 4 6 rfl (fun h46 => stop p A 4 tA h45 h46 rfl) (fun h46 =>
    fan p t 5 6 rfl (fun h56 =>
    let sx := permOK ⟨2,1,3,4,5,6,0⟩ rfl; end2 (renamed p sx) (im sx h45) (im sx h36) (im sx h56) (im sx h02) (im sx h01) (im sx h15) (im sx h26) (im sx h46) (im sx h03) (im sx h05) (im sx h25) (im sx h35) (im sx h16) (im sx h04) (im sx h06)) (fun h56 => stop p B 5 h05 h15 h56 rfl) (fun h56 => stop p C 5 h25 h35 h56 rfl)) (fun h46 => stop p C 4 tA h04 h46 rfl)) (fun h45 => stop p B 5 h05 h15 h45 rfl) (fun h45 => stop p C 4 tA h04 h45 rfl))) (fun h36 => stop p B 3 tA h03 h36 rfl) (fun h36 => stop p C 6 h06 h16 h36 rfl)) (fun h26 => stop p C 2 tA h25 h26 rfl)))) (fun h15 =>
    fan p t 1 6 rfl (fun h16 => stop p A 1 tA h01 h16 rfl) (fun h16 =>
    fan p t 2 5 rfl (fun h25 => stop p A 2 tA h02 h25 rfl) (fun h25 =>
    fan p t 2 6 rfl (fun h26 => stop p A 2 tA h02 h26 rfl) (fun h26 => stop p B 2 tA h25 h26 rfl) (fun h26 =>
    fan p t 3 6 rfl (fun h36 =>
    fan p t 3 5 rfl (fun h35 => stop p A 3 tA h36 h35 rfl) (fun h35 => stop p B 3 tA h03 h35 rfl) (fun h35 =>
    fan p t 4 5 rfl (fun h45 =>
    fan p t 4 6 rfl (fun h46 => stop p A 4 tA h45 h46 rfl) (fun h46 =>
    fan p t 5 6 rfl (fun h56 =>
    let sx := permOK ⟨1,2,3,4,5,6,0⟩ rfl; end2 (renamed p sx) (im sx h45) (im sx h36) (im sx h56) (im sx h01) (im sx h02) (im sx h25) (im sx h16) (im sx h46) (im sx h03) (im sx h05) (im sx h15) (im sx h35) (im sx h26) (im sx h04) (im sx h06)) (fun h56 => stop p B 5 h05 h25 h56 rfl) (fun h56 => stop p C 5 h15 h35 h56 rfl)) (fun h46 => stop p C 4 tA h04 h46 rfl)) (fun h45 => stop p B 5 h05 h25 h45 rfl) (fun h45 => stop p C 4 tA h04 h45 rfl))) (fun h36 => stop p B 3 tA h03 h36 rfl) (fun h36 => stop p C 6 h06 h26 h36 rfl))) (fun h25 =>
    fan p t 2 6 rfl (fun h26 => stop p A 2 tA h02 h26 rfl) (fun h26 =>
    fan p t 3 5 rfl (fun h35 =>
    fan p t 3 6 rfl (fun h36 => stop p A 3 tA h35 h36 rfl) (fun h36 => stop p B 3 tA h03 h36 rfl) (fun h36 =>
    fan p t 4 6 rfl (fun h46 =>
    fan p t 4 5 rfl (fun h45 => stop p A 4 tA h46 h45 rfl) (fun h45 =>
    fan p t 5 6 rfl (fun h56 =>
    let sx := permOK ⟨1,2,4,3,5,6,0⟩ rfl; end3 (renamed p sx) (im sx h35) (im sx h46) (im sx h56) (im sx h01) (im sx h02) (im sx h45) (im sx h16) (im sx h26) (im sx h03) (im sx h05) (im sx h15) (im sx h25) (im sx h36) (im sx h04) (im sx h06)) (fun h56 => stop p B 5 h05 h45 h56 rfl) (fun h56 => stop p C 5 h15 h25 h56 rfl)) (fun h45 => stop p C 4 tA h04 h45 rfl)) (fun h46 => stop p B 6 h16 h26 h46 rfl) (fun h46 => stop p C 4 tA h04 h46 rfl))) (fun h35 => stop p B 3 tA h03 h35 rfl) (fun h35 => stop p C 5 h15 h25 h35 rfl)) (fun h26 => stop p C 2 tA h25 h26 rfl))) (fun h16 => stop p C 1 tA h15 h16 rfl))

theorem caseq3 : DenyQ q3 := by
  intro g p t spokes
  have tA := topHit p t.x
  have h01 := spokes 1 (by decide) (by decide)
  have h02 := spokes 2 (by decide) (by decide)
  have h03 := spokes 3 (by decide) (by decide)
  have h04 := spokes 4 (by decide) (by decide)
  have h05 := spokes 5 (by decide) (by decide)
  have h06 := spokes 6 (by decide) (by decide)
  exact
    fan p t 1 5 rfl (fun h15 => stop p A 1 tA h01 h15 rfl) (fun h15 =>
    fan p t 1 6 rfl (fun h16 => stop p A 1 tA h01 h16 rfl) (fun h16 => stop p B 1 tA h15 h16 rfl) (fun h16 =>
    fan p t 2 6 rfl (fun h26 => stop p A 2 tA h02 h26 rfl) (fun h26 =>
    fan p t 2 5 rfl (fun h25 => stop p A 2 tA h02 h25 rfl) (fun h25 => stop p B 2 tA h26 h25 rfl) (fun h25 =>
    fan p t 3 5 rfl (fun h35 =>
    fan p t 3 6 rfl (fun h36 => stop p A 3 tA h35 h36 rfl) (fun h36 => stop p B 3 tA h03 h36 rfl) (fun h36 => stop p C 6 h06 h16 h36 rfl)) (fun h35 => stop p B 3 tA h03 h35 rfl) (fun h35 => stop p C 5 h05 h25 h35 rfl))) (fun h26 => stop p C 6 h06 h16 h26 rfl))) (fun h15 =>
    fan p t 1 6 rfl (fun h16 => stop p A 1 tA h01 h16 rfl) (fun h16 =>
    fan p t 2 5 rfl (fun h25 => stop p A 2 tA h02 h25 rfl) (fun h25 =>
    fan p t 2 6 rfl (fun h26 => stop p A 2 tA h02 h26 rfl) (fun h26 => stop p B 2 tA h25 h26 rfl) (fun h26 =>
    fan p t 3 5 rfl (fun h35 =>
    fan p t 3 6 rfl (fun h36 => stop p A 3 tA h35 h36 rfl) (fun h36 => stop p B 3 tA h03 h36 rfl) (fun h36 => stop p C 6 h06 h26 h36 rfl)) (fun h35 => stop p B 3 tA h03 h35 rfl) (fun h35 => stop p C 5 h05 h15 h35 rfl))) (fun h25 => stop p C 5 h05 h15 h25 rfl)) (fun h16 => stop p C 1 tA h15 h16 rfl))

theorem caseq4 : DenyQ q4 := by
  intro g p t spokes
  have tA := topHit p t.x
  have h01 := spokes 1 (by decide) (by decide)
  have h02 := spokes 2 (by decide) (by decide)
  have h03 := spokes 3 (by decide) (by decide)
  have h04 := spokes 4 (by decide) (by decide)
  have h05 := spokes 5 (by decide) (by decide)
  have h06 := spokes 6 (by decide) (by decide)
  exact
    fan p t 1 5 rfl (fun h15 => stop p A 1 tA h01 h15 rfl) (fun h15 =>
    fan p t 1 6 rfl (fun h16 => stop p A 1 tA h01 h16 rfl) (fun h16 => stop p B 1 tA h15 h16 rfl) (fun h16 =>
    fan p t 2 5 rfl (fun h25 => stop p A 2 tA h02 h25 rfl) (fun h25 => stop p B 5 h05 h15 h25 rfl) (fun h25 =>
    fan p t 2 6 rfl (fun h26 => stop p A 2 tA h02 h26 rfl) (fun h26 =>
    fan p t 3 5 rfl (fun h35 =>
    fan p t 3 6 rfl (fun h36 => stop p A 3 tA h35 h36 rfl) (fun h36 => stop p B 6 h06 h26 h36 rfl) (fun h36 => stop p C 3 tA h03 h36 rfl)) (fun h35 => stop p B 5 h05 h15 h35 rfl) (fun h35 => stop p C 3 tA h03 h35 rfl)) (fun h26 => stop p C 2 tA h25 h26 rfl)))) (fun h15 =>
    fan p t 1 6 rfl (fun h16 => stop p A 1 tA h01 h16 rfl) (fun h16 =>
    fan p t 2 6 rfl (fun h26 => stop p A 2 tA h02 h26 rfl) (fun h26 => stop p B 6 h06 h16 h26 rfl) (fun h26 =>
    fan p t 2 5 rfl (fun h25 => stop p A 2 tA h02 h25 rfl) (fun h25 =>
    fan p t 3 5 rfl (fun h35 =>
    fan p t 3 6 rfl (fun h36 => stop p A 3 tA h35 h36 rfl) (fun h36 => stop p B 6 h06 h16 h36 rfl) (fun h36 => stop p C 3 tA h03 h36 rfl)) (fun h35 => stop p B 5 h05 h25 h35 rfl) (fun h35 => stop p C 3 tA h03 h35 rfl)) (fun h25 => stop p C 2 tA h26 h25 rfl))) (fun h16 => stop p C 1 tA h15 h16 rfl))

theorem caseq5 : DenyQ q5 := by
  intro g p t spokes
  have tA := topHit p t.x
  have h01 := spokes 1 (by decide) (by decide)
  have h02 := spokes 2 (by decide) (by decide)
  have h03 := spokes 3 (by decide) (by decide)
  have h04 := spokes 4 (by decide) (by decide)
  have h05 := spokes 5 (by decide) (by decide)
  have h06 := spokes 6 (by decide) (by decide)
  exact
    fan p t 1 5 rfl (fun h15 =>
    fan p t 1 6 rfl (fun h16 => stop p A 1 tA h15 h16 rfl) (fun h16 => stop p B 1 tA h01 h16 rfl) (fun h16 =>
    fan p t 2 5 rfl (fun h25 => stop p A 5 h05 h15 h25 rfl) (fun h25 => stop p B 2 tA h02 h25 rfl) (fun h25 =>
    fan p t 2 6 rfl (fun h26 =>
    fan p t 3 5 rfl (fun h35 => stop p A 5 h05 h15 h35 rfl) (fun h35 =>
    fan p t 3 6 rfl (fun h36 => stop p A 6 h06 h26 h36 rfl) (fun h36 => stop p B 3 tA h35 h36 rfl) (fun h36 => stop p C 3 tA h03 h36 rfl)) (fun h35 => stop p C 3 tA h03 h35 rfl)) (fun h26 => stop p B 2 tA h02 h26 rfl) (fun h26 => stop p C 2 tA h25 h26 rfl)))) (fun h15 => stop p B 1 tA h01 h15 rfl) (fun h15 =>
    fan p t 1 6 rfl (fun h16 =>
    fan p t 2 6 rfl (fun h26 => stop p A 6 h06 h16 h26 rfl) (fun h26 => stop p B 2 tA h02 h26 rfl) (fun h26 =>
    fan p t 2 5 rfl (fun h25 =>
    fan p t 3 5 rfl (fun h35 => stop p A 5 h05 h25 h35 rfl) (fun h35 =>
    fan p t 3 6 rfl (fun h36 => stop p A 6 h06 h16 h36 rfl) (fun h36 => stop p B 3 tA h35 h36 rfl) (fun h36 => stop p C 3 tA h03 h36 rfl)) (fun h35 => stop p C 3 tA h03 h35 rfl)) (fun h25 => stop p B 2 tA h02 h25 rfl) (fun h25 => stop p C 2 tA h26 h25 rfl))) (fun h16 => stop p B 1 tA h01 h16 rfl) (fun h16 => stop p C 1 tA h15 h16 rfl))

theorem caset0 : DenyT t0 := by
  intro g p t
  have tA := topHit p t.x
  have tB := topHit p t.y
  have tC := topHit p t.z
  exact
    fan p t 0 4 rfl (fun h04 =>
    fan p t 0 5 rfl (fun h05 => stop p A 0 tC h04 h05 rfl) (fun h05 => stop p B 0 tA tC h05 rfl) (fun h05 =>
    fan p t 1 3 rfl (fun h13 => stop p A 3 tB tC h13 rfl) (fun h13 =>
    fan p t 1 4 rfl (fun h14 => stop p A 4 tB h04 h14 rfl) (fun h14 => stop p B 1 tA h13 h14 rfl) (fun h14 =>
    fan p t 1 5 rfl (fun h15 =>
    fan p t 1 6 rfl (fun h16 =>
    fan p t 2 3 rfl (fun h23 => stop p A 3 tB tC h23 rfl) (fun h23 => stop p B 3 tC h13 h23 rfl) (fun h23 =>
    fan p t 2 4 rfl (fun h24 => stop p A 4 tB h04 h24 rfl) (fun h24 =>
    fan p t 2 5 rfl (fun h25 => stop p A 5 tB h15 h25 rfl) (fun h25 => stop p B 2 tA h24 h25 rfl) (fun h25 => stop p C 2 tA h23 h25 rfl)) (fun h24 => stop p C 2 tA h23 h24 rfl))) (fun h16 => stop p B 1 tA h13 h16 rfl) (fun h16 => stop p C 1 tA h14 h16 rfl)) (fun h15 => stop p B 1 tA h13 h15 rfl) (fun h15 => stop p C 1 tA h14 h15 rfl))) (fun h13 =>
    fan p t 1 4 rfl (fun h14 => stop p A 4 tB h04 h14 rfl) (fun h14 =>
    fan p t 1 5 rfl (fun h15 =>
    fan p t 1 6 rfl (fun h16 =>
    fan p t 2 3 rfl (fun h23 => stop p A 3 tB tC h23 rfl) (fun h23 =>
    fan p t 2 5 rfl (fun h25 => stop p A 5 tB h15 h25 rfl) (fun h25 => stop p B 2 tA h23 h25 rfl) (fun h25 => stop p C 5 tB h05 h25 rfl)) (fun h23 => stop p C 3 tB h13 h23 rfl)) (fun h16 => stop p B 1 tA h14 h16 rfl) (fun h16 => stop p C 1 tA h13 h16 rfl)) (fun h15 => stop p B 1 tA h14 h15 rfl) (fun h15 => stop p C 1 tA h13 h15 rfl)) (fun h14 => stop p C 1 tA h13 h14 rfl)))) (fun h04 => stop p B 0 tA tC h04 rfl) (fun h04 =>
    fan p t 0 5 rfl (fun h05 =>
    fan p t 1 3 rfl (fun h13 => stop p A 3 tB tC h13 rfl) (fun h13 =>
    fan p t 1 4 rfl (fun h14 =>
    fan p t 1 5 rfl (fun h15 => stop p A 5 tB h05 h15 rfl) (fun h15 => stop p B 1 tA h13 h15 rfl) (fun h15 =>
    fan p t 1 6 rfl (fun h16 =>
    fan p t 2 3 rfl (fun h23 => stop p A 3 tB tC h23 rfl) (fun h23 => stop p B 3 tC h13 h23 rfl) (fun h23 =>
    fan p t 2 4 rfl (fun h24 => stop p A 4 tB h14 h24 rfl) (fun h24 =>
    fan p t 2 5 rfl (fun h25 => stop p A 5 tB h05 h25 rfl) (fun h25 => stop p B 2 tA h24 h25 rfl) (fun h25 => stop p C 2 tA h23 h25 rfl)) (fun h24 => stop p C 2 tA h23 h24 rfl))) (fun h16 => stop p B 1 tA h13 h16 rfl) (fun h16 => stop p C 1 tA h15 h16 rfl))) (fun h14 => stop p B 1 tA h13 h14 rfl) (fun h14 => stop p C 4 tB h04 h14 rfl)) (fun h13 =>
    fan p t 1 5 rfl (fun h15 => stop p A 5 tB h05 h15 rfl) (fun h15 =>
    fan p t 1 4 rfl (fun h14 =>
    fan p t 1 6 rfl (fun h16 =>
    fan p t 2 3 rfl (fun h23 => stop p A 3 tB tC h23 rfl) (fun h23 =>
    fan p t 2 4 rfl (fun h24 => stop p A 4 tB h14 h24 rfl) (fun h24 => stop p B 2 tA h23 h24 rfl) (fun h24 => stop p C 4 tB h04 h24 rfl)) (fun h23 => stop p C 3 tB h13 h23 rfl)) (fun h16 => stop p B 1 tA h15 h16 rfl) (fun h16 => stop p C 1 tA h13 h16 rfl)) (fun h14 => stop p B 1 tA h15 h14 rfl) (fun h14 => stop p C 1 tA h13 h14 rfl)) (fun h15 => stop p C 1 tA h13 h15 rfl))) (fun h05 => stop p B 0 tA tC h05 rfl) (fun h05 => stop p C 0 tA h04 h05 rfl))

theorem caset1 : DenyT t1 := by
  intro g p t
  have tA := topHit p t.x
  have tB := topHit p t.y
  have tC := topHit p t.z
  exact
    fan p t 0 5 rfl (fun h05 =>
    fan p t 0 6 rfl (fun h06 => stop p A 0 tB h05 h06 rfl) (fun h06 =>
    fan p t 1 3 rfl (fun h13 => stop p A 3 tB tC h13 rfl) (fun h13 =>
    fan p t 1 5 rfl (fun h15 => stop p A 5 tC h05 h15 rfl) (fun h15 => stop p B 1 tA h13 h15 rfl) (fun h15 =>
    fan p t 1 4 rfl (fun h14 =>
    fan p t 1 6 rfl (fun h16 =>
    fan p t 2 3 rfl (fun h23 => stop p A 3 tB tC h23 rfl) (fun h23 => stop p B 3 tC h13 h23 rfl) (fun h23 =>
    fan p t 2 6 rfl (fun h26 => stop p A 6 tC h16 h26 rfl) (fun h26 => stop p B 6 tC h06 h26 rfl) (fun h26 => stop p C 2 tA h23 h26 rfl))) (fun h16 => stop p B 1 tA h13 h16 rfl) (fun h16 => stop p C 1 tA h15 h16 rfl)) (fun h14 => stop p B 1 tA h13 h14 rfl) (fun h14 => stop p C 1 tA h15 h14 rfl))) (fun h13 =>
    fan p t 1 5 rfl (fun h15 => stop p A 5 tC h05 h15 rfl) (fun h15 =>
    fan p t 1 4 rfl (fun h14 =>
    fan p t 1 6 rfl (fun h16 =>
    fan p t 2 3 rfl (fun h23 => stop p A 3 tB tC h23 rfl) (fun h23 =>
    fan p t 2 4 rfl (fun h24 => stop p A 4 tB h14 h24 rfl) (fun h24 => stop p B 2 tA h23 h24 rfl) (fun h24 =>
    fan p t 2 5 rfl (fun h25 => stop p A 5 tC h05 h25 rfl) (fun h25 => stop p B 2 tA h23 h25 rfl) (fun h25 => stop p C 2 tA h24 h25 rfl))) (fun h23 => stop p C 3 tB h13 h23 rfl)) (fun h16 => stop p B 1 tA h15 h16 rfl) (fun h16 => stop p C 1 tA h13 h16 rfl)) (fun h14 => stop p B 1 tA h15 h14 rfl) (fun h14 => stop p C 1 tA h13 h14 rfl)) (fun h15 => stop p C 1 tA h13 h15 rfl))) (fun h06 => stop p C 0 tA tB h06 rfl)) (fun h05 =>
    fan p t 0 6 rfl (fun h06 =>
    fan p t 1 3 rfl (fun h13 => stop p A 3 tB tC h13 rfl) (fun h13 =>
    fan p t 1 6 rfl (fun h16 => stop p A 6 tC h06 h16 rfl) (fun h16 => stop p B 1 tA h13 h16 rfl) (fun h16 =>
    fan p t 1 4 rfl (fun h14 =>
    fan p t 1 5 rfl (fun h15 =>
    fan p t 2 3 rfl (fun h23 => stop p A 3 tB tC h23 rfl) (fun h23 => stop p B 3 tC h13 h23 rfl) (fun h23 =>
    fan p t 2 5 rfl (fun h25 => stop p A 5 tC h15 h25 rfl) (fun h25 => stop p B 5 tC h05 h25 rfl) (fun h25 => stop p C 2 tA h23 h25 rfl))) (fun h15 => stop p B 1 tA h13 h15 rfl) (fun h15 => stop p C 1 tA h16 h15 rfl)) (fun h14 => stop p B 1 tA h13 h14 rfl) (fun h14 => stop p C 1 tA h16 h14 rfl))) (fun h13 =>
    fan p t 1 5 rfl (fun h15 =>
    fan p t 1 6 rfl (fun h16 => stop p A 6 tC h06 h16 rfl) (fun h16 =>
    fan p t 1 4 rfl (fun h14 =>
    fan p t 2 3 rfl (fun h23 => stop p A 3 tB tC h23 rfl) (fun h23 =>
    fan p t 2 4 rfl (fun h24 => stop p A 4 tB h14 h24 rfl) (fun h24 => stop p B 2 tA h23 h24 rfl) (fun h24 =>
    fan p t 2 5 rfl (fun h25 => stop p A 5 tC h15 h25 rfl) (fun h25 => stop p B 2 tA h23 h25 rfl) (fun h25 => stop p C 2 tA h24 h25 rfl))) (fun h23 => stop p C 3 tB h13 h23 rfl)) (fun h14 => stop p B 1 tA h16 h14 rfl) (fun h14 => stop p C 1 tA h13 h14 rfl)) (fun h16 => stop p C 1 tA h13 h16 rfl)) (fun h15 => stop p B 5 tC h05 h15 rfl) (fun h15 => stop p C 1 tA h13 h15 rfl))) (fun h06 => stop p B 0 tA h05 h06 rfl) (fun h06 => stop p C 0 tA tB h06 rfl)) (fun h05 => stop p C 0 tA tB h05 rfl)

theorem caset2 : DenyT t2 := by
  intro g p t
  have tA := topHit p t.x
  have tB := topHit p t.y
  have tC := topHit p t.z
  exact
    fan p t 0 5 rfl (fun h05 =>
    fan p t 0 6 rfl (fun h06 => stop p A 0 tB h05 h06 rfl) (fun h06 =>
    fan p t 1 3 rfl (fun h13 =>
    fan p t 1 4 rfl (fun h14 => stop p A 1 tC h13 h14 rfl) (fun h14 => stop p B 1 tA tC h14 rfl) (fun h14 =>
    fan p t 3 6 rfl (fun h36 => stop p A 3 tB h13 h36 rfl) (fun h36 => stop p B 6 tC h06 h36 rfl) (fun h36 =>
    fan p t 2 3 rfl (fun h23 => stop p A 3 tB h13 h23 rfl) (fun h23 =>
    fan p t 2 4 rfl (fun h24 =>
    fan p t 4 6 rfl (fun h46 => stop p A 4 tB h24 h46 rfl) (fun h46 => stop p B 6 tC h06 h46 rfl) (fun h46 => stop p C 4 tB h14 h46 rfl)) (fun h24 => stop p B 2 tA h23 h24 rfl) (fun h24 => stop p C 4 tB h14 h24 rfl)) (fun h23 => stop p C 3 tB h36 h23 rfl)))) (fun h13 => stop p B 1 tA tC h13 rfl) (fun h13 =>
    fan p t 1 4 rfl (fun h14 =>
    fan p t 3 5 rfl (fun h35 => stop p A 5 tC h05 h35 rfl) (fun h35 =>
    fan p t 2 5 rfl (fun h25 => stop p A 5 tC h05 h25 rfl) (fun h25 => stop p B 5 tC h35 h25 rfl) (fun h25 =>
    fan p t 2 4 rfl (fun h24 => stop p A 4 tB h14 h24 rfl) (fun h24 =>
    fan p t 2 3 rfl (fun h23 =>
    fan p t 3 6 rfl (fun h36 => stop p A 3 tB h23 h36 rfl) (fun h36 => stop p B 6 tC h06 h36 rfl) (fun h36 => stop p C 3 tB h13 h36 rfl)) (fun h23 => stop p B 2 tA h24 h23 rfl) (fun h23 => stop p C 2 tA h25 h23 rfl)) (fun h24 => stop p C 2 tA h25 h24 rfl))) (fun h35 => stop p C 3 tB h13 h35 rfl)) (fun h14 => stop p B 1 tA tC h14 rfl) (fun h14 => stop p C 1 tA h13 h14 rfl))) (fun h06 => stop p C 0 tA tB h06 rfl)) (fun h05 =>
    fan p t 0 6 rfl (fun h06 =>
    fan p t 1 3 rfl (fun h13 =>
    fan p t 1 4 rfl (fun h14 => stop p A 1 tC h13 h14 rfl) (fun h14 => stop p B 1 tA tC h14 rfl) (fun h14 =>
    fan p t 3 5 rfl (fun h35 => stop p A 3 tB h13 h35 rfl) (fun h35 => stop p B 5 tC h05 h35 rfl) (fun h35 =>
    fan p t 2 3 rfl (fun h23 => stop p A 3 tB h13 h23 rfl) (fun h23 =>
    fan p t 2 4 rfl (fun h24 =>
    fan p t 4 5 rfl (fun h45 => stop p A 4 tB h24 h45 rfl) (fun h45 => stop p B 5 tC h05 h45 rfl) (fun h45 => stop p C 4 tB h14 h45 rfl)) (fun h24 => stop p B 2 tA h23 h24 rfl) (fun h24 => stop p C 4 tB h14 h24 rfl)) (fun h23 => stop p C 3 tB h35 h23 rfl)))) (fun h13 => stop p B 1 tA tC h13 rfl) (fun h13 =>
    fan p t 1 4 rfl (fun h14 =>
    fan p t 3 5 rfl (fun h35 =>
    fan p t 2 3 rfl (fun h23 => stop p A 3 tB h35 h23 rfl) (fun h23 =>
    fan p t 2 4 rfl (fun h24 => stop p A 4 tB h14 h24 rfl) (fun h24 => stop p B 2 tA h23 h24 rfl) (fun h24 =>
    fan p t 2 5 rfl (fun h25 => stop p A 5 tC h35 h25 rfl) (fun h25 => stop p B 2 tA h23 h25 rfl) (fun h25 => stop p C 2 tA h24 h25 rfl))) (fun h23 => stop p C 3 tB h13 h23 rfl)) (fun h35 => stop p B 5 tC h05 h35 rfl) (fun h35 => stop p C 3 tB h13 h35 rfl)) (fun h14 => stop p B 1 tA tC h14 rfl) (fun h14 => stop p C 1 tA h13 h14 rfl))) (fun h06 => stop p B 0 tA h05 h06 rfl) (fun h06 => stop p C 0 tA tB h06 rfl)) (fun h05 => stop p C 0 tA tB h05 rfl)

theorem caset3 : DenyT t3 := by
  intro g p t
  have tA := topHit p t.x
  have tB := topHit p t.y
  have tC := topHit p t.z
  exact
    fan p t 0 5 rfl (fun h05 =>
    fan p t 0 6 rfl (fun h06 => stop p A 0 tB h05 h06 rfl) (fun h06 =>
    fan p t 1 4 rfl (fun h14 =>
    fan p t 1 6 rfl (fun h16 => stop p A 1 tC h14 h16 rfl) (fun h16 => stop p B 1 tA tC h16 rfl) (fun h16 =>
    fan p t 2 3 rfl (fun h23 => stop p A 3 tB tC h23 rfl) (fun h23 =>
    fan p t 2 4 rfl (fun h24 => stop p A 4 tB h14 h24 rfl) (fun h24 => stop p B 2 tA h23 h24 rfl) (fun h24 =>
    fan p t 2 5 rfl (fun h25 => stop p A 5 tC h05 h25 rfl) (fun h25 => stop p B 2 tA h23 h25 rfl) (fun h25 => stop p C 2 tA h24 h25 rfl))) (fun h23 =>
    fan p t 2 4 rfl (fun h24 => stop p A 4 tB h14 h24 rfl) (fun h24 =>
    fan p t 2 5 rfl (fun h25 => stop p A 5 tC h05 h25 rfl) (fun h25 => stop p B 2 tA h24 h25 rfl) (fun h25 => stop p C 2 tA h23 h25 rfl)) (fun h24 => stop p C 2 tA h23 h24 rfl)))) (fun h14 => stop p B 1 tA tC h14 rfl) (fun h14 =>
    fan p t 1 6 rfl (fun h16 =>
    fan p t 4 5 rfl (fun h45 => stop p A 5 tC h05 h45 rfl) (fun h45 =>
    fan p t 2 5 rfl (fun h25 => stop p A 5 tC h05 h25 rfl) (fun h25 => stop p B 5 tC h45 h25 rfl) (fun h25 =>
    fan p t 2 3 rfl (fun h23 => stop p A 3 tB tC h23 rfl) (fun h23 =>
    fan p t 2 4 rfl (fun h24 =>
    fan p t 2 6 rfl (fun h26 =>
    fan p t 3 6 rfl (fun h36 => stop p A 3 tB tC h36 rfl) (fun h36 => stop p B 3 tC h23 h36 rfl) (fun h36 =>
    fan p t 4 6 rfl (fun h46 => stop p A 4 tB h24 h46 rfl) (fun h46 =>
    fan p t 5 6 rfl (fun h56 => stop p A 5 tC h05 h56 rfl) (fun h56 => stop p B 5 tC h45 h56 rfl) (fun h56 =>
    let sx := permOK ⟨1,0,2,3,5,4,6⟩ rfl; end0 (swapped (renamed p sx)) (swapHit (im sx tA)) (swapHit (im sx tC)) (swapHit (im sx tB)) (swapHit (im sx h05)) (swapHit (im sx h24)) (swapHit (im sx h16)) (swapHit (im sx h26)) (swapHit (im sx h25)) (swapHit (im sx h14)) (swapHit (im sx h36)) (swapHit (im sx h56)) (swapHit (im sx h23)) (swapHit (im sx h45)) (swapHit (im sx h06)) (swapHit (im sx h46)))) (fun h46 => stop p C 4 tB h14 h46 rfl))) (fun h26 => stop p B 2 tA h23 h26 rfl) (fun h26 => stop p C 2 tA h25 h26 rfl)) (fun h24 => stop p B 2 tA h23 h24 rfl) (fun h24 => stop p C 2 tA h25 h24 rfl)) (fun h23 => stop p C 2 tA h25 h23 rfl))) (fun h45 => stop p C 4 tB h14 h45 rfl)) (fun h16 => stop p B 1 tA tC h16 rfl) (fun h16 => stop p C 1 tA h14 h16 rfl))) (fun h06 => stop p C 0 tA tB h06 rfl)) (fun h05 =>
    fan p t 0 6 rfl (fun h06 =>
    fan p t 1 4 rfl (fun h14 =>
    fan p t 1 6 rfl (fun h16 => stop p A 1 tC h14 h16 rfl) (fun h16 => stop p B 1 tA tC h16 rfl) (fun h16 =>
    fan p t 4 5 rfl (fun h45 => stop p A 4 tB h14 h45 rfl) (fun h45 => stop p B 5 tC h05 h45 rfl) (fun h45 =>
    fan p t 2 4 rfl (fun h24 => stop p A 4 tB h14 h24 rfl) (fun h24 =>
    fan p t 2 3 rfl (fun h23 => stop p A 3 tB tC h23 rfl) (fun h23 => stop p B 2 tA h24 h23 rfl) (fun h23 =>
    fan p t 2 5 rfl (fun h25 =>
    fan p t 2 6 rfl (fun h26 =>
    fan p t 3 6 rfl (fun h36 => stop p A 3 tB tC h36 rfl) (fun h36 =>
    fan p t 4 6 rfl (fun h46 => stop p A 4 tB h14 h46 rfl) (fun h46 =>
    fan p t 5 6 rfl (fun h56 => stop p A 5 tC h25 h56 rfl) (fun h56 => stop p B 5 tC h05 h56 rfl) (fun h56 =>
    let sx := permOK ⟨0,1,2,3,4,5,6⟩ rfl; end0 (renamed p sx) (im sx tA) (im sx tB) (im sx tC) (im sx h14) (im sx h25) (im sx h06) (im sx h26) (im sx h24) (im sx h05) (im sx h36) (im sx h46) (im sx h23) (im sx h45) (im sx h16) (im sx h56))) (fun h46 => stop p C 4 tB h45 h46 rfl)) (fun h36 => stop p C 3 tB h23 h36 rfl)) (fun h26 => stop p B 2 tA h24 h26 rfl) (fun h26 => stop p C 2 tA h23 h26 rfl)) (fun h25 => stop p B 2 tA h24 h25 rfl) (fun h25 => stop p C 2 tA h23 h25 rfl))) (fun h24 => stop p C 4 tB h45 h24 rfl)))) (fun h14 => stop p B 1 tA tC h14 rfl) (fun h14 =>
    fan p t 1 6 rfl (fun h16 =>
    fan p t 4 5 rfl (fun h45 =>
    fan p t 2 4 rfl (fun h24 => stop p A 4 tB h45 h24 rfl) (fun h24 =>
    fan p t 2 3 rfl (fun h23 => stop p A 3 tB tC h23 rfl) (fun h23 => stop p B 2 tA h24 h23 rfl) (fun h23 =>
    fan p t 2 5 rfl (fun h25 => stop p A 5 tC h45 h25 rfl) (fun h25 => stop p B 2 tA h24 h25 rfl) (fun h25 => stop p C 2 tA h23 h25 rfl))) (fun h24 => stop p C 4 tB h14 h24 rfl)) (fun h45 => stop p B 5 tC h05 h45 rfl) (fun h45 => stop p C 4 tB h14 h45 rfl)) (fun h16 => stop p B 1 tA tC h16 rfl) (fun h16 => stop p C 1 tA h14 h16 rfl))) (fun h06 => stop p B 0 tA h05 h06 rfl) (fun h06 => stop p C 0 tA tB h06 rfl)) (fun h05 => stop p C 0 tA tB h05 rfl)

theorem caset4 : DenyT t4 := by
  intro g p t
  have tA := topHit p t.x
  have tB := topHit p t.y
  have tC := topHit p t.z
  exact
    fan p t 1 3 rfl (fun h13 =>
    fan p t 2 3 rfl (fun h23 => stop p A 3 tB h13 h23 rfl) (fun h23 =>
    fan p t 2 4 rfl (fun h24 =>
    fan p t 1 4 rfl (fun h14 => stop p A 4 tB h24 h14 rfl) (fun h14 =>
    fan p t 1 5 rfl (fun h15 =>
    fan p t 1 6 rfl (fun h16 => stop p A 1 h13 h15 h16 rfl) (fun h16 => stop p B 1 tA h14 h16 rfl) (fun h16 =>
    fan p t 2 5 rfl (fun h25 => stop p A 5 tC h15 h25 rfl) (fun h25 => stop p B 2 tA h23 h25 rfl) (fun h25 =>
    fan p t 2 6 rfl (fun h26 =>
    fan p t 3 5 rfl (fun h35 => stop p A 3 tB h13 h35 rfl) (fun h35 =>
    fan p t 3 6 rfl (fun h36 => stop p A 3 tB h13 h36 rfl) (fun h36 => stop p B 3 h23 h35 h36 rfl) (fun h36 =>
    fan p t 4 5 rfl (fun h45 => stop p A 4 tB h24 h45 rfl) (fun h45 => stop p B 5 tC h35 h45 rfl) (fun h45 =>
    fan p t 4 6 rfl (fun h46 => stop p A 4 tB h24 h46 rfl) (fun h46 =>
    let sx := permOK ⟨0,1,2,6,5,4,3⟩ rfl; end1 (swapped (renamed p sx)) (swapHit (im sx tA)) (swapHit (im sx tC)) (swapHit (im sx tB)) (swapHit (im sx h26)) (swapHit (im sx h15)) (swapHit (im sx h24)) (swapHit (im sx h13)) (swapHit (im sx h16)) (swapHit (im sx h25)) (swapHit (im sx h45)) (swapHit (im sx h36)) (swapHit (im sx h14)) (swapHit (im sx h46)) (swapHit (im sx h23)) (swapHit (im sx h35))) (fun h46 => stop p C 4 tB h45 h46 rfl)))) (fun h35 =>
    fan p t 3 6 rfl (fun h36 => stop p A 3 tB h13 h36 rfl) (fun h36 =>
    fan p t 4 5 rfl (fun h45 => stop p A 4 tB h24 h45 rfl) (fun h45 =>
    fan p t 4 6 rfl (fun h46 => stop p A 4 tB h24 h46 rfl) (fun h46 => stop p B 4 h14 h45 h46 rfl) (fun h46 =>
    let sx := permOK ⟨0,1,2,4,3,6,5⟩ rfl; end1 (renamed p sx) (im sx tA) (im sx tB) (im sx tC) (im sx h24) (im sx h13) (im sx h26) (im sx h15) (im sx h14) (im sx h23) (im sx h36) (im sx h45) (im sx h16) (im sx h46) (im sx h25) (im sx h35))) (fun h45 => stop p C 5 h25 h35 h45 rfl)) (fun h36 => stop p C 3 tB h35 h36 rfl))) (fun h26 => stop p B 2 tA h23 h26 rfl) (fun h26 => stop p C 2 tA h25 h26 rfl)))) (fun h15 => stop p B 1 tA h14 h15 rfl) (fun h15 =>
    fan p t 1 6 rfl (fun h16 =>
    fan p t 2 6 rfl (fun h26 => stop p A 6 tC h16 h26 rfl) (fun h26 => stop p B 2 tA h23 h26 rfl) (fun h26 =>
    fan p t 2 5 rfl (fun h25 =>
    fan p t 3 5 rfl (fun h35 => stop p A 3 tB h13 h35 rfl) (fun h35 =>
    fan p t 3 6 rfl (fun h36 => stop p A 3 tB h13 h36 rfl) (fun h36 => stop p B 3 h23 h35 h36 rfl) (fun h36 =>
    fan p t 4 5 rfl (fun h45 => stop p A 4 tB h24 h45 rfl) (fun h45 => stop p B 5 tC h35 h45 rfl) (fun h45 =>
    fan p t 4 6 rfl (fun h46 => stop p A 4 tB h24 h46 rfl) (fun h46 =>
    let sx := permOK ⟨0,1,2,4,3,5,6⟩ rfl; end1 (renamed p sx) (im sx tA) (im sx tB) (im sx tC) (im sx h24) (im sx h13) (im sx h25) (im sx h16) (im sx h14) (im sx h23) (im sx h35) (im sx h46) (im sx h15) (im sx h45) (im sx h26) (im sx h36)) (fun h46 => stop p C 4 tB h45 h46 rfl)))) (fun h35 =>
    fan p t 3 6 rfl (fun h36 => stop p A 3 tB h13 h36 rfl) (fun h36 =>
    fan p t 4 5 rfl (fun h45 => stop p A 4 tB h24 h45 rfl) (fun h45 =>
    fan p t 4 6 rfl (fun h46 => stop p A 4 tB h24 h46 rfl) (fun h46 => stop p B 4 h14 h45 h46 rfl) (fun h46 =>
    let sx := permOK ⟨0,1,2,5,6,4,3⟩ rfl; end1 (swapped (renamed p sx)) (swapHit (im sx tA)) (swapHit (im sx tC)) (swapHit (im sx tB)) (swapHit (im sx h25)) (swapHit (im sx h16)) (swapHit (im sx h24)) (swapHit (im sx h13)) (swapHit (im sx h15)) (swapHit (im sx h26)) (swapHit (im sx h46)) (swapHit (im sx h35)) (swapHit (im sx h14)) (swapHit (im sx h45)) (swapHit (im sx h23)) (swapHit (im sx h36)))) (fun h45 => stop p C 5 h15 h35 h45 rfl)) (fun h36 => stop p C 3 tB h35 h36 rfl))) (fun h25 => stop p B 2 tA h23 h25 rfl) (fun h25 => stop p C 2 tA h26 h25 rfl))) (fun h16 => stop p B 1 tA h14 h16 rfl) (fun h16 => stop p C 1 tA h15 h16 rfl))) (fun h14 =>
    fan p t 4 5 rfl (fun h45 => stop p A 4 tB h24 h45 rfl) (fun h45 =>
    fan p t 1 5 rfl (fun h15 =>
    fan p t 1 6 rfl (fun h16 => stop p A 1 h13 h15 h16 rfl) (fun h16 =>
    fan p t 4 6 rfl (fun h46 => stop p A 4 tB h24 h46 rfl) (fun h46 => stop p B 6 tC h16 h46 rfl) (fun h46 => stop p C 4 tB h14 h46 rfl)) (fun h16 => stop p C 1 tA h14 h16 rfl)) (fun h15 => stop p B 5 tC h45 h15 rfl) (fun h15 => stop p C 1 tA h14 h15 rfl)) (fun h45 => stop p C 4 tB h14 h45 rfl))) (fun h24 => stop p B 2 tA h23 h24 rfl) (fun h24 =>
    fan p t 2 5 rfl (fun h25 =>
    fan p t 2 6 rfl (fun h26 =>
    fan p t 4 5 rfl (fun h45 => stop p A 5 tC h25 h45 rfl) (fun h45 =>
    fan p t 1 5 rfl (fun h15 => stop p A 5 tC h25 h15 rfl) (fun h15 => stop p B 5 tC h45 h15 rfl) (fun h15 =>
    fan p t 1 6 rfl (fun h16 => stop p A 6 tC h26 h16 rfl) (fun h16 =>
    fan p t 4 6 rfl (fun h46 => stop p A 6 tC h26 h46 rfl) (fun h46 => stop p B 6 tC h16 h46 rfl) (fun h46 => stop p C 4 tB h24 h46 rfl)) (fun h16 => stop p C 1 tA h15 h16 rfl))) (fun h45 => stop p C 4 tB h24 h45 rfl)) (fun h26 => stop p B 2 tA h23 h26 rfl) (fun h26 => stop p C 2 tA h24 h26 rfl)) (fun h25 => stop p B 2 tA h23 h25 rfl) (fun h25 => stop p C 2 tA h24 h25 rfl))) (fun h23 =>
    fan p t 3 5 rfl (fun h35 => stop p A 3 tB h13 h35 rfl) (fun h35 =>
    fan p t 2 5 rfl (fun h25 =>
    fan p t 1 5 rfl (fun h15 => stop p A 5 tC h25 h15 rfl) (fun h15 => stop p B 5 tC h35 h15 rfl) (fun h15 =>
    fan p t 3 6 rfl (fun h36 => stop p A 3 tB h13 h36 rfl) (fun h36 =>
    fan p t 1 6 rfl (fun h16 =>
    fan p t 2 6 rfl (fun h26 => stop p A 6 tC h16 h26 rfl) (fun h26 => stop p B 6 tC h36 h26 rfl) (fun h26 => stop p C 2 tA h23 h26 rfl)) (fun h16 => stop p B 6 tC h36 h16 rfl) (fun h16 => stop p C 1 tA h15 h16 rfl)) (fun h36 => stop p C 3 tB h23 h36 rfl))) (fun h25 => stop p B 5 tC h35 h25 rfl) (fun h25 => stop p C 2 tA h23 h25 rfl)) (fun h35 => stop p C 3 tB h23 h35 rfl))) (fun h13 =>
    fan p t 1 4 rfl (fun h14 =>
    fan p t 1 5 rfl (fun h15 =>
    fan p t 1 6 rfl (fun h16 => stop p A 1 h14 h15 h16 rfl) (fun h16 => stop p B 1 tA h13 h16 rfl) (fun h16 =>
    fan p t 2 4 rfl (fun h24 => stop p A 4 tB h14 h24 rfl) (fun h24 =>
    fan p t 2 5 rfl (fun h25 => stop p A 5 tC h15 h25 rfl) (fun h25 => stop p B 2 tA h24 h25 rfl) (fun h25 =>
    fan p t 2 3 rfl (fun h23 =>
    fan p t 2 6 rfl (fun h26 =>
    fan p t 3 5 rfl (fun h35 => stop p A 3 tB h23 h35 rfl) (fun h35 =>
    fan p t 3 6 rfl (fun h36 => stop p A 3 tB h23 h36 rfl) (fun h36 => stop p B 3 h13 h35 h36 rfl) (fun h36 =>
    fan p t 4 5 rfl (fun h45 => stop p A 4 tB h14 h45 rfl) (fun h45 => stop p B 5 tC h35 h45 rfl) (fun h45 =>
    fan p t 4 6 rfl (fun h46 => stop p A 4 tB h14 h46 rfl) (fun h46 =>
    let sx := permOK ⟨0,1,2,3,4,6,5⟩ rfl; end1 (renamed p sx) (im sx tA) (im sx tB) (im sx tC) (im sx h23) (im sx h14) (im sx h26) (im sx h15) (im sx h13) (im sx h24) (im sx h46) (im sx h35) (im sx h16) (im sx h36) (im sx h25) (im sx h45)) (fun h46 => stop p C 4 tB h45 h46 rfl)))) (fun h35 =>
    fan p t 3 6 rfl (fun h36 => stop p A 3 tB h23 h36 rfl) (fun h36 =>
    fan p t 4 5 rfl (fun h45 => stop p A 4 tB h14 h45 rfl) (fun h45 =>
    fan p t 4 6 rfl (fun h46 => stop p A 4 tB h14 h46 rfl) (fun h46 => stop p B 4 h24 h45 h46 rfl) (fun h46 =>
    let sx := permOK ⟨0,1,2,6,5,3,4⟩ rfl; end1 (swapped (renamed p sx)) (swapHit (im sx tA)) (swapHit (im sx tC)) (swapHit (im sx tB)) (swapHit (im sx h26)) (swapHit (im sx h15)) (swapHit (im sx h23)) (swapHit (im sx h14)) (swapHit (im sx h16)) (swapHit (im sx h25)) (swapHit (im sx h35)) (swapHit (im sx h46)) (swapHit (im sx h13)) (swapHit (im sx h36)) (swapHit (im sx h24)) (swapHit (im sx h45)))) (fun h45 => stop p C 5 h25 h35 h45 rfl)) (fun h36 => stop p C 3 tB h35 h36 rfl))) (fun h26 => stop p B 2 tA h24 h26 rfl) (fun h26 => stop p C 2 tA h25 h26 rfl)) (fun h23 => stop p B 2 tA h24 h23 rfl) (fun h23 => stop p C 2 tA h25 h23 rfl))) (fun h24 =>
    fan p t 2 5 rfl (fun h25 => stop p A 5 tC h15 h25 rfl) (fun h25 =>
    fan p t 4 5 rfl (fun h45 => stop p A 4 tB h14 h45 rfl) (fun h45 => stop p B 5 tC h25 h45 rfl) (fun h45 => stop p C 4 tB h24 h45 rfl)) (fun h25 => stop p C 2 tA h24 h25 rfl)))) (fun h15 => stop p B 1 tA h13 h15 rfl) (fun h15 =>
    fan p t 1 6 rfl (fun h16 =>
    fan p t 2 4 rfl (fun h24 => stop p A 4 tB h14 h24 rfl) (fun h24 =>
    fan p t 2 6 rfl (fun h26 => stop p A 6 tC h16 h26 rfl) (fun h26 => stop p B 2 tA h24 h26 rfl) (fun h26 =>
    fan p t 2 3 rfl (fun h23 =>
    fan p t 2 5 rfl (fun h25 =>
    fan p t 3 5 rfl (fun h35 => stop p A 3 tB h23 h35 rfl) (fun h35 =>
    fan p t 3 6 rfl (fun h36 => stop p A 3 tB h23 h36 rfl) (fun h36 => stop p B 3 h13 h35 h36 rfl) (fun h36 =>
    fan p t 4 5 rfl (fun h45 => stop p A 4 tB h14 h45 rfl) (fun h45 => stop p B 5 tC h35 h45 rfl) (fun h45 =>
    fan p t 4 6 rfl (fun h46 => stop p A 4 tB h14 h46 rfl) (fun h46 =>
    let sx := permOK ⟨0,1,2,5,6,3,4⟩ rfl; end1 (swapped (renamed p sx)) (swapHit (im sx tA)) (swapHit (im sx tC)) (swapHit (im sx tB)) (swapHit (im sx h25)) (swapHit (im sx h16)) (swapHit (im sx h23)) (swapHit (im sx h14)) (swapHit (im sx h15)) (swapHit (im sx h26)) (swapHit (im sx h36)) (swapHit (im sx h45)) (swapHit (im sx h13)) (swapHit (im sx h35)) (swapHit (im sx h24)) (swapHit (im sx h46))) (fun h46 => stop p C 4 tB h45 h46 rfl)))) (fun h35 =>
    fan p t 3 6 rfl (fun h36 => stop p A 3 tB h23 h36 rfl) (fun h36 =>
    fan p t 4 5 rfl (fun h45 => stop p A 4 tB h14 h45 rfl) (fun h45 =>
    fan p t 4 6 rfl (fun h46 => stop p A 4 tB h14 h46 rfl) (fun h46 => stop p B 4 h24 h45 h46 rfl) (fun h46 =>
    let sx := permOK ⟨0,1,2,3,4,5,6⟩ rfl; end1 (renamed p sx) (im sx tA) (im sx tB) (im sx tC) (im sx h23) (im sx h14) (im sx h25) (im sx h16) (im sx h13) (im sx h24) (im sx h45) (im sx h36) (im sx h15) (im sx h35) (im sx h26) (im sx h46))) (fun h45 => stop p C 5 h15 h35 h45 rfl)) (fun h36 => stop p C 3 tB h35 h36 rfl))) (fun h25 => stop p B 2 tA h24 h25 rfl) (fun h25 => stop p C 2 tA h26 h25 rfl)) (fun h23 => stop p B 2 tA h24 h23 rfl) (fun h23 => stop p C 2 tA h26 h23 rfl))) (fun h24 =>
    fan p t 2 6 rfl (fun h26 => stop p A 6 tC h16 h26 rfl) (fun h26 =>
    fan p t 4 6 rfl (fun h46 => stop p A 4 tB h14 h46 rfl) (fun h46 => stop p B 6 tC h26 h46 rfl) (fun h46 => stop p C 4 tB h24 h46 rfl)) (fun h26 => stop p C 2 tA h24 h26 rfl))) (fun h16 => stop p B 1 tA h13 h16 rfl) (fun h16 => stop p C 1 tA h15 h16 rfl))) (fun h14 => stop p B 1 tA h13 h14 rfl) (fun h14 =>
    fan p t 1 5 rfl (fun h15 =>
    fan p t 1 6 rfl (fun h16 =>
    fan p t 4 5 rfl (fun h45 => stop p A 5 tC h15 h45 rfl) (fun h45 =>
    fan p t 2 5 rfl (fun h25 => stop p A 5 tC h15 h25 rfl) (fun h25 => stop p B 5 tC h45 h25 rfl) (fun h25 =>
    fan p t 2 6 rfl (fun h26 => stop p A 6 tC h16 h26 rfl) (fun h26 =>
    fan p t 4 6 rfl (fun h46 => stop p A 6 tC h16 h46 rfl) (fun h46 => stop p B 6 tC h26 h46 rfl) (fun h46 => stop p C 4 tB h14 h46 rfl)) (fun h26 => stop p C 2 tA h25 h26 rfl))) (fun h45 => stop p C 4 tB h14 h45 rfl)) (fun h16 => stop p B 1 tA h13 h16 rfl) (fun h16 => stop p C 1 tA h14 h16 rfl)) (fun h15 => stop p B 1 tA h13 h15 rfl) (fun h15 => stop p C 1 tA h14 h15 rfl))) (fun h13 =>
    fan p t 1 4 rfl (fun h14 =>
    fan p t 1 5 rfl (fun h15 =>
    fan p t 1 6 rfl (fun h16 => stop p A 1 h14 h15 h16 rfl) (fun h16 =>
    fan p t 3 5 rfl (fun h35 => stop p A 5 tC h15 h35 rfl) (fun h35 =>
    fan p t 2 5 rfl (fun h25 => stop p A 5 tC h15 h25 rfl) (fun h25 => stop p B 5 tC h35 h25 rfl) (fun h25 =>
    fan p t 2 4 rfl (fun h24 => stop p A 4 tB h14 h24 rfl) (fun h24 =>
    fan p t 2 3 rfl (fun h23 =>
    fan p t 3 6 rfl (fun h36 => stop p A 3 tB h23 h36 rfl) (fun h36 => stop p B 6 tC h16 h36 rfl) (fun h36 => stop p C 3 tB h13 h36 rfl)) (fun h23 => stop p B 2 tA h24 h23 rfl) (fun h23 => stop p C 2 tA h25 h23 rfl)) (fun h24 => stop p C 2 tA h25 h24 rfl))) (fun h35 => stop p C 3 tB h13 h35 rfl)) (fun h16 => stop p C 1 tA h13 h16 rfl)) (fun h15 =>
    fan p t 1 6 rfl (fun h16 =>
    fan p t 3 5 rfl (fun h35 =>
    fan p t 2 3 rfl (fun h23 => stop p A 3 tB h35 h23 rfl) (fun h23 =>
    fan p t 2 4 rfl (fun h24 => stop p A 4 tB h14 h24 rfl) (fun h24 => stop p B 2 tA h23 h24 rfl) (fun h24 =>
    fan p t 2 5 rfl (fun h25 => stop p A 5 tC h35 h25 rfl) (fun h25 => stop p B 2 tA h23 h25 rfl) (fun h25 => stop p C 2 tA h24 h25 rfl))) (fun h23 => stop p C 3 tB h13 h23 rfl)) (fun h35 => stop p B 5 tC h15 h35 rfl) (fun h35 => stop p C 3 tB h13 h35 rfl)) (fun h16 => stop p B 1 tA h15 h16 rfl) (fun h16 => stop p C 1 tA h13 h16 rfl)) (fun h15 => stop p C 1 tA h13 h15 rfl)) (fun h14 =>
    fan p t 1 5 rfl (fun h15 =>
    fan p t 1 6 rfl (fun h16 =>
    fan p t 3 5 rfl (fun h35 => stop p A 5 tC h15 h35 rfl) (fun h35 =>
    fan p t 2 5 rfl (fun h25 => stop p A 5 tC h15 h25 rfl) (fun h25 => stop p B 5 tC h35 h25 rfl) (fun h25 =>
    fan p t 2 6 rfl (fun h26 => stop p A 6 tC h16 h26 rfl) (fun h26 =>
    fan p t 3 6 rfl (fun h36 => stop p A 6 tC h16 h36 rfl) (fun h36 => stop p B 6 tC h26 h36 rfl) (fun h36 => stop p C 3 tB h13 h36 rfl)) (fun h26 => stop p C 2 tA h25 h26 rfl))) (fun h35 => stop p C 3 tB h13 h35 rfl)) (fun h16 => stop p B 1 tA h14 h16 rfl) (fun h16 => stop p C 1 tA h13 h16 rfl)) (fun h15 => stop p B 1 tA h14 h15 rfl) (fun h15 => stop p C 1 tA h13 h15 rfl)) (fun h14 => stop p C 1 tA h13 h14 rfl))

theorem noNet {g : Table} (p : Net g) : False := by
  rcases fork p with ⟨l,q⟩|t
  · exact sixQuartets p q caseq0 caseq1 caseq2 caseq3 caseq4 caseq5
  exact fiveTriples p t caset0 caset1 caset2 caset3 caset4

end GridProof
end

/-! ## Excluding the grid profile -/

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace GridProof
open PackingBound Row

/-- The public input has only the usual graph-partition hypotheses. Rows of Y
    are vertices (0..14 in row-major order, 15..21 exterior), columns are K₄s. -/
def pos : Row → Vec | A => fun i => i | B => fun i => 5+i | C => fun i => 10+i
def rowNum : Row → Nat | A => 0 | B => 1 | C => 2

def unpack (Y : PackingBound.Mat) : Table := ⟨fun r i => Y (pos r i),fun z => Y (15+z)⟩

theorem cellIndex (r : Row) {i : Nat} (hi : i<5) :
    pos r i < 22 ∧ G.tag (pos r i) = G.Label.cell (rowNum r) i := by
  cases r <;> apply fiveCases (i:=i) hi <;> exact ⟨by decide,rfl⟩

theorem extIndex {z : Nat} (hz : z<7) : 15+z < 22 ∧ G.tag (15+z) = G.Label.ext z := by
  rw [Nat.add_comm]; exact ⟨Nat.add_lt_add_right hz 15,rfl⟩

theorem distinctRow {r s : Row} (n : r≠s) : rowNum r ≠ rowNum s := by
  cases r <;> cases s <;> first | exact False.elim (n rfl) | decide

theorem distinctCell {i j : Nat} (hi : i<5) (hj : j<5) {r s : Row}
    (d : rowNum r ≠ rowNum s ∨ i ≠ j) : pos r i ≠ pos s j := by
  intro eq
  have h := congrArg G.tag eq
  rw [(cellIndex r hi).2,(cellIndex s hj).2] at h
  have f : ∀ a b c d, G.Label.cell a b = G.Label.cell c d → a=c ∧ b=d := by
    intro a b c d t; cases t; exact ⟨rfl,rfl⟩
  exact Or.elim d (fun a => a (f _ _ _ _ h).1) (fun a => a (f _ _ _ _ h).2)

variable {Y : PackingBound.Mat} (p : Cover4 31 G.ban Y)
include p

theorem ordinary {i j : Nat} (hi : i<22) (hj : j<22) (ne : i≠j) (ok : ¬ G.ban i j) : dot (Y i) (Y j)=1 := by
  obtain ⟨b,e⟩ := p.edge i hi j hj ne
  rcases leOne b with x|x
  · exact False.elim (ok (e.mp x))
  exact x

theorem inter {r s : Row} (d : r≠s) {i j : Nat} (hi : i<5) (hj : j<5) :
    dot (Y (pos r i)) (Y (pos s j)) + unitAt i j = 1 := by
  have hn := distinctRow d
  have ne := distinctCell (r:=r) (s:=s) hi hj (.inl hn)
  have l := cellIndex r hi; have k := cellIndex s hj
  by_cases e : i=j
  · have h := (p.edge _ l.1 _ k.1 ne).2.mpr (by
      unfold G.ban; rw [l.2,k.2]; exact Or.inr e)
    change dot _ _ = 0 at h
    rw [h,e,atSame]
  rw [atOther e]
  apply ordinary p l.1 k.1 ne
  unfold G.ban; rw [l.2,k.2]; exact fun x => Or.elim x hn e

theorem netOfCover : Net (unpack Y) := by
  refine ⟨fun r _ hi => p.bit _ (cellIndex r hi).1,fun _ hz => p.bit _ (extIndex hz).1,?_,?_,?_,?_,?_,?_⟩
  · intro l hl
    have f := p.size l hl
    unfold col at f
    rw [splitTotal 15 7,splitTotal 10 5,splitTotal 5 5] at f
    exact f
  · intro r i hi j hj d
    have x := cellIndex r hi; have y := cellIndex r hj
    exact (p.edge _ x.1 _ y.1 (distinctCell hi hj (.inr d))).2.mpr (by
      unfold G.ban; rw [x.2,y.2]; exact Or.inl rfl)
  · intro r s d i hi j hj
    exact (p.edge _ (cellIndex r hi).1 _ (cellIndex s hj).1 (distinctCell hi hj (.inl (distinctRow d)))).1
  · intro r s d i hi
    have e := congrTotal (fun _ hj => inter p d hi hj)
    rw [addTotal,totalUnit hi,flat] at e
    exact Nat.succ.inj e
  · intro r i hi z hz
    have a := cellIndex r hi; have b := extIndex hz
    apply ordinary p a.1 b.1
    · intro e; have t := congrArg G.tag e; rw [a.2,b.2] at t; cases t
    · unfold G.ban; rw [a.2,b.2]; exact fun f => f
  intro u hu v hv ne
  apply ordinary p (extIndex hu).1 (extIndex hv).1 (fun e => ne (eqCancelL e))
  unfold G.ban; rw [(extIndex hu).2]; exact fun f => f

omit p in
/-- Unconditional nonexistence, in the same interface as PackingBound.G.canonical. -/
theorem noGrid (Y : PackingBound.Mat) (c : Cover4 31 G.ban Y) : False := noNet (netOfCover c)

omit p in
theorem noGridBranch {X : PackingBound.Mat} (c : Packing X) (g : Grid X) : False := noGrid _ (G.canonical c g)

/-- Constructive decision for every matrix of 31 candidate blocks. -/
def rejectGrid (Y : PackingBound.Mat) : Decidable (Cover4 31 G.ban Y) := .isFalse (noGrid Y)

end GridProof
end

/-! ## Counting words and computing Hamming distances -/

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

/-! Constant-weight binary codes. A code is an arbitrary subset of the
    Boolean cube, represented by its membership predicate. -/
namespace ConstantWeight

abbrev Word (n : Nat) := Fin n → Bool
abbrev Code (n : Nat) := Word n → Prop

def weight {n : Nat} (v : Word n) := (List.ofFn v).countP id

def hamming {n : Nat} (u v : Word n) := (List.ofFn (fun i => u i != v i)).countP id

def IsCode {n : Nat} (C : Code n) (d w : Nat) : Prop :=
  (∀ v, C v → weight v = w) ∧ ∀ u, C u → ∀ v, C v → u ≠ v → d ≤ hamming u v

def prepend {n : Nat} (b : Bool) (v : Word n) : Word (n+1) :=
  Fin.cases (motive:=fun _ => Bool) b v

def cube : (n : Nat) → List (Word n)
  | 0 => [fun _ => false]
  | n+1 => (cube n).map (prepend false) ++ (cube n).map (prepend true)

theorem contains {n : Nat} (v : Word n) : v ∈ cube n := by
  induction n with
  | zero =>
    have z : v = fun _ => false := funext fun i => Fin.elim0 i
    rw [z,cube]; exact List.mem_cons_self
  | succ n ih =>
    let t : Word n := fun i => v i.succ
    have e : prepend (v 0) t = v := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => rfl
    rw [cube,List.mem_append,List.mem_map,List.mem_map]
    cases h : v 0 with
    | false => rw [h] at e; exact Or.inl ⟨t,ih t,e⟩
    | true => rw [h] at e; exact Or.inr ⟨t,ih t,e⟩

theorem distinct (n : Nat) : (cube n).Nodup := by
  induction n with
  | zero => simp [cube]
  | succ n ih =>
    have part (b : Bool) : ((cube n).map (prepend b)).Nodup := by
      apply List.Pairwise.map (prepend b) _ ih
      intro a c ne e
      exact ne (funext fun i => congrFun e i.succ)
    rw [cube,List.nodup_append]
    refine ⟨part false,part true,?_⟩
    intro x hx y hy
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    intro e; exact Bool.noConfusion (show false = true from congrFun e 0)

open Classical in
noncomputable def elements {n : Nat} (C : Code n) := (cube n).filter (fun v => decide (C v))

noncomputable def card {n : Nat} (C : Code n) := (elements C).length

theorem mem_elements {n : Nat} {C : Code n} {v : Word n} : v ∈ elements C ↔ C v := by
  simp only [elements,List.mem_filter,contains,true_and,decide_eq_true_eq]

theorem elements_distinct {n : Nat} (C : Code n) : (elements C).Nodup :=
  List.Pairwise.filter _ (distinct n)

theorem card_of_listing {n : Nat} {C : Code n} (L : List (Word n)) (nd : L.Nodup)
    (h : ∀ v, v ∈ L ↔ C v) : card C = L.length :=
  ((List.perm_ext_iff_of_nodup (elements_distinct C) nd).mpr
    (fun v => mem_elements.trans (h v).symm)).length_eq

theorem card_le {n : Nat} (C : Code n) : card C ≤ (cube n).length :=
  (elements_distinct C).length_le_of_subset (fun _ _ => contains _)

open Classical in
/-- Search cardinalities downwards from an upper bound. -/
noncomputable def greatest (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | m+1 => if P (m+1) then m+1 else greatest P m

noncomputable def A (n d w : Nat) :=
  greatest (fun m => ∃ C : Code n, IsCode C d w ∧ card C = m) (cube n).length

theorem greatest_eq {P : Nat → Prop} {n k : Nat} (h : P k) (le : k ≤ n)
    (upper : ∀ j, P j → j ≤ k) : greatest P n = k := by
  induction n with
  | zero => rw [greatest]; omega
  | succ n ih =>
    rw [greatest]; split <;> rename_i e
    · exact Nat.le_antisymm (upper _ e) le
    · apply ih; exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne le (fun g => e (Eq.mp (congrArg P g) h)))

theorem value {n d w k : Nat}
    (attain : ∃ C : Code n, IsCode C d w ∧ card C = k)
    (upper : ∀ C : Code n, IsCode C d w → card C ≤ k) : A n d w = k := by
  obtain ⟨C,v,rfl⟩ := attain
  exact greatest_eq (P:=fun m => ∃ D : Code n, IsCode D d w ∧ card D = m) ⟨C,v,rfl⟩
    (card_le C) (by rintro _ ⟨D,e,rfl⟩; exact upper _ e)

open PackingBound

theorem countCoordinates {n : Nat} (v : Word n) (f : Nat → Nat)
    (e : ∀ i : Fin n, (v i).toNat = f i.val) : weight v = total n f := by
  induction n with
  | zero => rw [weight,List.ofFn_zero,List.countP_nil]; rfl
  | succ n ih =>
    have z := ih (fun i => v i.castSucc) (fun i => e i.castSucc)
    unfold weight at *
    rw [List.ofFn_succ_last,List.countP_append,z,List.countP_cons,List.countP_nil,total]
    have a := e (Fin.last n)
    change (v (Fin.last n)).toNat = f n at a
    rw [← a]; cases v (Fin.last n) <;> rfl

theorem countDistance {X : Mat} {x y : Nat} {u v : Word 39}
    (e : ∀ i : Fin 39, (u i).toNat = X x i.val) (f : ∀ i : Fin 39, (v i).toNat = X y i.val) :
    hamming u v = distance X x y := by
  apply countCoordinates (fun i => u i != v i)
  intro i
  rw [← e,← f]; cases u i <;> cases v i <;> rfl

theorem noSelf {n : Nat} (u : Word n) : hamming u u = 0 := by
  rw [← sumZero n]; exact countCoordinates (fun i => u i != u i) _ (fun i => by simp)

def fromMatrix (X : Mat) (x : Nat) : Word 39 := fun i => decide (X x i.val = 1)

theorem readMatrix {n : Nat} {X : Mat} (v : Binary n X) {x : Nat} (hx : x < n) (i : Fin 39) :
    (fromMatrix X x i).toNat = X x i.val := by
  unfold fromMatrix
  rcases leOne (v.bit _ hx _ i.isLt) with g|g <;> rw [g] <;> rfl

theorem booleanWitness {n : Nat} (h : Attains n) : ∃ C : Code 39, IsCode C 12 7 ∧ card C = n := by
  obtain ⟨X,v⟩ := h
  let L := List.ofFn (fun i : Fin n => fromMatrix X i.val)
  have far (i : Nat) (hi : i < n) (j : Nat) (hj : j < n) (ne : i ≠ j) :
      12 ≤ hamming (fromMatrix X i) (fromMatrix X j) := by
    rw [countDistance (readMatrix v hi) (readMatrix v hj)]; exact v.far i hi j hj ne
  have nd : L.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt g
    unfold L at *
    rw [List.getElem_ofFn,List.getElem_ofFn] at g
    rw [List.length_ofFn] at hi hj
    have a := far _ hi _ hj (Nat.ne_of_lt lt)
    change fromMatrix X i = fromMatrix X j at g
    rw [g,noSelf] at a; omega
  refine ⟨fun a => a ∈ L,⟨?_,?_⟩,(card_of_listing L nd (fun _ => Iff.rfl)).trans List.length_ofFn⟩
  · intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact (countCoordinates _ _ (readMatrix v i.isLt)).trans (v.weight _ i.isLt)
  · intro a ha b hb ne
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
    exact far _ i.isLt _ j.isLt (fun h => ne (congrArg (fromMatrix X) h))

def toMatrix (L : List (Word 39)) : Mat := fun x i =>
  if hx : x < L.length then if hi : i < 39 then (L[x] ⟨i,hi⟩).toNat else 0 else 0

theorem readWords {L : List (Word 39)} {x : Nat} (hx : x < L.length) (i : Fin 39) :
    (L[x] i).toNat = toMatrix L x i.val := by
  unfold toMatrix; rw [dite_eq_left hx,dite_eq_left i.isLt]

theorem matrixOfCode {C : Code 39} (v : IsCode C 12 7) : Attains (card C) := by
  let L := elements C
  have ok (i : Nat) (hi : i < L.length) : C L[i] := mem_elements.mp (List.getElem_mem hi)
  have nd := List.pairwise_iff_getElem.mp (elements_distinct C)
  change Attains L.length
  refine ⟨toMatrix L,⟨?_,?_,?_⟩⟩
  · intro x hx i hi
    rw [← readWords hx ⟨i,hi⟩]; exact Bool.toNat_le _
  · intro x hx
    exact (countCoordinates _ _ (readWords hx)).symm.trans (v.1 _ (ok _ hx))
  · intro x hx y hy ne
    rw [← countDistance (readWords hx) (readWords hy)]
    apply v.2 _ (ok _ hx) _ (ok _ hy)
    rcases Nat.lt_or_gt_of_ne ne with h|h
    · exact nd _ _ hx hy h
    · exact Ne.symm (nd _ _ hy hx h)

theorem booleanIff (n : Nat) : Attains n ↔ ∃ C : Code 39, IsCode C 12 7 ∧ card C = n := by
  refine ⟨booleanWitness,?_⟩
  rintro ⟨C,v,rfl⟩; exact matrixOfCode v

end ConstantWeight
end

/-! ## Lanes -/

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Prism
open PackingBound

def Has (v i : Nat) : Prop := Nat.testBit v i = true

@[simp] theorem has_zero (i : Nat) : ¬ Has 0 i := by simp [Has]
@[simp] theorem has_union (a b i : Nat) : Has (union a b) i ↔ Has a i ∨ Has b i := by
  change Has (a ||| b) i ↔ _
  simp [Has]
@[simp] theorem has_inter (a b i : Nat) : Has (inter a b) i ↔ Has a i ∧ Has b i := by
  change Has (a &&& b) i ↔ _
  simp [Has]
@[simp] theorem has_bit (j i : Nat) : Has (bit j) i ↔ i = j := by
  change Has (1 <<< j) i ↔ _
  simp [Has,Nat.shiftLeft_eq,Nat.testBit_two_pow,eq_comm]
@[simp] theorem has_ones (w i : Nat) : Has (ones w) i ↔ i < w := by
  change Has ((1 <<< w) - 1) i ↔ _
  simp [Has,Nat.shiftLeft_eq]
@[simp] theorem has_lo (v w i : Nat) : Has (lo v w) i ↔ Has v i ∧ i < w := by
  rw [show lo v w = inter v (ones w) from rfl,has_inter,has_ones]
@[simp] theorem has_sr (v j i : Nat) : Has (Nat.shiftRight v j) i ↔ Has v (j+i) := by
  change Has (v >>> j) i ↔ _
  simp [Has]
@[simp] theorem has_sl (v j i : Nat) : Has (Nat.shiftLeft v j) i ↔ j ≤ i ∧ Has v (i-j) := by
  change Has (v <<< j) i ↔ _
  simp [Has]
@[simp] theorem has_off (a j w i : Nat) : Has (atOff a j w) i ↔ Has a (j+i) ∧ i < w := by
  rw [atOff,has_lo,has_sr]
@[simp] theorem has_xor (a b i : Nat) : Has (Nat.xor a b) i ↔ ¬ (Has a i ↔ Has b i) := by
  change Has (a ^^^ b) i ↔ _
  simp only [Has,Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> decide
@[simp] theorem on_iff (v i : Nat) : on v i = true ↔ Has v i := by
  change Nat.beq ((v >>> i) &&& 1) 1 = true ↔ _
  rw [Nat.beq_eq, Nat.and_comm]
  unfold Has Nat.testBit
  have h : 1 &&& (v >>> i) ≤ 1 := Nat.and_le_left
  simp only [bne_iff_ne]
  omega
@[simp] theorem eqn_iff (x y : Nat) : eqn x y = true ↔ x = y := by rw [eqn,Nat.beq_eq]

theorem has_ne {a i : Nat} (h : Has a i) : a ≠ 0 := by
  intro e; subst a; exact has_zero _ h

theorem has_sub {a b i : Nat} (h : subMask a b = true) (hi : Has a i) : Has b i := by
  have e := (eqn_iff _ _).mp h
  exact ((has_inter _ _ _).mp (e.symm ▸ hi : Has (inter a b) i)).2

theorem low_bound (a w : Nat) : lo a w < 2^w := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  apply Bool.eq_false_iff.mpr
  exact fun h => Nat.not_lt_of_ge hi ((has_lo _ _ _).mp h).2

theorem bounded {a w i : Nat} (h : a < 2^w) (hi : Has a i) : i < w := by
  apply Nat.lt_of_not_ge
  intro hw
  have z := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h
    (Nat.pow_le_pow_right (by decide : 0 < 2) hw))
  exact Bool.noConfusion (hi.symm.trans z)

/-- An assertion about one lane inside a row of fixed width. -/
theorem has_ins {w i : Nat} (hi : i < w) (v p x : Nat) (hv : ∀ j, Has v j → j < w) :
    Has (ins w v p) (w*x+i) ↔ x = p ∧ Has v i := by
  change Has (Nat.shiftLeft v (w*p)) _ ↔ _
  rw [has_sl]
  constructor
  · rintro ⟨h,h'⟩
    have u := hv _ h'
    have a : x = p := by
      rcases Nat.lt_trichotomy x p with l|e|l
      · have z := Nat.mul_le_mul_left w l
        rw [Nat.mul_succ] at z; omega
      · exact e
      · have z := Nat.mul_le_mul_left w l
        rw [Nat.mul_succ] at z; omega
    subst x; exact ⟨rfl,by simpa using h'⟩
  · rintro ⟨rfl,h⟩; exact ⟨by omega,by simpa using h⟩

theorem ins_at {w v i : Nat} (x : Nat) (h : Has v i) : Has (ins w v x) (w*x+i) := by
  rw [ins,has_sl]; exact ⟨Nat.le_add_right _ _, by simpa using h⟩

theorem below {n : Nat} {f : Nat → Bool} (a : allBelow n f = true) {i : Nat} (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBelow,Bool.and_eq_true] at a
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|l
    · subst i; exact a.1
    · exact ih a.2 l

theorem inJoin {n j i : Nat} {f : Nat → Nat} (hi : i < n) (a : Has (f i) j) :
    Has (joinBelow n f) j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [joinBelow,has_union]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|l
    · subst i; exact Or.inl a
    · exact Or.inr (ih l)

theorem ofJoin {n j : Nat} {f : Nat → Nat} (a : Has (joinBelow n f) j) :
    ∃ i, i < n ∧ Has (f i) j := by
  induction n with
  | zero => exact False.elim (has_zero _ a)
  | succ n ih =>
    rw [joinBelow,has_union] at a
    rcases a with u|u
    · exact ⟨n,Nat.lt_succ_self _,u⟩
    · obtain ⟨i,hi,h⟩ := ih u; exact ⟨i,by omega,h⟩

theorem count_bits (v n : Nat) : countBits v n = total n (fun i => (on v i).toNat) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [countBits, total, ih]

theorem has_meet {w i v : Nat} (hi : i < w) (h : ∀ x, x < 16 → Has v (w*x+i)) :
    Has (meet w v) i := by
  have halve {n m a d : Nat} (e : m = n+n) (u : ∀ x, x < m → Has a (d*x+i)) :
      ∀ x, x < n → Has (allAt d a) ((2*d)*x+i) := by
    intro x hx
    rw [allAt,has_inter,has_sr,Nat.mul_comm 2 d,Nat.mul_assoc]
    constructor
    · exact u _ (by omega)
    · rw [← Nat.add_assoc,Nat.add_comm d,← Nat.mul_succ]
      exact u _ (by omega)
  have u := halve (n:=1) rfl (halve (n:=2) rfl (halve (n:=4) rfl (halve (n:=8) rfl h)))
  have z := u 0 (by decide)
  simp only [Nat.mul_zero,Nat.zero_add,← Nat.mul_assoc] at z
  exact (has_lo _ _ _).mpr ⟨z,hi⟩

end Prism
end

/-! ## Pascal recursion for selector masks -/

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace Prism
open PackingBound PackingBound.Scan

/-- In the two halves of Pascal's recursion the columns are disjoint. -/
theorem choiceBound {n k i j : Nat} (a : Has (choices n k i) j) : j < binom n k := by
  induction n generalizing k j with
  | zero => exact False.elim (has_zero _ a)
  | succ n ih =>
    rw [choices] at a; rw [binom]
    split at a <;> rename_i e
    · exact False.elim (has_zero _ a)
    rw [ite_eq_right e]
    rw [has_union,has_sl] at a
    rcases a with u | ⟨le,u⟩
    · exact Nat.lt_of_lt_of_le (ih u) (Nat.le_add_right _ _)
    split at u
    · have := (has_ones _ _).mp u; omega
    · have := ih u; omega

/-- Every binary selector of the given cardinality has a simultaneous
    bit position. No completeness property of a generated table is assumed. -/
theorem choiceExists {n k : Nat} {s : Nat → Nat} (cap : ∀ i, i < n → s i ≤ 1)
    (sz : total n s = k) : ∃ j, j < binom n k ∧
      ∀ i, Has (choices n k i) j ↔ i < n ∧ s i = 1 := by
  induction n generalizing k with
  | zero =>
    change 0 = k at sz; subst k
    refine ⟨0,by decide,fun i => ?_⟩
    rw [choices]; simp
  | succ n ih =>
    have cap' : ∀ i, i < n → s i ≤ 1 := fun i hi => cap i (by omega)
    change total n s + s n = k at sz
    by_cases h : k = 0
    · rw [h] at sz ⊢
      refine ⟨0,?_,fun i => ?_⟩
      · rw [binom,ite_eq_left (by rfl)]; decide
      · rw [choices,ite_eq_left (by rfl)]
        constructor
        · exact fun a => False.elim (has_zero _ a)
        · rintro ⟨hi,e⟩
          have t := pointLe s hi
          rw [total] at t; omega
    have ne : ¬ eqn k 0 = true := fun a => h ((eqn_iff _ _).mp a)
    rw [binom,ite_eq_right ne]
    rcases leOne (cap n (by omega)) with e|e
    · obtain ⟨j,hj,hj'⟩ := ih cap' (show total n s = k by omega)
      refine ⟨j,by omega,fun i => ?_⟩
      rw [choices,ite_eq_right ne,has_union,has_sl,hj']
      by_cases b : i=n
      · subst i; simp [e,Nat.not_le.mpr hj]
      · rw [or_iff_left (fun z => Nat.not_le.mpr hj z.1)]
        exact and_congr (by omega) Iff.rfl
    · obtain ⟨j,hj,hj'⟩ := ih cap' (show total n s = k-1 by omega)
      refine ⟨binom n k + j,by omega,fun i => ?_⟩
      rw [choices,ite_eq_right ne,has_union,has_sl,or_iff_right (fun z =>
          Nat.not_lt_of_ge (Nat.le_add_right _ _) (choiceBound z)), and_iff_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]
      by_cases b : i=n
      · subst i; rw [ite_eq_left (eqn_iff _ _ |>.mpr rfl),has_ones]; simp [hj,e]
      · rw [ite_eq_right (fun z => b ((eqn_iff _ _).mp z)),hj']
        exact and_congr (by omega) Iff.rfl

def Point (a : Tr) (x : Nat) := x = a.x ∨ x = a.y ∨ x = a.z

def Occ : List Tr → Nat → Nat → Prop
  | [], _, _ => False
  | a::_, 0, x => Point a x
  | _::ts, i+1, x => Occ ts i x

def InPair (b p x : Nat) := x = atOff b (8*p) 4 ∨ x = atOff b (8*p+4) 4

theorem put3_at {x v j w : Nat} {a : Tr} (p : Point a x) (h : Has v j) :
    Has (put3 w v a.x a.y a.z) (w*x+j) := by
  rw [put3,put2,has_union,has_union]
  rcases p with rfl|rfl|rfl
  · exact Or.inl (Or.inl (ins_at _ h))
  · exact Or.inl (Or.inr (ins_at _ h))
  · exact Or.inr (ins_at _ h)

theorem coverAt {x j i w : Nat} {f : Nat → Nat} {ts : List Tr}
    (k : Nat) (p : Occ ts i x) (h : Has (f (k+i)) j) : Has (cover w f ts k) (w*x+j) := by
  induction ts generalizing k i with
  | nil => cases p
  | cons a ts ih =>
    rw [cover,has_union]
    cases i with
    | zero => exact Or.inl (put3_at (a := a) p h)
    | succ i => exact Or.inr (ih (k+1) p (by rw [show k+1+i = k+(i+1) by omega]; exact h))

theorem oneAt {x j i w : Nat} {ts : List Tr} (p : Occ ts i x) (h : j < w) :
    Has (oneTr w ts i) (w*x+j) := by
  induction ts generalizing i with
  | nil => cases p
  | cons a ts ih =>
    cases i with
    | zero => rw [oneTr,ite_eq_left (by rfl)]; exact put3_at (a:=a) p ((has_ones _ _).mpr h)
    | succ i => rw [oneTr,ite_eq_right (by rw [eqn_iff]; omega)]; exact ih p

theorem pairAt {x b p w j : Nat} (m : InPair b p x) (h : j < w) :
    Has (pairMask w b p) (w*x+j) := by
  rw [pairMask,put2,has_union]
  rcases m with rfl|rfl
  · exact Or.inl (ins_at _ ((has_ones _ _).mpr h))
  · exact Or.inr (ins_at _ ((has_ones _ _).mpr h))

structure Placed (d : Data) (b : Nat) (ts : List Tr) : Prop where
  valid : Valid d
  pairs : ∀ p, p < 6 → ∀ x, x < 16 → d.B x p = 1 → InPair b p x
  triangles : ∀ i, i < 24 → ∀ x, x < 16 → d.T x i = 1 → Occ ts i x

variable {d : Data} {b p q : Nat} {ts : List Tr} {s : Nat → Nat}

theorem eligibleAt (w : Placed d b ts) (hp : p < 6) (hq : q < 6) (e : Eligible d p q s)
    {k c j : Nat} (hj : j < k) (cov : ∀ i, i < 24 → s i = 1 → ∀ x, x < 16 →
      Occ ts i x → Has c (k*x+j)) : Has (available k b c p q) j := by
  apply has_meet hj
  intro x hx; rw [has_union,has_union]
  rcases leOne (w.valid.pairs.1 _ hx _ hp) with u|u
  · rcases leOne (w.valid.pairs.1 _ hx _ hq) with v|v
    · have a := e.2.2 x hx
      rw [u,v,Nat.zero_add] at a
      obtain ⟨i,hi,ht⟩ := sumPositive (Nat.lt_of_lt_of_eq (by decide : 0 < 1) a.symm)
      have z := posBoth ht
      apply Or.inl; apply Or.inl
      exact cov i hi (Nat.le_antisymm (e.2.1 _ hi) z.2) x hx
        (w.triangles i hi x hx (Nat.le_antisymm (w.valid.triangles.1 x hx _ hi) z.1))
    · exact Or.inr (pairAt (w.pairs _ hq x hx v) hj)
  · exact Or.inl (Or.inr (pairAt (w.pairs _ hp x hx u) hj))

def full (ts : List Tr) := cover 10626 (choices 24 4) ts 0

theorem fourAt (w : Placed d b ts) (hp : p < 6) (hq : q < 6) (e : Eligible d p q s) :
    ∃ j, Has (available 10626 b (full ts) p q) j ∧
      ∀ i, Has (choices 24 4 i) j ↔ i < 24 ∧ s i = 1 := by
  obtain ⟨j,hj,hh⟩ := choiceExists e.2.1 (factorSize w.valid hp hq e)
  have len : binom 24 4 = 10626 := by decide +kernel
  rw [len] at hj
  refine ⟨j,eligibleAt w hp hq e hj ?_,hh⟩
  intro i hi u x _ v
  exact coverAt 0 v (by rw [Nat.zero_add]; exact (hh i).mpr ⟨hi,u⟩)

theorem threeAt (w : Placed d b ts) (hp : p < 6) (hq : q < 6) (e : Eligible d p q s)
    {t : Nat} (ht : t < 24) (pick : s t = 1) :
    ∃ j, Has (available 2024 b (union (cover 2024 (choices 24 3) ts 0) (oneTr 2024 ts t)) p q) j := by
  let r := fun i => if i=t then 0 else s i
  have cap : ∀ i, i < 24 → r i ≤ 1 := by
    intro i hi; unfold r; split; decide; exact e.2.1 _ hi
  have eq : total 24 s = total 24 r + total 24 (unitAt t) := by
    rw [← addTotal]; apply congrTotal
    intro i _
    by_cases h : i = t
    · subst i; simp [r,pick,atSame]
    · simp [r,h,atOther (Ne.symm h)]
  rw [factorSize w.valid hp hq e,totalUnit ht] at eq
  obtain ⟨j,hj,hh⟩ := choiceExists cap (show total 24 r = 3 by omega)
  have len : binom 24 3 = 2024 := by decide +kernel
  rw [len] at hj
  refine ⟨j,eligibleAt w hp hq e hj ?_⟩
  intro i hi u x _ v
  rw [has_union]
  by_cases h : i=t
  · subst i; exact Or.inr (oneAt v hj)
  · exact Or.inl (coverAt 0 v (by rw [Nat.zero_add]; exact (hh i).mpr ⟨hi,by simp [r,h,u]⟩))

end Prism
end

/-! ## Labels -/

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Prism
open PackingBound PackingBound.Scan

abbrev Perm (n : Nat) (f : Nat → Nat) := Injects n n f

theorem chain {n : Nat} {f g : Nat → Nat} (a : Perm n f) (b : Perm n g) :
    Perm n (fun i => f (g i)) :=
  ⟨fun i hi => a.bound _ (b.bound i hi),fun i hi j hj e =>
   b.inj i hi j hj (a.inj _ (b.bound i hi) _ (b.bound j hj) e)⟩

def flipAt (a b i : Nat) := if i = b then a else if i = a then b else i

@[simp] theorem flip_last (a b : Nat) : flipAt a b b = a := by simp [flipAt]
@[simp] theorem flip_first (a b : Nat) : flipAt a b a = b := by unfold flipAt; split <;> simp_all
@[simp] theorem flip_fixed {a b i : Nat} (ha : i ≠ a) (hb : i ≠ b) : flipAt a b i = i := by
  simp [flipAt,ha,hb]

theorem flip_perm {a b n : Nat} (ha : a < n) (hb : b < n) : Perm n (flipAt a b) := by
  have e (i : Nat) : flipAt a b (flipAt a b i) = i := by
    by_cases h : i = a
    · subst i; simp
    by_cases g : i = b
    · subst i; simp
    rw [flip_fixed h g,flip_fixed h g]
  constructor
  · intro i hi; unfold flipAt; split; exact ha; split; exact hb; exact hi
  · intro i _ j _ h; exact (e i).symm.trans ((congrArg (flipAt a b) h).trans (e j))

def rename (d : Data) (r l b t : Nat → Nat) : Data :=
  ⟨fun x i => d.Q (r x) (l i),fun x p => d.B (r x) (b p),fun x j => d.T (r x) (t j)⟩

variable {d : Data} {r l b t : Nat → Nat}

theorem colsRen {n k : Nat} {X : Mat} (v : Columns X n k)
    (a : Perm 16 r) (c : Perm n l) : Columns (fun x i => X (r x) (l i)) n k :=
  ⟨fun x hx i hi => v.1 _ (a.bound x hx) _ (c.bound i hi), fun i hi =>
    (relabel a (fun x => X x (l i))).trans (v.2 _ (c.bound i hi))⟩

theorem multRen {n : Nat} (c : Perm n l) (X : Mat) (x y : Nat) :
    multiplicity n (fun u i => X u (l i)) x y = multiplicity n X x y :=
  relabel c (fun i => X x i * X y i)

theorem validRen (v : Valid d) (a : Perm 16 r) (c : Perm 7 l) (e : Perm 6 b) (f : Perm 24 t) :
    Valid (rename d r l b t) := by
  refine ⟨colsRen (X:=d.Q) v.quads a c,colsRen (X:=d.B) v.pairs a e,
    colsRen (X:=d.T) v.triangles a f,?_,?_⟩
  · intro x hx
    change total 7 (fun i => d.Q (r x) (l i)) = 1 + total 6 (fun i => d.B (r x) (b i)) ∧
      total 6 (fun i => d.B (r x) (b i)) ≤ 3
    rw [relabel c (d.Q (r x)),relabel e (d.B (r x))]
    exact v.row _ (a.bound _ hx)
  · intro x hx y hy ne
    unfold rename multiplicity; dsimp only
    rw [relabel c (fun i => d.Q (r x) i * d.Q (r y) i),
      relabel e (fun i => d.B (r x) i * d.B (r y) i),
      relabel f (fun i => d.T (r x) i * d.T (r y) i)]
    exact v.partition _ (a.bound _ hx) _ (a.bound _ hy) (fun h => ne (a.inj _ hx _ hy h))

theorem inversePerm {n : Nat} (h : Perm n b) : ∃ g, Perm n g ∧ ∀ i, i < n → b (g i) = i := by
  let g := fun i => pick n (fun j => unitAt (b j) i)
  have u (i : Nat) (hi : i < n) : g i < n ∧ b (g i) = i := by
    have a := hitCount h (f:=fun _ => 1) (fun _ _ => rfl) ((flat n 1).trans (Nat.one_mul _)) i hi
    have z := pickGood (show 0 < hits n b i by rw [a]; decide)
    exact ⟨z.1,positiveUnit z.2⟩
  exact ⟨g,⟨fun i hi => (u i hi).1,fun i hi j hj e =>
    (u i hi).2.symm.trans ((congrArg b e).trans (u j hj).2)⟩,fun i hi => (u i hi).2⟩

theorem relabelsRen (d : Data) (l : Nat → Nat) (a : Perm 16 r) (e : Perm 6 b) (f : Perm 24 t) :
    Nonempty (Relabels (rename d r l b t) d) := by
  obtain ⟨g,hg,inv⟩ := inversePerm e
  refine ⟨⟨r,g,t,a,hg,f,?_,fun _ _ _ _ => rfl⟩⟩
  intro x _ i hi
  change d.B (r x) i = d.B (r x) (b (g i))
  rw [inv i hi]

theorem pullCut (a : Perm 16 r) (e : Perm 6 b) (f : Perm 24 t)
    (h : Cut (rename d r l b t)) : Cut d := by
  obtain ⟨g⟩ := relabelsRen d l a e f
  exact transportCut g h

/-- Removing a marked point from a binary column drops its sum by one. -/
theorem removeOne {X : Nat → Nat} {x n : Nat} (hx : x < 16) (ex : X x = 1)
    (cap : ∀ i, i < 16 → X i ≤ 1) (size : total 16 X = n+1) :
    ∃ Y, (∀ i, i < 16 → Y i ≤ 1) ∧ total 16 Y = n ∧
      ∀ i, i < 16 → (Y i = 1 ↔ X i = 1 ∧ i ≠ x) := by
  let Y := fun i => if i=x then 0 else X i
  refine ⟨Y,?_,?_,?_⟩
  · intro i hi; unfold Y; split; decide; exact cap _ hi
  · have a : total 16 X = total 16 Y + total 16 (unitAt x) := by
      rw [← addTotal]; apply congrTotal
      intro i _; by_cases eq : i = x
      · subst i; simp [Y,ex,atSame]
      · simp [Y,eq,atOther (Ne.symm eq)]
    rw [totalUnit hx,size] at a; omega
  · intro i _; by_cases eq : i=x <;> simp [Y,eq]

theorem pairComplete {X : Nat → Nat} {x : Nat} (hx : x < 16) (ex : X x = 1)
    (cap : ∀ i, i < 16 → X i ≤ 1) (size : total 16 X = 2) :
    ∃ y, y < 16 ∧ x ≠ y ∧ X y = 1 ∧ ∀ i, i < 16 → (X i = 1 ↔ i = x ∨ i = y) := by
  obtain ⟨Y,capY,sizeY,h⟩ := removeOne (n:=1) hx ex cap size
  obtain ⟨y,hy,ey⟩ := sumPositive (show 0 < total 16 Y by omega)
  have g := (h _ hy).mp (Nat.le_antisymm (capY _ hy) ey)
  refine ⟨y,hy,Ne.symm g.2,g.1,fun i hi => ⟨?_,?_⟩⟩
  · intro e
    by_cases z : i=x
    · exact Or.inl z
    · have a := (h _ hi).mpr ⟨e,z⟩
      exact Or.inr (uniqueEntry hi hy (Nat.le_of_eq sizeY) (by omega) ey)
  · rintro (rfl|rfl); exact ex; exact g.1

theorem triComplete {X : Nat → Nat} {x y : Nat} (hx : x < 16) (hy : y < 16) (ne : x ≠ y)
    (ex : X x = 1) (ey : X y = 1) (cap : ∀ i, i < 16 → X i ≤ 1) (size : total 16 X = 3) :
    ∃ z, z < 16 ∧ x ≠ z ∧ y ≠ z ∧ X z = 1 ∧
      ∀ i, i < 16 → (X i = 1 ↔ i = x ∨ i = y ∨ i = z) := by
  obtain ⟨Y,capY,sizeY,h⟩ := removeOne (n:=2) hx ex cap size
  obtain ⟨z,hz,ny,ez,c⟩ := pairComplete hy ((h _ hy).mpr ⟨ey,Ne.symm ne⟩) capY sizeY
  obtain ⟨wx,nx⟩ := (h _ hz).mp ez
  refine ⟨z,hz,Ne.symm nx,ny,wx,fun i hi => ⟨?_,?_⟩⟩
  · intro e
    by_cases a : i=x
    · exact Or.inl a
    · exact Or.inr ((c i hi).mp ((h i hi).mpr ⟨e,a⟩))
  · rintro (rfl|rfl|rfl); exact ex; exact ey; exact wx

end Prism
end

/-! ## Cuts -/

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
namespace Prism
open PackingBound PackingBound.Scan

variable {d : Data} {b p q t u : Nat} {ts : List Tr} {s : Nat → Nat}

theorem turn (e : Eligible d p q s) : Eligible d q p s := by
  refine ⟨Ne.symm e.1,e.2.1,fun x hx => ?_⟩
  rw [Nat.add_comm (d.B x q)]; exact e.2.2 x hx

theorem cutMiss (w : Placed d b ts) (h : miss b ts t = true) : Cut d := by
  unfold miss at h
  rw [Bool.and_eq_true] at h
  have ht : t < 24 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true h.1)
  have no {a l : Nat} (ha : a < 6) (hl : l < a) (v : Nat → Nat) (e : Eligible d a l v)
      (f : v t = 1) : False := by
    obtain ⟨j,hj⟩ := threeAt w ha (by omega) e ht f
    exact has_ne hj ((eqn_iff _ _).mp (below (below h.2 ha) hl))
  apply Cut.missing t ht
  intro a ha l hl v e f
  rcases Nat.lt_or_gt_of_ne e.1 with z|z
  · exact no hl z v (turn e) f
  · exact no ha z v e f

theorem cutDeficient (w : Placed d b ts) {r : Nat} (h : deficient b ts p r = true) : Cut d := by
  unfold deficient at h
  rw [Bool.and_eq_true] at h
  have hp : p < 6 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true h.1)
  have unique (a : Nat) (ha : a < 6) (v : Nat → Nat) (e : Eligible d p a v) : a = r := by
    have k := below h.2 ha
    rw [Bool.or_eq_true,Bool.or_eq_true,eqn_iff,eqn_iff,eqn_iff] at k
    rcases k with (ep|er)|m
    · exact False.elim (e.1 ep.symm)
    · exact er
    · obtain ⟨j,hj,_⟩ := fourAt w hp ha e
      exact False.elim (has_ne hj m)
  exact .deficient p hp (fun a ha z hz v r' e f => (unique a ha v e).trans (unique z hz r' f).symm)

def Represents (s : Nat → Nat) (j : Nat) := ∀ i, Has (choices 24 4 i) j ↔ i < 24 ∧ s i = 1

theorem nbrAt (w : Placed d b ts) (hp : p < 6) (a : Adjacent d p q s) :
    ∃ v j, Separate s v ∧ Has (nbr b (full ts) p q) j ∧ Represents v j := by
  obtain ⟨r,hr,np,nq,v,e,dj⟩ := a
  obtain ⟨j,hj,rep⟩ := fourAt w hp hr e
  refine ⟨v,j,dj,?_,rep⟩
  unfold nbr; apply inJoin hr
  rw [ite_eq_right (by rw [Bool.or_eq_true,eqn_iff,eqn_iff]; exact fun k => k.elim np nq)]
  exact hj

/-- The chosen bit supplies a triangle common to two purportedly disjoint
    factors. Only containment in the auxiliary masks is required. -/
theorem noBlock (w : Placed d b ts) (hp : p < 6) (hq : q < 6)
    (ap : Adjacent d p q s) (aq : Adjacent d q p s) {j : Nat} (rep : Represents s j)
    (h : Has (blocked b (full ts) p q u) j) : False := by
  unfold blocked at h; dsimp only at h
  generalize hn : (if on u 20 then nbr b (full ts) q p else nbr b (full ts) p q) = n at h
  split at h <;> rename_i ht
  · rw [has_inter,has_inter,has_inter] at h
    have partners : ∃ v k, Separate s v ∧
        Has (if on u 20 then nbr b (full ts) q p else nbr b (full ts) p q) k ∧ Represents v k := by
      split
      · exact nbrAt w hq aq
      · exact nbrAt w hp ap
    obtain ⟨v,k,sp,hk,rk⟩ := partners
    rw [hn] at hk
    have g := has_sub ht hk
    rw [has_union,has_union,has_union] at g
    have hit {i : Nat} (a : Has (sel u i) j) (a' : Has (sel u i) k) : False := by
      have r := (rep _).mp a
      exact sp _ r.1 r.2 ((rk _).mp a').2
    exact g.elim (fun z => z.elim (hit h.1.1) (hit h.1.2))
      (fun z => z.elim (hit h.2.1) (hit h.2.2))
  · exact has_zero _ h

theorem noChord (w : Placed d b ts) (hp : p < 6) (hq : q < 6)
    (a : Supported d p q) (h : chord b (full ts) p q u = true) : False := by
  obtain ⟨v,e,l,r⟩ := a
  obtain ⟨j,hj,rep⟩ := fourAt w hp hq e
  unfold chord at h; rw [Bool.or_eq_true,eqn_iff] at h
  rcases h with z|z
  · exact has_ne hj z
  · exact ((has_union _ _ _).mp (has_sub z hj)).elim
      (noBlock w hp hq l r rep) (noBlock w hp hq l r rep)

theorem cutUnbalanced (w : Placed d b ts) (h : unbalanced b ts u = true) : Cut d := by
  unfold unbalanced at h
  rw [Bool.and_eq_true,eqn_iff,count_bits] at h
  let part := fun i => (on u i).toNat
  have across (a : Nat) (ha : a < 6) (l : Nat) (hl : l < a) (s : Supported d a l) :
      part a + part l = 1 := by
    have k := below (below h.2 ha) hl
    rw [Bool.or_eq_true] at k
    rcases k with e|e
    · unfold part; cases x : on u a <;> cases y : on u l <;> rw [x,y] at e <;> first | rfl | cases e
    · exact False.elim (noChord w ha (by omega) s e)
  apply Cut.unbalanced part h.1
  intro a ha l hl s
  rcases Nat.lt_or_ge l a with z|z
  · exact across a ha l z s
  · obtain ⟨v,e,p',q'⟩ := s
    rw [Nat.add_comm]; exact across l hl a (Nat.lt_of_le_of_ne z e.1) ⟨v,turn e,q',p'⟩

theorem terminalSound (w : Placed d b ts) {c : Nat} (h : terminal b ts c = true) : Cut d := by
  unfold terminal at h; dsimp only at h
  split at h
  · exact cutMiss w h
  · split at h
    · exact cutDeficient w h
    · exact cutUnbalanced w h

end Prism
end

/-! ## Completeness of the triangle search -/

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Prism
open PackingBound PackingBound.Scan

def Edge (a x y : Nat) := Has a (16*x+y)

/-- `a` is the support of a simple residual edge multiplicity. The diagonal
    is ignored in `f` and required to be clear in the adjacency matrix. -/
structure Realizes (a : Nat) (f : Mat) : Prop where
  small : ∀ i, i < 16 → ∀ j, j < 16 → i ≠ j → f i j ≤ 1
  mem : ∀ i, i < 16 → ∀ j, j < 16 → (Edge a i j ↔ i ≠ j ∧ 0 < f i j)

def Tile (s : Nat) (c : Nat → Nat) := ∀ i, i < 16 → ∀ j, j < 16 →
  (Edge s i j ↔ i ≠ j ∧ c i = 1 ∧ c j = 1)

theorem peel {a m : Nat} {f g : Mat} {c : Nat → Nat} (h : Realizes a f) (tile : Tile m c)
    (cap : ∀ i, i < 16 → c i ≤ 1) (step : ∀ i j, f i j = g i j + c i * c j) :
    Realizes (Nat.xor a m) g := by
  constructor
  · intro i hi j hj ne
    have q := h.small _ hi _ hj ne; rw [step] at q; omega
  intro i hi j hj
  change Has (Nat.xor a m) _ ↔ _
  rw [has_xor]
  change (¬ (Edge a i j ↔ Edge m i j)) ↔ _
  rw [h.mem i hi j hj,tile i hi j hj]
  by_cases ne : i=j
  · simp [ne]
  have q := h.small _ hi _ hj ne
  rw [step] at q ⊢
  rcases leOne (cap i hi) with u|u <;> rcases leOne (cap j hj) with v|v <;>
    rw [u,v] at q ⊢ <;> omega

theorem sideAt {w x y j : Nat} (hw : w < 16) (hx : x < 16) (hj : j < 16) (i : Nat) :
    Has (ins 16 (union (bit w) (bit x)) y) (16*i+j) ↔ i = y ∧ (j = w ∨ j = x) := by
  rw [has_ins hj,has_union,has_bit,has_bit]
  intro v hv; rw [has_union,has_bit,has_bit] at hv; omega

theorem sideTile {x y z : Nat} (hx : x < 16) (hy : y < 16) (hz : z < 16)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) {c : Nat → Nat}
    (val : ∀ i, i < 16 → (c i = 1 ↔ i=x ∨ i=y ∨ i=z)) : Tile (sides x y z) c := by
  intro i hi j hj
  rw [Edge,sides,has_union,has_union,sideAt hy hz hj,sideAt hx hz hj,sideAt hx hy hj,
    val _ hi,val _ hj]
  omega

theorem allKids {n m c z : Nat} {f : Nat → Nat → Bool} (h : kids f n m c = true) (hz : Has m z) :
    ∃ r, f z r = true := by
  induction n generalizing m c with
  | zero => cases h
  | succ n ih =>
    rw [kids] at h; dsimp only at h
    by_cases e : z = lo c 4
    · subst z; split at h
      · exact ⟨_,h⟩
      · exact ⟨_,(Bool.and_eq_true _ _ ▸ h : _ ∧ _).1⟩
    have g : Has (Nat.xor m (bit (lo c 4))) z := by
      rw [has_xor,has_bit]; exact fun w => e (w.mp hz)
    rw [ite_eq_right (fun t => has_ne g ((eqn_iff _ _).mp t))] at h
    rw [Bool.and_eq_true] at h
    exact ih h.2 g

structure TriState (d : Data) (b a k : Nat) (ts : List Tr) : Prop where
  valid : Valid d
  pairs : ∀ p, p < 6 → ∀ x, x < 16 → d.B x p = 1 → InPair b p x
  triangles : ∀ i, k ≤ i → i < 24 → ∀ x, x < 16 → d.T x i = 1 → Occ ts (i-k) x
  graph : Realizes a (multiplicity k d.T)

variable {d : Data} {a b k : Nat} {ts : List Tr}

theorem triStep (v : TriState d b a (k+1) ts) (hk : k+1 ≤ 24) {x y : Nat}
    (hx : x < 16) (hy : y < 16) (ha : Edge a x y) :
    ∃ z, Has (common a x y) z ∧ ∃ s,
      TriState s b (Nat.xor a (sides x y z)) k (⟨x,y,z⟩::ts) ∧ (Cut s → Cut d) := by
  obtain ⟨ne,hpos⟩ := (v.graph.mem _ hx _ hy).mp ha
  obtain ⟨i,hi,ui⟩ := sumPositive hpos
  have hi24 : i < 24 := by omega
  have cap := fun j hj => v.valid.triangles.1 j hj i hi24
  obtain ⟨ex,ey⟩ := posBoth ui
  have ex1 := Nat.le_antisymm (cap x hx) ex
  have ey1 := Nat.le_antisymm (cap y hy) ey
  obtain ⟨z,hz,nx,ny,ez,descr⟩ := triComplete hx hy ne ex1 ey1 cap (v.valid.triangles.2 _ hi24)
  have toz {u : Nat} (hu : u < 16) (nn : u ≠ z) (g : 0 < d.T u i) : Edge a u z := by
    apply (v.graph.mem _ hu _ hz).mpr
    exact ⟨nn,Nat.lt_of_lt_of_le (Nat.mul_pos g (Nat.le_of_eq ez.symm))
      (pointLe (fun j => d.T u j * d.T z j) hi)⟩
  have flip24 := flip_perm hi24 (show k < 24 by omega)
  let s := rename d id id id (flipAt i k)
  have last (u : Nat) : s.T u k = d.T u i := by
    change d.T u (flipAt i k k) = _; rw [flip_last]
  refine ⟨z,?_,s,⟨validRen v.valid (idInj _) (idInj _) (idInj _) flip24,v.pairs,?_,?_⟩,
    pullCut (idInj _) (idInj _) flip24⟩
  · rw [common,has_lo,has_inter,has_sr,has_sr]
    exact ⟨⟨toz hx nx ex,toz hy ny ey⟩,hz⟩
  · intro j hj j24 u hu g
    rcases Nat.eq_or_lt_of_le hj with h|h
    · subst j; rw [Nat.sub_self,Occ]; rw [last] at g
      exact (descr _ hu).mp g
    · have eq : s.T u j = d.T u j := by
        change d.T u (flipAt i k j) = _
        rw [flip_fixed (by omega) (by omega)]
      rw [eq] at g
      rw [show j-k = (j-(k+1))+1 by omega,Occ]
      exact v.triangles j h j24 u hu g
  · refine peel v.graph (sideTile hx hy hz ne nx ny descr) cap ?_
    intro l r
    have p := multRen (flip_perm hi (Nat.lt_succ_self k)) d.T l r
    change multiplicity (k+1) s.T l r = _ at p
    rw [← p]
    change multiplicity k s.T l r + s.T l k * s.T r k = _
    rw [last,last]

theorem treeSound (v : TriState d b a k ts) (hk : k ≤ 24) {c : Nat}
    (h : tree b k a ts c = true) : Cut d := by
  induction k generalizing d a ts c with
  | zero =>
    exact terminalSound ⟨v.valid,v.pairs,fun i hi => v.triangles i (Nat.zero_le i) hi⟩ h
  | succ k ih =>
    rw [tree] at h
    rw [Bool.and_eq_true,on_iff,Bool.or_eq_true] at h
    have hx : lo c 4 < 16 := low_bound _ 4
    have hy : atOff c 4 4 < 16 := low_bound _ 4
    obtain ⟨z,hz,s,w,pull⟩ := triStep v hk hx hy h.1
    have br := h.2.resolve_left (fun e => has_ne hz ((eqn_iff _ _).mp e))
    obtain ⟨r,t⟩ := allKids br hz
    exact pull (ih w (by omega) t)

def FitsGraph (d : Data) (g : Graph) := TriState d g.pairs g.adj 24 []

theorem graphSound {graphs : List Graph} (h : Sealed graphs) {g : Graph}
    (hg : g ∈ graphs) (v : FitsGraph d g) : Cut d := by
  obtain ⟨c,hc⟩ := h g hg
  exact treeSound v (Nat.le_refl _) hc

end Prism
end

/-! ## Packed -/

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Prism
open PackingBound PackingBound.Scan

/-- Exact support of a point, including absence of bits above 6. -/
def Encodes (d : Data) (w : Nat) := ∀ x, x < 16 → ∀ i,
  Has (support w x) i ↔ i < 7 ∧ d.Q x i = 1

theorem has_mark {n i : Nat} {p : Nat → Bool} : Has (mark n p) i ↔ i < n ∧ p i = true := by
  constructor
  · intro h
    obtain ⟨j,hj,z⟩ := ofJoin h
    split at z <;> rename_i a
    · rw [has_bit] at z; subst j; exact ⟨hj,a⟩
    · exact False.elim (has_zero _ z)
  · rintro ⟨hi,e⟩
    unfold mark; apply inJoin hi
    rw [ite_eq_left e,has_bit]

theorem adjacent {w x y : Nat} (hx : x < 16) (hy : y < 16) :
    Edge (adjacency w) x y ↔ compatible w x y = true := by
  have h (i : Nat) := has_ins hy (mark 16 (compatible w i)) i x
    (fun j hj => (has_mark.mp hj).1)
  constructor
  · intro a
    obtain ⟨i,_,e⟩ := ofJoin a
    obtain ⟨rfl,v⟩ := (h i).mp e
    exact (has_mark.mp v).2
  · intro a
    unfold Edge adjacency; apply inJoin hx
    exact (h x).mpr ⟨rfl,has_mark.mpr ⟨hy,a⟩⟩

theorem disjoint_masks (u v : Nat) : inter u v = 0 ↔ ∀ i, Has u i → Has v i → False := by
  constructor
  · intro e i a b; exact has_ne ((has_inter _ _ _).mpr ⟨a,b⟩) e
  · intro h
    by_cases e : inter u v = 0
    · exact e
    obtain ⟨i,g⟩ := Nat.exists_testBit_of_ne_zero e
    exact False.elim ((has_inter _ _ _).mp g |>.elim (h i))

variable {w : Nat} {d : Data}

theorem rowWeight (v : Valid d) (e : Encodes d w) {x : Nat} (hx : x < 16) :
    countBits (support w x) 7 = total 7 (d.Q x) := by
  rw [count_bits]; apply congrTotal
  intro i hi
  have h := (on_iff _ _).trans ((e x hx i).trans (and_iff_right hi))
  rcases leOne (v.quads.1 x hx i hi) with u|u
  · have z : on (support w x) i = false := Bool.eq_false_iff.mpr (fun z => by have := h.mp z; omega)
    rw [z,u]; rfl
  · rw [h.mpr u,u]; rfl

theorem compatible_iff (v : Valid d) (e : Encodes d w) {x y : Nat} (hx : x < 16) (hy : y < 16) :
    compatible w x y = true ↔ multiplicity 7 d.Q x y = 0 := by
  rw [compatible,eqn_iff,disjoint_masks]
  constructor
  · intro h
    cases Nat.eq_zero_or_pos (multiplicity 7 d.Q x y) with
    | inl z => exact z
    | inr z =>
      obtain ⟨i,hi,p⟩ := sumPositive z
      have q := posBoth p
      exact False.elim (h i ((e _ hx i).mpr ⟨hi,Nat.le_antisymm (v.quads.1 _ hx _ hi) q.1⟩)
        ((e _ hy i).mpr ⟨hi,Nat.le_antisymm (v.quads.1 _ hy _ hi) q.2⟩))
  · intro z i a b
    obtain ⟨hi,u⟩ := (e x hx i).mp a
    have l := pointLe (fun j => d.Q x j*d.Q y j) hi
    change d.Q x i * d.Q y i ≤ multiplicity 7 d.Q x y at l
    rw [z,u,((e y hy i).mp b).2] at l; omega

def leftover (d : Data) (k : Nat) (x y : Nat) :=
  multiplicity k d.B x y + multiplicity 24 d.T x y

theorem adjCorrect (v : Valid d) (e : Encodes d w) : Realizes (adjacency w) (leftover d 6) := by
  constructor
  · intro i hi j hj n; unfold leftover; have := v.partition _ hi _ hj n; omega
  intro i hi j hj
  rw [adjacent hi hj,compatible_iff v e hi hj]
  by_cases n : i=j
  · subst j
    have eq : multiplicity 7 d.Q i i = total 7 (d.Q i) := by
      apply congrTotal; intro t ht
      rcases leOne (v.quads.1 _ hi _ ht) with u|u <;> rw [u] <;> rfl
    rw [eq,(v.row _ hi).1]; omega
  · have := v.partition _ hi _ hj n; unfold leftover; omega

def Amount (l h i : Nat) := (on l i).toNat + 2 * (on h i).toNat

theorem amount_pos {l h i : Nat} : Has (union l h) i ↔ 0 < Amount l h i := by
  rw [has_union,←on_iff,←on_iff,Amount]
  cases on l i <;> cases on h i <;> decide

theorem degreeCorrect (v : Valid d) (e : Encodes d w) {x : Nat} (hx : x < 16) :
    Amount (degrees w 0) (degrees w 1) x = total 6 (d.B x) := by
  have a (i : Nat) : on (degrees w i) x = on (total 6 (d.B x)) i := by
    apply Bool.eq_iff_iff.mpr
    rw [on_iff,degrees,has_mark,and_iff_right hx,rowWeight v e hx,(v.row _ hx).1,Nat.add_sub_cancel_left]
  rw [Amount,a,a]
  have h := (v.row x hx).2
  generalize total 6 (d.B x) = n at *
  match n with
  | 0 | 1 | 2 | 3 => rfl
  | k+4 => omega

theorem top_mem {n v : Nat} (h : ∃ i, i < n ∧ Has v i) : top v n < n ∧ Has v (top v n) := by
  induction n with
  | zero => obtain ⟨_,z,_⟩ := h; omega
  | succ n ih =>
    rw [top]; split <;> rename_i e
    · exact ⟨by omega,(on_iff _ _).mp e⟩
    · obtain ⟨i,hi,t⟩ := h
      have u : i ≠ n := by intro w; subst i; exact e ((on_iff _ _).mpr t)
      have r := ih ⟨i,by omega,t⟩
      exact ⟨by omega,r.2⟩

theorem amount_step {l h r i : Nat} (p : Has r i → 0 < Amount l h i) :
    Amount (Nat.xor l r) (Nat.xor h (inter r (Nat.xor r l))) i + (on r i).toNat = Amount l h i := by
  have b : on (Nat.xor l r) i = true ↔ ¬ (on l i = true ↔ on r i = true) := by
    rw [on_iff,has_xor,on_iff,on_iff]
  have c : on (Nat.xor h (inter r (Nat.xor r l))) i = true ↔
      ¬ (on h i = true ↔ on r i = true ∧ ¬ (on r i = true ↔ on l i = true)) := by
    rw [on_iff,has_xor,has_inter,has_xor,on_iff,on_iff,on_iff]
  rw [← on_iff] at p
  unfold Amount at *
  generalize on l i = a at *; generalize on h i = d at *; generalize on r i = f at *
  generalize on (Nat.xor l r) i = e at *; generalize on (Nat.xor h (inter r (Nat.xor r l))) i = g at *
  revert a d f e g
  decide +kernel

/-- Four-bit pair endpoint slots. No write may destroy a previous slot. -/
theorem read_store (b n i v : Nat) (hv : v < 16) (blank : fieldAt b n = 0) :
    fieldAt (store b n v) i = if i=n then v else fieldAt b i := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  change Has _ _ ↔ Has _ _
  by_cases h : j < 4
  · have fit : ∀ k, Has v k → k < 4 := fun _ z => bounded hv z
    rw [fieldAt,has_off,store,has_union,has_ins h _ _ _ fit,and_iff_left h]
    by_cases a : i=n
    · subst i; rw [ite_eq_left rfl]
      have e : ¬ Has b (4*n+j) := fun z => has_ne ((has_off b (4*n) 4 j).mpr ⟨z,h⟩) blank
      simp only [e,or_false,true_and]
    · rw [ite_eq_right a,fieldAt,has_off,and_iff_left h]; simp only [a,false_and,false_or]
  · have e : ¬ Has v j := fun t => h (bounded (w:=4) hv t)
    split <;> simp only [fieldAt,has_off,h,and_false,e]

theorem read_pair (b k x y i : Nat) (hx : x < 16) (hy : y < 16)
    (z : ∀ j, j < 2*(k+1) → fieldAt b j = 0) :
    fieldAt (putPair b k x y) i = if i=2*k then x else if i=2*k+1 then y else fieldAt b i := by
  unfold putPair
  have r := read_store b (2*k+1) (2*k) y hy (z _ (by omega))
  rw [ite_eq_right (by omega),z _ (by omega)] at r
  rw [read_store _ _ _ _ hx r,read_store _ _ _ _ hy (z _ (by omega))]

theorem pair_fields (b i x : Nat) : InPair b i x ↔ x = fieldAt b (2*i) ∨ x = fieldAt b (2*i+1) := by
  unfold InPair fieldAt; rw [show 4*(2*i)=8*i by omega,show 4*(2*i+1)=8*i+4 by omega]

theorem sidePair {x y : Nat} (hx : x < 16) (hy : y < 16) (xy : x ≠ y)
    {c : Nat → Nat} (val : ∀ i, i < 16 → (c i = 1 ↔ i=x ∨ i=y)) : Tile (side x y) c := by
  intro i hi j hj
  have bitLt {t : Nat} (ht : t < 16) : ∀ k, Has (bit t) k → k < 16 := by
    intro k kh; rw [has_bit] at kh; omega
  rw [Edge,side,has_union,has_ins hj _ _ _ (bitLt hy),has_ins hj _ _ _ (bitLt hx),has_bit,has_bit,
    val _ hi,val _ hj]
  omega

end Prism
end

/-! ## Completeness of the pair search -/

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Prism
open PackingBound PackingBound.Scan

structure PairState (d : Data) (a l h b k : Nat) : Prop where
  valid : Valid d
  graph : Realizes a (leftover d k)
  amount : ∀ x, x < 16 → Amount l h x = total k (d.B x)
  blank : ∀ i, i < 2*k → fieldAt b i = 0
  pairs : ∀ i, k ≤ i → i < 6 → ∀ x, x < 16 → d.B x i = 1 → InPair b i x

variable {d : Data} {a l h b k : Nat}

theorem activePoint (v : PairState d a l h b (k+1)) (hk : k < 6) :
    ∃ i, i < 16 ∧ Has (union l h) i := by
  obtain ⟨x,hx,m⟩ := sumPositive (Nat.lt_of_lt_of_eq (by decide : 0 < 2) (v.valid.pairs.2 k hk).symm)
  refine ⟨x,hx,amount_pos.mpr ?_⟩
  rw [v.amount _ hx]; exact Nat.lt_of_lt_of_le m (pointLe _ (Nat.lt_succ_self k))

theorem endpointStep (v : PairState d a l h b (k+1)) {j : Nat} (hj : j < k+1) (le : j < 6) {x y : Nat}
    (descr : ∀ i, i < 16 → (d.B i j = 1 ↔ i=x ∨ i=y)) :
    ∀ i, i < 16 → Amount (Nat.xor l (endpoints x y))
      (Nat.xor h (inter (endpoints x y) (Nat.xor (endpoints x y) l))) i =
      total k (fun z => d.B i (flipAt j k z)) := by
  intro i hi
  have e : Has (endpoints x y) i ↔ d.B i j = 1 := by
    rw [endpoints,has_union,has_bit,has_bit,descr _ hi]
  have p : Has (endpoints x y) i → 0 < Amount l h i := by
    intro g; rw [v.amount _ hi]
    exact Nat.lt_of_lt_of_le (show 0 < d.B i j by rw [e.mp g]; decide) (pointLe _ hj)
  have r := amount_step p
  have u := relabel (flip_perm hj (Nat.lt_succ_self _)) (d.B i)
  rw [v.amount _ hi,← u,total,flip_last] at r
  have g : (on (endpoints x y) i).toNat = d.B i j := by
    have t := (on_iff _ _).trans e
    rcases leOne (v.valid.pairs.1 _ hi _ le) with z|z
    · have f : on (endpoints x y) i = false := Bool.eq_false_iff.mpr (fun u => by have := t.mp u; omega)
      rw [f,z]; rfl
    · rw [t.mpr z,z]; rfl
  rw [g] at r
  exact eqCancelR r

theorem pairStep (v : PairState d a l h b (k+1)) (hk : k < 6) {x : Nat}
    (hx : x < 16) (px : Has (union l h) x) :
    ∃ y, y < 16 ∧ Has (inter (graphRow a x) (union l h)) y ∧ ∃ s,
      PairState s (Nat.xor a (side x y)) (Nat.xor l (endpoints x y))
        (Nat.xor h (inter (endpoints x y) (Nat.xor (endpoints x y) l))) (putPair b k x y) k ∧
      (Cut s → Cut d) := by
  have z := amount_pos.mp px
  rw [v.amount _ hx] at z
  obtain ⟨j,hj,g⟩ := sumPositive z
  have j6 : j < 6 := by omega
  have cap := fun i hi => v.valid.pairs.1 i hi j j6
  obtain ⟨y,hy,ne,ey,descr⟩ := pairComplete hx (Nat.le_antisymm (cap x hx) g) cap (v.valid.pairs.2 _ j6)
  have p := flip_perm j6 hk
  let s := rename d id id (flipAt j k) id
  have u := read_pair b k x y
  refine ⟨y,hy,?_,s,⟨validRen v.valid (idInj _) (idInj _) p (idInj _),?_,?_,?_,?_⟩,
    pullCut (idInj _) p (idInj _)⟩
  · rw [has_inter,graphRow,has_off,amount_pos,v.amount _ hy]
    have gy : 0 < d.B y j := Nat.le_of_eq ey.symm
    refine ⟨⟨(v.graph.mem x hx y hy).mpr ⟨ne,?_⟩,hy⟩,Nat.lt_of_lt_of_le gy (pointLe _ hj)⟩
    exact Nat.lt_of_lt_of_le (Nat.mul_pos g gy)
      (Nat.le_trans (pointLe (fun i => d.B x i * d.B y i) hj) (Nat.le_add_right _ _))
  · refine peel v.graph (sidePair hx hy ne descr) cap ?_
    intro i r
    have e := multRen (flip_perm hj (Nat.lt_succ_self _)) d.B i r
    change multiplicity (k+1) s.B i r = _ at e
    unfold leftover; rw [← e]
    change multiplicity k s.B i r + (d.B i (flipAt j k k) * d.B r (flipAt j k k)) +
      multiplicity 24 d.T i r = multiplicity k s.B i r + multiplicity 24 d.T i r + _
    rw [flip_last]; omega
  · exact endpointStep v hj j6 descr
  · intro i hi
    rw [u _ hx hy v.blank,ite_eq_right (by omega),ite_eq_right (by omega),v.blank _ (by omega)]
  · intro i ki i6 x' xh val
    rw [pair_fields,u _ hx hy v.blank,u _ hx hy v.blank]
    change d.B x' (flipAt j k i) = 1 at val
    rcases Nat.eq_or_lt_of_le ki with e|e
    · subst i; rw [flip_last] at val
      rw [ite_eq_left rfl,ite_eq_right (by omega),ite_eq_left rfl]
      exact (descr _ xh).mp val
    · rw [flip_fixed (by omega) (by omega)] at val
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
      exact (pair_fields _ _ _).mp (v.pairs i e i6 x' xh val)

theorem collect_mem {v n i : Nat} {g : Graph} {f : Nat → List Graph}
    (hi : i < n) (m : Has v i) (h : g ∈ f i) : g ∈ collect v f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [collect]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|e
    · subst i; rw [ite_eq_left ((on_iff _ _).mpr m)]; exact List.mem_append.mpr (Or.inr h)
    · split
      · exact List.mem_append.mpr (Or.inl (ih e))
      · exact ih e

theorem growSound (v : PairState d a l h b k) (hk : k ≤ 6) (cert : Sealed (grow k a l h b)) :
    Cut d := by
  induction k generalizing d a l h b with
  | zero =>
    apply graphSound cert (g:=⟨a,b⟩) (by rw [grow]; exact List.mem_cons_self)
    refine ⟨v.valid,fun p hp => v.pairs p (Nat.zero_le _) hp,?_,?_⟩
    · intro i hi hi'; omega
    · have f : leftover d 0 = multiplicity 24 d.T := by
        funext i j
        change 0 + _ = _; rw [Nat.zero_add]
      exact f ▸ v.graph
  | succ k ih =>
    obtain ⟨hx,h⟩ := top_mem (activePoint v hk)
    obtain ⟨y,hy,m,s,u,p⟩ := pairStep v hk hx h
    apply p; apply ih u (by omega)
    intro g hg
    rw [grow] at cert
    exact cert g (collect_mem hy m hg)

theorem rowSound {w : Nat} (cert : Checked w) (v : Valid d) (e : Encodes d w) : Cut d := by
  apply growSound (a:=adjacency w) (l:=degrees w 0) (h:=degrees w 1) (b:=0) (k:=6)
    ⟨v,adjCorrect v e,fun _ hx => degreeCorrect v e hx,?_,?_⟩ (Nat.le_refl _) cert
  · intro i _; apply Nat.eq_of_testBit_eq; intro j
    apply Bool.eq_iff_iff.mpr; change Has _ _ ↔ Has _ _
    rw [fieldAt,has_off]; simp
  · intro i hi h; omega

end Prism
end

/-! ## Tables -/

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace Prism

/-- Blocks of 128 bits. Row i has 16 support bytes in ordinary-point order. -/
def rowBook : Nat := 0x404020201008412214110c0a06050378404020201008412114120c0a06050378404040201008222114110c0a06050378404020201010080402090503462a1c714040202010100804420a090503261c714040202010100804420c090503261a714040202010100842240c090605031a714040202010104224180c0a09060503714040202010100842240c0a09050316714040402020102218140c0a09060503714040202010412218140c0a09060503704040402010222118140c0a09060503704040202010080450120a09060503316c404020201008043012110a090605436c404020201008044114110a090603326c404020201008044114120a090603316c404020201008044130120a090603156c40402020100804411412110a0906236c4040202010080441221812090603156c4040202010080441221412110a09076c40402020100804412118120a0603156c404020201008423014110c0a0605036940402020100842241812110c0605036940402020100842241412110c0a05036940402020100842221814110c060503694040402020100814110c0a0605033269404040202010081412110c0a05032669404040202010082214110c0605031a694040202010084114110c0a06050368324040202010084114120c0a0605036831404020201008411412110c0a05036826404020201008411412110c0a06056823404020201008412214120c060503681940402020100841221412110c0605680b404020201008040212110c0503493866404020201008040218120c050349316640402020100804024814090503311a6640402020100804024814110503291a6640402020100804024112110c05380b6640402020100804024114110c03291a6640402020100804024118140a05291366404020201008040241281411031a0d664040202010080402412118140a130d66404020201008044814110a090603326540402020100804481412110906032a65404020201008044212110c090603386540402020100804421814110906032a6540402020100804421412110c09032a6540402020100804422812110906031c6540402020100804422814110906031a6540402020100804422814121109030e6540402020100804422214110c09031a6540402020100804422218141109030e65404040202010080412110906032a1c65404020100804222112110c0906036458404020100804222112110a09060564584040202010080412110a0605036449384040202010080418110a0605036449324040202010080418120a0605036449314040202010080418121106050364492a4040202010080412110a090605644338404020201008041812110a0605644329404020201008044112110a060364380d40402020100804411211090603642a1c40402020100804411812090603642a1540402020100804411812110603642a0d404020201008044112110a060364291c404020201008044118120a0603642915404020201008044112110a090664231c40402020100804411812110a0664230d40402020100804412212110a09641c074040202010080441221812090364150e4040201008040201282412110906635c404020201008040201120a054c341963404020201008040212110a09054c346340402020100804024412110a0905633c40402020100804020144120938150e6340402020100804024412110905380e63404020201008044412110a090605386340402020100844281412110a0906056340402020100844241812110a09060563404040202010080412110a090605633c404040202010081412110a0906052c63404040202010082412110a0906051c63404040202010241812110c0a09060563404040202020181412110c0a0906056340402010080402242112110a0905625c404020201008040211090503624c341a4040202010080402141109036245380e40402020100804021411090362452c1a40402020100804021811090362452c16404020201008040218110c03624529164040202010080402181411036245290e404020201008040241181105622c160b4040202010080402411814096225130e40402020101008040a0906050361523c404020201010080c0a090605036152344040202010080412110a090603614c344040202010084814110c0a0605036132404020201008481412110c060503612a404020201008040214110c090361463a404020201008040201140a614638130d404020201008040212110c056146380b4040202010080412110c0a0503614638404020201008041812110a050361462c404020201008041412110a090361462c40402020100804021211090561462a1c404020201008040201181461462a130d40402020100804021814090561462a134040202010080418141209050361462a40402020100804021814110361462a0d404020201008041412110c090361462a404020201008281412110c0a05036146404020201008044412110a090603613c404020201008044412110a060361380d40402020100804441211090603612a1c40402020100804441812090603612a1540402020100804441812110603612a0d404020201008044412110a090361261c40402020100804441812110a0361260d404020201008044212110a090605613c4040202010084214110c0a06050361384040202010423018140c0a09060503614040202010080402421814090561132e4040202010080442181412090503612e404020201008040242181105612c160b404020201008044218110a0503612c1640402020100804421812090603612c154040202010084218141209060503612c404020201008421814110a060503612c40402020100804421412110a09612c07404020201008421412110a090605612c404020201008421814110c060503612a404020201008421412110c090605612a404020201008422814110c060503611a404020201008422814120c060503611940402020100842281412110c0605610b404020201008044212110a090561261c404020201008044214110c090361261a40402020100804421814110a0361260d404020201008421814110c0a0503612640402020100804421812110c0561260b404020201008421412110c0a0905612640402020100804422412110a09611c07404020201008422414110c090603611a404020201008422414120c0a050361194040202010080442241812090361150e4040202010084224181412090503610e404020201042241814120c0a0905036140402020100842241812110c0605610b404020201042241812110c0a0906056140402020100842241412110c0a096107404020201008422214110c090605611a4040202010080442221814090561130e40402020100842221814110c0605610b404020201042221814110c0a0906056140404020201018140c0a0906050361324040402020100814120c060503612a194040402020100814120c0a05036126194040402020101814120c0a09050361264040402020102218140c0a0906056113404040202022181412110c0a0906056140402010080460242112110a0906035c40402010080460222112110a0906055c404020100860222114110c0a06050358404020106050222118140c0a090605034040202010086014110c0a06050349324040202010086014120c0a0605034931404020201008601412110c060503492a404020201008046012110a090603453c40402020100804601211090603452a1c404020201008046012110a060345291c404020201008046012110a090345261c404020201008046012110a090605433c404020201008601412110a090605432c404020201008601412110c0a06054329404020201008046012110a090643251c404020201008601412110c0a09064325404020201008604114120c0a060503394040202010604118140c0a0906050332404020201008604114120c0605032a19404020201008604114120c0a05032619404020201060411814120c0a09050326404020201008604114120c0a06052319404020201060411814120c0a09060523404020201060412218140c0a0906051340402020604122181412110c0a090605404040202060181412110c0a0906052340404020602221181412110c0a0906054040201008044128242212110906035c4040201008044128242112110a06035c4040201008044124222112110a09065c404040202010080412110a050329265c4040402010080428221211090603255c4040402010080424222112110a09075c404040202010082114120c0605032a5940404020100828222114120c06050359404040202010082114120c0a0503265940404020100824222114120c0a0503594040201008412824221412090605035840402010084128242212110c0605035840402010084128222114120c0605035840402010084124222114120c0a05035840402010084124222112110c0a060558404040201008242212110c060503582940404020100824222112110c0605580b404020201010080442210c090603553a404040202010222118140c0a090605534040201008040228242114110a03524d404020201008040211090503524c342a40402010080402302811090503524c2640402010080402282118110503524c2640402010080402282114110903524c2640402010080402282214110903524c2540402010080402242221181105524c0b40402010080402242221181109524c074040201008040230242218090503514e4040201008040201282414120951234e4040201008040224222118120905514e404020100804302422120a090503514c404020100804302421120a090603514c404020100804302221140a090603514c404020100804302221120a090605514c40402010080424222118120a0503514c4040201008042422211812090603514c40402010080424222114120a0903514c4040202010100804220a09050351463c4040202010100804020c09035146253a40402020101008040a0905035146322c40402020101008040c0a05035146322940402020101008040c0a0903514632254040202010100804420a09060551233c4040202010100842240c09060503513a4040202010100804420c0a050351293640402020101008420c0906050351342a40402020101008420c0a06050351342940402020101042280c0a09060503513440402020101008420c0a09060551342340404020201024180c0a0906050351324040402010302422180c0a09060503514040402020102814120c0a0905035126404040201028242214120c0a090503514040402020102418120c0a0906055123404040201024222118120c0a090605514040402020102422180c0a09050351164040201008040250282411090503324e4040201008040250242118090503324e4040201008040250242218090503314e4040201008040250282412110905234e4040201008040250242221180905134e4040201008045028242112110a06034d4040201008045024222118110a06034d404020100804502221110a0906034c34404020100804502422120a0905034c31404020100804503022110a0906034c25404020100804503022210a0906034c15404020100804503022210a0906054c1340402010080450282212110906034c2540402010080450242221120a05034c1940402010080450242221120a09034c154040201008045024222112110a094c07404020100850302422110c0a06050349404020100850302221140c0a0605034940402010085028242212110c0605034940402010085028222114120c0605034940402010085024222118120c0605034940402010085024222114120c0a05034940402010085024222112110c0a06054940402010085048242212110c0605032940402010085048242221120c060503194040201008504824222112110c06050b4040202010504124180c0a0906050332404020105041302422180c0a0906050340402010504128242214120c0a09050340402010504128242212110c0a09060540402010504124222118120c0a0906054040402010502422180c0a0906050331404040201050282412110c0a09060523404040201050242221180c0a090605134040201008040241242118140903324e4040201008040241242218120905314e4040201008040241302422180905134e4040201008040241242221181409134e4040402010080402242118090332154e4040201008044230242118110a06034d404020100804422422211814110a034d40404020100804222118110a0603344d40404020100804242118110a0603324d4040402010080424222118110a03164d4040202010100804220a09054c43311640402010080430222114110a09064c4340402010080424222118121109064c434040201008042422211412110a094c43404020201010080441220906034c1a3540402020100804412218120906034c35404020201008044112110906034c342a404020201008044112110a06034c3429404020201008044112110a09064c342340402010080441222118120a05034c3440402010080441222118120906034c3440402010080441222118110a06034c3440402010080441222112110a09064c34404020201008044122120a05034c341940402020100804412212110a094c3407404020201008044121120a06034c34194040202010100804410a06034c32251940402010080441242118110a06034c3240402010080441242218120906034c3140402010080441242214120a09034c3140402010080441302422110906034c1a40402010080441302422120a05034c1940402010080441302422110a09034c1640402010080441302422120a09034c1540402010080441302421120a06034c1940402010080441302221180a05034c1640402010080441302221180a06034c1540402010080441302221120a09064c1540402010080441302221140a09064c134040201008044130222114120a094c074040201008044124222114120a034c194040201008044124222118110a034c164040201008044124222118120a034c15404020100804412422211812110a4c07404040201008042221120a05034c341940404020100804222112110a094c3407404040201008043022110906034c251a404040201008043022110a09034c2516404040201008043022210a05034c19164040402010082422211812110c06054b404020201010080421120a050349463c404020201010080402210c034946153a40402020100804022114110c0349463a404020201008040214110a0549463823404020201008040212110c054946382340402010080402222114110a0549463840402010080402222112110c05494638404020201008042812110a0503494634404020201008042218110a0503494634404020201008042118120a0503494634404020201008042112110c0a034946344040202010080402181105034946322c4040201008040228211814050349463240402010080402242118110c0349463240402010080402242118110a054946324040202010100821140c0a050349463240402020100804020112054946312a1c40402020101008040205034946312a1c4040202010080402181405034946312a4040201008040201282212054946311c4040201008040201282214054946311a404020100804022822181405034946314040202010100804220a05034946311c4040202010100804220c05034946311a4040202010100822140c0a0503494631404020201008043012110a050349462c4040201008040230282211050349461c4040201008040230282114050349461a40402010080402013024110a4946231c40402010080402013024180a4946231540402010080402302418110a0549462340402010080430242218110a0503494640402010080430242118120a0503494640402010080402302221110a0549461c40402010080402013022210c49461a1540402010080402302221110c0549461a40402010080402302221180c0349461540402010080430222118140a0503494640402010080402302221180c0549461340402010080430222114110c0a03494640402010080430222112110c0a05494640402020100804211412110a0349462c4040202010100804020149462a251c13404020201008040201181449462a251340402020100804021814110349462a254040201008040201282412114946231c404020100804020128241812494623154040201008040228222112110549461c4040201008040228222114110549461a404020100804022822211814054946134040201008042422211814110a0349464040201008042422211812110c0349464040201008042422211812110a054946404020201010084221140c060503493a404020201008422414110a0605034938404020201008422412110c0605034938404020201008422214110c0605034938404020201008422114120c0605034938404020201008422812110c0605034934404020201008422218110c06050349344040202010100842210c06050349341a4040202010100842210c0a0605493413404020201008422814110c0605034932404020201008422418110c0605034932404020201008422414110c0a05034932404020201008422118140c0605034932404020201008422114110c0a06054932404020201008422814120c06050349314040202010100842240a06050349311c4040202010100842240c06050349311a404020201008422418140a0605034931404020201008422418120c06050349314040202010100842240c0a0503493116404020201008422414120c0a05034931404020201008422218140c0605034931404020201008423014110a060503492c404020201008423014110c060503492a40402010084230242218110c0605034940402010084230242118140a0605034940402010084230242118120c0605034940402010084230242114120c0a05034940402010084230242114110c0a06034940402010084230222118140c0605034940402010084230222114110c0a0605494040202010084222181411060503492c40402020101008422411060503492a1c4040202010084224181411060503492a40402020100842241412110c0503492a40402020100842211412110c0605492a404020100842282421181412060503494040201008422422211814120c0503494040201008422422211814110c0603494040201008422422211814110a0605494040201008422422211812110c0605494040201008422422211412110c0a0549404040201008222114120c06050349384040402020100814110a06050349322c4040402020100814110c0a0603493225404040201008242118140a0605034932404040201008242114110c0a060349324040402020100824110a06050349321c4040402020100814120c06050349312a4040402020100814120c0a0503493126404040201008242218120c0605034931404040201008242214120c0a050349314040402020100822140c06050349311a404040201008302422110c060503491a404040201008302422110c0a05034916404040201008302221140c060503491a404040201008302221140c0a06054913404040202010081412110c0603492a2540404020201008241211060503492a1c4040402010082824221411060503491a404040202010082412110a060549231c40404020100824222114110c0603491a40404020100824222118140a060549134040402010082422211814120503490e4040402010082422211412110c0a49074040201008040248242114110a09324740402010080402014824221409311a4740402010080402014824221411291a4740402010080402482422211411091a47404020100804482422211412110a09474020100804024841222114110a0546384020100804024841222112110c0546384040202010080402481411090346253a4040201008040248242114110903463a40402020100804024821141103460d3a404020100804024822211409054638134040201008040248222114110546380b4040202010080402481105034632291c4040201008040248282111050346321c404020100804024828211405034632194040202010080402481109034632251c4040201008040248242111090346321c404020100804024824211809034632154040201008040248242118110346320d4040201008040248242118110546320b40402010080402483021110503462a1c4040201008040248302211050346291c4040201008040248302411090546231a40402010080402483022210905461c1340402010080402483022211105461c0b4040202010080448221211090603453c40402020100804482112110a0603453c4040201008044822211412090603453840402010080448222114110a0603453840402010080448222112110c060345384040202010080448121109060345342a404020201008044812110a0603453429404020201008044812110a09064534234040201008044822211812090603453440402010080448222118110a0603453440402010080448222112110c0a03453440402010080448222112110a090645344040202010080448221109060345341a4040202010080448221211090345340e404020201008044821120a0603453419404020201008044814110a060345322940402010080448242118110a060345324040202010080448141209060345312a404020201008044814120a09034531264040201008044824221812090603453140402010080448242214120a090345314040201008044830242211090603451a40402010080448302422110a0903451640402010080448302421120a060345194040201008044830222112090603451c40402010080448302221110a0603451c4040201008044830222114090603451a40402010080448302221110c0603451a40402010080448302221140a0603451940402010080448302221120c0603451940402010080448302221110c0a03451640402010080448302221140a090645134040201008044830222114120903450e4040201008044830222112110c06450b40402020100804481412110a034529264040201008044828222112110603451c4040201008044828222114110603451a404020100804482822211412060345194040201008044824222112110a03451c4040201008044824222114120a0345194040201008044824222118110a0345164040201008044824222118121103450e4040201008044824222118121106450b4020100804020148443022140943251a4020100804020148443022110c43251a4020100804020148443022140a4325194020100804020148443022120c4325194020100804020148442822141143251a40201008040201484428221412432519402010080402484442282118110503364020100804024844422421110903321c4020100804024844422421181103320d4020100804024844423021110905261a4020100804484441222118120a050334402010080448444122211812090603344020100804484441222118110a0603344020100804484441222112110c0a03344020100804484441302422120a0503194020100804484441302421120a0603194040201008044844222112110906033c40402010080448442221120a050334194040201008044844222112110a03340d4040201008044844222112110a0934074040201008044844302211090603251a40402010080448443022110a0903251640402010080448443022210a050319164040201008044844302221120903150e404020201008482112110c0a06054334404020201008482414120a0906054331404020201008482214120c090605433140402010084830242114120a0906054340402010084830222114110c0a06054340402020100848211412110a0605432c40402020100848241412110a0605432940402020100848221412110c060543294040201008482422211814110a0605434040201008482422211812110c0605434040201008482422211412110c0906434020100848424130242118140a0605034020100848424130242118120c0605034020100848424130242114110c0a06034020100848424130222118140c0605034020100848424130222114110c0a06054020100848424128242118141206050340402020100848412214120c060503394040201008484124221412090605033840402010084841222114120c06050338404020201008484114110a060503322c404020201008484114110c0a0603322540402010084841242118140a0605033240402010084841242114110c0a060332404020201008484124110a060503321c404020201008484124140a060503321940402020100848412414110a0603320d404020201008484114120c060503312a404020201008484114120c0a0503312640402010084841242218120c0605033140402010084841242214120c0a05033140402010084841242214120a09060531404020201008484122140c060503311a40402020100848412214120c0605310b4040201008484130242214090605031a40402010084841302422110c0605031a40402010084841302422120c0605031940402010084841302422110c0a05031640402010084841302422140a090605134040201008484130242214120905030e40402010084841302221140c0605031a40402010084841302221140c0a0605134040201008484130222114120c06050b40402020100848411412110c06032a2540402020100848412412110605032a1c40402020100848412414120605032a1940402020100848412414121106032a0d4040201008484128242214110605031a404020100848412824221412060503194040201008484124222114110c06031a4040201008484124222114120a0605194040201008484124222118140a0605134040201008484124222118141205030e4040201008484124222118141206050b404020100848412422211412110c060b404020100848412422211412110c0a074040402010084824221409060503311a4040402010084824221412090503310e4040402010084824221411060503291a4040402010084824222114120503190e404040201008040201241209312a1c47404040201008040224211211092a1c474040402010080424222112110a091c474040402010082422211412110c0a094740402020100804024114110a4638230d4040201008040241222114110c46380b40402020100804024121140a4638130d40402020100804024118110546322c0b40402020100804024112090546312a1c40402020100804024118140346312a0d40402010080402413021120905462a1c404020201008040241300905462a1c1340402010080402413022110a0546291c40402010080402413022110c0546291a40402010080402413028110a0546231c40402010080402413028110c0546231a40402010080402413028120c0546231940402010080402413028221105461c0b40402010080402413028211403461a0d4040202010100804024109462a251c13404020201008040241121109462a251c404020201008040241181409462a251340402010080402412421121109462a1c404020201008040241211814462a130d4040201008040241282412110946231c4040201008040241282414110946231a4040201008040241282418120946231540402010080402412822211411461a0d4040201008040241282221181446130d404040201008040230210905462a1c13404020201010080442210a090645133c40402020100804422112110a0906453c404020201008044212110c09034538264040202010080442241211090345380e404020201008044212110c090645382340402010080442222114110c0a03453840402010080442222112110c090645384040202010080442221411090345380e4040202010080442211412090345380e40402020100804422112110c0645380b404020201010080442210c0a034519364040202010080442181109060345322c404020201008044214110a090345322c4040202010080442181209060345312c404020201008044214120a090345312c40402020101008044209060345312a1c4040202010080442181409060345312a404020201008044214120c090345312a4040202010100804420a09034531261c4040202010100804420c09034531261a40402020100804423011090603452c1a404020201008044230110a0903452c1640402020100804423011090603452a1c404020201008044230110c0903452a16404020201008044230110a060345291c404020201008044230110c060345291a404020201008044230110c0a034529164040201008044230282411090603451a4040201008044230282211090603451c40402010080442302821110a0603451c40402010080442302821110c0603451a40402010080442302821120c060345194040202010080442211814120903452e40402020100804421812110906452c2340402020100804421412110a09452c2340402020100804422214110903452c1a40402020100804422218110903452c1640402020100804422114120a03452c1940402020100804422118110a03452c1640402020100804422118121106452c0b40402020100804422412110903452a1c40402020100804422418110903452a16404020201010080442210906452a1c1340402020100804422112110906452a1c40402020100804422118110c03452a1640402020100804422118140906452a13404020201010080442110a034529261c404020201010080442110c034529261a40402020100804421814110a0345292640402020100804421812110c0345292640402020100804422412110a0345291c40402020100804422418110a034529164040202010080442241812110345290e40402020100804422218110c034529164040202010080442221814110345290e4040202010080442281211090345261c4040202010080442281411090345261a4040201008044228242212110903451c4040201008044228242214110903451a404020100804422824221811090345164040201008044228242112110a03451c4040201008044228242114120a0345194040201008044228242118110a0345164040201008044228222112110906451c4040201008044228222114110c03451a4040201008044228222114110906451a4040201008044228222114120c0345194040201008044228222118110c034516404020100804422822211814090645134040201008044228222118141103450e4040201008044228222118141106450b404020201010080442210a0945261c1340402020100804422112110a0945261c4040202010080442211812110c45260b4040201008044224222112110a09451c4040201008044224222118121109450e404020100804422422211812110c450b404040202010080412110a090645233c40404020100804222112110a0906453c4040402010080422211412090345380e40404020100804222112110c0645380b40404020201008041209060345312a1c40404020100804302112090603452a1c404040201008043022110a060345291c404040201008043022110c060345291a404040202010080412110a034529261c40404020100804242212110a0345291c40404020100804282112110a0345261c40404020100804282114120a0345261940404020100804282221121106451c0b4040402010080428222114120345190e40402020100804442112110a0906433c404020201010084421120a090605433c4040202010080402441211094338250e404020201008044412110a0906433825404020201008442412110a09060543384040201008040244222114110943380e4040201008040244222114110a43380d40402010080444222112110c090643384040202010080402442112094338150e40402020100804442112110a0643380d404020201008442112110c0a060543384040202010104421120c0a09060543384040202010080402441812090543312e40402010080402014424120943312a1c40402020100804024412090543312a1c404020201008040201441843312a160d40402020100804024418090543312a164040202010080444181209060543312a4040202010100844220a09060543311c4040202010100844220c09060543311a4040202010104422180c0a09060543314040202010100844220c0a0905433116404020201008443012110a090605432c40402010080402443021120905432a1c40402010080402443021110906432a1c40402010080402014430110a4329261c40402010080402443022110a0543291c40402010080402014430220c43291a1540402010080402443022110c0543291a404020201008443012110c0a060543294040201008040244302811090543261a4040201008040244302811090643251a4040201008040201443028124325190e4040201008040244302822110905431e40402010080402443028211106431a0d4040201008040244302821120543190e40402010080444302821120a06054319404020201044302812110c0a09060543404020201044302118120c0a090605434040202010080402442118120943152e40402020100844211812110a0605432c40402020100844211412110a0906432c404020201008040244121109432a251c404020201008040244181109432a251640402010080402442421121109432a1c404020201008040244211811432a160d40402020100804441812110a0543292640402020100844241812110a0605432940402020100804442212110a0543291c404020201010084422110a060543291c404020201010084422110c060543291a40402020100804442218110a0543291640402020100844221814110a060543294040202010080444221812110543290e40402020100844221812110c0605432940402020100844221412110c0a0543294040201008040244282112110943261c4040201008040244282114110943261a4040201008040244282212110943251c4040201008040244282214110943251a4040201008040244282218110943251640402020100844281412110a090643254040201008044428222112110906431c40402010080402442822211411431a0d4040201008044428222114120a0543194040201008040244282221181143160d404020100804442822211812090643154040201008442822211814110a0605434040201008044428222118121106430d4040201008442822211812110c06054340402020100844282112110a0605431c40402020100844282114120a060543194040202010084428211412110a06430d40402020100804442212110a0943251c404020201010084422110c090643251a4040202010080444221812110943250e40402020100844221812110c09064325404020201010084422110c0a0943251640402020100844221412110c0a0943254040201008044424222112110a09431c404020100804442422211812110a430d4040201008442422211812110c0906434040201008442422211412110c0a09434020100804024442412221141109380e402010080402444241222114110c380b4020100804444241222114110c0a03384020100804444241222112110c09063840201008040201444241241209312a1c40201008040244424130211209052a1c40201008040244424130211109062a1c4020100804024442413022110a05291c4020100804020144424130220c291a15402010080402014442413028120c19274020100804024442413028110905261a4020100804444241302824120a0503194020100804024442413028110a05231c4020100804024442413028110906231c4020100804024442413028110c05231a4020100804020144424130281423190e4020100804024442413028120c0523194020100804020144424130281823150e4020100804024442413028221109051e40201008040244424130282211051c0b40201008040244424130282211091c074020100804444241302821120a05031c4020100804444241302821110a06031c4020100804444241302821110c06031a4020100804024442413028211205190e402010080402444241302821120c19074020100804444241302821120c0603194020100804444241302821120a0605194020100804024442413028211805130e4020100804024442413028211806130d4020100804444241302821181206030d4020100844424130282118120c0605034020100804444241302821181206050b40201008040244424124211211092a1c4020100804024442412821141109261a4020100804024442412824121109231c4020100804024442412824141109231a4020100804024442412824181109231640201008040244424128241812092315402010080444424128242112110a031c402010080444424128242114120a0319402010080444424128242118110a0316402010080444424128242118120a03154020100804444241282221121109061c4020100804024442412822211811160d402010080444424128222118120c0315402010080444424128222118120906154020100804024442412822211814130d402010080444424128222118140906134020100804024442412822211814110f4020100804444241282221181411030e40201008044442412822211814110a07402010084442412822211814110a0605402010084442412822211812110c0605402010080444424124222112110a091c40201008044442412422211812110a0d40201008044442412422211812110c0b402010084442412422211812110c0906402010084442412422211412110c0a09404020100804024442302109052a1c13404020100804024442302111092a1c074040201008040244423028110905231e40402020100804444112110a0906233c4040201008044441222112110a09063c4040202010080444412212110a09073c40402020100804444112110a0338260d40402020100804444112110a0638230d4040201008044441222114120903380e4040201008044441222114120a03380d4040201008044441222112110a06380d4040201008044441222112110c06380b4040201008044441222112110c0a38074040202010080444412212090338150e40402020100804444118110a0603322d40402020100804444112090603312a1c40402020100804444118120603312a0d40402010080444413021120906032a1c40402010080444413022120a0503291c40402010080444413022110a0603291c40402010080444413022110c0603291a40402010080444413028120a0503261940402010080444413028120a0603251940402010080444413028120a0605231940402010080444413028221106031a0d4040201008044441302822120503190e4040201008044441302821120a06031d4040202010080444412218110a03162d40402020100804444112110a0329261c40402020100804444118120a032926154040201008044441242212110a03291c4040202010080444412212110a291c074040202010080444412218120329150e4040201008044441282112110a03261c4040201008044441282114120a0326194040201008044441282212110a03251c4040201008044441282214120a0325194040201008044441282218110a03251640402010080444412822211211061c0b404020100804444128222112110a1c074040201008044441282221141203190e404020100804444128222114120a19074040201008044441282221181203150e4040201008044441282221181206150b4040402010080444222112110a09073c4040402010080444222112090338150e404040201008222114110c0a060543384040402020102812110c0a09060543344040402020102118120c0a09060543344040402020100814120a09060543312c4040402020100814120c09060543312a4040402020102418120c0a09060543314040402020102218140c0a0906054331404040201008040230110a054329261c404040201008040201300c4329261a15404040201030242118120c0a09060543404040201030222118140c0a09060543404040202010082114120a0605432c19404040202010211814120a090605432c404040202020181412110a090605432c404040202010080412110a054329261c404040202010081412110c0a05432926404040202010082412110a060543291c404040202010082214110c060543291a40404020100804022821141143261a0d4040402010080428221211090643251c4040402010080428221411090643251a404040202010281412110c0a0906432540404020100828242112110a0605431c40404020100828242114120a0605431940404020102824211814120a09060543404040202010282412110a090605431c40404020202824181412110a0906054340404020100828222114120c06054319404040202010082214110c090643251a404040202010221814110c0a09064325404040202020181412110c0a0906432540404020100824222114120c0a0543194040402010080424222118120943150e4040402010082422211814110a06430d40404020102422211814110c0a090643404040202010242118120c0a0906431540404020202421181412110c0a090643404020201010084241240c0a0503163940402020100842412414120c0a050339404020201008424114110c0a0603382540402010084241242114110c0a06033840402020100842412414110a0603380d40402020100842412412110c0605380b404020201008424114110c0a0605382340402010084241222114110c0a06053840402020100842412114120c0605380b4040202010100842410c06050334291a4040202010104241280c0a0605033419404020201042412818110c0a06050334404020201042412812110c0a090605344040202010100842410c0a06053423194040202010104241180c0a0906053423404020201042412118120c0a09060534404020201010084241240a0906051c33404020201010424124180c0a09060533404020201008040242411805312c160b404020201008044241180a0503312c16404020201008424118140a060503312c40402020100804424114120a09312c07404020201008424114120a090605312c404020201008424118140c060503312a404020201008424114120c090605312a404020201042412418140c0a09060331404020201042412418120c0a09060531404020201042412218140c0a09060531404020201008044241300a05032c1916404020201008424130140a0605032c19404020201042413018140a090605032c404020201008424130140a0906052c1340402010080402424130110a0529261c40402010080402014241300c29261a15404020201008424130140c060503291a404020201008424130140c0a0605291340402010080402424130281105261c0b40402010080402424130281106251c0b40402010080442413028110a0603251c4040201008040242413028140325190e40402010084241302824110a0605031c40402010084241302824120c0605031940402010424130282418140a0906050340402010084241302821140c0605031a404020201042413018140c0a0906032540402010424130242118140c0a09060340402010424130242118120c0a090605404020201042413024180c0a09060315404020201042413024180c0a09060513404020201042413018140c0a0906052340402010424130222118140c0a090605404020201008044241181209062c231540402020100842411814110a06052c2340402020100842412114120a06052c19404020201008044241211812062c150b40402020100842412118140a06052c1340402020100842412118141206052c0b40402020104241211814120a0906052c4040202010084241241812110c06052b404020201010080442410a0529261c1340402020100804424112110a0529261c404020201010080442410c0329261a1540402020100804424118120c0329261540402020100804424118140a0529261340402020100842411814120c0503292640402020100842411412110c0a052926404020201010084241240a0605291c1340402020100842412412110a0605291c404020201010084241240c0603291a1540402020100842412414110c0603291a40402020100842412418120c0603291540402020100842412418140a060529134040202010084241241814120503290e4040202010084241241412110c0a290740402020100842412214110c0605291a40402020100842412218140c0605291340402010080402424128211411261a0d4040201008044241282212110906251c4040201008044241282214110c03251a4040201008044241282214110906251a4040201008044241282214120c0325194040201008044241282218110c03251640402020100804424128121106251c0b40402020100842412814110c0603251a404020201010424128140c090603251a4040202010080442412814120325190e40402020100842412814120c06032519404020201010424128140c0a0603251940402020104241281814120c0906032540402020104241281814110c0a0603254040202010084241281412110c06250b40402020104241281412110c0a0906254040201008044241282412110906231c4040201008040242412824181123160d404020100804424128242112110a1c074040201008424128242112110a06051c4040201008424128242114110c06031a4040201008424128242114120c0603194040201008424128242114120a0605194040201008044241282421181203150e4040201008424128242118120c0603154040201008044241282421181206150b4040201008424128242118140a0605134040201008424128242118141206030d4040201042412824211814120c0906034040201008424128242118141206050b4040201042412824211814120a0906054040201042412824211814110c0a0603404020201010424128240a0906051c1340402020100842412824121106051c0b404020201010424128240c0a050319164040202010084241282414120503190e40402020104241282418120c0906031540402020104241282418140a090605134040202042412824181412110c0906034040202042412824181412110a0906054040202010424128241412110c0a090740402020100842412814120c060523194040201008424128222114120c0605194040201008424128222118140c06051340402020100842412214110c0906251a4040202010080442412218140925130e4040202010084241221814110c06250b40402020104241221814110c0a090625404020201010084241240c0a0523191640402020100842412414120c0a0523194040202010080442412418120923150e404020201010424124180c0a090623154040202010084241241814110a06230d40402020104241241814110c0a0906234040201008424124222114120c0a05194040201008044241242221181209150e404020100804424124222118140a130d404020100842412422211814110a060d404020100842412422211814110c060b4040201042412422211814110c0a0906404020100842412422211814110c0a074040202010084241242114120c0a19074040202010084241242118140a06130d40402020104241242118140c0a0906134040202042412421181412110c0a09064040202010424124211814120c0a0907404040202010084114120c0a0503263940404020100841242214120c0a0503394040402010084124221412090503380e40404020100841222114120c0605380b4040402020100841140a060503322c194040402020104118140a09060503322c404040201041282418140a09060503324040402020104118140c0a0906033225404040201041242118140c0a090603324040402020104124180c0a0906033215404040201041242218120c0a0906053140404020100841302412090605032a1c404040201008044130120a050329261c404040201008040241300c0329261a15404040201008413022140c060503291a404040201041302422180c0a09050316404040201041302422180c0a09060513404040202010084114120c06032a2519404040202010411814120c0a0503292640404020100841242214110c0603291a404040202010412814120c0a0503261940404020204128181412110c0a05032640404020100804412822121106251c0b4040402010080441282214120325190e40404020100841282412110a0605231c40404020100841282414120a0605231940404020100841282422141106031a0d4040402010084128242214120503190e40404020104128242218110c0a05031640404020104128242218140a090605134040402041282422181412110a0906054040402010412824221814120905030e404040202010412418120c0a0906231540404020204124181412110c0a0906234040402010084124222114120c0a19074040402010084124222118140a06130d40404020104124222118140c0a0906134040402041242221181412110c0a09064040402010412422211814120c0a09074040402020412422181412110c0a090740404040201008241209060503312a1c4040404020102422180c0a0905033116404040402020181412110c0a05032926404040402010282412110a090605231c40404040202824181412110a090605234040404028242221181412110a0906054040404020242221181412110c0a0907

def entry (i : Nat) := atOff rowBook (128*i) 128

def afterTable : Nat := 0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e0000007e007e7ee8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070e0000070e070e7ee80000000000000000000000000000000000000000000013320000133213327ee800000000000015540000155415547ee800000000000001160000011601161668000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007000e0007000e077e0ee800000000000000000000000000000000000000000013003200130032137e32e8000000000015005400150054157e54e80000000000010016000100160116166800000000000000000000000000000000000000000103030201030302173e3e28000000000105050401050504175e5e4800000000000101060001010601161668000000000111111001111110177676600000000000010112000101120116166800000000000101140001011401161668000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0000000e0007077e000e0ee80000000000000000000000000000000000000033000000320013137e003232e800000055000000540015157e005454e8000000170000001600010116001616680000000000000000000000000000000000000303000003020103173e03023e2800000505000005040105175e05045e4800000107000001060001011601061668000011110000111001111776111076600000011300000112000101160112166800000115000001140001011601141668000000010000000000000000000000000000000000000000000000000000000000030003000300020117033e033e022800050005000500040117055e055e0448000100070007000600010116011606680011001100110010011711761176106000010013001300120001011601161268000100150015001400010116011614680000000100010000000000000000000001010101010101000117171617161600000101030103030200010116011616280001010501050504000101160116164800000001000101000000000000000000000101110111111000010116011616600000000100010110000000000000000000000001000101140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000f0ffe0000000e000e0ee80000000000000000000000000000000000000033003333fe00000032003232e800000055005555fe00000054005454e8000000170017177e0000001600161668000000000000000000000000000000000000030303033f3e0000030203023e280000050505055f5e0000050405045e48000001070107177e000001060106166800001111111177760000111011107660000001130113177e0000011201121668000001150115177e0000011401141668000000010001011600000000000000000000000000000000000000000000000000030003033f033e00030002033e022800050005055f055e00050004055e0448000100070117077e000700060116066800110011117711760011001011761060000100130117137e0013001201161268000100150117157e00150014011614680000000100010116000100000000000001010101171717160101010017161600000101030117173e0103030201161628000101050117175e01050504011616480000000100010116000101000000000000010111011717760111111001161660000000010001011600010110000000000000000100010116000101140000000000000000000000000000000000000000000000000000000000000000000000000003033f0003033e0003033e000202280005055f0005055e0005055e00040448000101170007077e0007077e0006066800111177001111760011117600101060000101170013137e0013137e00121268000101170015157e0015157e001414680000000100010116000101160000000001011717010117160101171601001600000101170103173e0103173e03021628000101170105175e0105175e05041648000000010001011600010116010000000001011701111776011117761110166000000001000101160001011601100000000000010001011600010116011400000000000000000000000000000000000001170117011701160117011601160000000101170117033e0117033e033e0228000101170117055e0117055e055e044800000001000101160001011601160000000101170117117601171176117610600000000100010116000101160116100000000001000101160001011601161400000000000000000000000000000000000001011701171716011717161716160000000001000101160001011601161600000000010001011600010116011616400000000000000000000000000000000000000001000101160001011601161660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def sizeTable : Nat := 0x0117177f177f7ffe177f7ffe7ffefee80117177f177f7ffe177f7ffe7ffefee80117177f177f7ffe177f7ffe7ffefee80117177f177f7ffe177f7ffe7ffefee80117177f177f7ffe177f7ffe7ffefee80117177f177f7ffe177f7ffe7ffefee80117177f177f7ffe177f7ffe7ffefee80117177f177f7ffe177f7ffe7ffefee80117177f177f7ffe177f7ffe7ffefee80117177f177f7ffe177f7ffe7ffefee8000101170117177e0117177e177e7ee80000000100010116000101160116166800000000000000000000000000000000

def after (v : Nat) := atOff afterTable (128*v) 128
def sizes (r : Nat) := atOff sizeTable (128*r) 128

def weight (v : Nat) := countBits v 7
def priority (v : Nat) := (4 - weight v)*128 + v

def sizeCheck (r v : Nat) :=
  !(Nat.ble 2 (weight v) && Nat.ble (weight v) 4 && Nat.ble (weight v - 1) r) || on (sizes r) v

def afterCheck (v u : Nat) :=
  !(Nat.ble 2 (weight v) && Nat.ble (weight v) 4 && Nat.ble 2 (weight u) && Nat.ble (weight u) 4 &&
    Nat.ble (priority v) (priority u) && Nat.ble (weight (inter v u)) 1) || on (after v) u

theorem sizesCorrect : allBelow 13 (fun r => allBelow 128 (sizeCheck r)) = true := by decide +kernel

theorem afterCorrect : allBelow 128 (fun v => allBelow 128 (afterCheck v)) = true := by decide +kernel
end Prism
end

/-! ## Stem -/

section
set_option genInjectivity false
set_option autoImplicit false
namespace Prism

/-- Prefix of an ordered support array. Pool is a superset of every
    still unplaced nonsingleton. Rem is the unused excess over singletons. -/
structure Stem where
  n : Nat
  w : Nat
  rem : Nat
  pool : Nat

def rootStem : Stem := ⟨0,0,12,ones 128⟩

def put (w k v : Nat) := union (lo w (8*k)) (ins 8 v k)

def enter (s : Stem) (v : Nat) : Stem :=
  ⟨s.n+1, put s.w s.n v, s.rem - (weight v - 1), inter s.pool (after v)⟩

def optionsFor (s : Stem) := inter s.pool (sizes s.rem)

def slotPerm (p n : Nat) := allBelow n fun i =>
  Nat.ble (fieldAt p i + 1) n && allBelow i fun j => !(eqn (fieldAt p i) (fieldAt p j))

def image (w p l x : Nat) := mark 7 (fun i => on (support w (fieldAt p x)) (fieldAt l i))

def improves (s : Stem) (p l j : Nat) :=
  slotPerm p s.n && slotPerm l 7 && Nat.ble (j+1) s.n &&
  allBelow j (fun i => eqn (image s.w p l i) (support s.w i)) &&
  Nat.ble (priority (image s.w p l j) + 1) (priority (support s.w j))

def degree (w i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => degree w i n + (on (support w n) i).toNat

def over (s : Stem) (i : Nat) := Nat.ble (i+1) 7 && Nat.ble 5 (degree s.w i s.n)

/-- In the singleton suffix take the first column not filled to four. -/
def firstFree (w k : Nat) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let a := firstFree w k i
    if eqn a 0 then (if Nat.ble (degree w i k) 3 then bit i else 0) else a

def complete : Nat → Nat → Nat → Nat
  | 0, w, _ => w
  | m+1, w, k => complete m (put w k (firstFree w k 7)) (k+1)

def namesRow (s : Stem) (i p l : Nat) :=
  eqn s.rem 0 && Nat.ble (i+1) 1134 && slotPerm p 16 && slotPerm l 7 &&
  allBelow 16 fun x => eqn (image (complete (16-s.n) s.w s.n) p l x) (support (entry i) x)

end Prism
end

/-! ## Lexicographic minimization -/

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Prism
open PackingBound PackingBound.Scan

/-- Masks of the all-ordinary blocks through a vertex. -/
def raw (d : Data) (x : Nat) := mark 7 (fun i => eqn (d.Q x i) 1)

theorem raw_spec (d : Data) (x i : Nat) : Has (raw d x) i ↔ i < 7 ∧ d.Q x i = 1 := by
  rw [raw,has_mark,eqn_iff]

theorem raw_bound (d : Data) (x : Nat) : raw d x < 128 := by
  apply Nat.lt_pow_two_of_testBit (n:=7)
  intro i hi
  exact Bool.eq_false_iff.mpr (fun z => Nat.not_lt_of_ge hi ((raw_spec d x i).mp z).1)

theorem ofBit {x : Nat} {v : Bool} (cap : x ≤ 1) (e : v = true ↔ x = 1) : v.toNat = x := by
  rcases leOne cap with z|z
  · have a : v = false := Bool.eq_false_iff.mpr (fun g => by have := e.mp g; omega)
    rw [a,z]; rfl
  · rw [e.mpr z,z]; rfl

variable {d : Data}

theorem raw_bit (v : Valid d) {x i : Nat} (hx : x < 16) (hi : i < 7) :
    (on (raw d x) i).toNat = d.Q x i :=
  ofBit (v.quads.1 _ hx _ hi) (by rw [on_iff,raw_spec,and_iff_right hi])

theorem raw_weight (v : Valid d) {x : Nat} (hx : x < 16) :
    weight (raw d x) = 1 + total 6 (d.B x) := by
  rw [weight,count_bits,← (v.row x hx).1]
  exact congrTotal (fun _ hi => raw_bit v hx hi)

theorem raw_range (v : Valid d) {x : Nat} (hx : x < 16) :
    1 ≤ weight (raw d x) ∧ weight (raw d x) ≤ 4 := by
  rw [raw_weight v hx]; have := (v.row _ hx).2; omega

theorem crosses (v : Valid d) {x y : Nat} (hx : x < 16) (hy : y < 16) (e : x ≠ y) :
    weight (inter (raw d x) (raw d y)) ≤ 1 := by
  have a : weight (inter (raw d x) (raw d y)) = multiplicity 7 d.Q x y := by
    rw [weight,count_bits]; apply congrTotal
    intro i hi
    have s := raw_bit v hx hi; have u := raw_bit v hy hi
    have h : on (inter (raw d x) (raw d y)) i = (on (raw d x) i && on (raw d y) i) := by
      apply Bool.eq_iff_iff.mpr; rw [Bool.and_eq_true,on_iff,has_inter,on_iff,on_iff]
    rw [h,← s,← u]
    cases on (raw d x) i <;> cases on (raw d y) i <;> rfl
  rw [a]; exact supportLinear v hx hy e

/-- Lexicographic minimality among all point and quadruple names. -/
def Ordered (d : Data) : Prop :=
  ∀ r l, Perm 16 r → Perm 7 l → ∀ j, j < 16 →
    (∀ i, i < j → priority (raw (rename d r l id id) i) = priority (raw d i)) →
    priority (raw d j) ≤ priority (raw (rename d r l id id) j)

private theorem leastWitness (P : Nat → Prop) (x : Nat) (h : P x) :
    ∃ y, P y ∧ ∀ z, P z → y ≤ z := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases e : ∃ y, P y ∧ y < x
    · obtain ⟨y,u,l⟩ := e; exact ih y l u
    · exact ⟨x,h,fun z g => Nat.le_of_not_lt (fun l => e ⟨z,g,l⟩)⟩

private def rating (d : Data) (r l : Nat → Nat) (x : Nat) :=
  priority (raw (rename d r l id id) x)

private theorem bestThrough (d : Data) (n : Nat) :
    ∃ r l, Perm 16 r ∧ Perm 7 l ∧ ∀ a b, Perm 16 a → Perm 7 b → ∀ j, j < n →
    (∀ i, i < j → rating d a b i = rating d r l i) → rating d r l j ≤ rating d a b j := by
  induction n with
  | zero => exact ⟨id,id,idInj _,idInj _,fun _ _ _ _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    obtain ⟨r,l,pr,pl,h⟩ := ih
    let candidate := fun t => ∃ a b, Perm 16 a ∧ Perm 7 b ∧
      (∀ i, i < n → rating d a b i = rating d r l i) ∧ rating d a b n = t
    obtain ⟨_,⟨a,b,pa,pb,ear,rfl⟩,low⟩ := leastWitness candidate (rating d r l n)
      ⟨r,l,pr,pl,fun _ _ => rfl,rfl⟩
    refine ⟨a,b,pa,pb,?_⟩
    intro u w pu pw j hj eq
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with e|e
    · subst j; exact low _ ⟨u,w,pu,pw,fun i hi => (eq i hi).trans (ear i hi),rfl⟩
    · rw [ear j e]
      exact h u w pu pw j e (fun i hi => (eq i hi).trans (ear i (by omega)))

theorem orderable (d : Data) : ∃ r l, Perm 16 r ∧ Perm 7 l ∧ Ordered (rename d r l id id) := by
  obtain ⟨r,l,a,b,g⟩ := bestThrough d 16
  exact ⟨r,l,a,b,fun _ _ h k j hj e => g _ _ (chain a h) (chain b k) j hj e⟩

theorem sorted (o : Ordered d) {x y : Nat} (l : x ≤ y) (hy : y < 16) :
    priority (raw d x) ≤ priority (raw d y) := by
  have hx : x < 16 := by omega
  have h := o (flipAt x y) id (flip_perm hx hy) (idInj _) x hx (by
    intro i hi
    change priority (raw d (flipAt x y i)) = _
    rw [flip_fixed (by omega) (by omega)])
  change _ ≤ priority (raw d (flipAt x y x)) at h
  rw [flip_first] at h; exact h

theorem nonincreasing (v : Valid d) (o : Ordered d) {x y : Nat} (l : x ≤ y) (hy : y < 16) :
    weight (raw d y) ≤ weight (raw d x) := by
  have h := sorted o l hy; unfold priority at h
  have a := raw_bound d x; have b := raw_bound d y
  have hx : x < 16 := by omega
  have c := raw_range v hx; have e := raw_range v hy
  omega

theorem slot_inj {p n : Nat} (h : slotPerm p n = true) : Perm n (fieldAt p) := by
  unfold slotPerm at h
  have diff {i j : Nat} (hi : i < n) (hj : j < i) : fieldAt p i ≠ fieldAt p j := by
    have k := below (Bool.and_eq_true _ _ |>.mp (below h hi)).2 hj
    rw [Bool.not_eq_true',Bool.eq_false_iff] at k
    exact fun a => k ((eqn_iff _ _).mpr a)
  constructor
  · intro i hi; exact Nat.le_of_ble_eq_true (Bool.and_eq_true _ _ |>.mp (below h hi)).1
  · intro i hi j hj e
    rcases Nat.lt_trichotomy i j with t|t|t
    · exact False.elim (diff hj t e.symm)
    · exact t
    · exact False.elim (diff hi t e)

def extend (k : Nat) (p : Nat → Nat) (i : Nat) := if i < k then p i else i

theorem extend_perm {n k : Nat} {p : Nat → Nat} (b : k ≤ n) (u : Perm k p) :
    Perm n (extend k p) := by
  constructor
  · intro i hi; unfold extend; split
    · exact Nat.lt_of_lt_of_le (u.bound _ (by assumption)) b
    · exact hi
  · intro i hi j hj h
    unfold extend at h; split at h <;> rename_i a <;> split at h <;> rename_i g
    · exact u.inj _ a _ g h
    · have := u.bound _ a; omega
    · have := u.bound _ g; omega
    · exact h

end Prism
end

/-! ## Forced singleton supports -/

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Prism
open PackingBound PackingBound.Scan

theorem partialSum (f : Nat → Nat) {k n : Nat} (l : k ≤ n) : total k f ≤ total n f := by
  induction l with
  | refl => exact Nat.le_refl _
  | step h ih => rw [total]; exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem later {k n : Nat} {f : Nat → Nat} (h : total k f < total n f) :
    ∃ i, k ≤ i ∧ i < n ∧ 0 < f i := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    have l : k ≤ n := Nat.le_of_not_gt (fun e => Nat.not_lt_of_ge (partialSum f e) h)
    rw [total] at h
    rcases Nat.eq_zero_or_pos (f n) with z|z
    · obtain ⟨i,a,b,c⟩ := ih (by omega); exact ⟨i,a,by omega,c⟩
    · exact ⟨n,l,Nat.lt_succ_self _,z⟩

def agrees (d : Data) (w n : Nat) := ∀ i, i < n → support w i = raw d i

def excess (d : Data) (x : Nat) := total 6 (d.B x)

theorem field_put (w k v i : Nat) (hv : v < 128) (hi : i ≤ k) :
    support (put w k v) i = if i=k then v else support w i := by
  have fit : ∀ j, Has v j → j < 8 := fun j h => bounded (w:=8) (by omega) h
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr
  change Has _ _ ↔ Has _ _
  by_cases a : j < 8
  · rw [support,has_off,put,has_union,has_lo,has_ins a _ _ _ fit]
    split <;> rw [and_iff_left a]
    · rename_i e; subst i
      rw [or_iff_right (fun h => (show ¬ 8*k+j < 8*k by omega) h.2),and_iff_right rfl]
    · rename_i e
      rw [support,has_off,or_iff_left (fun h => e h.1),and_iff_left a,and_iff_left (by omega)]
  · have e : ¬ Has v j := fun z => a (fit _ z)
    split <;> simp only [support,has_off,a,and_false,e]

variable {d : Data} {w k : Nat}

theorem append_agrees (a : agrees d w k) : agrees d (put w k (raw d k)) (k+1) := by
  intro i hi
  rw [field_put _ _ _ _ (raw_bound _ _) (by omega)]; split
  · subst i; rfl
  · exact a i (by omega)

theorem degree_eq (v : Valid d) (le : k ≤ 16) (a : agrees d w k) {i : Nat} (hi : i < 7) :
    degree w i k = total k (fun x => d.Q x i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [degree,total,a k (by omega),raw_bit v (by omega) hi]
    exact congrArg (fun u => u+d.Q k i) (ih (by omega) (fun j hj => a _ (by omega)))

theorem singletonMask (v : Valid d) {x j : Nat} (hx : x < 16) (hj : j < 7)
    (sz : excess d x = 0) (h : 0 < d.Q x j) : raw d x = bit j := by
  have q : total 7 (d.Q x) ≤ 1 := by rw [(v.row _ hx).1]; unfold excess at sz; omega
  apply Nat.eq_of_testBit_eq; intro i; apply Bool.eq_iff_iff.mpr
  change Has _ _ ↔ Has _ _
  rw [raw_spec,has_bit]
  constructor
  · rintro ⟨hi,a⟩; exact uniqueEntry hi hj q (by omega) h
  · rintro rfl; exact ⟨hj,Nat.le_antisymm (v.quads.1 _ hx _ hj) h⟩

theorem freeZero {n : Nat} (h : ∀ i, i < n → 4 ≤ degree w i k) : firstFree w k n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have no : ¬ Nat.ble (degree w n k) 3 = true := fun z =>
      Nat.not_lt_of_ge (h n (by omega)) (Nat.lt_succ_of_le (Nat.le_of_ble_eq_true z))
    rw [firstFree,ih (fun i hi => h _ (by omega))]
    change (if eqn 0 0 then (if Nat.ble (degree w n k) 3 then bit n else 0) else 0) = 0
    rw [ite_eq_left (by rfl),ite_eq_right no]

theorem freeAt {n j : Nat} (hj : j < n) (h : ∀ i, i < j → 4 ≤ degree w i k)
    (e : degree w j k ≤ 3) : firstFree w k n = bit j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [firstFree]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with a|a
    · subst n
      rw [freeZero h,ite_eq_left (by rfl),ite_eq_left (Nat.ble_eq.mpr e)]
    · rw [ih a,ite_eq_right (fun g => has_ne ((has_bit j j).mpr rfl) ((eqn_iff _ _).mp g))]

/-- With no excess left, every later support is a singleton. Those
    singletons occur in increasing order and their counts are forced. -/
theorem suffixStep (v : Valid d) (o : Ordered d) (hk : k < 16) (a : agrees d w k)
    (ex : total k (excess d) = 12) : firstFree w k 7 = raw d k := by
  have last : ∀ x, k ≤ x → x < 16 → excess d x = 0 := by
    intro x hx x16
    have u := partialSum (excess d) hx
    have z := partialSum (excess d) x16
    have m : total 16 (excess d) = 12 := budget v
    rw [total] at z; omega
  have sz := (v.row k hk).1
  change total 7 (d.Q k) = 1 + excess d k at sz
  rw [last k (by omega) hk] at sz
  obtain ⟨j,hj,u⟩ := sumPositive (show 0 < total 7 (d.Q k) by omega)
  have r := singletonMask v hk hj (last k (by omega) hk) u
  rw [r]; apply freeAt hj
  · intro i hi
    have i7 : i < 7 := by omega
    rw [degree_eq v (by omega) a i7]
    apply Nat.le_of_not_gt; intro g
    have b := v.quads.2 i i7
    obtain ⟨x,hx,x16,t⟩ := later (Nat.lt_of_lt_of_eq g b.symm)
    have f := sorted o hx x16
    unfold priority at f; rw [raw_weight v hk,raw_weight v x16] at f
    have sk := last k (by omega) hk; have sx := last x hx x16
    change total 6 (d.B k) = 0 at sk; change total 6 (d.B x) = 0 at sx
    rw [sk,sx,r,singletonMask v x16 i7 sx t] at f
    have y : bit i < bit j := by
      change (1 <<< i) < (1 <<< j)
      rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.one_mul,Nat.one_mul]
      exact Nat.pow_lt_pow_right (by decide) hi
    omega
  · rw [degree_eq v (by omega) a hj]
    have q := partialSum (fun x => d.Q x j) hk
    rw [total,v.quads.2 _ hj] at q; omega

theorem complete_agrees (v : Valid d) (o : Ordered d) {n : Nat} (len : k+n=16)
    (a : agrees d w k) (ex : total k (excess d) = 12) : agrees d (complete n w k) 16 := by
  induction n generalizing k w with
  | zero => rw [complete]; exact len ▸ a
  | succ n ih =>
    rw [complete,suffixStep v o (by omega) a ex]
    apply ih (by omega) (append_agrees a)
    have z := partialSum (excess d) (show k+1 ≤ 16 by omega)
    have m : total 16 (excess d) = 12 := budget v
    rw [total] at z ⊢; omega

end Prism
end

/-! ## Exhaustion of the support tree -/

section
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Prism
open PackingBound PackingBound.Scan

/-- The same raw incidence arrays, with a point and quadruple permutation,
    have exactly the support bytes in one of the checked catalogue slots. -/
def Covered (d : Data) := ∃ i, i < 1134 ∧ ∃ r l, Perm 16 r ∧ Perm 7 l ∧
  Encodes (rename d r l id id) (entry i)

structure Extends (d : Data) (s : Stem) : Prop where
  valid : Valid d
  order : Ordered d
  len : s.n ≤ 16
  prefixEq : agrees d s.w s.n
  mass : total s.n (excess d) + s.rem = 12
  allowed : ∀ x, s.n ≤ x → x < 16 → 2 ≤ weight (raw d x) → Has s.pool (raw d x)

def Solved (s : Stem) : Prop := ∀ d, Extends d s → Covered d

def Children (s : Stem) (m : Nat) : Prop := ∀ v, Has m v → Solved (enter s v)

variable {d : Data} {s : Stem}

theorem atRoot (v : Valid d) (o : Ordered d) : Extends d rootStem := by
  refine ⟨v,o,by decide,fun i hi => False.elim (Nat.not_lt_zero _ hi),rfl,?_⟩
  intro x _ _ _; exact (has_ones _ _).mpr (raw_bound d x)

theorem possibleSize {v r : Nat} (h : v < 128) (b : r < 13) (l : 2 ≤ weight v)
    (u : weight v ≤ 4) (t : weight v - 1 ≤ r) : Has (sizes r) v := by
  have e := below (below sizesCorrect b) h
  rw [sizeCheck,Nat.ble_eq.mpr l,Nat.ble_eq.mpr u,Nat.ble_eq.mpr t] at e
  exact (on_iff _ _).mp e

theorem possibleAfter {v u : Nat} (hv : v < 128) (hu : u < 128) (vl : 2 ≤ weight v)
    (vh : weight v ≤ 4) (ul : 2 ≤ weight u) (uh : weight u ≤ 4)
    (k : priority v ≤ priority u) (q : weight (inter v u) ≤ 1) : Has (after v) u := by
  have e := below (below afterCorrect hv) hu
  rw [afterCheck,Nat.ble_eq.mpr vl,Nat.ble_eq.mpr vh,Nat.ble_eq.mpr ul,
     Nat.ble_eq.mpr uh,Nat.ble_eq.mpr k,Nat.ble_eq.mpr q] at e
  exact (on_iff _ _).mp e

theorem advance (v : Extends d s) (h : 0 < s.rem) :
    Has (optionsFor s) (raw d s.n) ∧ Extends d (enter s (raw d s.n)) := by
  have totalAll : total 16 (excess d) = 12 := budget v.valid
  have mass := v.mass
  obtain ⟨x,nx,hx,e⟩ := later (show total s.n (excess d) < total 16 (excess d) by omega)
  have hn : s.n < 16 := by omega
  have lower : 2 ≤ weight (raw d s.n) := by
    have z := nonincreasing v.valid v.order nx hx
    rw [raw_weight v.valid hx] at z; unfold excess at e; omega
  have upper := (raw_range v.valid hn).2
  have diff : weight (raw d s.n) - 1 = excess d s.n := by
    rw [raw_weight v.valid hn, Nat.add_sub_cancel_left]; rfl
  have t := partialSum (excess d) hn
  rw [total] at t
  constructor
  · rw [optionsFor,has_inter]
    exact ⟨v.allowed _ (Nat.le_refl _) hn lower,
      possibleSize (raw_bound _ _) (by omega) lower upper (by omega)⟩
  · refine ⟨v.valid,v.order,hn,append_agrees v.prefixEq,?_,?_⟩
    · change total (s.n+1) (excess d) + (s.rem - (weight (raw d s.n) - 1)) = 12
      rw [total]; omega
    · intro y ny hy g
      change s.n + 1 ≤ y at ny
      apply (has_inter _ _ _).mpr
      exact ⟨v.allowed _ (by omega) hy g,possibleAfter (raw_bound _ _) (raw_bound _ _) lower upper
        g (raw_range v.valid hy).2 (sorted v.order (by omega) hy) (crosses v.valid hn hy (by omega))⟩

theorem imageEq {n w p l i : Nat} (a : agrees d w n) (ip : fieldAt p i < n)
    (lp : Perm 7 (fieldAt l)) :
    image w p l i = raw (rename d (fieldAt p) (fieldAt l) id id) i := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr
  change Has _ _ ↔ Has _ _
  rw [image,has_mark,on_iff,a _ ip,raw_spec,raw_spec]
  change (j < 7 ∧ fieldAt l j < 7 ∧ d.Q (fieldAt p i) (fieldAt l j) = 1) ↔
    j < 7 ∧ d.Q (fieldAt p i) (fieldAt l j) = 1
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,lp.bound _ h.1,h.2⟩⟩

theorem overfull {s : Stem} (i : Nat) (h : over s i = true) : Solved s := by
  intro d v
  rw [over,Bool.and_eq_true] at h
  have hi : i < 7 := Nat.le_of_ble_eq_true h.1
  have e := Nat.le_of_ble_eq_true h.2
  rw [degree_eq v.valid v.len v.prefixEq hi] at e
  have cap := partialSum (fun x => d.Q x i) v.len
  rw [v.valid.quads.2 i hi] at cap
  omega

theorem smaller {s : Stem} (p l j : Nat) (h : improves s p l j = true) : Solved s := by
  intro d v
  simp only [improves,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ap,al⟩,b⟩,eq⟩,lt⟩ := h
  have ps := slot_inj ap
  have ls := slot_inj al
  have jn : j < s.n := Nat.le_of_ble_eq_true b
  have u (i : Nat) (hi : i < s.n) :
      raw (rename d (extend s.n (fieldAt p)) (fieldAt l) id id) i = image s.w p l i := by
    rw [imageEq v.prefixEq (ps.bound _ hi) ls]
    let d' := rename d id (fieldAt l) id id
    change raw d' (extend s.n (fieldAt p) i) = raw d' (fieldAt p i)
    rw [extend,ite_eq_left hi]
  have e := v.order _ _ (extend_perm v.len ps) ls j (Nat.lt_of_lt_of_le jn v.len) (by
    intro i hi; have g := Nat.lt_trans hi jn
    rw [u _ g,(eqn_iff _ _).mp (below eq hi),v.prefixEq _ g])
  rw [u _ jn] at e
  have m := Nat.le_of_ble_eq_true lt; rw [v.prefixEq _ jn] at m; omega

theorem identify {s : Stem} (i p l : Nat) (h : namesRow s i p l = true) : Solved s := by
  intro d v
  simp only [namesRow,Bool.and_eq_true,eqn_iff] at h
  obtain ⟨⟨⟨⟨empty,lt⟩,ap⟩,al⟩,eq⟩ := h
  have ps := slot_inj ap
  have ls := slot_inj al
  have r := v.mass; rw [empty] at r
  have a := complete_agrees v.valid v.order (Nat.add_sub_of_le v.len) v.prefixEq r
  refine ⟨i,Nat.le_of_ble_eq_true lt,fieldAt p,fieldAt l,ps,ls,?_⟩
  intro x hx j
  have e := (eqn_iff _ _).mp (below eq hx)
  rw [←e,imageEq a (ps.bound _ hx) ls,raw_spec]

theorem noneLeft (s : Stem) : Children s 0 := fun _ h => False.elim (has_zero _ h)

theorem includeChild {s : Stem} {m : Nat} (v : Nat) (a : Solved (enter s v))
    (b : Children s m) : Children s (union (bit v) m) := by
  intro u h; rw [has_union,has_bit] at h
  rcases h with e|e
  · subst u; exact a
  · exact b u e

theorem fork {s : Stem} {m : Nat} (c : Children s m)
    (h : (Nat.ble 1 s.rem && subMask (optionsFor s) m) = true) : Solved s := by
  intro d v
  rw [Bool.and_eq_true] at h
  obtain ⟨e,f⟩ := advance v (Nat.le_of_ble_eq_true h.1)
  exact c _ (has_sub h.2 e) _ f

theorem coverAll (root : Solved rootStem) (d : Data) (v : Valid d) : Covered d := by
  obtain ⟨r,l,a,b,o⟩ := orderable d
  have real := validRen v a b (idInj _) (idInj _)
  obtain ⟨i,hi,u,w,p,q,h⟩ := root _ (atRoot real o)
  exact ⟨i,hi,_,_,chain a p,chain b q,h⟩

end Prism
end
