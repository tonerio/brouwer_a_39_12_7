module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Data.Set.Card

@[expose] public section

namespace ConstantWeight

set_option warn.sorry false

/-- A code of size 21 exists, and every such code has at most 21 words. -/
theorem sharp_set :
    (∃ C : Set (Fin 39 → Bool),
      C ⊆ {x | (Finset.univ.filter (fun i => x i = true)).card = 7} ∧
      C.ncard = 21 ∧ C.Pairwise (fun x y => 12 ≤ hammingDist x y)) ∧
    (∀ C : Set (Fin 39 → Bool),
      C ⊆ {x | (Finset.univ.filter (fun i => x i = true)).card = 7} →
      C.Pairwise (fun x y => 12 ≤ hammingDist x y) → C.ncard ≤ 21) := by
  sorry

/-- The greatest attainable cardinality at length 39, distance 12 and weight 7. -/
theorem greatest_size : IsGreatest
    {m : ℕ | ∃ C : Set (Fin 39 → Bool), C.ncard = m ∧
      (∀ x ∈ C, (Finset.univ.filter (fun i => x i = true)).card = 7) ∧
      C.Pairwise (fun x y => 12 ≤ hammingDist x y)} 21 := by
  sorry

end ConstantWeight
