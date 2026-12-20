module

public import ConstantWeight
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Data.Set.Card

@[expose] public section

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ConstantWeight

variable {n : ℕ}

theorem weight_eq_card (x : Fin n → Bool) :
    weight x = (Finset.univ.filter (fun i => x i = true)).card := by
  have u : (List.finRange n).toFinset = Finset.univ := by
    ext i
    simp
  rw [weight,List.ofFn_eq_map,List.countP_map,List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _),List.toFinset_filter,u]
  rfl

theorem hamming_eq_dist (x y : Fin n → Bool) : hamming x y = hammingDist x y := by
  change weight (fun i => x i != y i) = _
  rw [weight_eq_card,hammingDist]
  exact congrArg Finset.card (Finset.filter_congr (fun _ _ => bne_iff_ne))

theorem card_eq_ncard (C : Set (Fin n → Bool)) : card (fun x => x ∈ C) = C.ncard := by
  classical
  have e : ((elements (fun x => x ∈ C)).toFinset : Set (Fin n → Bool)) = C := by
    ext x
    exact List.mem_toFinset.trans mem_elements
  exact (List.toFinset_card_of_nodup (elements_distinct (fun x => x ∈ C))).symm.trans
    ((Set.ncard_coe_finset _).symm.trans (congrArg Set.ncard e))

theorem code_iff (C : Set (Fin n → Bool)) (d w : ℕ) : IsCode (fun x => x ∈ C) d w ↔
    C ⊆ {x | (Finset.univ.filter (fun i => x i = true)).card = w} ∧
    C.Pairwise (fun x y => d ≤ hammingDist x y) := by
  constructor
  · rintro ⟨a,b⟩
    refine ⟨fun x hx => (weight_eq_card x).symm.trans (a x hx),?_⟩
    intro x hx y hy ne
    rw [← hamming_eq_dist]; exact b x hx y hy ne
  · rintro ⟨a,b⟩
    refine ⟨fun x hx => (weight_eq_card x).trans (a hx),?_⟩
    intro x hx y hy ne
    rw [hamming_eq_dist]; exact b hx hy ne

/-- The coding bound with Mathlib's Hamming metric and set cardinality. -/
theorem sharp_set :
    (∃ C : Set (Fin 39 → Bool),
      C ⊆ {x | (Finset.univ.filter (fun i => x i = true)).card = 7} ∧
      C.ncard = 21 ∧ C.Pairwise (fun x y => 12 ≤ hammingDist x y)) ∧
    (∀ C : Set (Fin 39 → Bool),
      C ⊆ {x | (Finset.univ.filter (fun i => x i = true)).card = 7} →
      C.Pairwise (fun x y => 12 ≤ hammingDist x y) → C.ncard ≤ 21) := by
  constructor
  · obtain ⟨C,h,s⟩ := lower
    obtain ⟨a,b⟩ := (code_iff (Set.ofPred C) 12 7).mp h
    exact ⟨Set.ofPred C,a,(card_eq_ncard (Set.ofPred C)).symm.trans s,b⟩
  · intro C w d
    rw [← card_eq_ncard]
    exact upper (fun x => x ∈ C) ((code_iff C 12 7).mpr ⟨w,d⟩)

theorem greatest_size : IsGreatest
    {m : ℕ | ∃ C : Set (Fin 39 → Bool), C.ncard = m ∧
      (∀ x ∈ C, (Finset.univ.filter (fun i => x i = true)).card = 7) ∧
      C.Pairwise (fun x y => 12 ≤ hammingDist x y)} 21 := by
  obtain ⟨C,w,q,d⟩ := sharp_set.1
  refine ⟨⟨C,q,fun _ e => w e,d⟩,?_⟩
  rintro m ⟨D,rfl,g,h⟩
  exact sharp_set.2 D (fun _ e => g _ e) h

end ConstantWeight
