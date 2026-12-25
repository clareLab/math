module

public import B0118.Octopus.InnerProduct

@[expose] public section

namespace B0118

open Finset

variable {α : Type} [Fintype α]

section Combination

variable {β : Type}

noncomputable def combinationOperator (ρ : Equiv.Perm β →* Module.End ℝ (α → ℂ))
    (L : List (ℤ × Equiv.Perm β)) : Module.End ℝ (α → ℂ) :=
  (L.map fun a => (a.1 : ℝ) • ρ a.2).sum

def combinationProduct (L L' : List (ℤ × Equiv.Perm β)) : List (ℤ × Equiv.Perm β) :=
  L.flatMap fun a => L'.map fun b => (a.1 * b.1, a.2 * b.2)

def combinationScale (c : ℤ) (L : List (ℤ × Equiv.Perm β)) : List (ℤ × Equiv.Perm β) :=
  L.map fun a => (c * a.1, a.2)

def combinationInverse (L : List (ℤ × Equiv.Perm β)) : List (ℤ × Equiv.Perm β) :=
  L.map fun a => (a.1, a.2⁻¹)

variable (ρ : Equiv.Perm β →* Module.End ℝ (α → ℂ))

omit [Fintype α] in
theorem combinationOperator_nil : combinationOperator ρ [] = 0 := rfl

omit [Fintype α] in
theorem combinationOperator_cons (a : ℤ × Equiv.Perm β) (L : List (ℤ × Equiv.Perm β)) :
    combinationOperator ρ (a :: L) = (a.1 : ℝ) • ρ a.2 + combinationOperator ρ L := by
  simp [combinationOperator]

omit [Fintype α] in
theorem combinationOperator_append (L L' : List (ℤ × Equiv.Perm β)) :
    combinationOperator ρ (L ++ L') = combinationOperator ρ L + combinationOperator ρ L' := by
  simp [combinationOperator]

omit [Fintype α] in
theorem combinationOperator_scale (c : ℤ) (L : List (ℤ × Equiv.Perm β)) :
    combinationOperator ρ (combinationScale c L) = (c : ℝ) • combinationOperator ρ L := by
  induction L with
  | nil => simp [combinationScale, combinationOperator]
  | cons a L ih =>
    simp only [combinationScale, List.map_cons, combinationOperator_cons] at ih ⊢
    rw [ih, smul_add, smul_smul, Int.cast_mul]

omit [Fintype α] in
theorem combinationOperator_map_mul (a : ℤ × Equiv.Perm β) (L : List (ℤ × Equiv.Perm β)) :
    combinationOperator ρ (L.map fun b => (a.1 * b.1, a.2 * b.2)) =
      ((a.1 : ℝ) • ρ a.2) * combinationOperator ρ L := by
  induction L with
  | nil => simp [combinationOperator]
  | cons b L ih =>
    simp only [List.map_cons, combinationOperator_cons, ih, mul_add, map_mul, smul_mul_smul_comm,
      Int.cast_mul]

omit [Fintype α] in
theorem combinationOperator_product (L L' : List (ℤ × Equiv.Perm β)) :
    combinationOperator ρ (combinationProduct L L') =
      combinationOperator ρ L * combinationOperator ρ L' := by
  induction L with
  | nil => simp [combinationProduct, combinationOperator]
  | cons a L ih =>
    simp only [combinationProduct, List.flatMap_cons, combinationOperator_append] at ih ⊢
    rw [ih, combinationOperator_map_mul, combinationOperator_cons, add_mul]

theorem realInner_combinationOperator_left (hρ : IsOrthogonal ρ) (L : List (ℤ × Equiv.Perm β))
    (f f' : α → ℂ) :
    realInner (combinationOperator ρ L f) f' =
      realInner f (combinationOperator ρ (combinationInverse L) f') := by
  induction L with
  | nil => simp [combinationOperator, combinationInverse, realInner]
  | cons a L ih =>
    simp only [combinationInverse, List.map_cons, combinationOperator_cons, LinearMap.add_apply,
      LinearMap.smul_apply, realInner_add_left, realInner_add_right, realInner_smul_left,
      realInner_smul_right] at ih ⊢
    rw [ih, realInner_apply_left hρ]

end Combination

section Normalization

variable {m : ℕ}

def permEq (g h : Equiv.Perm (Fin m)) : Bool :=
  (List.finRange m).all fun i => g i == h i

theorem permEq_iff (g h : Equiv.Perm (Fin m)) : permEq g h = true ↔ g = h := by
  simp [permEq, Equiv.ext_iff]

def addTerm (a : ℤ × Equiv.Perm (Fin m)) :
    List (ℤ × Equiv.Perm (Fin m)) → List (ℤ × Equiv.Perm (Fin m))
  | [] => [a]
  | b :: L => if permEq a.2 b.2 then (a.1 + b.1, b.2) :: L else b :: addTerm a L

def combinationNormalForm (L : List (ℤ × Equiv.Perm (Fin m))) : List (ℤ × Equiv.Perm (Fin m)) :=
  (L.foldr addTerm []).filter fun a => a.1 != 0

def combinationCoefficient (L : List (ℤ × Equiv.Perm (Fin m))) (g : Equiv.Perm (Fin m)) : ℤ :=
  ((L.filter fun a => permEq a.2 g).map Prod.fst).sum

def combinationEquivalent (L L' : List (ℤ × Equiv.Perm (Fin m))) : Bool :=
  (L ++ L').all fun a => combinationCoefficient L a.2 == combinationCoefficient L' a.2

def positivityCertificate (c : ℤ) (L : List (ℤ × Equiv.Perm (Fin m))) : Bool :=
  combinationEquivalent (combinationInverse (combinationNormalForm L)) (combinationNormalForm L) &&
    combinationEquivalent
      (combinationNormalForm (combinationProduct (combinationNormalForm L)
        (combinationNormalForm L)))
      (combinationScale c (combinationNormalForm L))

variable (ρ : Equiv.Perm (Fin m) →* Module.End ℝ (α → ℂ))

omit [Fintype α] in
theorem combinationOperator_addTerm (a : ℤ × Equiv.Perm (Fin m))
    (L : List (ℤ × Equiv.Perm (Fin m))) :
    combinationOperator ρ (addTerm a L) = (a.1 : ℝ) • ρ a.2 + combinationOperator ρ L := by
  induction L with
  | nil => simp [addTerm, combinationOperator]
  | cons b L ih =>
    rw [addTerm]
    split_ifs with h
    · rw [(permEq_iff _ _).1 h]
      simp only [combinationOperator_cons, Int.cast_add, add_smul, add_assoc]
    · rw [combinationOperator_cons, ih, combinationOperator_cons, add_left_comm]

omit [Fintype α] in
theorem combinationOperator_filter (L : List (ℤ × Equiv.Perm (Fin m))) :
    combinationOperator ρ (L.filter fun a => a.1 != 0) = combinationOperator ρ L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases h : a.1 = 0
    · rw [List.filter_cons_of_neg (by simp [h]), ih, combinationOperator_cons, h]
      simp
    · rw [List.filter_cons_of_pos (by simp [h]), combinationOperator_cons, ih,
        combinationOperator_cons]

omit [Fintype α] in
theorem combinationOperator_normalForm (L : List (ℤ × Equiv.Perm (Fin m))) :
    combinationOperator ρ (combinationNormalForm L) = combinationOperator ρ L := by
  rw [combinationNormalForm, combinationOperator_filter]
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.foldr_cons, combinationOperator_addTerm, ih, combinationOperator_cons]

theorem combinationCoefficient_cons (a : ℤ × Equiv.Perm (Fin m))
    (L : List (ℤ × Equiv.Perm (Fin m))) (g : Equiv.Perm (Fin m)) :
    combinationCoefficient (a :: L) g =
      (if a.2 = g then a.1 else 0) + combinationCoefficient L g := by
  unfold combinationCoefficient
  simp only [List.filter_cons]
  by_cases h : a.2 = g
  · rw [ite_eq_left ((permEq_iff _ _).2 h), ite_eq_left h, List.map_cons, List.sum_cons]
  · have h' : ¬ permEq a.2 g = true := fun e => h ((permEq_iff _ _).1 e)
    rw [ite_eq_right h', ite_eq_right h, zero_add]

omit [Fintype α] in
theorem combinationOperator_eq_sum (L : List (ℤ × Equiv.Perm (Fin m)))
    (S : Finset (Equiv.Perm (Fin m))) (hS : ∀ a ∈ L, a.2 ∈ S) :
    combinationOperator ρ L = ∑ g ∈ S, (combinationCoefficient L g : ℝ) • ρ g := by
  induction L with
  | nil => simp [combinationOperator, combinationCoefficient]
  | cons a L ih =>
    have ha : a.2 ∈ S := hS a (by simp)
    rw [combinationOperator_cons, ih fun b hb => hS b (List.mem_cons_of_mem a hb)]
    simp only [combinationCoefficient_cons, Int.cast_add, add_smul, Finset.sum_add_distrib,
      Int.cast_ite, Int.cast_zero, ite_smul, zero_smul, Finset.sum_ite_eq, ha, ↓reduceIte]

omit [Fintype α] in
theorem combinationOperator_eq_of_equivalent {L L' : List (ℤ × Equiv.Perm (Fin m))}
    (h : combinationEquivalent L L' = true) :
    combinationOperator ρ L = combinationOperator ρ L' := by
  set S := ((L ++ L').map Prod.snd).toFinset with hSdef
  have hmem : ∀ a ∈ L ++ L', a.2 ∈ S := fun a ha =>
    List.mem_toFinset.2 (List.mem_map.2 ⟨a, ha, rfl⟩)
  rw [combinationOperator_eq_sum ρ L S fun a ha => hmem a (List.mem_append_left L' ha),
    combinationOperator_eq_sum ρ L' S fun a ha => hmem a (List.mem_append_right L ha)]
  refine Finset.sum_congr rfl fun g hg => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hg)
  have e := List.all_eq_true.1 h a ha
  simp only [beq_iff_eq] at e
  rw [e]

theorem realInner_nonneg_of_positivityCertificate (hρ : IsOrthogonal ρ) {c : ℤ} (hc : 0 < c)
    (L : List (ℤ × Equiv.Perm (Fin m))) (h : positivityCertificate c L = true) (f : α → ℂ) :
    0 ≤ realInner f (combinationOperator ρ L f) := by
  rw [positivityCertificate, Bool.and_eq_true] at h
  have hsym : IsSymmetricOperator (combinationOperator ρ (combinationNormalForm L)) :=
    fun f f' => by
      rw [realInner_combinationOperator_left ρ hρ, combinationOperator_eq_of_equivalent ρ h.1]
  have hsq : combinationOperator ρ (combinationNormalForm L) *
      combinationOperator ρ (combinationNormalForm L) =
      (c : ℝ) • combinationOperator ρ (combinationNormalForm L) := by
    rw [← combinationOperator_product, ← combinationOperator_normalForm ρ
      (combinationProduct (combinationNormalForm L) (combinationNormalForm L)),
      combinationOperator_eq_of_equivalent ρ h.2, combinationOperator_scale]
  rw [← combinationOperator_normalForm ρ L]
  exact realInner_nonneg_of_mul_self hsym (by exact_mod_cast hc) hsq f

end Normalization

end B0118
