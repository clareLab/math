module

public import B0194.Rank.GroupAlgebraWindow

@[expose] public noncomputable section

namespace B0194

open Module Submodule
open scoped Classical

variable {ι κ G E D : Type*} [Group G] [DivisionRing E] [DivisionRing D]
  (φ : MonoidAlgebra E G →+* D) (hf : Function.Injective φ)
  {S U : Finset G} {A : Matrix ι κ (MonoidAlgebra E G)}
  (hs : ∀ i j g, g ∈ (A i j).coeff.support → ∀ x ∈ S, g⁻¹ * x ∈ U)

include hs hf in
theorem linearIndependent_window {α : Type*} [Fintype α] (a : α → ι)
    (hi : LinearIndependent D ((A.map φ) ∘ a)) :
    LinearIndependent E (fun p : α × S => windowMatrix A S U (a p.1, p.2)) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
  let d : α → D := fun i => φ (windowElement S (fun x => c (i, x)))
  have he : ∑ i, d i • ((A.map φ) ∘ a) i = 0 := by
    funext j
    have hh := congrArg (windowRow U j) hc
    rw [map_sum, map_zero, Fintype.sum_prod_type] at hh
    simp only [windowRow_smul_eq hs] at hh
    rw [Finset.sum_apply]
    change ∑ i, φ (windowElement S (fun x => c (i, x))) * φ (A (a i) j) = 0
    simp only [← map_mul, ← map_sum]
    change φ (∑ i, (∑ x : S, MonoidAlgebra.single x.val⁻¹ (c (i, x))) * A (a i) j) = 0
    simp only [Finset.sum_mul, hh, map_zero]
  rintro ⟨i, x⟩
  have hh : φ (windowElement S (fun y => c (i, y))) = 0 :=
    Fintype.linearIndependent_iff.mp hi d he i
  exact congrFun (windowElement_eq_zero (hf (hh.trans (map_zero φ).symm))) x

include hs in
theorem windowRow_mem {v : κ × U → E} (hv : v ∈ span E (Set.range (windowMatrix A S U))) :
    (fun j => φ (windowRow U j v)) ∈ span D (Set.range (A.map φ)) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨⟨i, x⟩, rfl⟩ := hv
    have he : (fun j => φ (windowRow U j (windowMatrix A S U (i, x)))) =
        φ (MonoidAlgebra.single x.val⁻¹ 1) • A.map φ i := by
      funext j
      rw [windowRow_eq hs, map_mul]
      rfl
    rw [he]
    exact Submodule.smul_mem _ _ (subset_span ⟨i, rfl⟩)
  | zero =>
    simp only [map_zero]
    exact zero_mem _
  | add v w _ _ hv hw =>
    simp only [map_add]
    exact Submodule.add_mem _ hv hw
  | smul c v _ hv =>
    have he : (fun j => φ (windowRow U j (c • v))) =
        φ (MonoidAlgebra.single (1 : G) c) • (fun j => φ (windowRow U j v)) := by
      funext j
      change φ (windowElement U (c • (fun y => v (j, y)))) = _
      rw [windowElement_smul, map_mul]
      rfl
    rw [he]
    exact Submodule.smul_mem _ _ hv

include hs hf in
theorem division_window_bounds [Fintype ι] [Fintype κ] :
    S.card * rowRank (A.map φ) ≤ rowRank (windowMatrix A S U) ∧
    rowRank (windowMatrix A S U) ≤ U.card * rowRank (A.map φ) := by
  constructor
  · obtain ⟨α, a, ha, he, hi⟩ := exists_linearIndependent' D (A.map φ)
    have : Finite α := Finite.of_injective a ha
    let _ := Fintype.ofFinite α
    have hl := linearIndependent_window φ hf hs a hi
    have hle : span E (Set.range fun p : α × S => windowMatrix A S U (a p.1, p.2)) ≤
        span E (Set.range (windowMatrix A S U)) := by
      apply span_mono
      rintro _ ⟨p, rfl⟩
      exact ⟨_, rfl⟩
    unfold rowRank
    rw [← he, finrank_span_eq_card hi, mul_comm, ← Fintype.card_coe,
      ← Fintype.card_prod, ← finrank_span_eq_card hl]
    exact Submodule.finrank_mono hle
  · obtain ⟨T, ht, ht'⟩ := exists_separating_coordinates (span D (Set.range (A.map φ)))
    rw [mul_comm, ← Fintype.card_coe]
    refine le_trans (finrank_le_of_separating_coordinates _ T ?_) (Nat.mul_le_mul_right _ ht)
    intro v hv hz
    have he := ht' _ (windowRow_mem φ hs hv) (fun i hi => by
      change φ (windowElement U (fun y => v (i, y))) = 0
      rw [show (fun y => v (i, y)) = 0 from funext (hz i hi), map_zero, map_zero])
    funext ⟨j, y⟩
    have hj : φ (windowElement U (fun z => v (j, z))) = 0 := congrFun he j
    exact congrFun (windowElement_eq_zero (hf (hj.trans (map_zero φ).symm))) y

end B0194
