module

public import B0178.Representation.LinearForms
public import B0178.Representation.LinearShape
public import Mathlib.Combinatorics.Matroid.Map
public import Mathlib.Combinatorics.Matroid.Sum
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Prod

@[expose] public section

noncomputable section

namespace B0178

open Module Submodule

theorem linearIndepOn_image_iff {ι ι' K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {f : ι → ι'} (hf : Function.Injective f) (v : ι' → V) (s : Set ι) :
    LinearIndepOn K v (f '' s) ↔ LinearIndepOn K (v ∘ f) s :=
  ⟨fun h => h.comp_of_image hf.injOn, fun h => h.image_of_comp f v⟩

theorem linearCharacteristicSet_mapEquiv {α β : Type} (M : Matroid α) (e : α ≃ β) :
    linearCharacteristicSet (M.mapEquiv e) = linearCharacteristicSet M := by
  ext c
  constructor
  · rintro ⟨K, _, m, u, rfl, hu⟩
    refine ⟨K, inferInstance, m, u ∘ e, rfl, fun I => ?_⟩
    have h1 := hu (e '' I)
    rw [Matroid.mapEquiv_indep_iff, Equiv.symm_image_image] at h1
    rw [h1]
    exact linearIndepOn_image_iff e.injective u I
  · rintro ⟨K, _, m, v, rfl, hv⟩
    refine ⟨K, inferInstance, m, v ∘ e.symm, rfl, fun I => ?_⟩
    rw [Matroid.mapEquiv_indep_iff, hv]
    exact linearIndepOn_image_iff e.symm.injective v I

section Sum

variable {α β K : Type} [Field K] {m n : ℕ}

def sumColumns (vM : α → Fin m → K) (vN : β → Fin n → K) :
    α ⊕ β → (Fin m → K) × (Fin n → K) :=
  Sum.elim (fun a => (vM a, 0)) (fun b => (0, vN b))

theorem linearIndepOn_sumColumns_iff (vM : α → Fin m → K) (vN : β → Fin n → K)
    (I : Set (α ⊕ β)) :
    LinearIndepOn K (sumColumns vM vN) I ↔
      LinearIndepOn K vM (Sum.inl ⁻¹' I) ∧ LinearIndepOn K vN (Sum.inr ⁻¹' I) := by
  have hI : I = Sum.inl '' (Sum.inl ⁻¹' I) ∪ Sum.inr '' (Sum.inr ⁻¹' I) := by
    ext z
    cases z <;> simp
  have hl : LinearIndepOn K (sumColumns vM vN) (Sum.inl '' (Sum.inl ⁻¹' I)) ↔
      LinearIndepOn K vM (Sum.inl ⁻¹' I) := by
    rw [linearIndepOn_image_iff Sum.inl_injective]
    exact (LinearMap.inl K (Fin m → K) (Fin n → K)).linearIndepOn_iff_of_injOn
      LinearMap.inl_injective.injOn
  have hr : LinearIndepOn K (sumColumns vM vN) (Sum.inr '' (Sum.inr ⁻¹' I)) ↔
      LinearIndepOn K vN (Sum.inr ⁻¹' I) := by
    rw [linearIndepOn_image_iff Sum.inr_injective]
    exact (LinearMap.inr K (Fin m → K) (Fin n → K)).linearIndepOn_iff_of_injOn
      LinearMap.inr_injective.injOn
  conv_lhs => rw [hI]
  constructor
  · intro h
    exact ⟨hl.1 (h.mono Set.subset_union_left), hr.1 (h.mono Set.subset_union_right)⟩
  · rintro ⟨h1, h2⟩
    refine (hl.2 h1).union (hr.2 h2) ?_
    refine Disjoint.mono (span_le.2 ?_) (span_le.2 ?_)
      (LinearMap.disjoint_inl_inr (R := K) (M := Fin m → K) (M₂ := Fin n → K))
    · rintro _ ⟨z, ⟨a, -, rfl⟩, rfl⟩
      exact LinearMap.mem_range.2 ⟨vM a, rfl⟩
    · rintro _ ⟨z, ⟨b, -, rfl⟩, rfl⟩
      exact LinearMap.mem_range.2 ⟨vN b, rfl⟩

theorem exists_linear_sum {M : Matroid α} {N : Matroid β} {vM : α → Fin m → K}
    {vN : β → Fin n → K}
    (hM : ∀ I : Set α, M.Indep I ↔ LinearIndependent K (fun i : I => vM i))
    (hN : ∀ I : Set β, N.Indep I ↔ LinearIndependent K (fun i : I => vN i)) :
    ∃ v : α ⊕ β → Fin (m + n) → K,
      ∀ I : Set (α ⊕ β), (M.sum N).Indep I ↔ LinearIndependent K (fun i : I => v i) := by
  let e : ((Fin m → K) × (Fin n → K)) ≃ₗ[K] (Fin (m + n) → K) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin n) K K).symm.trans
      (LinearEquiv.funCongrLeft K K finSumFinEquiv.symm)
  refine ⟨e ∘ sumColumns vM vN, fun I => ?_⟩
  rw [Matroid.sum_indep_iff]
  change _ ↔ LinearIndepOn K (e.toLinearMap ∘ sumColumns vM vN) I
  rw [e.toLinearMap.linearIndepOn_iff_of_injOn e.injective.injOn,
    linearIndepOn_sumColumns_iff]
  exact and_congr (hM _) (hN _)

end Sum

theorem exists_linear_algebraicClosure_rat {α : Type} [Fintype α] [DecidableEq α]
    {M : Matroid α} (hE : M.E = Set.univ) (h : 0 ∈ linearCharacteristicSet M) :
    ∃ (m : ℕ) (v : α → Fin m → AlgebraicClosure ℚ),
      ∀ I : Set α, M.Indep I ↔
        LinearIndependent (AlgebraicClosure ℚ) (fun i : I => v i) := by
  rw [linearCharacteristicSet_eq_iUnion hE] at h
  obtain ⟨m, ch, hs⟩ := Set.mem_iUnion₂.1 h
  obtain ⟨x, hx⟩ := (zero_mem_polynomialSpectrum_iff _).1 hs
  exact ⟨m, fun e j => x (.inl (e, j)), indep_iff_of_isSolvableIn x hx⟩

theorem exists_linear_algebraicClosure_zmod {α : Type} [Fintype α] [DecidableEq α]
    {M : Matroid α} (hE : M.E = Set.univ) (p : ℕ) [Fact p.Prime]
    (h : p ∈ linearCharacteristicSet M) :
    ∃ (m : ℕ) (v : α → Fin m → AlgebraicClosure (ZMod p)),
      ∀ I : Set α, M.Indep I ↔
        LinearIndependent (AlgebraicClosure (ZMod p)) (fun i : I => v i) := by
  rw [linearCharacteristicSet_eq_iUnion hE] at h
  obtain ⟨m, ch, hs⟩ := Set.mem_iUnion₂.1 h
  obtain ⟨x, hx⟩ := (prime_mem_polynomialSpectrum_iff _ p).1 hs
  exact ⟨m, fun e j => x (.inl (e, j)), indep_iff_of_isSolvableIn x hx⟩

theorem linearCharacteristicSet_sum {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] {M : Matroid α} {N : Matroid β} (hM : M.E = Set.univ)
    (hN : N.E = Set.univ) :
    linearCharacteristicSet (M.sum N) = linearCharacteristicSet M ∩ linearCharacteristicSet N := by
  ext c
  constructor
  · rintro ⟨K, _, m, v, rfl, hv⟩
    refine ⟨⟨K, inferInstance, m, v ∘ Sum.inl, rfl, fun I => ?_⟩,
      ⟨K, inferInstance, m, v ∘ Sum.inr, rfl, fun I => ?_⟩⟩
    · have h1 := hv (Sum.inl '' I)
      rw [Matroid.sum_indep_iff, Set.preimage_image_eq _ Sum.inl_injective,
        Set.preimage_inr_image_inl] at h1
      have h2 := linearIndepOn_image_iff (K := K) Sum.inl_injective v I
      exact ⟨fun h => h2.1 (h1.1 ⟨h, N.empty_indep⟩), fun h => (h1.2 (h2.2 h)).1⟩
    · have h1 := hv (Sum.inr '' I)
      rw [Matroid.sum_indep_iff, Set.preimage_image_eq _ Sum.inr_injective,
        Set.preimage_inl_image_inr] at h1
      have h2 := linearIndepOn_image_iff (K := K) Sum.inr_injective v I
      exact ⟨fun h => h2.1 (h1.1 ⟨M.empty_indep, h⟩), fun h => (h1.2 (h2.2 h)).2⟩
  · rintro ⟨hcM, hcN⟩
    rcases linearCharacteristicSet_subset M hcM with rfl | hc
    · obtain ⟨m, vM, hvM⟩ := exists_linear_algebraicClosure_rat hM hcM
      obtain ⟨n, vN, hvN⟩ := exists_linear_algebraicClosure_rat hN hcN
      obtain ⟨v, hv⟩ := exists_linear_sum hvM hvN
      have : CharZero (AlgebraicClosure ℚ) :=
        charZero_of_injective_algebraMap (algebraMap ℚ (AlgebraicClosure ℚ)).injective
      exact ⟨AlgebraicClosure ℚ, inferInstance, _, v, ringChar.eq_zero, hv⟩
    · have : Fact c.Prime := ⟨hc⟩
      obtain ⟨m, vM, hvM⟩ := exists_linear_algebraicClosure_zmod hM c hcM
      obtain ⟨n, vN, hvN⟩ := exists_linear_algebraicClosure_zmod hN c hcN
      obtain ⟨v, hv⟩ := exists_linear_sum hvM hvN
      have : CharP (AlgebraicClosure (ZMod c)) c :=
        charP_of_injective_algebraMap (algebraMap (ZMod c) (AlgebraicClosure (ZMod c))).injective c
      exact ⟨AlgebraicClosure (ZMod c), inferInstance, _, v, ringChar.eq _ c, hv⟩

end B0178
