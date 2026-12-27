module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

noncomputable section

namespace B0166

open Finset Module

variable {F M N : Type*} [Field F] [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]

theorem finrank_map_add_finrank_inf_ker [FiniteDimensional F M] (f : M →ₗ[F] N)
    (U : Submodule F M) :
    finrank F (U.map f) + finrank F ↥(U ⊓ LinearMap.ker f) = finrank F U := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (f.domRestrict U)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h1
  have h2 : finrank F ↥((LinearMap.ker f).comap U.subtype) =
      finrank F ↥(U ⊓ LinearMap.ker f) := by
    rw [← Submodule.map_comap_subtype]
    exact (Submodule.equivMapOfInjective _ Subtype.val_injective _).finrank_eq
  omega

theorem exists_section (Ψ : M →ₗ[F] N) (U : Submodule F N) (hU : U ≤ LinearMap.range Ψ) :
    ∃ σ : U →ₗ[F] M, ∀ x, Ψ (σ x) = x := by
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective Ψ.rangeRestrict
    (LinearMap.range_rangeRestrict Ψ)
  refine ⟨g ∘ₗ Submodule.inclusion hU, fun x => ?_⟩
  have := congrArg (fun φ => (φ (Submodule.inclusion hU x) : N)) hg
  simpa using this

section Layers

variable [FiniteDimensional F M] (T : ℕ → M →ₗ[F] M) (hT0 : ∀ a, T 0 a = a)
  (hTl : ∀ j a, T (j + 1) a = T 1 (T j a)) (hTr : ∀ j a, T (j + 1) a = T j (T 1 a))

def kernelLayer (j : ℕ) : ℕ := finrank F ↥(LinearMap.range (T j) ⊓ LinearMap.ker (T 1))

include hTl in
theorem finrank_range_succ (j : ℕ) :
    finrank F (LinearMap.range (T j)) =
      finrank F (LinearMap.range (T (j + 1))) + kernelLayer T j := by
  have h := finrank_map_add_finrank_inf_ker (T 1) (LinearMap.range (T j))
  have e : (LinearMap.range (T j)).map (T 1) = LinearMap.range (T (j + 1)) := by
    rw [← LinearMap.range_comp]
    congr 1
    ext a
    exact (hTl j a).symm
  rw [e] at h
  unfold kernelLayer
  omega

include hTr in
omit [FiniteDimensional F M] in
theorem range_succ_le (j : ℕ) : LinearMap.range (T (j + 1)) ≤ LinearMap.range (T j) := by
  rintro _ ⟨a, rfl⟩
  exact ⟨T 1 a, (hTr j a).symm⟩

include hTr in
theorem kernelLayer_succ_le (j : ℕ) : kernelLayer T (j + 1) ≤ kernelLayer T j :=
  Submodule.finrank_mono (inf_le_inf_right _ (range_succ_le T hTr j))

include hT0 hTl in
theorem finrank_eq_range_add_sum (k : ℕ) :
    finrank F M = finrank F (LinearMap.range (T k)) + ∑ j ∈ range k, kernelLayer T j := by
  induction k with
  | zero =>
    have : LinearMap.range (T 0) = ⊤ := by
      rw [eq_top_iff]
      intro a _
      exact ⟨a, hT0 a⟩
    rw [this, finrank_top, sum_range_zero, add_zero]
  | succ k ih =>
    rw [ih, finrank_range_succ T hTl k, sum_range_succ]
    ring

include hT0 hTl hTr in
theorem layers_le {n : ℕ} (hn : 2 ≤ n) :
    (n - 1) * kernelLayer T (n - 2) + kernelLayer T (n - 1) +
      finrank F (LinearMap.range (T n)) ≤ finrank F M := by
  have h := finrank_eq_range_add_sum T hT0 hTl n
  have hanti : ∀ j, j ≤ n - 2 → kernelLayer T (n - 2) ≤ kernelLayer T j := by
    intro j hj
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hj
    rw [hk]
    clear hk hj
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (kernelLayer_succ_le T hTr _).trans ih
  have hsum : (n - 1) * kernelLayer T (n - 2) ≤ ∑ j ∈ range (n - 1), kernelLayer T j := by
    have := Finset.card_nsmul_le_sum (range (n - 1)) (kernelLayer T) (kernelLayer T (n - 2))
      fun j hj => hanti j (by have := mem_range.mp hj; omega)
    simpa using this
  have h' : ∑ j ∈ range n, kernelLayer T j =
      ∑ j ∈ range (n - 1), kernelLayer T j + kernelLayer T (n - 1) := by
    conv_lhs => rw [show n = n - 1 + 1 by omega]
    exact sum_range_succ _ _
  omega

include hTl hTr in
theorem finrank_le_sup_ker (j : ℕ) :
    finrank F M ≤ finrank F ↥(LinearMap.range (T 1) ⊔ LinearMap.ker (T j)) + kernelLayer T j := by
  let Φ := (LinearMap.range (T (j + 1))).mkQ ∘ₗ T j
  have h1 := LinearMap.finrank_range_add_finrank_ker Φ
  have h2 := finrank_map_add_finrank_inf_ker (LinearMap.range (T (j + 1))).mkQ
    (LinearMap.range (T j))
  rw [Submodule.ker_mkQ, inf_eq_right.mpr (range_succ_le T hTr j)] at h2
  have h3 : LinearMap.range Φ = (LinearMap.range (T j)).map (LinearMap.range (T (j + 1))).mkQ :=
    LinearMap.range_comp _ _
  have h4 := finrank_range_succ T hTl j
  have h5 : LinearMap.ker Φ ≤ LinearMap.range (T 1) ⊔ LinearMap.ker (T j) := by
    intro a ha
    have : T j a ∈ LinearMap.range (T (j + 1)) := by
      simpa [Φ, Submodule.Quotient.mk_eq_zero] using ha
    obtain ⟨b, hb⟩ := this
    have hab : a - T 1 b ∈ LinearMap.ker (T j) := by
      rw [LinearMap.mem_ker, map_sub, ← hTr, hb, sub_self]
    rw [show a = T 1 b + (a - T 1 b) by abel]
    exact Submodule.add_mem_sup ⟨b, rfl⟩ hab
  have h6 := Submodule.finrank_mono h5
  rw [h3] at h1
  omega

include hTl hTr in
theorem finrank_add_le_sup (j : ℕ) (P : Submodule F M) (hP : LinearMap.ker (T j) ≤ P) :
    finrank F M + finrank F ↥(P.map ((LinearMap.range (T (j + 1))).mkQ ∘ₗ T j)) ≤
      finrank F ↥(LinearMap.range (T 1) ⊔ P) + kernelLayer T j := by
  let Φ := (LinearMap.range (T (j + 1))).mkQ ∘ₗ T j
  show finrank F M + finrank F ↥(P.map Φ) ≤ _
  have h1 := LinearMap.finrank_range_add_finrank_ker Φ
  have h2 := finrank_map_add_finrank_inf_ker (LinearMap.range (T (j + 1))).mkQ
    (LinearMap.range (T j))
  rw [Submodule.ker_mkQ, inf_eq_right.mpr (range_succ_le T hTr j)] at h2
  have h3 : LinearMap.range Φ = (LinearMap.range (T j)).map (LinearMap.range (T (j + 1))).mkQ :=
    LinearMap.range_comp _ _
  have h4 := finrank_range_succ T hTl j
  have h5 : LinearMap.ker Φ ≤ LinearMap.range (T 1) ⊔ P := by
    intro a ha
    have : T j a ∈ LinearMap.range (T (j + 1)) := by
      simpa [Φ, Submodule.Quotient.mk_eq_zero] using ha
    obtain ⟨b, hb⟩ := this
    have hab : a - T 1 b ∈ P := hP (by rw [LinearMap.mem_ker, map_sub, ← hTr, hb, sub_self])
    rw [show a = T 1 b + (a - T 1 b) by abel]
    exact Submodule.add_mem_sup ⟨b, rfl⟩ hab
  have h7 := finrank_map_add_finrank_inf_ker Φ (LinearMap.range (T 1) ⊔ P)
  rw [inf_eq_right.mpr h5] at h7
  have h8 : finrank F ↥(P.map Φ) ≤ finrank F ↥((LinearMap.range (T 1) ⊔ P).map Φ) :=
    Submodule.finrank_mono (Submodule.map_mono le_sup_right)
  rw [h3] at h1
  omega

end Layers

theorem socle_rank_formula [FiniteDimensional F M] (T : M →ₗ[F] M) (S D : Submodule F M)
    (hD : D ≤ LinearMap.range T) :
    finrank F ↥((LinearMap.ker (S.mkQ ∘ₗ T)).map (D.mkQ ∘ₗ T)) + finrank F ↥(S ⊓ D) +
      finrank F (LinearMap.range (S.mkQ ∘ₗ T)) = finrank F (LinearMap.range T) := by
  have e1 : (LinearMap.ker (S.mkQ ∘ₗ T)).map T = LinearMap.range T ⊓ S := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_inf, LinearMap.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, rfl⟩, ha⟩
    · rintro ⟨⟨a, rfl⟩, ha⟩
      exact ⟨a, ha, rfl⟩
  have h1 := finrank_map_add_finrank_inf_ker S.mkQ (LinearMap.range T)
  rw [Submodule.ker_mkQ, ← LinearMap.range_comp] at h1
  have h2 := finrank_map_add_finrank_inf_ker D.mkQ ((LinearMap.ker (S.mkQ ∘ₗ T)).map T)
  rw [Submodule.ker_mkQ, ← Submodule.map_comp, e1, inf_assoc, inf_eq_right.mpr
    (inf_le_right.trans hD)] at h2
  omega

end B0166
