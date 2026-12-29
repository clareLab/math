module

public import B0189.ProjectiveRank.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public section

noncomputable section

namespace B0189

open Statements Module Matrix
open scoped ComplexOrder

section Tensor

variable {α β : Type} [Fintype α] [Fintype β]

def tensorMap (u : EuclideanSpace ℂ α) :
    EuclideanSpace ℂ β →ₗ[ℂ] EuclideanSpace ℂ (α × β) where
  toFun x := WithLp.toLp 2 (fun p => u p.1 * x p.2)
  map_add' x y := by
    ext p
    simp [mul_add]
  map_smul' c x := by
    ext p
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

omit [Fintype α] [Fintype β] in
theorem tensorMap_apply (u : EuclideanSpace ℂ α) (x : EuclideanSpace ℂ β) (p : α × β) :
    tensorMap u x p = u p.1 * x p.2 := rfl

theorem inner_tensorMap (u u' : EuclideanSpace ℂ α) (x x' : EuclideanSpace ℂ β) :
    inner ℂ (tensorMap u x) (tensorMap u' x') = inner ℂ u u' * inner ℂ x x' := by
  simp only [PiLp.inner_apply, tensorMap_apply, RCLike.inner_apply', Fintype.sum_prod_type,
    Finset.sum_mul_sum, map_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end Tensor

section Construction

variable {m d : ℕ} {γ : Type} [Fintype γ]

def tensorFamily (b : γ → EuclideanSpace ℂ (Fin m))
    (V : γ → Submodule ℂ (EuclideanSpace ℂ (Fin d))) :
    ((i : γ) → V i) →ₗ[ℂ] EuclideanSpace ℂ (Fin m × Fin d) :=
  ∑ i, (tensorMap (b i)).comp ((V i).subtype.comp (LinearMap.proj i))

theorem tensorFamily_apply (b : γ → EuclideanSpace ℂ (Fin m))
    (V : γ → Submodule ℂ (EuclideanSpace ℂ (Fin d))) (x : (i : γ) → V i) :
    tensorFamily b V x = ∑ i, tensorMap (b i) (x i : EuclideanSpace ℂ (Fin d)) := by
  simp [tensorFamily]

theorem tensorFamily_injective {b : γ → EuclideanSpace ℂ (Fin m)} (hb : LinearIndependent ℂ b)
    (V : γ → Submodule ℂ (EuclideanSpace ℂ (Fin d))) :
    Function.Injective (tensorFamily b V) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  funext i
  apply Subtype.ext
  ext k
  have hk : ∑ j, ((x j : EuclideanSpace ℂ (Fin d)) k) • b j = 0 := by
    ext a
    have := congrArg (fun z : EuclideanSpace ℂ (Fin m × Fin d) => z (a, k)) hx
    simp only [tensorFamily_apply, WithLp.ofLp_sum, Finset.sum_apply, tensorMap_apply,
      PiLp.zero_apply] at this
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
    simpa [mul_comm] using this
  have := Fintype.linearIndependent_iff.1 hb _ hk i
  simpa using this

theorem finrank_range_tensorFamily {b : γ → EuclideanSpace ℂ (Fin m)}
    (hb : LinearIndependent ℂ b) (V : γ → Submodule ℂ (EuclideanSpace ℂ (Fin d))) {r : ℕ}
    (hV : ∀ i, finrank ℂ (V i) = r) :
    finrank ℂ (LinearMap.range (tensorFamily b V)) = Fintype.card γ * r := by
  rw [LinearMap.finrank_range_of_inj (tensorFamily_injective hb V), Module.finrank_pi_fintype]
  simp [hV]

theorem isOrtho_range_tensorFamily {γ' : Type} [Fintype γ']
    (b : γ → EuclideanSpace ℂ (Fin m)) (V : γ → Submodule ℂ (EuclideanSpace ℂ (Fin d)))
    (b' : γ' → EuclideanSpace ℂ (Fin m)) (V' : γ' → Submodule ℂ (EuclideanSpace ℂ (Fin d)))
    (h : ∀ i j, inner ℂ (b i) (b' j) = 0 ∨ V i ⟂ V' j) :
    LinearMap.range (tensorFamily b V) ⟂ LinearMap.range (tensorFamily b' V') := by
  rw [Submodule.isOrtho_iff_inner_eq]
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  rw [tensorFamily_apply, tensorFamily_apply, sum_inner]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [inner_tensorMap]
  rcases h i j with h' | h'
  · rw [h', zero_mul]
  · rw [h'.inner_eq (x i).2 (y j).2, mul_zero]

end Construction

theorem exists_basis_of_iSup_eq_top {m : ℕ} {κ : Type}
    (L : κ → Submodule ℂ (EuclideanSpace ℂ (Fin m))) (hL : (⨆ y, L y) = ⊤) :
    ∃ (γ : Type) (_ : Fintype γ) (b : γ → EuclideanSpace ℂ (Fin m)) (c : γ → κ),
      LinearIndependent ℂ b ∧ Fintype.card γ = m ∧ ∀ i, b i ∈ L (c i) := by
  obtain ⟨s, hs, hspan, hli⟩ :=
    exists_linearIndependent ℂ (⋃ y, (L y : Set (EuclideanSpace ℂ (Fin m))))
  have htop : Submodule.span ℂ s = ⊤ := by
    rw [hspan, Submodule.span_iUnion]
    simpa using hL
  let B := Basis.mk hli (by rw [Subtype.range_coe, htop])
  let _ : Fintype s := FiniteDimensional.fintypeBasisIndex B
  have hc : ∀ i : s, ∃ y, (i : EuclideanSpace ℂ (Fin m)) ∈ L y := fun i =>
    Set.mem_iUnion.1 (hs i.2)
  choose c hc using hc
  refine ⟨s, inferInstance, fun i => i, c, hli, ?_, hc⟩
  rw [← finrank_eq_card_basis B]
  simp

theorem projectiveValues_subset {G H : Graph} (h : SubspaceCohomomorphism G H) :
    projectiveValues H.rel ⊆ projectiveValues G.rel := by
  obtain ⟨m, hm, L, hspan, horth⟩ := h
  rintro _ ⟨d, r, U, hr, hU, hH, rfl⟩
  have hb := fun v => exists_basis_of_iSup_eq_top (L v) (hspan v)
  choose γ hγ b c hli hcard hmem using hb
  have h := div_mem_projectiveValues (R := G.rel) (E := EuclideanSpace ℂ (Fin m × Fin d))
    (Nat.mul_pos hm hr)
    (fun v => LinearMap.range (tensorFamily (b v) (fun i => U (c v i))))
    (fun v => by rw [finrank_range_tensorFamily (hli v) _ (fun i => hU _), hcard v])
    (fun v w hvw => isOrtho_range_tensorFamily _ _ _ _ fun i j => by
      by_cases hyz : H.rel (c v i) (c w j)
      · exact Or.inl ((horth v w _ _ hvw hyz).inner_eq (hmem v i) (hmem w j))
      · exact Or.inr (hH _ _ hyz))
  convert h using 1
  simp only [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin]
  push_cast
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

theorem subspaceCohomomorphism_of_entanglementAssisted {G H : Graph}
    (h : EntanglementAssisted G H) : SubspaceCohomomorphism G H := by
  obtain ⟨d, hd, W, hW, E, hE, hsum, hzero⟩ := h
  refine ⟨d, hd, fun v y => LinearMap.range (toEuclideanLin (E v y)), fun v => ?_,
    fun v w y z hvw hyz => isOrtho_range ?_⟩
  · refine eq_top_iff.2 fun x _ => ?_
    have hinv : W * W⁻¹ = 1 := mul_nonsing_inv W ((isUnit_iff_isUnit_det W).1 hW.isUnit)
    have hx : x = ∑ y, toEuclideanLin (E v y) (toEuclideanLin W⁻¹ x) := by
      rw [← LinearMap.sum_apply, ← map_sum, hsum v]
      change x = toEuclideanCLM (𝕜 := ℂ) W (toEuclideanCLM (𝕜 := ℂ) W⁻¹ x)
      have : toEuclideanCLM (𝕜 := ℂ) W (toEuclideanCLM (𝕜 := ℂ) W⁻¹ x) =
          toEuclideanCLM (𝕜 := ℂ) (W * W⁻¹) x := by
        rw [map_mul]
        rfl
      rw [this, hinv, map_one]
      rfl
    rw [hx]
    exact Submodule.sum_mem _ fun y _ =>
      Submodule.mem_iSup_of_mem y (LinearMap.mem_range_self _ _)
  · rw [(hE v y).isHermitian.eq]
    exact hzero v w y z hvw hyz

end B0189

end
