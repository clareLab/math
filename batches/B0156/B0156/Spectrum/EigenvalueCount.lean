module

public import B0156.Concentration.MatrixExponential

@[expose] public section

namespace B0156

open Matrix Finset
open scoped MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma re_star_mul_self_eq_normSq (c : ℂ) : (star c * c).re = Complex.normSq c := by
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

omit [DecidableEq ι] in
lemma re_star_dotProduct_self (z : ι → ℂ) : (star z ⬝ᵥ z).re = ∑ i, Complex.normSq (z i) := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, re_star_mul_self_eq_normSq]

lemma star_dotProduct_unitary {U : Matrix ι ι ℂ} (hU : star U * U = 1) (x y : ι → ℂ) :
    star (U *ᵥ x) ⬝ᵥ (U *ᵥ y) = star x ⬝ᵥ y := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose, hU,
    one_mulVec]

theorem card_eigenvalues_le_add_finrank {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (μ : ℝ)
    (S : Submodule ℂ (ι → ℂ))
    (hS : ∀ x ∈ S, x ≠ 0 → μ * (star x ⬝ᵥ x).re < (star x ⬝ᵥ (A *ᵥ x)).re) :
    (univ.filter fun i => hA.eigenvalues i ≤ μ).card + Module.finrank ℂ S ≤
      Fintype.card ι := by
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : star U * U = 1 := (star_mul_unitary hA)
  set I := univ.filter fun i => hA.eigenvalues i ≤ μ
  let g : (I → ℂ) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun y i => if h : i ∈ I then y ⟨i, h⟩ else 0
      map_add' := fun y y' => by
        ext i
        by_cases h : i ∈ I <;> simp [h]
      map_smul' := fun c y => by
        ext i
        by_cases h : i ∈ I <;> simp [h] }
  have hg : ∀ y i, g y i = if h : i ∈ I then y ⟨i, h⟩ else 0 := fun _ _ => rfl
  let f := (Matrix.mulVecLin U).comp g
  have hfy : ∀ y, f y = U *ᵥ g y := fun _ => rfl
  have hinj : Function.Injective f := fun y y' h => by
    have h1 : g y = g y' := by
      have h2 : star U *ᵥ (U *ᵥ g y) = star U *ᵥ (U *ᵥ g y') := by rw [← hfy, ← hfy, h]
      simpa only [mulVec_mulVec, hU, one_mulVec] using h2
    ext ⟨i, hi⟩
    have := congrFun h1 i
    simpa only [hg, hi, ↓reduceDIte] using this
  set E := LinearMap.range f
  have hE : Module.finrank ℂ E = I.card := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe]
  have hdisj : E ⊓ S = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf] at hx
    obtain ⟨⟨y, rfl⟩, hxS⟩ := hx
    rw [Submodule.mem_bot]
    by_contra hne
    have hlt := hS _ hxS hne
    set z := g y
    have h1 : star (f y) ⬝ᵥ f y = star z ⬝ᵥ z := by
      rw [hfy, star_dotProduct_unitary hU]
    have hAx : A *ᵥ f y = U *ᵥ (diagonal (fun i => (hA.eigenvalues i : ℂ)) *ᵥ z) := by
      have hAe := (eq_conj_diagonal hA)
      calc A *ᵥ f y = (U * diagonal (fun i => (hA.eigenvalues i : ℂ)) * star U) *ᵥ f y := by
            rw [← hAe]
        _ = U *ᵥ (diagonal (fun i => (hA.eigenvalues i : ℂ)) *ᵥ z) := by
            rw [hfy, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec _ (star U) U, hU, one_mulVec]
    have h2 : (star (f y) ⬝ᵥ (A *ᵥ f y)).re = ∑ i, hA.eigenvalues i * Complex.normSq (z i) := by
      rw [hAx, hfy, star_dotProduct_unitary hU]
      simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_left_comm, Complex.re_ofReal_mul, re_star_mul_self_eq_normSq]
    have h3 : ∑ i, hA.eigenvalues i * Complex.normSq (z i) ≤
        μ * ∑ i, Complex.normSq (z i) := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ I
      · exact mul_le_mul_of_nonneg_right (mem_filter.mp hi).2 (Complex.normSq_nonneg _)
      · have : z i = 0 := by simp only [z, hg, hi, ↓reduceDIte]
        rw [this, Complex.normSq_zero, mul_zero, mul_zero]
    rw [h1, re_star_dotProduct_self] at hlt
    rw [h2] at hlt
    linarith
  have hle := Submodule.finrank_sup_add_finrank_inf_eq E S
  rw [hdisj, finrank_bot, add_zero, hE] at hle
  have h4 := Submodule.finrank_le (E ⊔ S)
  rw [Module.finrank_fintype_fun_eq_card] at h4
  omega

def perpSpace (G : Submodule ℂ (ι → ℂ)) : Submodule ℂ (ι → ℂ) where
  carrier := {x | ∀ g ∈ G, star g ⬝ᵥ x = 0}
  add_mem' := fun ha hb g hg => by rw [dotProduct_add, ha g hg, hb g hg, add_zero]
  zero_mem' := fun g _ => dotProduct_zero _
  smul_mem' := fun c x hx g hg => by rw [dotProduct_smul, hx g hg, smul_zero]

omit [DecidableEq ι] in
lemma mem_perpSpace {G : Submodule ℂ (ι → ℂ)} {x : ι → ℂ} :
    x ∈ perpSpace G ↔ ∀ g ∈ G, star g ⬝ᵥ x = 0 := Iff.rfl

omit [DecidableEq ι] in
theorem card_le_finrank_add_finrank_perpSpace (G : Submodule ℂ (ι → ℂ)) :
    Fintype.card ι ≤ Module.finrank ℂ G + Module.finrank ℂ (perpSpace G) := by
  set d := Module.finrank ℂ G
  set b := Module.finBasis ℂ G
  let Φ : (ι → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun x j => star ((b j : G) : ι → ℂ) ⬝ᵥ x
      map_add' := fun x y => by
        ext j
        simp [dotProduct_add]
      map_smul' := fun c x => by
        ext j
        simp [dotProduct_smul] }
  have hker : LinearMap.ker Φ ≤ perpSpace G := by
    intro x hx g hg
    have hx' : ∀ j, star ((b j : G) : ι → ℂ) ⬝ᵥ x = 0 := fun j => congrFun hx j
    have hsum := b.sum_repr ⟨g, hg⟩
    have hg' : g = ∑ j, (b.repr ⟨g, hg⟩ j) • ((b j : G) : ι → ℂ) := by
      have := congrArg (fun y : G => (y : ι → ℂ)) hsum
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using this.symm
    rw [hg', star_sum, sum_dotProduct]
    refine sum_eq_zero fun j _ => ?_
    rw [star_smul, smul_dotProduct, hx' j, smul_zero]
  have h1 := LinearMap.finrank_range_add_finrank_ker Φ
  have h2 : Module.finrank ℂ (LinearMap.range Φ) ≤ d := by
    have := Submodule.finrank_le (LinearMap.range Φ)
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
  have h3 := Submodule.finrank_mono hker
  rw [Module.finrank_fintype_fun_eq_card] at h1
  omega

end B0156
