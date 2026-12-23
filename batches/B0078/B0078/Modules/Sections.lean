module

public import B0078.Curve.RiemannRoch
public import B0078.Kronecker.Basic

@[expose] public section

open Module

namespace B0078

noncomputable section

namespace Curve

open IsDedekindDomain KMod

def mulMap {s : K} {E : Divisor} (hs : s ∈ L E) (D D' : Divisor) (h : D + E = D') :
    L D →ₗ[ℂ] L D' where
  toFun f := ⟨s * f.1, h ▸ by rw [mul_comm]; exact mul_mem_L f.2 hs⟩
  map_add' f g := by ext; simp [mul_add]
  map_smul' c f := by ext; simp

@[simp] lemma mulMap_apply {s : K} {E : Divisor} (hs : s ∈ L E) (D D' : Divisor)
    (h : D + E = D') (f : L D) : (mulMap hs D D' h f : K) = s * f := rfl

lemma xK_mem : algebraMap R K xc ∈ L (3 • oD) := by
  have : (3 • oD : Divisor) = Finsupp.single none ((3 : ℕ) : ℤ) := by
    simp [oD, Finsupp.smul_single]
  rw [this, mem_L_single_none_iff]
  refine ⟨xc, (mem_Rle_iff _ _).mpr ?_, rfl⟩
  have : xc = (Polynomial.X : Polynomial ℂ) • (1 : R) + (0 : Polynomial ℂ) • yc := by
    simp [xc, Algebra.smul_def]
  rw [this, degN_le_iff]
  refine ⟨Polynomial.mem_degreeLT.mpr ?_, Submodule.zero_mem _⟩
  rw [Polynomial.degree_X]; exact WithBot.coe_lt_coe.mpr (by norm_num)

lemma yK_mem : algebraMap R K yc ∈ L (3 • oD) := by
  have : (3 • oD : Divisor) = Finsupp.single none ((3 : ℕ) : ℤ) := by
    simp [oD, Finsupp.smul_single]
  rw [this, mem_L_single_none_iff]
  refine ⟨yc, (mem_Rle_iff _ _).mpr ?_, rfl⟩
  have : yc = (0 : Polynomial ℂ) • (1 : R) + (1 : Polynomial ℂ) • yc := by simp
  rw [this, degN_le_iff]
  refine ⟨Submodule.zero_mem _, Polynomial.mem_degreeLT.mpr ?_⟩
  rw [Polynomial.degree_one]; exact WithBot.coe_lt_coe.mpr (by norm_num)

lemma oD_nonneg : (0 : Divisor) ≤ oD := single_nonneg none

lemma oneK_mem : (1 : K) ∈ L (3 • oD) := one_mem_L (nsmul_nonneg oD_nonneg 3)

def sec : Fin 3 → K := ![1, algebraMap R K xc, algebraMap R K yc]

lemma sec_mem (j : Fin 3) : sec j ∈ L (3 • oD) := by
  fin_cases j
  · exact oneK_mem
  · exact xK_mem
  · exact yK_mem

abbrev F (D : Divisor) : KMod where
  V₀ := L (6 • oD - D)
  V₁ := L (9 • oD - D)
  arr j := mulMap (sec_mem j) _ _ (by abel)

lemma F_arr_apply (D : Divisor) (j : Fin 3) (f : L (6 • oD - D)) :
    (((F D).arr j f : L (9 • oD - D)) : K) = sec j * (f : K) := rfl

def NoCommonZero (σ₁ : K) (E₁ : Divisor) (σ₂ : K) (E₂ : Divisor) : Prop :=
  ∀ q, val q σ₁ = WithZero.exp (E₁ q) ∨ val q σ₂ = WithZero.exp (E₂ q)

variable {DU D₁ D₂ G : Divisor} {σ₁ σ₂ : K}

def twoβ (h₁ : σ₁ ∈ L (D₁ - DU)) (h₂ : σ₂ ∈ L (D₂ - DU)) (G : Divisor) :
    L (G - (D₁ + D₂ - DU)) →ₗ[ℂ] L (G - D₁) × L (G - D₂) :=
  LinearMap.prod (-mulMap h₂ _ _ (by abel)) (mulMap h₁ _ _ (by abel))

def twoα (h₁ : σ₁ ∈ L (D₁ - DU)) (h₂ : σ₂ ∈ L (D₂ - DU)) (G : Divisor) :
    L (G - D₁) × L (G - D₂) →ₗ[ℂ] L (G - DU) :=
  LinearMap.coprod (mulMap h₁ _ _ (by abel)) (mulMap h₂ _ _ (by abel))

lemma twoβ_fst (h₁ : σ₁ ∈ L (D₁ - DU)) (h₂ : σ₂ ∈ L (D₂ - DU)) (f : L (G - (D₁ + D₂ - DU))) :
    ((twoβ h₁ h₂ G f).1 : K) = -(σ₂ * f) := rfl

lemma twoβ_snd (h₁ : σ₁ ∈ L (D₁ - DU)) (h₂ : σ₂ ∈ L (D₂ - DU)) (f : L (G - (D₁ + D₂ - DU))) :
    ((twoβ h₁ h₂ G f).2 : K) = σ₁ * f := rfl

lemma twoα_apply (h₁ : σ₁ ∈ L (D₁ - DU)) (h₂ : σ₂ ∈ L (D₂ - DU)) (g : L (G - D₁) × L (G - D₂)) :
    (twoα h₁ h₂ G g : K) = σ₁ * g.1 + σ₂ * g.2 := rfl

lemma twoβ_injective (h₁ : σ₁ ∈ L (D₁ - DU)) (h₂ : σ₂ ∈ L (D₂ - DU)) (h₁0 : σ₁ ≠ 0) :
    Function.Injective (twoβ h₁ h₂ G) := by
  intro f g hfg
  have := congrArg (fun x => ((x.2 : L (G - D₂)) : K)) hfg
  simp only [twoβ_snd] at this
  exact Subtype.ext (mul_left_cancel₀ h₁0 this)

lemma twoα_twoβ (h₁ : σ₁ ∈ L (D₁ - DU)) (h₂ : σ₂ ∈ L (D₂ - DU)) (f : L (G - (D₁ + D₂ - DU))) :
    twoα h₁ h₂ G (twoβ h₁ h₂ G f) = 0 := by
  apply Subtype.ext
  rw [twoα_apply, twoβ_fst, twoβ_snd, ZeroMemClass.coe_zero]
  ring

lemma exact_twoβ_twoα (h₁ : σ₁ ∈ L (D₁ - DU)) (h₂ : σ₂ ∈ L (D₂ - DU)) (h₁0 : σ₁ ≠ 0)
    (h₂0 : σ₂ ≠ 0) (hz : NoCommonZero σ₁ (D₁ - DU) σ₂ (D₂ - DU)) :
    Function.Exact (twoβ h₁ h₂ G) (twoα h₁ h₂ G) := by
  intro g
  constructor
  · intro hg
    have hsum : σ₁ * (g.1 : K) + σ₂ * (g.2 : K) = 0 := by
      rw [← twoα_apply h₁ h₂ g, hg, ZeroMemClass.coe_zero]
    have hf' : (g.2 : K) / σ₁ = -(g.1 : K) / σ₂ := by
      rw [div_eq_div_iff h₁0 h₂0]
      linear_combination hsum
    have hfmem : (g.2 : K) / σ₁ ∈ L (G - (D₁ + D₂ - DU)) := by
      intro q
      rcases hz q with hq | hq
      · rw [map_div₀, hq]
        have := g.2.2 q
        rw [div_le_iff₀ (zero_lt_iff.mpr WithZero.exp_ne_zero), ← WithZero.exp_add]
        convert this using 2
        simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply]
        ring
      · rw [hf', map_div₀, Valuation.map_neg, hq]
        have := g.1.2 q
        rw [div_le_iff₀ (zero_lt_iff.mpr WithZero.exp_ne_zero), ← WithZero.exp_add]
        convert this using 2
        simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply]
        ring
    refine ⟨⟨_, hfmem⟩, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · rw [twoβ_fst]
      change -(σ₂ * ((g.2 : K) / σ₁)) = g.1
      rw [hf', mul_div_assoc', mul_div_cancel_left₀ _ h₂0, neg_neg]
    · rw [twoβ_snd]
      change σ₁ * ((g.2 : K) / σ₁) = g.2
      rw [mul_div_cancel₀ _ h₁0]
  · rintro ⟨f, rfl⟩
    exact twoα_twoβ h₁ h₂ f

lemma twoα_surjective (h₁ : σ₁ ∈ L (D₁ - DU)) (h₂ : σ₂ ∈ L (D₂ - DU)) (h₁0 : σ₁ ≠ 0)
    (h₂0 : σ₂ ≠ 0) (hz : NoCommonZero σ₁ (D₁ - DU) σ₂ (D₂ - DU))
    (hW : 1 ≤ deg (G - (D₁ + D₂ - DU))) (hG₁ : 1 ≤ deg (G - D₁)) (hG₂ : 1 ≤ deg (G - D₂)) :
    Function.Surjective (twoα h₁ h₂ G) := by
  have hdeg₁ : 0 ≤ deg (D₁ - DU) := by
    by_contra h
    rw [not_le] at h
    have h1 := h₁
    rw [L_eq_bot_of_deg_neg h, Submodule.mem_bot] at h1
    exact h₁0 h1
  have hU : 1 ≤ deg (G - DU) := by
    have : G - DU = (G - D₁) + (D₁ - DU) := by abel
    rw [this, map_add]; omega
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  have hker : LinearMap.ker (twoα h₁ h₂ G) = LinearMap.range (twoβ h₁ h₂ G) :=
    LinearMap.exact_iff.mp (exact_twoβ_twoα h₁ h₂ h₁0 h₂0 hz)
  have h1 := LinearMap.finrank_range_add_finrank_ker (twoα h₁ h₂ G)
  rw [hker, LinearMap.finrank_range_of_inj (twoβ_injective h₁ h₂ h₁0), finrank_prod] at h1
  have e1 := finrank_L hW
  have e2 := finrank_L hG₁
  have e3 := finrank_L hG₂
  have e4 := finrank_L hU
  have hd : deg (G - DU) = deg (G - D₁) + deg (G - D₂) - deg (G - (D₁ + D₂ - DU)) := by
    simp only [map_sub, map_add]; ring
  omega

def twoSectionSES (h₁ : σ₁ ∈ L (D₁ - DU)) (h₂ : σ₂ ∈ L (D₂ - DU)) (h₁0 : σ₁ ≠ 0)
    (h₂0 : σ₂ ≠ 0) (hz : NoCommonZero σ₁ (D₁ - DU) σ₂ (D₂ - DU))
    (h6 : 1 ≤ deg (6 • oD - (D₁ + D₂ - DU)) ∧ 1 ≤ deg (6 • oD - D₁) ∧ 1 ≤ deg (6 • oD - D₂))
    (h9 : 1 ≤ deg (9 • oD - (D₁ + D₂ - DU)) ∧ 1 ≤ deg (9 • oD - D₁) ∧ 1 ≤ deg (9 • oD - D₂)) :
    KMod.SES (F (D₁ + D₂ - DU)) (KMod.sum (F D₁) (F D₂)) (F DU) where
  i := ⟨twoβ h₁ h₂ _, twoβ h₁ h₂ _, fun j => LinearMap.ext fun f => Prod.ext
      (Subtype.ext (by
        change -(σ₂ * (sec j * (f : K))) = sec j * -(σ₂ * (f : K))
        ring))
      (Subtype.ext (by
        change σ₁ * (sec j * (f : K)) = sec j * (σ₁ * (f : K))
        ring))⟩
  p := ⟨twoα h₁ h₂ _, twoα h₁ h₂ _, fun j => LinearMap.ext fun g => Subtype.ext (by
      change σ₁ * (sec j * (g.1 : K)) + σ₂ * (sec j * (g.2 : K)) =
        sec j * (σ₁ * (g.1 : K) + σ₂ * (g.2 : K))
      ring)⟩
  inj₀ := twoβ_injective h₁ h₂ h₁0
  inj₁ := twoβ_injective h₁ h₂ h₁0
  surj₀ := twoα_surjective h₁ h₂ h₁0 h₂0 hz h6.1 h6.2.1 h6.2.2
  surj₁ := twoα_surjective h₁ h₂ h₁0 h₂0 hz h9.1 h9.2.1 h9.2.2
  exact₀ := exact_twoβ_twoα h₁ h₂ h₁0 h₂0 hz
  exact₁ := exact_twoβ_twoα h₁ h₂ h₁0 h₂0 hz

lemma deg_oD : deg oD = 1 := deg_single none 1

lemma finrank_F₀ {D : Divisor} (hD : deg D ≤ 5) : (finrank ℂ (F D).V₀ : ℤ) = 6 - deg D := by
  have h := finrank_L (D := 6 • oD - D)
    (by rw [map_sub, map_nsmul, deg_oD, nsmul_eq_mul, mul_one]; omega)
  rw [map_sub, map_nsmul, deg_oD, nsmul_eq_mul, mul_one] at h
  simpa using h

lemma finrank_F₁ {D : Divisor} (hD : deg D ≤ 5) : (finrank ℂ (F D).V₁ : ℤ) = 9 - deg D := by
  have h := finrank_L (D := 9 • oD - D)
    (by rw [map_sub, map_nsmul, deg_oD, nsmul_eq_mul, mul_one]; omega)
  rw [map_sub, map_nsmul, deg_oD, nsmul_eq_mul, mul_one] at h
  simpa using h

end Curve

end

end B0078
