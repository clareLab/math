module

public import B0155.Chain.Distance

@[expose] public section

namespace B0155

open Matrix Finset

noncomputable section

variable {S S' : Type} [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']

theorem pow_mulVec_comp {A : Matrix S S ℝ} {B : Matrix S' S' ℝ} {φ : S' → S}
    (h : ∀ g : S → ℝ, B *ᵥ (g ∘ φ) = (A *ᵥ g) ∘ φ) (m : ℕ) (g : S → ℝ) :
    B ^ m *ᵥ (g ∘ φ) = (A ^ m *ᵥ g) ∘ φ := by
  induction m generalizing g with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, h, pow_succ', ← Matrix.mulVec_mulVec]

theorem exp_mulVec_comp {A : Matrix S S ℝ} {B : Matrix S' S' ℝ} {φ : S' → S}
    (h : ∀ g : S → ℝ, B *ᵥ (g ∘ φ) = (A *ᵥ g) ∘ φ) (g : S → ℝ) :
    NormedSpace.exp B *ᵥ (g ∘ φ) = (NormedSpace.exp A *ᵥ g) ∘ φ := by
  funext s
  have h1 : HasSum (fun m : ℕ => ((((m.factorial : ℝ)⁻¹) • B ^ m) *ᵥ (g ∘ φ)) s)
      ((NormedSpace.exp B *ᵥ (g ∘ φ)) s) := by
    simp only [Matrix.mulVec, dotProduct]
    exact hasSum_sum fun j _ => (exp_hasSum_apply B s j).mul_right _
  have h2 : HasSum (fun m : ℕ => ((((m.factorial : ℝ)⁻¹) • A ^ m) *ᵥ g) (φ s))
      ((NormedSpace.exp A *ᵥ g) (φ s)) := by
    simp only [Matrix.mulVec, dotProduct]
    exact hasSum_sum fun j _ => (exp_hasSum_apply A (φ s) j).mul_right _
  refine h1.unique (h2.congr_fun fun m => ?_)
  rw [Matrix.smul_mulVec, Matrix.smul_mulVec, pow_mulVec_comp h m g]
  rfl

theorem transitionMatrix_mulVec_comp {A : Matrix S S ℝ} {B : Matrix S' S' ℝ} {φ : S' → S}
    (h : ∀ g : S → ℝ, B *ᵥ (g ∘ φ) = (A *ᵥ g) ∘ φ) (t : ℝ) (g : S → ℝ) :
    transitionMatrix B t *ᵥ (g ∘ φ) = (transitionMatrix A t *ᵥ g) ∘ φ :=
  exp_mulVec_comp (fun g => by rw [Matrix.smul_mulVec, h, Matrix.smul_mulVec]; rfl) g

theorem sum_filter_transitionMatrix {A : Matrix S S ℝ} {B : Matrix S' S' ℝ} {φ : S' → S}
    (h : ∀ g : S → ℝ, B *ᵥ (g ∘ φ) = (A *ᵥ g) ∘ φ) (t : ℝ) (s' : S') (y : S) :
    ∑ z ∈ univ.filter (fun z => φ z = y), transitionMatrix B t s' z =
      transitionMatrix A t (φ s') y := by
  have e := congrFun (transitionMatrix_mulVec_comp h t fun z => if z = y then 1 else 0) s'
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  rw [Finset.sum_filter]
  exact e

omit [DecidableEq S'] in
theorem totalVariation_pushforward_le (φ : S' → S) (μ ν : S' → ℝ) :
    totalVariation (fun y => ∑ z ∈ univ.filter (fun z => φ z = y), μ z)
        (fun y => ∑ z ∈ univ.filter (fun z => φ z = y), ν z) ≤ totalVariation μ ν := by
  unfold totalVariation
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  calc ∑ y, |∑ z ∈ univ.filter (fun z => φ z = y), μ z -
        ∑ z ∈ univ.filter (fun z => φ z = y), ν z|
      ≤ ∑ y, ∑ z ∈ univ.filter (fun z => φ z = y), |μ z - ν z| := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ z, |μ z - ν z| := Finset.sum_fiberwise _ _ _

theorem worstCaseDistance_le_of_intertwining {A : Matrix S S ℝ} {B : Matrix S' S' ℝ}
    {φ : S' → S} (h : ∀ g : S → ℝ, B *ᵥ (g ∘ φ) = (A *ᵥ g) ∘ φ)
    (hsurj : Function.Surjective φ) {c : ℕ}
    (hc : ∀ y, (univ.filter fun z => φ z = y).card = c) (t : ℝ) :
    worstCaseDistance A t ≤ worstCaseDistance B t := by
  refine worstCaseDistance_le (worstCaseDistance_nonneg _ _) fun y => ?_
  obtain ⟨s', rfl⟩ := hsurj y
  have hcard : Fintype.card S' = c * Fintype.card S := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := φ) (t := univ)
      (fun _ _ => Finset.mem_univ _)]
    simp only [hc, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    ring
  have hrow : transitionMatrix A t (φ s') =
      fun y => ∑ z ∈ univ.filter (fun z => φ z = y), transitionMatrix B t s' z :=
    funext fun y => (sum_filter_transitionMatrix h t s' y).symm
  have hunif : (fun _ => 1 / (Fintype.card S : ℝ)) =
      fun y => ∑ z ∈ univ.filter (fun z => φ z = y), 1 / (Fintype.card S' : ℝ) := by
    funext y
    rw [Finset.sum_const, hc, hcard, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · exfalso
      have := hc (φ s')
      rw [h0, Finset.card_eq_zero] at this
      exact (Finset.eq_empty_iff_forall_notMem.1 this) s' (by simp)
    · push_cast
      have : (0 : ℝ) < c := by exact_mod_cast h0
      field_simp
  rw [hrow, hunif]
  exact (totalVariation_pushforward_le φ _ _).trans (totalVariation_le_worstCaseDistance B t s')

theorem mixingTime_le_mixingTime_of_le {S'' : Type} [Fintype S''] [DecidableEq S'']
    {A : Matrix S S ℝ} {B : Matrix S'' S'' ℝ} {ε ε' : ℝ}
    (h : ∀ t, 0 ≤ t → worstCaseDistance B t ≤ ε → worstCaseDistance A t ≤ ε')
    (hex : ∃ t, 0 ≤ t ∧ worstCaseDistance B t ≤ ε) :
    mixingTime A ε' ≤ mixingTime B ε := by
  unfold mixingTime
  exact csInf_le_csInf ⟨0, fun _ ht => ht.1⟩ hex fun t ht => ⟨ht.1, h t ht.1 ht.2⟩

end

end B0155
