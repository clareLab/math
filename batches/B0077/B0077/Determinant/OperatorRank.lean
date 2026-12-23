module

public import B0077.States.Rank
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace B0077

open Finset

section SchmidtRank

variable {α β : Type*}

def SchmidtRankLE (S : Finset α) (f : (α → β) → ℂ) (R : ℕ) : Prop :=
  ∃ F G : Fin R → (α → β) → ℂ, (∀ k, DependsOn (F k) (S : Set α)) ∧
    (∀ k, DependsOn (G k) ((S : Set α)ᶜ)) ∧ ∀ w, f w = ∑ k, F k w * G k w

variable {S : Finset α}

theorem dependsOn_mul {s : Set α} {f g : (α → β) → ℂ} (hf : DependsOn f s) (hg : DependsOn g s) :
    DependsOn (fun w => f w * g w) s := fun _ _ h => by beta_reduce; rw [hf h, hg h]

theorem dependsOn_const_fun (s : Set α) (c : ℂ) : DependsOn (fun _ : α → β => c) s :=
  (dependsOn_const c).mono (Set.empty_subset s)

theorem SchmidtRankLE.of_dependsOn {f : (α → β) → ℂ} (hf : DependsOn f (S : Set α)) :
    SchmidtRankLE S f 1 :=
  ⟨fun _ => f, fun _ _ => 1, fun _ => hf, fun _ => dependsOn_const_fun _ 1,
    fun w => by simp⟩

theorem SchmidtRankLE.const (c : ℂ) : SchmidtRankLE S (fun _ : α → β => c) 1 :=
  SchmidtRankLE.of_dependsOn (dependsOn_const_fun _ c)

theorem SchmidtRankLE.congr {f g : (α → β) → ℂ} {R : ℕ} (h : SchmidtRankLE S f R)
    (hfg : ∀ w, g w = f w) : SchmidtRankLE S g R := by
  obtain ⟨F, G, hF, hG, he⟩ := h
  exact ⟨F, G, hF, hG, fun w => by rw [hfg, he]⟩

theorem SchmidtRankLE.add {f g : (α → β) → ℂ} {R R' : ℕ} (hf : SchmidtRankLE S f R)
    (hg : SchmidtRankLE S g R') : SchmidtRankLE S (fun w => f w + g w) (R + R') := by
  obtain ⟨F, G, hF, hG, he⟩ := hf
  obtain ⟨F', G', hF', hG', he'⟩ := hg
  refine ⟨fun k => Sum.elim F F' (finSumFinEquiv.symm k),
    fun k => Sum.elim G G' (finSumFinEquiv.symm k), fun k => ?_, fun k => ?_, fun w => ?_⟩
  · beta_reduce
    generalize finSumFinEquiv.symm k = j
    rcases j with j | j
    · exact hF j
    · exact hF' j
  · beta_reduce
    generalize finSumFinEquiv.symm k = j
    rcases j with j | j
    · exact hG j
    · exact hG' j
  · beta_reduce
    rw [he, he', ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp

theorem SchmidtRankLE.mul {f g : (α → β) → ℂ} {R R' : ℕ} (hf : SchmidtRankLE S f R)
    (hg : SchmidtRankLE S g R') : SchmidtRankLE S (fun w => f w * g w) (R * R') := by
  obtain ⟨F, G, hF, hG, he⟩ := hf
  obtain ⟨F', G', hF', hG', he'⟩ := hg
  refine ⟨fun k => fun w => F (finProdFinEquiv.symm k).1 w * F' (finProdFinEquiv.symm k).2 w,
    fun k => fun w => G (finProdFinEquiv.symm k).1 w * G' (finProdFinEquiv.symm k).2 w,
    fun k => dependsOn_mul (hF _) (hF' _), fun k => dependsOn_mul (hG _) (hG' _),
    fun w => ?_⟩
  beta_reduce
  rw [he, he', ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.symm_apply_apply]
  ring

theorem SchmidtRankLE.const_mul {f : (α → β) → ℂ} {R : ℕ} (hf : SchmidtRankLE S f R)
    (c : ℂ) : SchmidtRankLE S (fun w => c * f w) R := by
  obtain ⟨F, G, hF, hG, he⟩ := hf
  refine ⟨fun k w => c * F k w, G, fun k => dependsOn_mul (dependsOn_const_fun _ c) (hF k), hG,
    fun w => ?_⟩
  beta_reduce
  rw [he, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem SchmidtRankLE.sum {K : ℕ} {f : Fin K → (α → β) → ℂ} {R : ℕ}
    (hf : ∀ l, SchmidtRankLE S (f l) R) : SchmidtRankLE S (fun w => ∑ l, f l w) (K * R) := by
  choose F G hF hG he using hf
  refine ⟨fun k => F (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2,
    fun k => G (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2,
    fun k => hF _ _, fun k => hG _ _, fun w => ?_⟩
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  exact Finset.sum_congr rfl fun l _ => he l w

theorem SchmidtRankLE.prod_apply [Fintype α] [DecidableEq α] (u : α → β → ℂ) :
    SchmidtRankLE S (fun w => ∏ i, u i (w i)) 1 := by
  refine ⟨fun _ w => ∏ i ∈ S, u i (w i), fun _ w => ∏ i ∈ Sᶜ, u i (w i),
    fun _ x y h => Finset.prod_congr rfl fun i hi => by rw [h i hi],
    fun _ x y h => Finset.prod_congr rfl fun i hi => by
      rw [h i (by simpa using Finset.mem_compl.mp hi)], fun w => ?_⟩
  rw [Fin.sum_univ_one, Finset.prod_mul_prod_compl]

end SchmidtRank

section Choi

open scoped Matrix

variable {n q : ℕ}

theorem ofReal_sqrt_pow_mul_self (q n : ℕ) :
    (Real.sqrt ((q : ℝ) ^ n) : ℂ) * (Real.sqrt ((q : ℝ) ^ n) : ℂ) = (q : ℂ) ^ n := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  push_cast
  ring

theorem choiVector_norm (hq : 0 < q) {U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Fin q) ℂ) :
    star (choiVector U) ⬝ᵥ choiVector U = 1 := by
  have hUU : Uᴴ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hU
    rwa [Matrix.star_eq_conjTranspose] at h
  have htr : ∑ x : Fin n → Fin q, ∑ y : Fin n → Fin q, star (U y x) * U y x = (q : ℂ) ^ n := by
    have h : ∀ x : Fin n → Fin q, ∑ y, star (U y x) * U y x = 1 := fun x => by
      have := congrFun (congrFun hUU x) x
      simpa [Matrix.mul_apply] using this
    rw [Finset.sum_congr rfl fun x _ => h x, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin]
    simp
  have hq' : (q : ℂ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hq.ne')
  rw [dotProduct, ← (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) (Fin q)).symm.sum_comp]
  simp only [Fintype.sum_prod_type, choiVector, Pi.star_apply, star_div₀, star_ofReal,
    Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.sumArrowEquivProdArrow_symm_apply_inr]
  have e : ∀ x y : Fin n → Fin q, star (U y x) / (Real.sqrt ((q : ℝ) ^ n) : ℂ) *
      (U y x / (Real.sqrt ((q : ℝ) ^ n) : ℂ)) = star (U y x) * U y x / (q : ℂ) ^ n := by
    intro x y
    rw [div_mul_div_comm, ofReal_sqrt_pow_mul_self]
  simp only [e, ← Finset.sum_div, htr, div_self hq']

def pairConfiguration {n q : ℕ} (y x : Fin n → Fin q) : Fin n → Fin q × Fin q :=
  fun i => (y i, x i)

theorem rank_matricization_choiVector_le (hq : 0 < q)
    (Y : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ) (A : Finset (Fin n))
    {f : (Fin n → Fin q × Fin q) → ℂ} {R : ℕ} (hf : SchmidtRankLE A f R)
    (hY : ∀ y x, Y y x = f (pairConfiguration y x)) :
    (matricization (D := fun _ => q) (choiVector Y) (A.disjSum A)).rank ≤ R := by
  obtain ⟨F, G, hF, hG, he⟩ := hf
  set e := Equiv.piEquivPiSubtypeProd (· ∈ A.disjSum A) (fun _ : Fin n ⊕ Fin n => Fin q)
  let u₀ : ∀ _ : {i // i ∈ A.disjSum A}, Fin q := fun _ => ⟨0, hq⟩
  let v₀ : ∀ _ : {i // i ∉ A.disjSum A}, Fin q := fun _ => ⟨0, hq⟩
  let g : (Fin n ⊕ Fin n → Fin q) → Fin n → Fin q × Fin q :=
    fun w => pairConfiguration (fun i => w (Sum.inr i)) (fun i => w (Sum.inl i))
  have hA : ∀ u v v', ∀ i ∈ (A : Set (Fin n)), g (e.symm (u, v)) i = g (e.symm (u, v')) i := by
    intro u v v' i hi
    have h1 : Sum.inl i ∈ A.disjSum A := Finset.inl_mem_disjSum.mpr hi
    have h2 : Sum.inr i ∈ A.disjSum A := Finset.inr_mem_disjSum.mpr hi
    simp [g, pairConfiguration, e, Equiv.piEquivPiSubtypeProd_symm_apply, h1, h2]
  have hB : ∀ u u' v, ∀ i ∈ (A : Set (Fin n))ᶜ, g (e.symm (u, v)) i = g (e.symm (u', v)) i := by
    intro u u' v i hi
    have hi' : i ∉ A := hi
    have h1 : Sum.inl i ∉ A.disjSum A := fun h => hi' (Finset.inl_mem_disjSum.mp h)
    have h2 : Sum.inr i ∉ A.disjSum A := fun h => hi' (Finset.inr_mem_disjSum.mp h)
    simp [g, pairConfiguration, e, Equiv.piEquivPiSubtypeProd_symm_apply, h1, h2]
  let P : Matrix (∀ _ : {i // i ∈ A.disjSum A}, Fin q) (Fin R) ℂ :=
    fun u k => F k (g (e.symm (u, v₀))) / (Real.sqrt (q ^ n) : ℂ)
  let Q : Matrix (Fin R) (∀ _ : {i // i ∉ A.disjSum A}, Fin q) ℂ :=
    fun k v => G k (g (e.symm (u₀, v)))
  have hM : matricization (D := fun _ => q) (choiVector Y) (A.disjSum A) = P * Q := by
    ext u v
    simp only [matricization, choiVector, P, Q]
    rw [hY, he, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hF k (hA u v v₀), hG k (hB u u₀ v)]
    ring
  rw [hM]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_le_card_width _).trans (Fintype.card_fin R).le)

theorem euclideanNorm_choiVector (Y : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ) :
    euclideanNorm (choiVector Y) = frobeniusNorm Y / Real.sqrt (q ^ n) := by
  have hq : 0 ≤ (q : ℝ) ^ n := by positivity
  rw [euclideanNorm, frobeniusNorm, ← Real.sqrt_div' _ hq]
  congr 1
  rw [← (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) (Fin q)).symm.sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [choiVector, Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_symm_mk, Sum.elim_inl,
    Sum.elim_inr, norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs,
    Real.sq_sqrt hq]

theorem choiVector_sub (Y Y' : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ) :
    choiVector (Y - Y') = choiVector Y - choiVector Y' := by
  ext w
  simp [choiVector, sub_div]

theorem vonNeumannEntropy_choiVector_le (hq : 0 < q)
    (U Y : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ) (hU : star (choiVector U) ⬝ᵥ choiVector U = 1)
    (A : Finset (Fin n)) {f : (Fin n → Fin q × Fin q) → ℂ} {R : ℕ} (hf : SchmidtRankLE A f R)
    (hY : ∀ y x, Y y x = f (pairConfiguration y x)) :
    vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector U) (A.disjSum A)) ≤
      1 + Real.logb 2 R + (frobeniusNorm (U - Y) / Real.sqrt (q ^ n)) ^ 2 *
        (2 * n * Real.logb 2 q) := by
  have hM : (matricization (D := fun _ => q) (choiVector U) (A.disjSum A) *
      (matricization (D := fun _ => q) (choiVector U) (A.disjSum A))ᴴ).trace = 1 := by
    rw [← reducedState_eq_mul_conjTranspose, trace_reducedState, hU]
  have h := vonNeumannEntropy_le_of_rank _ _ hM (rank_matricization_choiVector_le hq Y A hf hY)
  rw [← matricization_sub, frobeniusNorm_matricization, ← reducedState_eq_mul_conjTranspose,
    ← choiVector_sub, euclideanNorm_choiVector] at h
  refine h.trans ?_
  gcongr
  have hc := logb_card_le (d := q) (D := fun _ : Fin n ⊕ Fin n => q) hq (fun _ => ⟨hq, le_rfl⟩)
    (A.disjSum A)
  rw [Fintype.card_sum, Fintype.card_fin] at hc
  calc Real.logb 2 (Fintype.card (∀ i : {i // i ∈ A.disjSum A}, Fin q)) ≤
      ((n + n : ℕ) : ℝ) * Real.logb 2 q := hc
    _ = 2 * n * Real.logb 2 q := by push_cast; ring

end Choi

end B0077
