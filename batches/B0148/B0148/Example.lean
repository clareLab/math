module

public import B0148.Statements.Main
public import B0098.Parties.Complement
public import B0098.Matrix.Smoothing

@[expose] public section

namespace B0148

open Matrix B0098 B0098.Statements B0148.Statements
open scoped ComplexOrder MatrixOrder

section Marginal

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {X : Λ → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

theorem marginal_singleton_apply_self (p : Λ) (A : Matrix (Cfg X) (Cfg X) ℂ)
    (u : CfgIn X {p}) :
    marginal X {p} A u u =
      ∑ x : Cfg X, if x p = u ⟨p, Finset.mem_singleton_self p⟩ then A x x else 0 := by
  rw [← (splitEquiv X {p}).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single u]
  · simp only [marginal]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [ite_eq_left]
    · rfl
    · simp [splitEquiv, join]
  · intro u' _ hu'
    refine Finset.sum_eq_zero fun v _ => ite_eq_right fun h => hu' ?_
    funext ⟨j, hj⟩
    obtain rfl := Finset.mem_singleton.mp hj
    simpa [splitEquiv, join] using h
  · simp

end Marginal

section Family

theorem mem_singletons {k : ℕ} (i : Fin k) : ({some i} : Finset (Option (Fin k))) ∈ singletons k :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)

theorem singletons_laminar (k : ℕ) : Laminar (singletons k) := by
  intro S hS T hT
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hT
  by_cases hij : i = j
  · subst hij
    exact Or.inl subset_rfl
  · refine Or.inr (Or.inr (Finset.disjoint_singleton.mpr fun h => hij ?_))
    exact Option.some_injective _ h

theorem singletons_not_crossing (k : ℕ) :
    ∀ S ∈ singletons k, ∀ T ∈ singletons k, ¬ Crossing S T := by
  rintro S hS T hT ⟨h1, h2, -, -⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hT
  by_cases hij : i = j
  · subst hij
    obtain ⟨x, hx⟩ := h2
    simp at hx
  · obtain ⟨x, hx⟩ := h1
    rw [Finset.mem_inter, Finset.mem_singleton, Finset.mem_singleton] at hx
    exact hij (Option.some_injective _ (hx.1.symm.trans hx.2))

theorem card_singletons (k : ℕ) : (singletons k).card = k := by
  rw [singletons, Finset.card_image_of_injective _
    (fun i j h => Option.some_injective _ (Finset.singleton_injective h)),
    Finset.card_univ, Fintype.card_fin]

end Family

section Instance

variable (k M : ℕ)

abbrev Configuration : Type := Cfg fun _ : Option (Fin k) => Symbol k M

def codeword (r : Option (Fin k) × Fin M) : Configuration k M :=
  fun p => p.elim (some r) fun i => if r.1 = some i then none else some (none, r.2)

noncomputable def weight (ε : ℝ) (r : Option (Fin k) × Fin M) : ℝ :=
  if r.1 = none then (1 - k * ε) / M else ε / M

noncomputable def lowerBoundVector (ε : ℝ) : Configuration k M → ℂ :=
  fun x => ∑ r, if codeword k M r = x then (Real.sqrt (weight k M ε r) : ℂ) else 0

noncomputable def marginalWeight (ε : ℝ) (i : Fin k) (w : Symbol k M) : ℝ :=
  ∑ r, if codeword k M r (some i) = w then weight k M ε r else 0

abbrev SingletonConfiguration (i : Fin k) : Type :=
  CfgIn (fun _ : Option (Fin k) => Symbol k M) {some i}

def evaluation (i : Fin k) (u : SingletonConfiguration k M i) : Symbol k M :=
  u ⟨some i, Finset.mem_singleton_self _⟩

variable {k M}

theorem codeword_some_eq_none (r : Option (Fin k) × Fin M) (i : Fin k) :
    codeword k M r (some i) = none ↔ r.1 = some i := by
  simp only [codeword, Option.elim_some]
  split_ifs with h <;> simp [h]

theorem codeword_injective : Function.Injective (codeword k M) := fun _ _ h =>
  Option.some_injective _ (congrFun h none)

theorem lowerBoundVector_codeword (ε : ℝ) (r : Option (Fin k) × Fin M) :
    lowerBoundVector k M ε (codeword k M r) = Real.sqrt (weight k M ε r) := by
  unfold lowerBoundVector
  rw [Finset.sum_eq_single r]
  · rw [ite_eq_left rfl]
  · intro r' _ h
    exact ite_eq_right fun h' => h (codeword_injective h')
  · simp

theorem lowerBoundVector_eq_zero (ε : ℝ) {x : Configuration k M}
    (h : ∀ r, codeword k M r ≠ x) : lowerBoundVector k M ε x = 0 :=
  Finset.sum_eq_zero fun r _ => ite_eq_right (h r)

variable {ε : ℝ}

theorem weight_nonneg (hε : 0 ≤ ε) (hkε : (k : ℝ) * ε ≤ 1) (r : Option (Fin k) × Fin M) :
    0 ≤ weight k M ε r := by
  unfold weight
  split_ifs
  · exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  · exact div_nonneg hε (Nat.cast_nonneg _)

theorem sum_mul_lowerBoundVector (hε : 0 ≤ ε) (hkε : (k : ℝ) * ε ≤ 1)
    (g : Configuration k M → ℂ) :
    ∑ x, g x * (lowerBoundVector k M ε x * star (lowerBoundVector k M ε x)) =
      ∑ r, g (codeword k M r) * (weight k M ε r : ℂ) := by
  refine (Fintype.sum_of_injective (codeword k M) codeword_injective _ _
    (fun x hx => ?_) fun r => ?_).symm
  · rw [lowerBoundVector_eq_zero ε fun r h => hx ⟨r, h⟩]
    simp
  · rw [lowerBoundVector_codeword, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (weight_nonneg hε hkε r)]

theorem re_dotProduct_indicator (hε : 0 ≤ ε) (hkε : (k : ℝ) * ε ≤ 1)
    (D : Configuration k M → Prop) [DecidablePred D] :
    (star (fun x => if D x then lowerBoundVector k M ε x else 0) ⬝ᵥ
        (fun x => if D x then lowerBoundVector k M ε x else 0)).re =
      ∑ r, if D (codeword k M r) then weight k M ε r else 0 := by
  have e : star (fun x => if D x then lowerBoundVector k M ε x else 0) ⬝ᵥ
      (fun x => if D x then lowerBoundVector k M ε x else 0) =
      ∑ x, (if D x then 1 else 0) *
        (lowerBoundVector k M ε x * star (lowerBoundVector k M ε x)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Pi.star_apply]
    split_ifs <;> simp [mul_comm]
  rw [e, sum_mul_lowerBoundVector hε hkε, Complex.re_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp

theorem sum_pairs (f : Option (Fin k) × Fin M → ℝ) :
    ∑ r, f r = ∑ m, f (none, m) + ∑ i, ∑ m, f (some i, m) := by
  rw [Fintype.sum_prod_type, Fintype.sum_option]

theorem sum_weight (hM : 0 < M) : ∑ r, weight k M ε r = 1 := by
  rw [sum_pairs]
  simp only [weight, ite_true, reduceCtorEq, ite_false, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have : (M : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem sum_weight_exists (hM : 0 < M) :
    ∑ r, (if ∃ i, codeword k M r (some i) = none then weight k M ε r else 0) = k * ε := by
  simp only [codeword_some_eq_none]
  rw [sum_pairs]
  simp only [weight, reduceCtorEq, exists_false, ite_false, Option.some.injEq, exists_eq',
    ite_true, Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have : (M : ℝ) ≠ 0 := by positivity
  field_simp

theorem sum_weight_not_exists (hM : 0 < M) :
    ∑ r, (if ¬ ∃ i, codeword k M r (some i) = none then weight k M ε r else 0) = 1 - k * ε := by
  simp only [codeword_some_eq_none]
  rw [sum_pairs]
  simp only [weight, reduceCtorEq, exists_false, not_false_eq_true, ite_true, Option.some.injEq,
    exists_eq', not_true_eq_false, ite_false, Finset.sum_const_zero, add_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (M : ℝ) ≠ 0 := by positivity
  field_simp

theorem marginalWeight_nonneg (hε : 0 ≤ ε) (hkε : (k : ℝ) * ε ≤ 1) (i : Fin k)
    (w : Symbol k M) : 0 ≤ marginalWeight k M ε i w :=
  Finset.sum_nonneg fun r _ => by
    split_ifs
    · exact weight_nonneg hε hkε r
    · exact le_rfl

theorem marginalWeight_none (hM : 0 < M) (i : Fin k) : marginalWeight k M ε i none = ε := by
  unfold marginalWeight
  simp only [codeword_some_eq_none]
  rw [sum_pairs]
  simp only [weight, reduceCtorEq, ite_false, Option.some.injEq, ite_true, Finset.sum_const_zero,
    zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_ite,
    mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  have : (M : ℝ) ≠ 0 := by positivity
  field_simp

theorem marginalWeight_le (hM : 0 < M) (hε1 : ε ≤ 1) (i : Fin k)
    {w : Symbol k M} (hw : w ≠ none) : marginalWeight k M ε i w ≤ (1 - ε) / M := by
  have hM' : (M : ℝ) ≠ 0 := by positivity
  obtain ⟨⟨o, m₀⟩, rfl⟩ := Option.ne_none_iff_exists'.mp hw
  unfold marginalWeight
  cases o with
  | some j =>
    rw [Finset.sum_eq_zero]
    · exact div_nonneg (by linarith) (Nat.cast_nonneg _)
    · intro r _
      rw [ite_eq_right]
      simp only [codeword, Option.elim_some]
      split_ifs <;> simp
  | none =>
    have e : ∀ r : Option (Fin k) × Fin M,
        (if codeword k M r (some i) = some (none, m₀) then weight k M ε r else 0) =
          (if r.2 = m₀ then weight k M ε r else 0) -
            (if r = (some i, m₀) then weight k M ε r else 0) := by
      intro r
      simp only [codeword, Option.elim_some]
      by_cases h1 : r.1 = some i
      · by_cases h2 : r.2 = m₀
        · have : r = (some i, m₀) := Prod.ext h1 h2
          simp [this]
        · have : r ≠ (some i, m₀) := fun h => h2 (by rw [h])
          simp [h1, h2, this]
      · have : r ≠ (some i, m₀) := fun h => h1 (by rw [h])
        simp [h1, this]
    rw [Finset.sum_congr rfl fun r _ => e r, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      sum_pairs]
    simp only [weight, Finset.mem_univ, ite_true, reduceCtorEq, ite_false, Finset.sum_ite_eq',
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply le_of_eq
    field_simp
    ring

theorem marginal_lowerBoundVector (hε : 0 ≤ ε) (hkε : (k : ℝ) * ε ≤ 1) (i : Fin k) :
    marginal (fun _ : Option (Fin k) => Symbol k M) {some i}
        (vecMulVec (lowerBoundVector k M ε) (star (lowerBoundVector k M ε))) =
      diagonal fun u => (marginalWeight k M ε i (evaluation k M i u) : ℂ) := by
  ext u u'
  simp only [evaluation]
  by_cases h : u = u'
  · subst h
    rw [diagonal_apply_eq, marginal_singleton_apply_self]
    have e : ∀ x : Configuration k M,
        (if x (some i) = u ⟨some i, Finset.mem_singleton_self _⟩ then
          vecMulVec (lowerBoundVector k M ε) (star (lowerBoundVector k M ε)) x x else 0) =
        (if x (some i) = u ⟨some i, Finset.mem_singleton_self _⟩ then 1 else 0) *
          (lowerBoundVector k M ε x * star (lowerBoundVector k M ε x)) := by
      intro x
      rw [boole_mul]
      rfl
    rw [Finset.sum_congr rfl fun x _ => e x, sum_mul_lowerBoundVector hε hkε, marginalWeight,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  · rw [diagonal_apply_ne _ h]
    simp only [marginal, vecMulVec_apply, Pi.star_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases h1 : ∃ r, codeword k M r = join (fun _ => Symbol k M) {some i} u v
    · by_cases h2 : ∃ r, codeword k M r = join (fun _ => Symbol k M) {some i} u' v
      · obtain ⟨r, hr⟩ := h1
        obtain ⟨r', hr'⟩ := h2
        have e1 := congrFun hr none
        have e2 := congrFun hr' none
        simp only [codeword, join, Option.elim_none, Finset.mem_singleton, reduceCtorEq,
          dite_false] at e1 e2
        obtain rfl := Option.some_injective _ (e1.trans e2.symm)
        have e3 := congrFun (hr.symm.trans hr') (some i)
        simp only [join, Finset.mem_singleton, dite_true] at e3
        exact absurd (funext fun ⟨j, hj⟩ => by
          obtain rfl := Finset.mem_singleton.mp hj
          exact e3) h
      · rw [lowerBoundVector_eq_zero ε fun r hr => h2 ⟨r, hr⟩]
        simp
    · rw [lowerBoundVector_eq_zero ε fun r hr => h1 ⟨r, hr⟩]
      simp

theorem re_dotProduct_lowerBoundVector (hM : 0 < M) (hε : 0 ≤ ε) (hkε : (k : ℝ) * ε ≤ 1) :
    (star (lowerBoundVector k M ε) ⬝ᵥ lowerBoundVector k M ε).re = 1 := by
  have h := re_dotProduct_indicator (M := M) hε hkε (fun _ => True)
  simp only [ite_true] at h
  rw [h, sum_weight hM]

theorem eq_of_evaluation_eq_none {i : Fin k} {u : SingletonConfiguration k M i}
    (h : evaluation k M i u = none) : u = fun _ => none :=
  funext fun ⟨j, hj⟩ => by
    obtain rfl := Finset.mem_singleton.mp hj
    exact h

theorem exists_competitor (hM : 0 < M) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hkε : (k : ℝ) * ε ≤ 1)
    (i : Fin k) :
    ∃ τ : Matrix (SingletonConfiguration k M i) (SingletonConfiguration k M i) ℂ,
      Subnormalised τ ∧
      traceDistance (marginal (fun _ : Option (Fin k) => Symbol k M) {some i}
        (vecMulVec (lowerBoundVector k M ε) (star (lowerBoundVector k M ε)))) τ ≤ ε ∧
      (((1 - ε) / M : ℝ) • (1 : Matrix (SingletonConfiguration k M i)
        (SingletonConfiguration k M i) ℂ) - τ).PosSemidef := by
  have hω := marginal_lowerBoundVector (M := M) hε hkε i
  have htr1 : (marginal (fun _ : Option (Fin k) => Symbol k M) {some i}
      (vecMulVec (lowerBoundVector k M ε) (star (lowerBoundVector k M ε)))).trace.re = 1 := by
    rw [trace_marginal, trace_vecMulVec_star, re_dotProduct_lowerBoundVector hM hε hkε]
  rw [hω] at htr1 ⊢
  have hdiff : (diagonal fun u => (marginalWeight k M ε i (evaluation k M i u) : ℂ)) -
      diagonal (fun u => ((if evaluation k M i u = none then 0 else
        marginalWeight k M ε i (evaluation k M i u) : ℝ) : ℂ)) =
      diagonal (fun u => ((if evaluation k M i u = none then ε else 0 : ℝ) : ℂ)) := by
    rw [diagonal_sub]
    congr 1
    funext u
    by_cases h : evaluation k M i u = none
    · simp [h, marginalWeight_none hM]
    · simp [h]
  have hpsd : (diagonal (fun u : SingletonConfiguration k M i =>
      ((if evaluation k M i u = none then ε else 0 : ℝ) : ℂ))).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun u => Complex.zero_le_real.mpr (by split_ifs <;> linarith)
  have hsum : (diagonal (fun u : SingletonConfiguration k M i =>
      ((if evaluation k M i u = none then ε else 0 : ℝ) : ℂ))).trace.re = ε := by
    rw [trace_diagonal, Complex.re_sum, Finset.sum_eq_single (fun _ => none)]
    · simp [evaluation]
    · intro u _ hu
      have : evaluation k M i u ≠ none := fun h => hu (eq_of_evaluation_eq_none h)
      simp [this]
    · simp
  refine ⟨diagonal (fun u => ((if evaluation k M i u = none then 0 else
    marginalWeight k M ε i (evaluation k M i u) : ℝ) : ℂ)),
    ⟨posSemidef_diagonal_iff.mpr fun u => Complex.zero_le_real.mpr ?_, ?_⟩, ?_, ?_⟩
  · split_ifs
    · exact le_rfl
    · exact marginalWeight_nonneg hε hkε i _
  · have e := congrArg (fun A => A.trace.re) hdiff
    simp only [trace_sub, Complex.sub_re] at e
    rw [hsum, htr1] at e
    linarith
  · rw [traceDistance, hdiff, traceNorm_of_posSemidef hpsd, ← Complex.sub_re, ← trace_sub, hdiff,
      hsum, abs_of_nonneg hε]
    linarith
  · have e : ((1 - ε) / M : ℝ) • (1 : Matrix (SingletonConfiguration k M i)
        (SingletonConfiguration k M i) ℂ) - diagonal (fun u => ((if evaluation k M i u = none
          then 0 else marginalWeight k M ε i (evaluation k M i u) : ℝ) : ℂ)) =
        diagonal fun u => (((1 - ε) / M - if evaluation k M i u = none then 0 else
          marginalWeight k M ε i (evaluation k M i u) : ℝ) : ℂ) := by
      ext u u'
      by_cases h : u = u'
      · subst h
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, diagonal_apply_eq,
          Complex.real_smul, mul_one, Complex.ofReal_sub]
      · simp [diagonal_apply_ne _ h, Matrix.one_apply_ne h]
    rw [e]
    refine posSemidef_diagonal_iff.mpr fun u => Complex.zero_le_real.mpr ?_
    split_ifs with h
    · have : 0 ≤ (1 - ε) / M := div_nonneg (by linarith) (Nat.cast_nonneg _)
      linarith
    · linarith [marginalWeight_le hM hε1 i h]

theorem re_marginal_apply_le (hk : 0 < k) (hM : 0 < M) (hε : 0 ≤ ε) (hkε : (k : ℝ) * ε ≤ 1)
    (i : Fin k) {σ : Matrix (Configuration k M) (Configuration k M) ℂ} (hσ : σ.PosSemidef)
    (h : smoothMinEntropyTrace ε (marginal (fun _ : Option (Fin k) => Symbol k M) {some i}
        (vecMulVec (lowerBoundVector k M ε) (star (lowerBoundVector k M ε)))) ≤
      minEntropy (marginal (fun _ : Option (Fin k) => Symbol k M) {some i} σ))
    (u : SingletonConfiguration k M i) :
    (marginal (fun _ : Option (Fin k) => Symbol k M) {some i} σ u u).re ≤ (1 - ε) / M := by
  have hε1 : ε ≤ 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  obtain ⟨τ, hτ, hd, hc⟩ := exists_competitor hM hε hε1 hkε i
  have h0 : minEntropy τ ≤ smoothMinEntropyTrace ε (marginal
      (fun _ : Option (Fin k) => Symbol k M) {some i}
      (vecMulVec (lowerBoundVector k M ε) (star (lowerBoundVector k M ε)))) := by
    unfold smoothMinEntropyTrace
    exact le_iSup₂_of_le τ ⟨hτ, hd⟩ le_rfl
  have hσi := posSemidef_marginal (fun _ : Option (Fin k) => Symbol k M) {some i} hσ
  have h2 := ((minEntropy_le_iff hτ.1 _).mp (h0.trans h)).trans ((lamMax_le_iff hτ.1.1 _).mpr hc)
  have h3 := ((lamMax_le_iff hσi.1 _).mp h2).diag_nonneg (i := u)
  have h4 := (Complex.le_def.mp h3).1
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Complex.real_smul,
    mul_one, Complex.zero_re, Complex.sub_re, Complex.ofReal_re] at h4
  linarith

end Instance

end B0148
