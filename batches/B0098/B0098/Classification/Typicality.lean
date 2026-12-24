module

public import B0098.Parties.Filtering
public import B0098.Matrix.Truncation
public import B0098.Classification.Basic

@[expose] public section

namespace B0098

open Matrix Statements
open scoped ComplexOrder MatrixOrder

section Copies

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {n : ℕ}

def copyBasis (e : κ ≃ (Fin n → ι)) (U : Matrix ι ι ℂ) : Matrix κ (Fin n → ι) ℂ :=
  Matrix.of fun u J => ∏ k, U (e u k) (J k)

omit [DecidableEq κ] in
theorem copyBasis_conjTranspose_mul (e : κ ≃ (Fin n → ι)) {U : Matrix ι ι ℂ}
    (hU : Uᴴ * U = 1) : (copyBasis e U)ᴴ * copyBasis e U = 1 := by
  have h1 : ∀ x y : ι, ∑ z, star (U z x) * U z y = if x = y then 1 else 0 := fun x y => by
    have h := congrFun (congrFun hU x) y
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    simpa only [conjTranspose_apply] using h
  ext J J'
  calc ((copyBasis e U)ᴴ * copyBasis e U) J J'
      = ∑ u, ∏ k, star (U (e u k) (J k)) * U (e u k) (J' k) := by
        simp only [Matrix.mul_apply, conjTranspose_apply, copyBasis, of_apply, star_prod,
          ← Finset.prod_mul_distrib]
    _ = ∑ w : Fin n → ι, ∏ k, star (U (w k) (J k)) * U (w k) (J' k) :=
        Fintype.sum_equiv e _ _ fun u => rfl
    _ = ∏ k, ∑ x, star (U x (J k)) * U x (J' k) :=
        (Fintype.prod_sum fun k x => star (U x (J k)) * U x (J' k)).symm
    _ = ∏ k, (if J k = J' k then (1 : ℂ) else 0) :=
        Finset.prod_congr rfl fun k _ => h1 (J k) (J' k)
    _ = (1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) J J' := by
        rw [Finset.prod_boole, Matrix.one_apply]
        split_ifs with ha hb hb
        · rfl
        · exact absurd (funext fun k => ha k (Finset.mem_univ k)) hb
        · exact absurd (fun k _ => congrFun hb k) ha
        · rfl

omit [Fintype κ] [DecidableEq κ] in
theorem prod_entries_eq (e : κ ≃ (Fin n → ι)) {M U : Matrix ι ι ℂ} {μ : ι → ℝ}
    (hM : M = U * diagonal (fun j => (μ j : ℂ)) * Uᴴ) :
    (Matrix.of fun u u' => ∏ k, M (e u k) (e u' k)) =
      copyBasis e U * diagonal (fun J => ((∏ k, μ (J k) : ℝ) : ℂ)) * (copyBasis e U)ᴴ := by
  subst hM
  ext u u'
  have h : ∀ x y : ι, (U * diagonal (fun j => (μ j : ℂ)) * Uᴴ) x y =
      ∑ j, U x j * (μ j : ℂ) * star (U y j) := fun x y => by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, conjTranspose_apply]
  rw [Matrix.of_apply, Matrix.mul_apply]
  simp only [h, Matrix.mul_diagonal, conjTranspose_apply, copyBasis, of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [star_prod, Complex.ofReal_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

omit [DecidableEq ι] in
theorem sum_prod_eq_pow (μ : ι → ℝ) : ∑ J : Fin n → ι, ∏ k, μ (J k) = (∑ j, μ j) ^ n := by
  rw [← Fintype.prod_sum (fun (_ : Fin n) (j : ι) => μ j), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

end Copies

section Tail

variable {ι : Type} [Fintype ι]

theorem prod_rpow_of_nonneg {α : Type} (t : Finset α) (f : α → ℝ) (hf : ∀ i ∈ t, 0 ≤ f i)
    (r : ℝ) : ∏ i ∈ t, f i ^ r = (∏ i ∈ t, f i) ^ r := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      Real.mul_rpow (hf a (Finset.mem_insert_self a t))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))]

theorem mul_rpow_le_quadratic {x s A : ℝ} (hx : 0 ≤ x) (hs : 0 < s)
    (hA : |Real.log x| ≤ A) (hsA : s * A ≤ 1) :
    x * x ^ s ≤ x + s * (x * Real.log x) + s ^ 2 * (x * Real.log x ^ 2) := by
  rcases hx.eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow hs.ne']
    simp
  have hy : |s * Real.log x| ≤ 1 := by
    rw [abs_mul, abs_of_pos hs]
    nlinarith [abs_nonneg (Real.log x)]
  have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hy)).2
  have hexp : x ^ s ≤ 1 + s * Real.log x + (s * Real.log x) ^ 2 := by
    rw [Real.rpow_def_of_pos hpos, mul_comm (Real.log x) s]
    linarith
  calc x * x ^ s ≤ x * (1 + s * Real.log x + (s * Real.log x) ^ 2) :=
        mul_le_mul_of_nonneg_left hexp hx
    _ = x + s * (x * Real.log x) + s ^ 2 * (x * Real.log x ^ 2) := by ring

theorem tail_bound (μ : ι → ℝ) (hμ : ∀ j, 0 ≤ μ j) (hμ1 : ∑ j, μ j = 1) {d : ℝ} (hd : 0 < d) :
    ∃ t : ℝ, 0 < t ∧ ∀ n : ℕ,
      ∑ J : Fin n → ι, (if Real.exp (-(n * (∑ j, Real.negMulLog (μ j) - d))) < ∏ k, μ (J k)
        then ∏ k, μ (J k) else 0) ≤ Real.exp (-(n * t)) := by
  obtain ⟨h, hh⟩ : ∃ h, h = ∑ j, Real.negMulLog (μ j) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = ∑ j, μ j * Real.log (μ j) ^ 2 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ j, |Real.log (μ j)| := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by
    rw [hV]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hμ j) (sq_nonneg _)
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact Finset.sum_nonneg fun j _ => abs_nonneg _
  obtain ⟨s, hsdef⟩ : ∃ s, s = min (1 / (A + 1)) (d / (2 * (V + 1))) := ⟨_, rfl⟩
  have hs : 0 < s := by
    rw [hsdef]
    exact lt_min (by positivity) (by positivity)
  have hsA : s * (A + 1) ≤ 1 := by
    have h1 : s ≤ 1 / (A + 1) := by
      rw [hsdef]
      exact min_le_left _ _
    rwa [le_div_iff₀ (by positivity)] at h1
  have hsV : s * V ≤ d / 2 := by
    have h1 : s ≤ d / (2 * (V + 1)) := by
      rw [hsdef]
      exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  refine ⟨s * d / 2, by positivity, fun n => ?_⟩
  rw [← hh]
  obtain ⟨g, hg⟩ : ∃ g, g = ∑ j, μ j * μ j ^ s := ⟨_, rfl⟩
  have hg0 : 0 ≤ g := by
    rw [hg]
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (hμ j) (Real.rpow_nonneg (hμ j) s)
  have hgle : g - 1 ≤ -(s * h) + s ^ 2 * V := by
    have hsum : ∑ j, μ j * Real.log (μ j) = -h := by
      rw [hh, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Real.negMulLog]
      ring
    have hle : g ≤ ∑ j, (μ j + s * (μ j * Real.log (μ j)) +
        s ^ 2 * (μ j * Real.log (μ j) ^ 2)) := by
      rw [hg]
      refine Finset.sum_le_sum fun j _ => mul_rpow_le_quadratic (A := A) (hμ j) hs ?_ ?_
      · rw [hA]
        exact Finset.single_le_sum (f := fun j => |Real.log (μ j)|)
          (fun i _ => abs_nonneg _) (Finset.mem_univ j)
      · nlinarith
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hμ1, hsum, ← hV] at hle
    linarith
  obtain ⟨c, hc⟩ : ∃ c, c = Real.exp (-(n * (h - d))) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    exact Real.exp_pos _
  have hterm : ∀ J : Fin n → ι, (if c < ∏ k, μ (J k) then ∏ k, μ (J k) else 0) ≤
      (∏ k, (μ (J k) * μ (J k) ^ s)) / c ^ s := by
    intro J
    have hP : 0 ≤ ∏ k, μ (J k) := Finset.prod_nonneg fun k _ => hμ (J k)
    have e : (∏ k, (μ (J k) * μ (J k) ^ s)) / c ^ s =
        (∏ k, μ (J k)) * ((∏ k, μ (J k)) / c) ^ s := by
      rw [Finset.prod_mul_distrib, prod_rpow_of_nonneg _ _ (fun k _ => hμ (J k)),
        Real.div_rpow hP hc0.le, mul_div_assoc]
    rw [e]
    split_ifs with hlt
    · have h1 : 1 ≤ (∏ k, μ (J k)) / c := (one_le_div hc0).mpr hlt.le
      exact le_mul_of_one_le_right hP (Real.one_le_rpow h1 hs.le)
    · exact mul_nonneg hP (Real.rpow_nonneg (div_nonneg hP hc0.le) s)
  have hsumJ : ∑ J : Fin n → ι, ∏ k, (μ (J k) * μ (J k) ^ s) = g ^ n := by
    rw [hg]
    exact sum_prod_eq_pow (fun j => μ j * μ j ^ s)
  have hgn : g ^ n ≤ Real.exp (n * (g - 1)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hg0 (by linarith [Real.add_one_le_exp (g - 1)]) n
  have hcs : c ^ s = Real.exp (-(n * (h - d)) * s) := by
    rw [hc, Real.exp_mul]
  rw [← hc]
  calc ∑ J : Fin n → ι, (if c < ∏ k, μ (J k) then ∏ k, μ (J k) else 0)
      ≤ ∑ J : Fin n → ι, (∏ k, (μ (J k) * μ (J k) ^ s)) / c ^ s :=
        Finset.sum_le_sum fun J _ => hterm J
    _ = g ^ n / c ^ s := by rw [← Finset.sum_div, hsumJ]
    _ ≤ Real.exp (n * (g - 1)) / Real.exp (-(n * (h - d)) * s) := by
        rw [hcs]
        exact div_le_div_of_nonneg_right hgn (Real.exp_pos _).le
    _ = Real.exp (n * (g - 1) + n * (h - d) * s) := by
        rw [← Real.exp_sub]
        congr 1
        ring
    _ ≤ Real.exp (-(n * (s * d / 2))) := by
        apply Real.exp_le_exp.mpr
        have hn : (0 : ℝ) ≤ n := n.cast_nonneg
        have h2 : s ^ 2 * V ≤ s * (d / 2) := by nlinarith
        have h3 := mul_le_mul_of_nonneg_left (hgle.trans (by linarith [h2] :
          -(s * h) + s ^ 2 * V ≤ -(s * h) + s * (d / 2))) hn
        nlinarith

end Tail

section Tensor

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] (X : Λ → Type) [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

omit [Fintype Λ] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem join_copies (T : Finset Λ) {n : ℕ} (u : CfgIn (fun i => Fin n → X i) T)
    (v : CfgOut (fun i => Fin n → X i) T) (k : Fin n) :
    (fun i => join (fun i => Fin n → X i) T u v i k) =
      join X T (fun j => u j k) (fun j => v j k) := by
  funext i
  unfold join
  split_ifs <;> rfl

omit [∀ i, DecidableEq (X i)] in
theorem marginal_tensorPow (T : Finset Λ) (n : ℕ) (ρ : Matrix (Cfg X) (Cfg X) ℂ) :
    marginal (fun i => Fin n → X i) T (tensorPow X n ρ) =
      Matrix.of fun u u' => ∏ k, marginal X T ρ
        (Equiv.piComm (fun (i : {i // i ∈ T}) (_ : Fin n) => X i) u k)
        (Equiv.piComm (fun (i : {i // i ∈ T}) (_ : Fin n) => X i) u' k) := by
  ext u u'
  rw [Matrix.of_apply]
  simp only [marginal, tensorPow]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm (fun (i : {i // i ∉ T}) (_ : Fin n) => X i)) _ _
    fun v => Finset.prod_congr rfl fun k _ => ?_
  exact congrArg₂ ρ (join_copies X T u v k) (join_copies X T u' v k)

theorem eq_eigenvectorUnitary_mul {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) :
    M = (hM.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (fun k => (hM.eigenvalues k : ℂ)) *
      (hM.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ :=
  (cfc_id_eq hM).symm.trans (cfc_eq_conj hM _)

theorem sum_eigenvalues_eq {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) : ∑ k, hM.eigenvalues k = M.trace.re := by
  have h := sum_eigenvalues_eq_re_trace hM (fun x => x)
  rwa [cfc_id_eq] at h

theorem tensorPow_eq (n : ℕ) {ρ : Matrix (Cfg X) (Cfg X) ℂ} (hρ : ρ.IsHermitian) :
    tensorPow X n ρ = copyBasis (Equiv.piComm (fun (i : Λ) (_ : Fin n) => X i))
        (hρ.eigenvectorUnitary : Matrix (Cfg X) (Cfg X) ℂ) *
      diagonal (fun J => ((∏ k, hρ.eigenvalues (J k) : ℝ) : ℂ)) *
      (copyBasis (Equiv.piComm (fun (i : Λ) (_ : Fin n) => X i))
        (hρ.eigenvectorUnitary : Matrix (Cfg X) (Cfg X) ℂ))ᴴ :=
  prod_entries_eq (Equiv.piComm (fun (i : Λ) (_ : Fin n) => X i)) (eq_eigenvectorUnitary_mul hρ)

theorem marginal_tensorPow_eq (T : Finset Λ) (n : ℕ) {ρ : Matrix (Cfg X) (Cfg X) ℂ}
    (hρ : (marginal X T ρ).IsHermitian) :
    marginal (fun i => Fin n → X i) T (tensorPow X n ρ) =
      copyBasis (Equiv.piComm (fun (i : {i // i ∈ T}) (_ : Fin n) => X i))
          (hρ.eigenvectorUnitary : Matrix (CfgIn X T) (CfgIn X T) ℂ) *
        diagonal (fun J => ((∏ k, hρ.eigenvalues (J k) : ℝ) : ℂ)) *
        (copyBasis (Equiv.piComm (fun (i : {i // i ∈ T}) (_ : Fin n) => X i))
          (hρ.eigenvectorUnitary : Matrix (CfgIn X T) (CfgIn X T) ℂ))ᴴ := by
  rw [marginal_tensorPow]
  exact prod_entries_eq (Equiv.piComm (fun (i : {i // i ∈ T}) (_ : Fin n) => X i))
    (eq_eigenvectorUnitary_mul hρ)

omit [∀ i, DecidableEq (X i)] in
theorem marginal_smul (T : Finset Λ) (r : ℝ) (M : Matrix (Cfg X) (Cfg X) ℂ) :
    marginal X T (r • M) = r • marginal X T M := by
  ext u u'
  simp only [marginal, Matrix.smul_apply, Finset.smul_sum]

end Tensor

theorem re_trace_mul_self_le {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ} {a : ℝ}
    (hM : M.PosSemidef) (ha : (a • (1 : Matrix ι ι ℂ) - M).PosSemidef) :
    (M * M).trace.re ≤ a * M.trace.re := by
  have h := re_trace_mul_nonneg hM ha
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul, Complex.sub_re,
    Complex.real_smul, Complex.re_ofReal_mul] at h
  linarith

theorem re_trace_smul_mul_smul {ι : Type} [Fintype ι] (r : ℝ) (M : Matrix ι ι ℂ) :
    ((r • M) * (r • M)).trace.re = r ^ 2 * (M * M).trace.re := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, Complex.real_smul,
    Complex.re_ofReal_mul, sq]

theorem two_mul_exp_le_rpow {n : ℕ} {h δ : ℝ} (hn : Real.log 2 ≤ n * (δ * Real.log 2 / 2)) :
    2 * Real.exp (-(n * (h - δ * Real.log 2 / 2))) ≤
      (2 : ℝ) ^ (-((n : ℝ) * (h / Real.log 2 - δ))) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.rpow_def_of_pos (by norm_num)]
  calc 2 * Real.exp (-(n * (h - δ * Real.log 2 / 2)))
      = Real.exp (Real.log 2 + -(n * (h - δ * Real.log 2 / 2))) := by
        rw [Real.exp_add, Real.exp_log (by norm_num)]
    _ ≤ Real.exp (Real.log 2 * -((n : ℝ) * (h / Real.log 2 - δ))) := by
        apply Real.exp_le_exp.mpr
        have e : Real.log 2 * -((n : ℝ) * (h / Real.log 2 - δ)) =
            -(n * h) + n * (δ * Real.log 2) := by
          field_simp
          ring
        rw [e]
        nlinarith

theorem laminar_typicality : LaminarTypicality := by
  intro Λ _ _ X _ _ ρ hρ hρ1 L hL ε hε δ hδ
  have hρre : ρ.trace.re = 1 := by rw [hρ1, Complex.one_re]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨d, hd⟩ : ∃ d, d = δ * Real.log 2 / 2 := ⟨_, rfl⟩
  have hd0 : 0 < d := by
    rw [hd]
    positivity
  obtain ⟨p, hp⟩ : ∃ p, p = min ε 1 / 4 := ⟨_, rfl⟩
  have hp0 : 0 < p := by
    rw [hp]
    positivity
  have hp1 : p ≤ 1 / 4 := by
    rw [hp]
    linarith [min_le_right ε 1]
  obtain ⟨η, hη⟩ : ∃ η, η = (p / (L.card + 1)) ^ 2 / 2 := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    positivity
  have hmarg : ∀ T : Finset Λ, (marginal X T ρ).PosSemidef := fun T => posSemidef_marginal X T hρ
  have htail := fun T : Finset Λ => tail_bound (hmarg T).1.eigenvalues
    (fun j => (hmarg T).eigenvalues_nonneg j)
    (by rw [sum_eigenvalues_eq, trace_marginal, hρre]) hd0
  choose t ht0 htail using htail
  refine ⟨L.sup (fun T => ⌈-Real.log η / t T⌉₊) ⊔ ⌈Real.log 2 / d⌉₊, fun n hn => ?_⟩
  have hnd : Real.log 2 ≤ n * d := by
    have h1 : ⌈Real.log 2 / d⌉₊ ≤ n := le_trans le_sup_right hn
    have h2 := (Nat.le_ceil (Real.log 2 / d)).trans (Nat.cast_le.mpr h1)
    rwa [div_le_iff₀ hd0] at h2
  have hnT : ∀ T ∈ L, Real.exp (-(n * t T)) ≤ η := by
    intro T hT
    have h1 : ⌈-Real.log η / t T⌉₊ ≤ n :=
      le_trans (Finset.le_sup (f := fun T => ⌈-Real.log η / t T⌉₊) hT) (le_trans le_sup_left hn)
    have h2 := (Nat.le_ceil (-Real.log η / t T)).trans (Nat.cast_le.mpr h1)
    rw [div_le_iff₀ (ht0 T)] at h2
    calc Real.exp (-(n * t T)) ≤ Real.exp (Real.log η) := Real.exp_le_exp.mpr (by linarith)
      _ = η := Real.exp_log hη0
  have hR := tensorPow_eq X n hρ.1
  have hW := copyBasis_conjTranspose_mul (Equiv.piComm (fun (i : Λ) (_ : Fin n) => X i))
    (eigenvectorUnitary_conjTranspose_mul hρ.1)
  have hRpos : (tensorPow X n ρ).PosSemidef := by
    rw [hR]
    exact posSemidef_mul_diagonal_mul_conjTranspose _ fun J =>
      Finset.prod_nonneg fun k _ => hρ.eigenvalues_nonneg (J k)
  have hRtr : (tensorPow X n ρ).trace.re = 1 := by
    rw [hR, trace_mul_diagonal_mul_conjTranspose hW, sum_prod_eq_pow, sum_eigenvalues_eq, hρre,
      one_pow]
  have hRsub : Subnormalised (tensorPow X n ρ) := ⟨hRpos, hRtr.le⟩
  obtain ⟨N, hN, hP, hS⟩ := laminar_smoothing_bound Λ L hL (fun i => Fin n → X i)
    (tensorPow X n ρ) hRsub η hη0
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = N * tensorPow X n ρ * Nᴴ := ⟨_, rfl⟩
  rw [← hσdef] at hP hS
  have hσpos : σ.PosSemidef := by
    rw [hσdef]
    exact hRpos.mul_mul_conjTranspose_same N
  have hσtr : σ.trace.re ≤ 1 := by
    rw [hσdef, trace_mul_cycle]
    exact (re_trace_mul_le hN hRpos).trans hRtr.le
  have hσsub : Subnormalised σ := ⟨hσpos, hσtr⟩
  have hPp : purifiedDistance (tensorPow X n ρ) σ ≤ p := by
    refine hP.trans ?_
    have e : Real.sqrt (2 * η) = p / (L.card + 1) := by
      rw [hη, show 2 * ((p / (L.card + 1)) ^ 2 / 2) = (p / (L.card + 1)) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    rw [e, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hΔ := ((distance_comparison _ _ σ hRsub hσsub).1).trans hPp
  rw [traceDistance, hRtr] at hΔ
  have hnorm := traceNorm_nonneg (tensorPow X n ρ - σ)
  have habs := abs_nonneg (1 - σ.trace.re)
  have htσ : 1 - 2 * p ≤ σ.trace.re := by linarith [le_abs_self (1 - σ.trace.re)]
  obtain ⟨s, hs⟩ : ∃ s, s = σ.trace.re := ⟨_, rfl⟩
  have hs0 : 0 < s := by linarith
  have hs1 : s ≤ 1 := by
    rw [hs]
    exact hσtr
  refine ⟨(1 / s) • σ, hσpos.smul (by positivity), ?_, ?_, fun T hT => ?_⟩
  · rw [trace_smul, trace_eq_ofReal hσpos, ← hs, Complex.real_smul, ← Complex.ofReal_mul,
      one_div_mul_cancel hs0.ne', Complex.ofReal_one]
  · have e : (1 / s) • σ - tensorPow X n ρ = (1 / s - 1) • σ + (σ - tensorPow X n ρ) := by
      rw [sub_smul, one_smul]
      abel
    have hpos : ((1 / s - 1) • σ).PosSemidef :=
      hσpos.smul (sub_nonneg.mpr ((one_le_div hs0).mpr hs1))
    rw [e]
    refine (traceNorm_add_le _ _).trans ?_
    rw [traceNorm_of_posSemidef hpos, trace_smul, Complex.real_smul, Complex.re_ofReal_mul, ← hs,
      traceNorm_sub_comm]
    have e2 : (1 / s - 1) * s = 1 - s := by field_simp
    rw [e2]
    have hmin : min ε 1 = 4 * p := by rw [hp]; ring
    linarith [min_le_left ε 1]
  · have hMT := hmarg T
    obtain ⟨Γ, hΓ, hΓc, hΓd⟩ := exists_truncation _ (copyBasis_conjTranspose_mul
      (Equiv.piComm (fun (i : {i // i ∈ T}) (_ : Fin n) => X i))
      (eigenvectorUnitary_conjTranspose_mul hMT.1))
      (fun J => ∏ k, hMT.1.eigenvalues (J k))
      (fun J => Finset.prod_nonneg fun k _ => hMT.eigenvalues_nonneg (J k))
      (by simp only [sum_prod_eq_pow, sum_eigenvalues_eq, trace_marginal, hρre, one_pow, le_refl])
      (Real.exp_pos (-(n * (∑ j, Real.negMulLog (hMT.1.eigenvalues j) - d)))).le
    have hΓball : traceDistance (marginal (fun i => Fin n → X i) T (tensorPow X n ρ)) Γ ≤ η := by
      rw [marginal_tensorPow_eq X T n hMT.1]
      exact hΓd.trans ((htail T n).trans (hnT T hT))
    have hσT := posSemidef_marginal (fun i => Fin n → X i) T hσpos
    have hlow : minEntropy Γ ≤ minEntropy (marginal (fun i => Fin n → X i) T σ) :=
      le_trans (by unfold smoothMinEntropyTrace; exact le_iSup₂_of_le Γ ⟨hΓ, hΓball⟩ le_rfl)
        (hS T hT)
    have hlam := (minEntropy_le_iff hΓ.1 _).mp hlow
    have hpur : (marginal (fun i => Fin n → X i) T σ * marginal (fun i => Fin n → X i) T σ).trace.re
        ≤ Real.exp (-(n * (∑ j, Real.negMulLog (hMT.1.eigenvalues j) - d))) * s := by
      rcases isEmpty_or_nonempty (CfgIn (fun i => Fin n → X i) T) with hι | hι
      · rw [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty, Complex.zero_re]
        exact mul_nonneg (Real.exp_pos _).le hs0.le
      · have hc := (lamMax_le_iff hσT.1 _).mp (hlam.trans ((lamMax_le_iff hΓ.1.1 _).mpr hΓc))
        have h := re_trace_mul_self_le hσT hc
        rwa [trace_marginal, ← hs] at h
    rw [marginal_smul, re_trace_smul_mul_smul]
    have hent : entropyOf (marginal X T ρ) = ∑ j, Real.negMulLog (hMT.1.eigenvalues j) := by
      unfold entropyOf
      rw [dite_eq_left hMT.1]
    rw [hent]
    have hfin := two_mul_exp_le_rpow (n := n) (h := ∑ j, Real.negMulLog (hMT.1.eigenvalues j))
      (δ := δ) (by rw [← hd]; exact hnd)
    rw [← hd] at hfin
    have hexp := Real.exp_pos (-(n * (∑ j, Real.negMulLog (hMT.1.eigenvalues j) - d)))
    have hs2 : 1 / 2 ≤ s := by linarith
    calc (1 / s) ^ 2 * (marginal (fun i => Fin n → X i) T σ *
          marginal (fun i => Fin n → X i) T σ).trace.re
        ≤ (1 / s) ^ 2 * (Real.exp (-(n * (∑ j, Real.negMulLog (hMT.1.eigenvalues j) - d))) * s) :=
          mul_le_mul_of_nonneg_left hpur (by positivity)
      _ = Real.exp (-(n * (∑ j, Real.negMulLog (hMT.1.eigenvalues j) - d))) / s := by
          field_simp
      _ ≤ 2 * Real.exp (-(n * (∑ j, Real.negMulLog (hMT.1.eigenvalues j) - d))) := by
          rw [div_le_iff₀ hs0]
          nlinarith
      _ ≤ _ := hfin

end B0098
