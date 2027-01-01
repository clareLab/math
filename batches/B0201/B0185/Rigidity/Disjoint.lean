module

public import B0184.Rigidity.Criterion
public import B0185.Statements.Main

@[expose] public section

noncomputable section

namespace B0185

open B0184

open Finset Real Classical

section Coupling

variable {Ω α : Type} [Fintype Ω] {μ : Ω → ℝ}

def boundedCode (D : Ω → ℕ) (ω : Ω) : Fin (univ.sup D + 1) :=
  ⟨D ω, Nat.lt_succ_of_le (le_sup (mem_univ ω))⟩

theorem sum_mul_boundedCode (ν : Ω → ℝ) (D : Ω → ℕ) (g : ℕ → ℝ) :
    ∑ ω, ν ω * g (D ω) = ∑ k, law ν (boundedCode D) k * g k.val := by
  have e1 : ∀ ω, ν ω * g (D ω) =
      ∑ k, ν ω * (if boundedCode D ω = k then g k.val else 0) := fun ω => by
    rw [← mul_sum, sum_ite_eq]
    simp [boundedCode]
  rw [sum_congr rfl fun ω _ => e1 ω, sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [law_def, sum_filter, sum_mul]
  exact sum_congr rfl fun ω _ => by split_ifs <;> simp

theorem mutualInfo_boundedCode (hμ : IsLaw μ) (C : Ω → α) (D : Ω → ℕ) :
    mutualInfo μ (boundedCode D) C = mutualInfo μ C D := by
  rw [mutualInfo_comm hμ]
  unfold mutualInfo
  rw [entropy_congr hμ.1 (f := boundedCode D) (g := D) fun _ _ _ _ => by
      simp [boundedCode, Fin.ext_iff],
    entropy_congr hμ.1 (f := fun ω => (C ω, boundedCode D ω)) (g := fun ω => (C ω, D ω))
      fun _ _ _ _ => by simp [boundedCode, Fin.ext_iff]]

theorem coupling_lower (hμ : IsLaw μ) (C : Ω → α) (D : Ω → ℕ) {φ : α → ℝ} {g : ℕ → ℝ}
    (hφ : ∀ c, 0 ≤ φ c) (hφ1 : ∀ c, φ c ≤ 1) (hg : ∀ d, 0 ≤ g d) (hg1 : ∀ d, g d ≤ 1) :
    (∑ ω, μ ω * φ (C ω)) * (∑ ω, μ ω * g (D ω)) - 2 * √(mutualInfo μ C D / 2) ≤
      ∑ ω, μ ω * (φ (C ω) * g (D ω)) := by
  have hpin := mean_le_sqrt hμ (posterior_tv hμ (boundedCode D) C)
  rw [mutualInfo_boundedCode hμ] at hpin
  have htower := sum_given_tower hμ.1 C (fun ω => φ (C ω) * g (D ω))
  have hinner : ∀ ω, ∑ ω', given μ C (C ω) ω' * (φ (C ω') * g (D ω')) =
      φ (C ω) * ∑ k, posterior μ (boundedCode D) C ω k * g k.val := by
    intro ω
    have e : ∀ ω', given μ C (C ω) ω' * (φ (C ω') * g (D ω')) =
        φ (C ω) * (given μ C (C ω) ω' * g (D ω')) := by
      intro ω'
      rw [given_eq]
      by_cases h : C ω' = C ω
      · rw [h, ite_eq_left rfl]
        ring
      · simp [h]
    rw [sum_congr rfl fun ω' _ => e ω', ← mul_sum, sum_mul_boundedCode]
    rfl
  have hR : ∑ ω, μ ω * (φ (C ω) * g (D ω)) =
      ∑ ω, μ ω * (φ (C ω) * ∑ k, posterior μ (boundedCode D) C ω k * g k.val) :=
    htower.symm.trans (sum_congr rfl fun ω _ => by rw [hinner ω])
  have hL : (∑ ω, μ ω * φ (C ω)) * (∑ ω, μ ω * g (D ω)) =
      ∑ ω, μ ω * (φ (C ω) * ∑ k, law μ (boundedCode D) k * g k.val) := by
    rw [sum_mul_boundedCode μ D g, sum_mul]
    exact sum_congr rfl fun ω _ => by ring
  have hdiff : ∀ ω, μ ω * (φ (C ω) * ∑ k, law μ (boundedCode D) k * g k.val) -
      2 * (μ ω * tv (posterior μ (boundedCode D) C ω) (law μ (boundedCode D))) ≤
      μ ω * (φ (C ω) * ∑ k, posterior μ (boundedCode D) C ω k * g k.val) := by
    intro ω
    have hS : 0 ≤ ∑ k, |posterior μ (boundedCode D) C ω k - law μ (boundedCode D) k| :=
      sum_nonneg fun _ _ => abs_nonneg _
    have htv : 2 * tv (posterior μ (boundedCode D) C ω) (law μ (boundedCode D)) =
        ∑ k, |posterior μ (boundedCode D) C ω k - law μ (boundedCode D) k| := by
      unfold tv
      ring
    have h1 : ∑ k, law μ (boundedCode D) k * g k.val -
        ∑ k, |posterior μ (boundedCode D) C ω k - law μ (boundedCode D) k| ≤
        ∑ k, posterior μ (boundedCode D) C ω k * g k.val := by
      rw [← sum_sub_distrib]
      refine sum_le_sum fun k _ => ?_
      have hk := hg k.val
      have hk1 := hg1 k.val
      rcases le_total (posterior μ (boundedCode D) C ω k) (law μ (boundedCode D) k) with h | h
      · rw [abs_of_nonpos (by linarith)]
        nlinarith
      · rw [abs_of_nonneg (by linarith)]
        nlinarith
    have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (hμ.1 ω) (hφ (C ω)))
    have h4 := mul_nonneg (mul_nonneg (hμ.1 ω) hS) (sub_nonneg.mpr (hφ1 (C ω)))
    have h5 := congrArg (fun t => μ ω * t) htv
    nlinarith
  have hs := sum_le_sum fun ω (_ : ω ∈ univ) => hdiff ω
  rw [sum_sub_distrib, ← mul_sum] at hs
  rw [hR, hL]
  linarith

end Coupling

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

omit [Fintype A] [Fintype B] in
theorem posterior_mem_unit (r : Extension P) (F : r.Ω → ℕ) (ω : r.Ω) (x : A) :
    0 ≤ posterior r.μ r.X F ω x ∧ posterior r.μ r.X F ω x ≤ 1 := by
  unfold posterior
  rw [law_given]
  refine ⟨div_nonneg (law_nonneg r.isLaw.1 _ _) (law_nonneg r.isLaw.1 _ _), ?_⟩
  rcases (law_nonneg r.isLaw.1 F (F ω)).eq_or_lt with h0 | h0
  · rw [← h0, div_zero]
    exact zero_le_one
  · rw [div_le_one h0]
    exact law_le_law r.isLaw.1 fun i e => (Prod.mk.inj e).1

omit [Fintype B] in
theorem row_cross_bound (r : Extension P) {x : A} :
    ∑ ω, r.μ ω * ((if 0 < P (x, r.Y ω) then 0 else 1) * posterior r.μ r.X r.C ω x) ≤
      2 * √(condMutualInfo r.μ r.X r.Y r.C / 2) := by
  have hpin := mean_le_sqrt r.isLaw (conditional_tv_le r.isLaw r.X r.Y r.C)
  have hP0 : ∀ y, ¬ 0 < P (x, y) → P (x, y) = 0 := fun y hy => by
    have := congrFun r.marginal (x, y)
    refine le_antisymm (not_lt.mp hy) ?_
    rw [← this]
    exact law_nonneg r.isLaw.1 _ _
  have hpt : ∀ ω, r.μ ω * ((if 0 < P (x, r.Y ω) then 0 else 1) * posterior r.μ r.X r.C ω x) ≤
      2 * (r.μ ω * tv (posterior r.μ r.X (fun ω => (r.C ω, r.Y ω)) ω)
        (posterior r.μ r.X r.C ω)) := by
    intro ω
    have hle : (if 0 < P (x, r.Y ω) then 0 else 1) * posterior r.μ r.X r.C ω x ≤
        2 * tv (posterior r.μ r.X (fun ω => (r.C ω, r.Y ω)) ω) (posterior r.μ r.X r.C ω) := by
      split_ifs with hy
      · rw [zero_mul]
        exact mul_nonneg two_pos.le (tv_nonneg _ _)
      · rw [one_mul]
        have hzero : posterior r.μ r.X (fun ω => (r.C ω, r.Y ω)) ω x = 0 := by
          unfold posterior
          rw [law_given]
          have hle : law r.μ (fun i => ((r.C i, r.Y i), r.X i)) ((r.C ω, r.Y ω), x) ≤
              law r.μ (fun i => (r.X i, r.Y i)) (x, r.Y ω) :=
            law_le_law r.isLaw.1 fun i e => by
              simp only [Prod.mk.injEq] at e ⊢
              exact ⟨e.2, e.1.2⟩
          rw [r.marginal, hP0 _ hy] at hle
          rw [le_antisymm hle (law_nonneg r.isLaw.1 _ _), zero_div]
        have hcoord : |posterior r.μ r.X (fun ω => (r.C ω, r.Y ω)) ω x -
            posterior r.μ r.X r.C ω x| ≤
            2 * tv (posterior r.μ r.X (fun ω => (r.C ω, r.Y ω)) ω) (posterior r.μ r.X r.C ω) := by
          have h2 := single_le_sum (f := fun a => |posterior r.μ r.X (fun ω => (r.C ω, r.Y ω)) ω a -
            posterior r.μ r.X r.C ω a|) (fun _ _ => abs_nonneg _) (mem_univ x)
          unfold tv
          linarith
        rw [hzero, zero_sub, abs_neg] at hcoord
        exact (le_abs_self _).trans hcoord
    have := mul_le_mul_of_nonneg_left hle (r.isLaw.1 ω)
    linarith
  have hs := sum_le_sum fun ω (_ : ω ∈ univ) => hpt ω
  rw [← mul_sum] at hs
  linarith

theorem disjoint_rows_bound {x x' : A} (hdis : ∀ y, ¬ (0 < P (x, y) ∧ 0 < P (x', y)))
    (r : Extension P) :
    (∑ y, P (x, y)) * (∑ y, P (x', y)) ≤
      2 * √(condMutualInfo r.μ r.X r.Y r.C / 2) + 2 * √(condMutualInfo r.μ r.X r.Y r.D / 2) +
        2 * √(mutualInfo r.μ r.C r.D / 2) := by
  have h1 := row_cross_bound r (x := x)
  have h2 : ∑ ω, r.μ ω * ((if 0 < P (x', r.Y ω) then 0 else 1) *
      posterior r.μ r.X r.D ω x') ≤ 2 * √(condMutualInfo r.μ r.X r.Y r.D / 2) :=
    row_cross_bound (r := { r with C := r.D }) (x := x')
  have hc : (∑ ω, r.μ ω * posterior r.μ r.X r.C ω x) *
      (∑ ω, r.μ ω * posterior r.μ r.X r.D ω x') - 2 * √(mutualInfo r.μ r.C r.D / 2) ≤
      ∑ ω, r.μ ω * (posterior r.μ r.X r.C ω x * posterior r.μ r.X r.D ω x') :=
    coupling_lower r.isLaw r.C r.D (φ := fun c => law (given r.μ r.C c) r.X x)
      (g := fun d => law (given r.μ r.D d) r.X x')
      (fun c => by
        rw [law_given]
        exact div_nonneg (law_nonneg r.isLaw.1 _ _) (law_nonneg r.isLaw.1 _ _))
      (fun c => by
        rw [law_given]
        rcases (law_nonneg r.isLaw.1 r.C c).eq_or_lt with h0 | h0
        · rw [← h0, div_zero]
          exact zero_le_one
        · rw [div_le_one h0]
          exact law_le_law r.isLaw.1 fun i e => (Prod.mk.inj e).1)
      (fun d => by
        rw [law_given]
        exact div_nonneg (law_nonneg r.isLaw.1 _ _) (law_nonneg r.isLaw.1 _ _))
      (fun d => by
        rw [law_given]
        rcases (law_nonneg r.isLaw.1 r.D d).eq_or_lt with h0 | h0
        · rw [← h0, div_zero]
          exact zero_le_one
        · rw [div_le_one h0]
          exact law_le_law r.isLaw.1 fun i e => (Prod.mk.inj e).1)
  have ea : ∑ ω, r.μ ω * posterior r.μ r.X r.C ω x = ∑ y, P (x, y) := by
    rw [← law_fst_prod P x]
    exact (posterior_expectation r.isLaw r.X r.C x).trans (r.law_source Prod.fst x)
  have ea' : ∑ ω, r.μ ω * posterior r.μ r.X r.D ω x' = ∑ y, P (x', y) := by
    rw [← law_fst_prod P x']
    exact (posterior_expectation r.isLaw r.X r.D x').trans (r.law_source Prod.fst x')
  rw [ea, ea'] at hc
  have hpt : ∀ ω, r.μ ω * (posterior r.μ r.X r.C ω x * posterior r.μ r.X r.D ω x') ≤
      r.μ ω * ((if 0 < P (x, r.Y ω) then 0 else 1) * posterior r.μ r.X r.C ω x) +
        r.μ ω * ((if 0 < P (x', r.Y ω) then 0 else 1) * posterior r.μ r.X r.D ω x') := by
    intro ω
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (r.isLaw.1 ω)
    obtain ⟨a0, a1⟩ := posterior_mem_unit r r.C ω x
    obtain ⟨b0, b1⟩ := posterior_mem_unit r r.D ω x'
    have hd := hdis (r.Y ω)
    by_cases e1 : 0 < P (x, r.Y ω) <;> by_cases e2 : 0 < P (x', r.Y ω)
    · exact absurd ⟨e1, e2⟩ hd
    all_goals
      simp only [e1, e2, ↓reduceIte]
      nlinarith
  have hsum := sum_le_sum fun ω (_ : ω ∈ univ) => hpt ω
  rw [sum_add_distrib] at hsum
  linarith

theorem disjointRows_T_ne_zero (hP : IsLaw P) (h : DisjointRows P) : T P ≠ 0 := by
  obtain ⟨x, x', ⟨y, hy⟩, ⟨y', hy'⟩, hdis⟩ := h
  have ha : 0 < ∑ y, P (x, y) :=
    lt_of_lt_of_le hy (single_le_sum (f := fun y => P (x, y)) (fun _ _ => hP.1 _) (mem_univ y))
  have ha' : 0 < ∑ y, P (x', y) :=
    lt_of_lt_of_le hy' (single_le_sum (f := fun y => P (x', y)) (fun _ _ => hP.1 _)
      (mem_univ y'))
  set p := (∑ y, P (x, y)) * (∑ y, P (x', y)) with hp
  have hp0 : 0 < p := mul_pos ha ha'
  intro hT
  have := nonempty_extension hP
  obtain ⟨r, hr⟩ := exists_costT_lt (P := P) (ε := p ^ 2 / 72) (by positivity)
  rw [hT, zero_add, Extension.costT_eq] at hr
  unfold costTOf at hr
  have hα := condMutualInfo_nonneg r.isLaw r.X r.Y r.C
  have hβ := condMutualInfo_nonneg r.isLaw r.X r.Y r.D
  have hγ := mutualInfo_nonneg r.isLaw r.C r.D
  have hroot : √(p ^ 2 / 72 / 2) = p / 12 := by
    rw [show p ^ 2 / 72 / 2 = (p / 12) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have s1 : √(condMutualInfo r.μ r.X r.Y r.C / 2) ≤ p / 12 := by
    rw [← hroot]
    exact Real.sqrt_le_sqrt (by linarith)
  have s2 : √(condMutualInfo r.μ r.X r.Y r.D / 2) ≤ p / 12 := by
    rw [← hroot]
    exact Real.sqrt_le_sqrt (by linarith)
  have s3 : √(mutualInfo r.μ r.C r.D / 2) ≤ p / 12 := by
    rw [← hroot]
    exact Real.sqrt_le_sqrt (by linarith)
  have hb := disjoint_rows_bound hdis r
  linarith

theorem T_transpose_le (P : Table A B) (hP : IsLaw P) : T (transpose P) ≤ T P := by
  have := nonempty_extension hP
  have := nonempty_extension (isLaw_transpose hP)
  apply le_T
  intro r
  let s : Extension (transpose P) :=
    { Ω := r.Ω, μ := r.μ, isLaw := r.isLaw, X := r.Y, Y := r.X, C := r.C, D := r.D,
      marginal := by
        funext z
        have h := r.law_source (fun z => (z.2, z.1)) z
        refine h.trans ?_
        rw [law_def, sum_filter, sum_eq_single (z.2, z.1)]
        · simp [transpose]
        · intro w _ hw
          have : (w.2, w.1) ≠ z := fun e => hw (by subst e; rfl)
          simp [this]
        · simp }
  refine (T_le s).trans (le_of_eq ?_)
  rw [Extension.costT_eq, Extension.costT_eq]
  unfold costTOf
  rw [condInfo_comm r.isLaw r.Y r.X r.C, condInfo_comm r.isLaw r.Y r.X r.D]

theorem T_transpose (P : Table A B) (hP : IsLaw P) : T (transpose P) = T P :=
  le_antisymm (T_transpose_le P hP) (T_transpose_le (transpose P) (isLaw_transpose hP))

end B0185
