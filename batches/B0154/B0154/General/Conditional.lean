module

public import B0154.General.Typical
public import B0154.General.Selection

@[expose] public section

namespace B0154

open Finset Real Classical

noncomputable section

variable {Ω S₁ S₂ S₃ S₄ : Type} [Fintype Ω] [Fintype S₁] [Fintype S₂] [Fintype S₃] [Fintype S₄]

theorem law_pos_of_imp {T₁ T₂ : Type} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {f : Ω → T₁}
    {g : Ω → T₂} {x : T₁} {y : T₂} (h : ∀ ω, f ω = x → g ω = y) (hx : 0 < law μ f x) :
    0 < law μ g y :=
  lt_of_lt_of_le hx (law_le_law hμ h)

theorem log_mul_div_mul {x y z w : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) :
    log (x * y / (z * w)) = log x + log y - log z - log w := by
  rw [log_div (mul_pos hx hy).ne' (mul_pos hz hw).ne', log_mul hx.ne' hy.ne',
    log_mul hz.ne' hw.ne']
  ring

theorem log_mul_mul_div_mul_mul {x y z w t q : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hw : 0 < w) (ht : 0 < t) (hq : 0 < q) :
    log (x * y * z / (w * t * q)) = log x + log y + log z - log w - log t - log q := by
  rw [log_div (mul_pos (mul_pos hx hy) hz).ne' (mul_pos (mul_pos hw ht) hq).ne',
    log_mul (mul_pos hx hy).ne' hz.ne', log_mul hx.ne' hy.ne',
    log_mul (mul_pos hw ht).ne' hq.ne', log_mul hw.ne' ht.ne']
  ring

theorem log_exp_mul_div {k x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log (exp k * (x / y)) = k + log x - log y := by
  rw [log_mul (exp_pos k).ne' (div_pos hx hy).ne', log_exp, log_div hx.ne' hy.ne']
  ring

omit [Fintype S₁] [Fintype S₂] [Fintype S₃] [Fintype S₄] in
theorem law_pos_of_typical {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (U : Ω → S₁) (V : Ω → S₂)
    (A : Ω → S₃) (B : Ω → S₄) {u : S₁} {v : S₂} {a : S₃} {b : S₄}
    (hp : 0 < law μ (fun ω => (U ω, V ω, A ω, B ω)) (u, v, a, b)) :
    0 < law μ U u ∧ 0 < law μ V v ∧ 0 < law μ (fun ω => (U ω, V ω)) (u, v) ∧
      0 < law μ (fun ω => (A ω, U ω)) (a, u) ∧ 0 < law μ (fun ω => (B ω, U ω)) (b, u) ∧
      0 < law μ (fun ω => (A ω, V ω)) (a, v) ∧ 0 < law μ (fun ω => (B ω, V ω)) (b, v) ∧
      0 < law μ (fun ω => (U ω, A ω, V ω)) (u, a, v) ∧
      0 < law μ (fun ω => (U ω, B ω, V ω)) (u, b, v) := by
  refine ⟨law_pos_of_imp hμ ?_ hp, law_pos_of_imp hμ ?_ hp, law_pos_of_imp hμ ?_ hp,
    law_pos_of_imp hμ ?_ hp, law_pos_of_imp hμ ?_ hp, law_pos_of_imp hμ ?_ hp,
    law_pos_of_imp hμ ?_ hp, law_pos_of_imp hμ ?_ hp, law_pos_of_imp hμ ?_ hp⟩
  all_goals
    intro ω hω
    simp only [Prod.mk.injEq] at hω
    first
    | exact hω.1
    | exact hω.2.1
    | (simp only [Prod.mk.injEq]; tauto)

omit [Fintype S₁] [Fintype S₂] in
theorem cond_ratio_bounds {T : Type} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (U : Ω → S₁)
    (V : Ω → S₂) (X : Ω → T) {u : S₁} {v : S₂} {x : T} {r : ℝ}
    (hpos : 0 < law μ (fun ω => (U ω, X ω, V ω)) (u, x, v))
    (h1 : condInfoDensity μ V X U v x u ≤ r) (h2 : -condInfoDensity μ V X U v x u ≤ r)
    (h3 : condInfoDensity μ U X V u x v ≤ r) (h4 : -condInfoDensity μ U X V u x v ≤ r) :
    exp (-(2 * r)) * (law μ (fun ω => (X ω, V ω)) (x, v) / law μ V v) ≤
        law μ (fun ω => (X ω, U ω)) (x, u) / law μ U u ∧
      law μ (fun ω => (X ω, U ω)) (x, u) / law μ U u ≤
        exp (2 * r) * (law μ (fun ω => (X ω, V ω)) (x, v) / law μ V v) ∧
      law μ (fun ω => (U ω, X ω, V ω)) (u, x, v) / law μ (fun ω => (U ω, V ω)) (u, v) ≤
        exp r * (law μ (fun ω => (X ω, V ω)) (x, v) / law μ V v) := by
  have e1 : law μ (fun ω => (V ω, X ω, U ω)) (v, x, u) =
      law μ (fun ω => (U ω, X ω, V ω)) (u, x, v) :=
    law_eq_law fun ω => by simp only [Prod.mk.injEq]; tauto
  have e2 : law μ (fun ω => (V ω, U ω)) (v, u) = law μ (fun ω => (U ω, V ω)) (u, v) :=
    law_eq_law fun ω => by simp only [Prod.mk.injEq]; tauto
  have pxv : 0 < law μ (fun ω => (X ω, V ω)) (x, v) := law_pos_of_imp hμ (fun ω hω => by
    simp only [Prod.mk.injEq] at hω ⊢; tauto) hpos
  have pxu : 0 < law μ (fun ω => (X ω, U ω)) (x, u) := law_pos_of_imp hμ (fun ω hω => by
    simp only [Prod.mk.injEq] at hω ⊢; tauto) hpos
  have puv : 0 < law μ (fun ω => (U ω, V ω)) (u, v) := law_pos_of_imp hμ (fun ω hω => by
    simp only [Prod.mk.injEq] at hω ⊢; tauto) hpos
  have pu : 0 < law μ U u := law_pos_of_imp hμ (fun ω hω => by
    simp only [Prod.mk.injEq] at hω; exact hω.1) hpos
  have pv : 0 < law μ V v := law_pos_of_imp hμ (fun ω hω => by
    simp only [Prod.mk.injEq] at hω; exact hω.2.2) hpos
  unfold condInfoDensity at h1 h2 h3 h4
  rw [e1, e2, log_mul_div_mul hpos pu puv pxu] at h1 h2
  rw [log_mul_div_mul hpos pv puv pxv] at h3 h4
  refine ⟨?_, ?_, ?_⟩
  · rw [← log_le_log_iff (mul_pos (exp_pos _) (div_pos pxv pv)) (div_pos pxu pu),
      log_exp_mul_div pxv pv, log_div pxu.ne' pu.ne']
    linarith
  · rw [← log_le_log_iff (div_pos pxu pu) (mul_pos (exp_pos _) (div_pos pxv pv)),
      log_exp_mul_div pxv pv, log_div pxu.ne' pu.ne']
    linarith
  · rw [← log_le_log_iff (div_pos hpos puv) (mul_pos (exp_pos _) (div_pos pxv pv)),
      log_exp_mul_div pxv pv, log_div hpos.ne' puv.ne']
    linarith

omit [Fintype S₁] [Fintype S₂] [Fintype S₃] in
theorem sum_law_fourth {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (U : Ω → S₁) (V : Ω → S₂)
    (A : Ω → S₃) (B : Ω → S₄) (u : S₁) (v : S₂) (a : S₃) :
    ∑ b, law μ (fun ω => (U ω, V ω, A ω, B ω)) (u, v, a, b) =
      law μ (fun ω => (U ω, A ω, V ω)) (u, a, v) := by
  rw [← sum_law_pair_univ hμ B (fun ω => (U ω, A ω, V ω)) (u, a, v)]
  exact sum_congr rfl fun b _ => law_eq_law fun ω => by simp only [Prod.mk.injEq]; tauto

omit [Fintype S₁] [Fintype S₂] [Fintype S₄] in
theorem sum_law_third {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (U : Ω → S₁) (V : Ω → S₂)
    (A : Ω → S₃) (B : Ω → S₄) (u : S₁) (v : S₂) (b : S₄) :
    ∑ a, law μ (fun ω => (U ω, V ω, A ω, B ω)) (u, v, a, b) =
      law μ (fun ω => (U ω, B ω, V ω)) (u, b, v) := by
  rw [← sum_law_pair_univ hμ A (fun ω => (U ω, B ω, V ω)) (u, b, v)]
  exact sum_congr rfl fun a _ => law_eq_law fun ω => by simp only [Prod.mk.injEq]; tauto

omit [Fintype S₁] [Fintype S₂] in
theorem sum_sum_law_third_fourth {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (U : Ω → S₁) (V : Ω → S₂)
    (A : Ω → S₃) (B : Ω → S₄) (u : S₁) (v : S₂) :
    ∑ a, ∑ b, law μ (fun ω => (U ω, V ω, A ω, B ω)) (u, v, a, b) =
      law μ (fun ω => (U ω, V ω)) (u, v) := by
  simp only [sum_law_fourth hμ U V A B u v]
  rw [← sum_law_pair_univ hμ A (fun ω => (U ω, V ω)) (u, v)]
  exact sum_congr rfl fun a _ => law_eq_law fun ω => by simp only [Prod.mk.injEq]; tauto

theorem exists_slice_mass_ge {μ : Ω → ℝ} (hμ : IsLaw μ) (U : Ω → S₁) (V : Ω → S₂)
    (A : Ω → S₃) (B : Ω → S₄) (good : S₁ → S₂ → S₃ → S₄ → Prop) {β : ℝ}
    (h : β ≤ ∑ ω, μ ω * (if good (U ω) (V ω) (A ω) (B ω) then 1 else 0)) :
    ∃ v, 0 < law μ V v ∧ β ≤ ∑ u, law μ (fun ω => (U ω, V ω)) (u, v) / law μ V v *
      ∑ a, ∑ b, if good u v a b then law μ (fun ω => (U ω, V ω, A ω, B ω)) (u, v, a, b) /
        law μ (fun ω => (U ω, V ω)) (u, v) else 0 := by
  have hterm : ∀ u v a b, law μ V v * (law μ (fun ω => (U ω, V ω)) (u, v) / law μ V v *
      (if good u v a b then law μ (fun ω => (U ω, V ω, A ω, B ω)) (u, v, a, b) /
        law μ (fun ω => (U ω, V ω)) (u, v) else 0)) =
      law μ (fun ω => (U ω, V ω, A ω, B ω)) (u, v, a, b) * (if good u v a b then 1 else 0) := by
    intro u v a b
    have h1 : law μ (fun ω => (U ω, V ω, A ω, B ω)) (u, v, a, b) ≤
        law μ (fun ω => (U ω, V ω)) (u, v) :=
      law_le_law hμ.1 fun ω hω => by
        simp only [Prod.mk.injEq] at hω ⊢
        exact ⟨hω.1, hω.2.1⟩
    have h2 : law μ (fun ω => (U ω, V ω)) (u, v) ≤ law μ V v :=
      law_le_law hμ.1 fun ω hω => congrArg Prod.snd hω
    have h0 := law_nonneg hμ.1 (fun ω => (U ω, V ω, A ω, B ω)) (u, v, a, b)
    rcases (law_nonneg hμ.1 V v).eq_or_lt with hv | hv
    · have e : law μ (fun ω => (U ω, V ω, A ω, B ω)) (u, v, a, b) = 0 := by linarith
      rw [← hv, e]
      simp
    rcases (law_nonneg hμ.1 (fun ω => (U ω, V ω)) (u, v)).eq_or_lt with huv | huv
    · have e : law μ (fun ω => (U ω, V ω, A ω, B ω)) (u, v, a, b) = 0 := by linarith
      rw [← huv, e]
      simp
    split_ifs
    · rw [mul_one, div_mul_div_comm, ← mul_div_assoc, div_eq_iff (mul_ne_zero hv.ne' huv.ne')]
      ring
    · simp
  set F : S₂ → ℝ := fun v => ∑ u, law μ (fun ω => (U ω, V ω)) (u, v) / law μ V v *
      ∑ a, ∑ b, if good u v a b then law μ (fun ω => (U ω, V ω, A ω, B ω)) (u, v, a, b) /
        law μ (fun ω => (U ω, V ω)) (u, v) else 0 with hF
  have hslice : ∀ v, ∑ u, ∑ a, ∑ b, law μ (fun ω => (U ω, V ω, A ω, B ω)) (u, v, a, b) *
      (if good u v a b then 1 else 0) = law μ V v * F v := by
    intro v
    simp only [hF, mul_sum]
    exact sum_congr rfl fun u _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
      (hterm u v a b).symm
  have hsplit : ∑ ω, μ ω * (if good (U ω) (V ω) (A ω) (B ω) then 1 else 0) =
      ∑ v, law μ V v * F v := by
    have e := sum_mul_comp_univ μ (fun ω => (U ω, V ω, A ω, B ω))
      (fun t => if good t.1 t.2.1 t.2.2.1 t.2.2.2 then (1 : ℝ) else 0)
    simp only at e
    rw [e]
    simp only [Fintype.sum_prod_type]
    rw [sum_comm]
    exact sum_congr rfl fun v _ => hslice v
  rw [hsplit] at h
  by_contra hne
  push Not at hne
  obtain ⟨ω₀, -, hω₀⟩ : ∃ ω ∈ univ, 0 < μ ω := by
    by_contra hc
    push Not at hc
    have : ∑ ω, μ ω ≤ 0 := sum_nonpos fun ω hω => hc ω hω
    linarith [hμ.2]
  have hlt : ∑ v, law μ V v * F v < ∑ v, law μ V v * β := by
    refine sum_lt_sum (fun v _ => ?_) ⟨V ω₀, mem_univ _, ?_⟩
    · rcases (law_nonneg hμ.1 V v).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hne v h0).le h0.le
    · exact mul_lt_mul_of_pos_left (hne _ (law_pos hμ.1 V hω₀)) (law_pos hμ.1 V hω₀)
  rw [← sum_mul, sum_law_univ hμ V, one_mul] at hlt
  linarith

set_option maxHeartbeats 1000000 in
theorem hasInducedMatchings_of_typical_mass {μ : Ω → ℝ} (hμ : IsLaw μ) (U : Ω → S₁)
    (V : Ω → S₂) (A : Ω → S₃) (B : Ω → S₄) {h r s₁ s₂ t β : ℝ} {n m : ℕ} (hs₁ : 0 ≤ s₁)
    (ht : 0 < t) (hβ : 0 < β) (hn : 0 < n) (hm : 0 < m) (hs₂ : s₂ < n * t)
    (hmass : β ≤ ∑ ω, μ ω *
      (if IsJointlyTypical μ U V A B h r s₁ s₂ (U ω) (V ω) (A ω) (B ω) then 1 else 0))
    (hmD : ((m : ℝ) - 1) * (2 / (β / n) * exp (-h + t + 8 * r)) ≤ β / n / 4) :
    HasInducedMatchings (Fin ⌈exp s₁⌉₊) (Fin ⌈exp s₁⌉₊)
      ((β / n / 8) ^ 2 / (16 * (exp r + exp (2 * r))) / 2 * (m * (β / n) / 8))
      ((β / n / 8) ^ 2 / (16 * (exp r + exp (2 * r))) / 2 * ⌈exp s₁⌉₊) := by
  obtain ⟨v, hv, hslice⟩ := exists_slice_mass_ge hμ U V A B
    (fun u v a b => IsJointlyTypical μ U V A B h r s₁ s₂ u v a b) hmass
  refine hasInducedMatchings_of_candidates
    (fun u => law μ (fun ω => (U ω, V ω)) (u, v) / law μ V v)
    (fun u => div_nonneg (law_nonneg hμ.1 _ _) hv.le) ?_
    (fun u a b => law μ (fun ω => (U ω, V ω, A ω, B ω)) (u, v, a, b) /
      law μ (fun ω => (U ω, V ω)) (u, v))
    (fun u a b => div_nonneg (law_nonneg hμ.1 _ _) (law_nonneg hμ.1 _ _)) ?_
    (fun u a b => IsJointlyTypical μ U V A B h r s₁ s₂ u v a b)
    (fun a => law μ (fun ω => (A ω, V ω)) (a, v) / law μ V v)
    (fun b => law μ (fun ω => (B ω, V ω)) (b, v) / law μ V v)
    (fun a => div_nonneg (law_nonneg hμ.1 _ _) hv.le) ?_
    (fun b => div_nonneg (law_nonneg hμ.1 _ _) hv.le) ?_
    (fun a u => exp (-(2 * r)) * (law μ (fun ω => (A ω, V ω)) (a, v) / law μ V v) ≤
      law μ (fun ω => (A ω, U ω)) (a, u) / law μ U u)
    (fun b u => exp (-(2 * r)) * (law μ (fun ω => (B ω, V ω)) (b, v) / law μ V v) ≤
      law μ (fun ω => (B ω, U ω)) (b, u) / law μ U u)
    (fun u => condSelfInfo μ V U v u)
    (fun a b u => law μ (fun ω => (A ω, U ω)) (a, u) * law μ (fun ω => (B ω, U ω)) (b, u) /
      law μ U u / condIndepLaw μ U A B a b)
    (fun a b u => div_nonneg (div_nonneg (mul_nonneg (law_nonneg hμ.1 _ _)
      (law_nonneg hμ.1 _ _)) (law_nonneg hμ.1 _ _)) (condIndepLaw_nonneg μ U A B hμ.1 a b))
    ?_ (B₀ := r) (D := exp (-h + t + 8 * r)) (one_le_exp hs₁) (exp_pos _).le ht hβ hn hm
    ?_ ?_ ?_ ?_ ?_ ?_ hslice hmD
  · refine le_of_eq ?_
    rw [← sum_div, sum_law_pair_univ hμ.1 U V v, div_self hv.ne']
  · intro u
    have e : ∑ a, ∑ b, law μ (fun ω => (U ω, V ω, A ω, B ω)) (u, v, a, b) /
        law μ (fun ω => (U ω, V ω)) (u, v) =
        (∑ a, ∑ b, law μ (fun ω => (U ω, V ω, A ω, B ω)) (u, v, a, b)) /
          law μ (fun ω => (U ω, V ω)) (u, v) := by
      rw [sum_div]
      exact sum_congr rfl fun a _ => by rw [sum_div]
    rw [e, sum_sum_law_third_fourth hμ.1 U V A B u v]
    exact div_self_le_one _
  · rw [← sum_div, sum_law_pair_univ hμ.1 A V v, div_self hv.ne']
  · rw [← sum_div, sum_law_pair_univ hμ.1 B V v, div_self hv.ne']
  · intro a b
    rw [← sum_div]
    exact div_self_le_one _
  · intro u a b hg
    obtain ⟨hp, -, h1, h2, h3, h4, h5, h6, h7, h8, -, -⟩ := hg
    obtain ⟨-, -, -, -, -, -, -, pA, pB⟩ := law_pos_of_typical hμ.1 U V A B hp
    exact ⟨(cond_ratio_bounds hμ.1 U V A pA h1 h2 h3 h4).1,
      (cond_ratio_bounds hμ.1 U V B pB h5 h6 h7 h8).1⟩
  · intro u a b hg
    obtain ⟨hp, -, h1, h2, h3, h4, -, -, -, -, -, -⟩ := hg
    obtain ⟨-, -, -, -, -, -, -, pA, -⟩ := law_pos_of_typical hμ.1 U V A B hp
    rw [← sum_div, sum_law_fourth hμ.1 U V A B u v a]
    exact (cond_ratio_bounds hμ.1 U V A pA h1 h2 h3 h4).2.2
  · intro u a b hg
    obtain ⟨hp, -, -, -, -, -, h5, h6, h7, h8, -, -⟩ := hg
    obtain ⟨-, -, -, -, -, -, -, -, pB⟩ := law_pos_of_typical hμ.1 U V A B hp
    rw [← sum_div, sum_law_third hμ.1 U V A B u v b]
    exact (cond_ratio_bounds hμ.1 U V B pB h5 h6 h7 h8).2.2
  · intro u a b hg
    obtain ⟨hp, -, -, -, -, -, -, -, -, -, hj, -⟩ := hg
    obtain ⟨-, pv, puv, -, -, pav, pbv, -, -⟩ := law_pos_of_typical hμ.1 U V A B hp
    unfold jointLogRatio at hj
    rw [log_mul_mul_div_mul_mul hp pv pv puv pav pbv] at hj
    rw [← log_le_log_iff (div_pos hp puv)
      (mul_pos (exp_pos _) (mul_pos (div_pos pav pv) (div_pos pbv pv))),
      log_mul (exp_pos _).ne' (mul_pos (div_pos pav pv) (div_pos pbv pv)).ne', log_exp,
      log_mul (div_pos pav pv).ne' (div_pos pbv pv).ne', log_div hp.ne' puv.ne',
      log_div pav.ne' pv.ne', log_div pbv.ne' pv.ne']
    linarith
  · intro u a b hg
    exact ⟨condSelfInfo_nonneg hμ.1 V U v u, lt_of_le_of_lt hg.2.2.2.2.2.2.2.2.2.2.2 hs₂⟩
  · intro u a b hg u' hex hℓ hLA hLB
    obtain ⟨a', b', hg'⟩ := hex
    obtain ⟨hp, hG, h1, h2, h3, h4, h5, h6, h7, h8, -, -⟩ := hg
    obtain ⟨pu, pv, puv, pau, pbu, pav, pbv, pA, pB⟩ := law_pos_of_typical hμ.1 U V A B hp
    obtain ⟨pu', -, pu'v, -, -, -, -, -, -⟩ := law_pos_of_typical hμ.1 U V A B hg'.1
    have qA := (cond_ratio_bounds hμ.1 U V A pA h1 h2 h3 h4).2.1
    have qB := (cond_ratio_bounds hμ.1 U V B pB h5 h6 h7 h8).2.1
    have hQ : 0 < condIndepLaw μ U A B a b :=
      lt_of_lt_of_le (div_pos (mul_pos pau pbu) pu) (le_condIndepLaw μ U A B hμ.1 u a b)
    have pau' : 0 < law μ (fun ω => (A ω, U ω)) (a, u') :=
      (div_pos_iff_of_pos_right pu').1
        (lt_of_lt_of_le (mul_pos (exp_pos _) (div_pos pav pv)) hLA)
    have pbu' : 0 < law μ (fun ω => (B ω, U ω)) (b, u') :=
      (div_pos_iff_of_pos_right pu').1
        (lt_of_lt_of_le (mul_pos (exp_pos _) (div_pos pbv pv)) hLB)
    have lA := (log_le_log_iff (div_pos pau pu) (mul_pos (exp_pos _) (div_pos pav pv))).2 qA
    rw [log_div pau.ne' pu.ne', log_exp_mul_div pav pv] at lA
    have lB := (log_le_log_iff (div_pos pbu pu) (mul_pos (exp_pos _) (div_pos pbv pv))).2 qB
    rw [log_div pbu.ne' pu.ne', log_exp_mul_div pbv pv] at lB
    have lA' := (log_le_log_iff (mul_pos (exp_pos _) (div_pos pav pv)) (div_pos pau' pu')).2 hLA
    rw [log_exp_mul_div pav pv, log_div pau'.ne' pu'.ne'] at lA'
    have lB' := (log_le_log_iff (mul_pos (exp_pos _) (div_pos pbv pv)) (div_pos pbu' pu')).2 hLB
    rw [log_exp_mul_div pbv pv, log_div pbu'.ne' pu'.ne'] at lB'
    unfold posteriorLogRatio at hG
    rw [log_mul_mul_div_mul_mul pau pbu pv pu hQ puv] at hG
    have e : ∀ w, law μ (fun ω => (V ω, U ω)) (v, w) = law μ (fun ω => (U ω, V ω)) (w, v) :=
      fun w => law_eq_law fun ω => by simp only [Prod.mk.injEq]; tauto
    unfold condSelfInfo at hℓ
    rw [e, e, log_div puv.ne' pu.ne', log_div pu'v.ne' pu'.ne'] at hℓ
    have hq' : 0 < law μ (fun ω => (A ω, U ω)) (a, u') * law μ (fun ω => (B ω, U ω)) (b, u') /
        law μ U u' / condIndepLaw μ U A B a b := div_pos (div_pos (mul_pos pau' pbu') pu') hQ
    rw [← log_le_log_iff (div_pos pu'v pv) (mul_pos (exp_pos _) hq'),
      log_mul (exp_pos _).ne' hq'.ne', log_exp,
      log_div (div_pos (mul_pos pau' pbu') pu').ne' hQ.ne',
      log_div (mul_pos pau' pbu').ne' pu'.ne', log_mul pau'.ne' pbu'.ne',
      log_div pu'v.ne' pv.ne']
    linarith

end

end B0154
