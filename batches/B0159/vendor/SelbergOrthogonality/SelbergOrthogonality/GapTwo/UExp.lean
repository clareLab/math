module

public import SelbergOrthogonality.GapTwo.CExp
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

noncomputable section
open Real Complex Filter Asymptotics Topology Polynomial

namespace Selberg.GapTwo

abbrev UPhase := ℝ →₀ ℂ[X]

namespace UPhase

def ev (P : UPhase) (u : ℂ) (x : ℝ) : ℂ := P.sum fun e p => p.eval u * ((x ^ e : ℝ) : ℂ)

def evHom (u : ℂ) (x : ℝ) : UPhase →+ ℂ where
  toFun P := ev P u x
  map_zero' := by simp [ev]
  map_add' P Q := by
    unfold ev
    exact Finsupp.sum_add_index' (fun _ => by simp) fun _ p q => by rw [Polynomial.eval_add, add_mul]

theorem ev_single (e : ℝ) (p : ℂ[X]) (u : ℂ) (x : ℝ) :
    UPhase.ev (Finsupp.single e p) u x = p.eval u * ((x ^ e : ℝ) : ℂ) :=
  Finsupp.sum_single_index (by simp)

theorem ev_sum {ι : Type*} (s : Finset ι) (F : ι → UPhase) (u : ℂ) (x : ℝ) :
    UPhase.ev (∑ i ∈ s, F i) u x = ∑ i ∈ s, UPhase.ev (F i) u x :=
  map_sum (evHom u x) F s

def mul (P Q : UPhase) : UPhase :=
  ∑ e₁ ∈ P.support, ∑ e₂ ∈ Q.support, Finsupp.single (e₁ + e₂) (P e₁ * Q e₂)

theorem ev_mul (P Q : UPhase) (u : ℂ) {x : ℝ} (hx : 0 < x) :
    UPhase.ev (UPhase.mul P Q) u x = UPhase.ev P u x * UPhase.ev Q u x := by
  unfold mul
  rw [ev_sum]
  simp_rw [ev_sum, ev_single]
  unfold ev Finsupp.sum
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => ?_
  rw [Polynomial.eval_mul, Real.rpow_add hx]
  push_cast
  ring

def Neg (P : UPhase) : Prop := ∀ e ∈ P.support, e ≤ 0

theorem mul_neg {P Q : UPhase} (hP : UPhase.Neg P) (hQ : UPhase.Neg Q) : UPhase.Neg (UPhase.mul P Q) := by
  intro e he
  unfold mul at he
  obtain ⟨e₁, he₁, he'⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum he)
  obtain ⟨e₂, he₂, he''⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum he')
  have := Finsupp.support_single_subset he''
  rw [Finset.mem_singleton] at this
  rw [this]
  linarith [hP e₁ he₁, hQ e₂ he₂]

theorem ev_bound {P : UPhase} (hP : UPhase.Neg P) (M : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, 1 ≤ x → ∀ u : ℂ, ‖u‖ ≤ M → ‖UPhase.ev P u x‖ ≤ B := by
  choose B hB using fun e : ℝ =>
    (isCompact_closedBall (0:ℂ) M).exists_bound_of_continuousOn (P e).continuous.continuousOn
  refine ⟨∑ e ∈ P.support, |B e|, by positivity, fun x hx u hu => ?_⟩
  unfold ev Finsupp.sum
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e he => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h1 : x ^ e ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (hP e he)
  have h2 : ‖(P e).eval u‖ ≤ |B e| := (hB e u (mem_closedBall_zero_iff.2 hu)).trans (le_abs_self _)
  calc ‖(P e).eval u‖ * x ^ e ≤ |B e| * 1 := mul_le_mul h2 h1 (by positivity) (abs_nonneg _)
    _ = |B e| := mul_one _

end UPhase

def UExp (F : ℂ → ℝ → ℂ) : Prop :=
  ∀ K : ℝ, ∃ P : UPhase, UPhase.Neg P ∧ ∀ M : ℝ, ∃ C : ℝ, ∀ᶠ x in atTop, ∀ u : ℂ, ‖u‖ ≤ M →
    ‖F u x - UPhase.ev P u x‖ ≤ C * x ^ (-K)

namespace UExp

theorem mul {F G : ℂ → ℝ → ℂ} (hF : UExp F) (hG : UExp G) : UExp fun u x => F u x * G u x := by
  intro K
  obtain ⟨P, hP, hPF⟩ := hF (max K 0)
  obtain ⟨Q, hQ, hQG⟩ := hG (max K 0)
  refine ⟨UPhase.mul P Q, UPhase.mul_neg hP hQ, fun M => ?_⟩
  obtain ⟨C₁, h₁⟩ := hPF M
  obtain ⟨C₂, h₂⟩ := hQG M
  obtain ⟨B₁, hB₁, hb₁⟩ := UPhase.ev_bound hP M
  obtain ⟨B₂, hB₂, hb₂⟩ := UPhase.ev_bound hQ M
  refine ⟨|C₁| * (B₂ + |C₂|) + B₁ * |C₂|, ?_⟩
  filter_upwards [h₁, h₂, eventually_ge_atTop 1] with x hx1 hx2 hx u hu
  have hx0 : 0 < x := by linarith
  have hK : x ^ (-max K 0) ≤ x ^ (-K) :=
    Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg (le_max_left _ _))
  have hK1 : x ^ (-max K 0) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.2 (le_max_right _ _))
  have hpos : 0 ≤ x ^ (-max K 0) := by positivity
  set ε := x ^ (-max K 0)
  have e1 : ‖F u x - UPhase.ev P u x‖ ≤ |C₁| * ε :=
    (hx1 u hu).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hpos)
  have e2 : ‖G u x - UPhase.ev Q u x‖ ≤ |C₂| * ε :=
    (hx2 u hu).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hpos)
  have gb : ‖G u x‖ ≤ B₂ + |C₂| := by
    have h3 : |C₂| * ε ≤ |C₂| * 1 := mul_le_mul_of_nonneg_left hK1 (abs_nonneg _)
    calc ‖G u x‖ = ‖UPhase.ev Q u x + (G u x - UPhase.ev Q u x)‖ := by ring_nf
      _ ≤ ‖UPhase.ev Q u x‖ + ‖G u x - UPhase.ev Q u x‖ := norm_add_le _ _
      _ ≤ B₂ + |C₂| := by linarith [hb₂ x hx u hu]
  rw [UPhase.ev_mul P Q u hx0]
  have hsplit : F u x * G u x - UPhase.ev P u x * UPhase.ev Q u x =
      (F u x - UPhase.ev P u x) * G u x + UPhase.ev P u x * (G u x - UPhase.ev Q u x) := by ring
  rw [hsplit]
  calc _ ≤ ‖F u x - UPhase.ev P u x‖ * ‖G u x‖ + ‖UPhase.ev P u x‖ * ‖G u x - UPhase.ev Q u x‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
    _ ≤ (|C₁| * ε) * (B₂ + |C₂|) + B₁ * (|C₂| * ε) :=
        add_le_add (mul_le_mul e1 gb (norm_nonneg _) (by positivity))
          (mul_le_mul (hb₁ x hx u hu) e2 (norm_nonneg _) hB₁)
    _ = (|C₁| * (B₂ + |C₂|) + B₁ * |C₂|) * ε := by ring
    _ ≤ (|C₁| * (B₂ + |C₂|) + B₁ * |C₂|) * x ^ (-K) := by gcongr

theorem cexp_affine {ℓ : ℝ → ℝ} (hℓ : HasExp ℓ) (h0 : Tendsto ℓ atTop (𝓝 0)) (a b : ℂ) :
    UExp fun u x => cexp ((a + b * u) * ℓ x) := by
  intro K
  obtain ⟨N, P, hPneg, hb⟩ := cexp_expand hℓ h0 (le_max_right K 0)
  set Q : UPhase := ∑ k ∈ Finset.range N, ∑ e ∈ (P k).support,
    Finsupp.single e (Polynomial.C (((P k) e / k.factorial : ℝ) : ℂ) *
      (Polynomial.C a + Polynomial.C b * Polynomial.X) ^ k) with hQdef
  have hQev : ∀ u x, UPhase.ev Q u x =
      ∑ k ∈ Finset.range N, (a + b * u) ^ k / k.factorial * ((P k).eval x : ℂ) := by
    intro u x
    rw [hQdef, UPhase.ev_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [UPhase.ev_sum, Phase.eval_eq_sum]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [UPhase.ev_single]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X]
    ring
  refine ⟨Q, fun e he => ?_, fun M => ?_⟩
  · rw [hQdef] at he
    obtain ⟨k, -, he'⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum he)
    obtain ⟨e', he'', he'''⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum he')
    have := Finsupp.support_single_subset he'''
    rw [Finset.mem_singleton] at this
    rw [this]
    exact hPneg k e' he''
  · obtain ⟨C, hC⟩ := hb (‖a‖ + ‖b‖ * |M|) (by positivity)
    refine ⟨|C|, ?_⟩
    filter_upwards [hC, eventually_ge_atTop 1] with x hx hx1 u hu
    have hv : ‖a + b * u‖ ≤ ‖a‖ + ‖b‖ * |M| := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      gcongr
      exact hu.trans (le_abs_self M)
    rw [hQev]
    refine (hx _ hv).trans ?_
    have h1 : x ^ (-max K 0) ≤ x ^ (-K) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_left _ _))
    have h2 : 0 ≤ x ^ (-max K 0) := by positivity
    calc C * x ^ (-max K 0) ≤ |C| * x ^ (-max K 0) := mul_le_mul_of_nonneg_right (le_abs_self _) h2
      _ ≤ |C| * x ^ (-K) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

end UExp

end Selberg.GapTwo
