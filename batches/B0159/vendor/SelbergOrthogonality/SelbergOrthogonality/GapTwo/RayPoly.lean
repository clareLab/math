module

public import SelbergOrthogonality.GapTwo.IMain
public import SelbergOrthogonality.GapTwo.Voronoi
public import SelbergOrthogonality.GapTwo.Jterm
public import SelbergOrthogonality.GapTwo.IUnif

@[expose] public section

noncomputable section
open Real Complex Filter Topology MeasureTheory Set

namespace Selberg.GapTwo

theorem Bpow_eq (A : Archimedean) (hd : 0 < A.degree) (sg : ℝ) (x : ℂ) :
    Bpow A sg x = cexp (x * ((logB A : ℂ) + sg * I * π * A.degree / 2)) := by
  unfold Bpow
  rw [log_bpow A hd]

theorem Tm_eq_ray (A : Archimedean) (hd1 : 1 ≤ A.degree) {f : Phase} {dd : ℝ} (hf : f.Good dd)
    {X : ℝ} (hX : 0 < X) {c : ℝ} (hc : -f.lowexp < c) (hc' : c < 0) {σ : ℝ} (ℓ : ℕ)
    (hσ₀ : 0 < (alphaL A ℓ).re - A.degree * σ - A.degree * c) {sg : ℝ} (hsg : sg = -1 ∨ sg = 1)
    {n : ℕ} (hn : n ≠ 0) :
    Tm A f X c σ sg ℓ n = (2 * π / A.degree) * ((n : ℂ) ^ ((σ : ℂ) - 1) *
      cexp (σ * ((logB A : ℂ) + sg * I * π * A.degree / 2))) *
        RayInt f X ((logB A : ℂ) + sg * I * π * A.degree / 2) (alphaL A ℓ) A.degree σ n
          (-sg * psiX f X) := by
  have hd : 0 < A.degree := by linarith
  have hψ0 := psiX_pos hf hX
  have hψ1 := psiX_le_one f X
  have hpi := Real.pi_gt_three
  have hψ : |-sg * psiX f X| ≤ psiX f X := by
    rcases hsg with h | h <;> subst h <;> simp [abs_of_pos hψ0]
  have hΛ : |((logB A : ℂ) + sg * I * π * A.degree / 2).im + -sg * psiX f X| <
      A.degree * (π / 2) := by
    have him : ((logB A : ℂ) + sg * I * π * A.degree / 2).im = sg * (π * A.degree / 2) := by
      simp [Complex.add_im, Complex.mul_im]
      ring
    rw [him]
    have h1 : psiX f X < π * A.degree / 2 := by nlinarith
    rcases hsg with h | h <;> subst h
    · rw [abs_lt]; constructor <;> nlinarith
    · rw [abs_lt]; constructor <;> nlinarith
  have := main_to_ray hd hf hX hc hc' (Lm := (logB A : ℂ) + sg * I * π * A.degree / 2)
    (α := alphaL A ℓ) hσ₀ hψ hΛ hn
  unfold RayInt
  rw [← this]
  unfold Tm
  congr 1
  funext v
  rw [Bpow_eq A hd]

theorem exp_kL_le {wr lx L L0 e1 D κ low k : ℝ} (hL : L = L0 + (D - 1) * lx + e1)
    (he1 : |e1| ≤ 1) (hlx : 0 ≤ lx) (hk : wr * D + low ≤ k * (κ * (D - 1))) :
    wr * lx + wr * L + -(k * (κ * L)) ≤ |wr - k * κ| * (|L0| + 1) + lx * (-low) := by
  have h1 : (wr - k * κ) * (L0 + e1) ≤ |wr - k * κ| * (|L0| + 1) := by
    calc _ ≤ |(wr - k * κ) * (L0 + e1)| := le_abs_self _
      _ = |wr - k * κ| * |L0 + e1| := abs_mul _ _
      _ ≤ |wr - k * κ| * (|L0| + 1) := by
          gcongr
          exact (abs_add_le _ _).trans (by linarith)
  have h2 : (wr + (wr - k * κ) * (D - 1)) * lx ≤ (-low) * lx := by
    apply mul_le_mul_of_nonneg_right _ hlx
    have : wr + (wr - k * κ) * (D - 1) = wr * D - k * (κ * (D - 1)) := by ring
    rw [this]; linarith
  have e : wr * lx + wr * L + -(k * (κ * L)) =
      (wr - k * κ) * (L0 + e1) + (wr + (wr - k * κ) * (D - 1)) * lx := by
    rw [hL]; ring
  rw [e]; linarith

variable {d Lr : ℝ} {f : Phase}

theorem ray_poly (hd : 1 < d) (hf : f.Good d) (Lr : ℝ) {α : ℂ} {σ : ℝ} (hp0 : 0 < α.re - d * σ) :
    ∃ k : ℕ, ∃ n0 : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, n0 ≤ n → ∀ X : ℝ, 1 ≤ X →
      ‖RayInt f X ((Lr : ℂ) - I * π * d / 2) α d σ n (psiX f X)‖ ≤
        C * (n : ℝ) ^ (-f.lowexp) * (1 + X ^ k) := by
  have hd0 : 0 < d := by linarith
  have hκ : 0 < f.lexp := hf.lexp_pos
  have hlow : 0 < f.lowexp := hf.lowexp_pos
  have hD1 : 0 < Dex d f - 1 := Dex_sub_one_pos hf
  obtain ⟨n1, K, hK⟩ := rayI_split hd hf Lr hp0
  have hev := (ev_Lsd hd hf Lr).and (ev_Eterm_bound hd hf Lr ((α - d * σ) / d))
  obtain ⟨n2, hn2⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually hev)
  set w : ℂ := (α - d * σ) / d with hwdef
  set D := Dex d f with hDdef
  set k : ℕ := ⌈(w.re * D + f.lowexp) / (f.lexp * (D - 1))⌉₊ with hkdef
  have hk : w.re * D + f.lowexp ≤ k * (f.lexp * (D - 1)) := by
    have := Nat.le_ceil ((w.re * D + f.lowexp) / (f.lexp * (D - 1)))
    rwa [div_le_iff₀ (by positivity)] at this
  set Λ0 := |L0 d Lr f| + 1
  set C1 := cMn d Lr w * (4 * Real.exp (2 * ‖w‖)) * (k.factorial * 6 ^ k) *
    Real.exp (|w.re - k * f.lexp| * Λ0)
  have hcM : 0 < cMn d Lr w := Real.exp_pos _
  have hC1 : 0 ≤ C1 := by positivity
  refine ⟨k, max n1 n2, |K| + C1, by positivity, fun n hn X hX => ?_⟩
  have hn1 : n1 ≤ n := le_trans (le_max_left _ _) hn
  obtain ⟨⟨hx1, he1, hL⟩, hEb⟩ := hn2 n (le_trans (le_max_right _ _) hn)
  have hx0 : (0:ℝ) < n := by linarith
  have hX0 : 0 < X := by linarith
  have hlx : 0 ≤ Real.log n := Real.log_nonneg hx1
  have hA := hK n hn1 X hX
  have hp : 0 ≤ (n : ℝ) ^ (-f.lowexp) := by positivity
  have hXk : 0 ≤ X ^ k := by positivity
  have hY : 0 < Yv d Lr f n / (6 * X) := div_pos (Real.exp_pos _) (by linarith)
  have hpre : 0 ≤ cMn d Lr w * Real.exp (w.re * Real.log n + w.re * Lsd d Lr f n) :=
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hEx := exp_neg_le_div hY k
  have hYk : (Yv d Lr f n / (6 * X)) ^ k = Real.exp (k * (f.lexp * Lsd d Lr f n)) / (6 ^ k * X ^ k) := by
    rw [div_pow, Yv, ← Real.exp_nat_mul, mul_pow]
  rw [hYk] at hEx
  have hEx' : Real.exp (-(Yv d Lr f n / (6 * X))) ≤
      (k.factorial * 6 ^ k) * X ^ k * Real.exp (-(k * (f.lexp * Lsd d Lr f n))) := by
    refine hEx.trans (le_of_eq ?_)
    rw [Real.exp_neg]
    field_simp
  have hB : ‖cexp (w * ((Lr : ℂ) - I * π * d / 2 + Real.log n)) *
      (cexp (w * Lsd d Lr f n) * Eterm d Lr f X w n)‖ ≤ C1 * (n : ℝ) ^ (-f.lowexp) * X ^ k := by
    rw [← mul_assoc, show cexp (w * ((Lr : ℂ) - I * π * d / 2 + Real.log n)) * cexp (w * Lsd d Lr f n) =
      Mn d Lr f w n from rfl, norm_mul, norm_Mn]
    have hexp := exp_kL_le (L0 := L0 d Lr f) (κ := f.lexp) (low := f.lowexp) (wr := w.re)
      (k := k) hL he1 hlx hk
    calc cMn d Lr w * Real.exp (w.re * Real.log n + w.re * Lsd d Lr f n) * ‖Eterm d Lr f X w n‖
        ≤ cMn d Lr w * Real.exp (w.re * Real.log n + w.re * Lsd d Lr f n) *
          (4 * Real.exp (2 * ‖w‖) * Real.exp (-(Yv d Lr f n / (6 * X)))) := by
          exact mul_le_mul_of_nonneg_left (hEb X hX0) hpre
      _ ≤ cMn d Lr w * Real.exp (w.re * Real.log n + w.re * Lsd d Lr f n) *
          (4 * Real.exp (2 * ‖w‖) * ((k.factorial * 6 ^ k) * X ^ k *
            Real.exp (-(k * (f.lexp * Lsd d Lr f n))))) := by gcongr
      _ = cMn d Lr w * (4 * Real.exp (2 * ‖w‖)) * (k.factorial * 6 ^ k) * X ^ k *
          Real.exp (w.re * Real.log n + w.re * Lsd d Lr f n + -(k * (f.lexp * Lsd d Lr f n))) := by
          rw [Real.exp_add (w.re * Real.log n + w.re * Lsd d Lr f n)]; ring
      _ ≤ cMn d Lr w * (4 * Real.exp (2 * ‖w‖)) * (k.factorial * 6 ^ k) * X ^ k *
          Real.exp (|w.re - k * f.lexp| * Λ0 + Real.log n * (-f.lowexp)) := by gcongr
      _ = C1 * (n : ℝ) ^ (-f.lowexp) * X ^ k := by
          rw [Real.rpow_def_of_pos hx0, Real.exp_add]; ring
  calc ‖RayInt f X ((Lr : ℂ) - I * π * d / 2) α d σ n (psiX f X)‖
      ≤ ‖RayInt f X ((Lr : ℂ) - I * π * d / 2) α d σ n (psiX f X) -
          cexp (w * ((Lr : ℂ) - I * π * d / 2 + Real.log n)) *
            (cexp (w * Lsd d Lr f n) * Eterm d Lr f X w n)‖ +
        ‖cexp (w * ((Lr : ℂ) - I * π * d / 2 + Real.log n)) *
            (cexp (w * Lsd d Lr f n) * Eterm d Lr f X w n)‖ := norm_le_norm_sub_add _ _
    _ ≤ |K| * (n : ℝ) ^ (-f.lowexp) + C1 * (n : ℝ) ^ (-f.lowexp) * X ^ k := by
        gcongr
        exact hA.trans (mul_le_mul_of_nonneg_right (le_abs_self K) hp)
    _ ≤ (|K| + C1) * (n : ℝ) ^ (-f.lowexp) * (1 + X ^ k) := by
        nlinarith [mul_nonneg (abs_nonneg K) (mul_nonneg hp hXk), mul_nonneg hC1 hp]

end Selberg.GapTwo
