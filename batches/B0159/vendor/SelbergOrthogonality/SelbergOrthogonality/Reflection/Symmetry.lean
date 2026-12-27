module

public import SelbergOrthogonality.Reflection.Integral

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Topology
open scoped ComplexConjugate

namespace Selberg.Reflection

lemma arg_ne_pi_of_re_pos {w : ℂ} (hw : 0 < w.re) : w.arg ≠ Real.pi := by
  have h := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  intro he
  rw [he, abs_of_pos Real.pi_pos] at h
  linarith [Real.pi_pos]

lemma conj_natCast_cpow (n : ℕ) (w : ℂ) : conj ((n : ℂ) ^ w) = (n : ℂ) ^ (conj w) := by
  rw [Complex.cpow_conj _ _ (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm),
    Complex.conj_natCast]

lemma conj_half_add (w : ℂ) : conj (1 / 2 + w) = 1 / 2 + conj w := by
  apply Complex.ext <;> simp

lemma conj_half_pt (x t : ℝ) : conj (1 / 2 + pt x t) = 1 / 2 + pt x (-t) := by
  rw [conj_half_add, conj_pt]

namespace Chars

variable {ι : Type*} (X : Chars ι)

def barPerm : Equiv.Perm ι := Function.Involutive.toPerm X.bar X.bar_bar

lemma tsum_bar {α : Type*} [AddCommMonoid α] [TopologicalSpace α] (f : ι → α) :
    ∑' ν, f (X.bar ν) = ∑' ν, f ν :=
  X.barPerm.tsum_eq f

lemma conj_val_bar (i : ι) (n : ℕ) : conj (X.val (X.bar i) n) = X.val i n := by
  rw [X.val_bar, Complex.conj_conj]

end Chars

namespace GammaData

variable {ι : Type*} {P : Params} {X : Chars ι} (Γ : GammaData P X)

lemma conj_G_bar (i : ι) {s : ℂ} (hs : 1 / 2 - P.θ ≤ s.re) :
    conj (Γ.G (X.bar i) s) = Γ.G i (conj s) := by
  have := Γ.G_bar (X.bar i) (conj s) (by simpa using hs)
  rw [X.bar_bar, Complex.conj_conj] at this
  rw [this]

lemma conj_G (i : ι) {s : ℂ} (hs : 1 / 2 - P.θ ≤ s.re) :
    conj (Γ.G i s) = Γ.G (X.bar i) (conj s) := by
  rw [Γ.G_bar i (conj s) (by simpa using hs), Complex.conj_conj]

lemma conj_Rb {Dp Dm : ι → ℝ → ℂ} (h : Γ.Ball Dp Dm) (i : ι) (t : ℝ) :
    conj (Γ.Rb Dp Dm i t) = Γ.Rb Dp Dm (X.bar i) (-t) := by
  have hθ := P.θ_pos
  have e1 : conj (Γ.G (X.bar i) (1 / 2 + pt (-P.θ) (-t))) = Γ.G i (1 / 2 + pt (-P.θ) t) := by
    rw [Γ.conj_G_bar i (by simp), conj_half_pt, neg_neg]
  have e2 : conj (Γ.G i (1 / 2 + pt P.θ t)) = Γ.G (X.bar i) (1 / 2 + pt P.θ (-t)) := by
    rw [Γ.conj_G i (by simp; linarith), conj_half_pt]
  have e3 : conj (Dm (X.bar i) (-t)) = Dm i t := by
    have hm := h.sym_m (X.bar i) (-t)
    rw [X.bar_bar, neg_neg] at hm
    exact hm.symm
  have e4 : conj (Dp i t) = Dp (X.bar i) (-t) := (h.sym_p i t).symm
  have e5 : conj (Γ.ω i) = Γ.ω (X.bar i) := (Γ.ω_bar i).symm
  unfold Rb
  rw [map_div₀, map_mul, map_mul, map_mul, ← Complex.exp_conj, ← Complex.exp_conj, e1, e2, e3,
    e4, e5, X.bar_bar, neg_neg]

lemma conj_fb {Dp Dm : ι → ℝ → ℂ} (h : Γ.Ball Dp Dm) (i : ι) (t : ℝ) :
    conj (Γ.fb Dp Dm i t) = Γ.fb Dp Dm (X.bar i) (-t) := by
  have hR := Γ.norm_Rb_le_half h i t
  have hre : 0 < (1 + Γ.Rb Dp Dm i t).re := by
    have := Complex.abs_re_le_norm (Γ.Rb Dp Dm i t)
    have := neg_abs_le (Γ.Rb Dp Dm i t).re
    simp only [Complex.add_re, Complex.one_re]
    linarith
  unfold fb
  rw [← Complex.log_conj _ (arg_ne_pi_of_re_pos hre), map_add, map_one, Γ.conj_Rb h]

end GammaData

namespace Data

variable {ι : Type*} [DecidableEq ι] (A : Data ι)

lemma conj_tCint {Dp Dm : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) (p : Nat.Primes) (ν : ι) (t : ℝ) :
    conj (A.tCint Dp Dm p ν t) = A.tCint Dp Dm p (A.X.bar ν) (-t) := by
  unfold tCint
  have h1 := A.Γ.conj_fb h ν t
  have h2 := A.Γ.conj_fb h (A.X.bar ν) t
  rw [A.X.bar_bar] at h2
  simp only [map_mul, map_sub, map_inv₀, Complex.conj_conj, h1, h2, conj_natCast_cpow, map_neg,
    conj_pt, A.X.conj_val_bar, A.X.bar_bar, Complex.conj_ofReal, map_ofNat]

lemma tC_conj {Dp Dm : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) (p : Nat.Primes) :
    conj (A.tC Dp Dm p) = A.tC Dp Dm p := by
  unfold tC
  rw [map_mul, Complex.conj_ofReal, Complex.conj_tsum]
  congr 1
  simp_rw [← integral_conj, A.conj_tCint h]
  rw [A.X.tsum_bar (fun ν => ∫ t, A.tCint Dp Dm p ν (-t))]
  congr 1
  funext ν
  exact integral_neg_eq_self (fun t => A.tCint Dp Dm p ν t) volume

lemma tr_eq {Dp Dm : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) (p : Nat.Primes) :
    ((A.tr Dp Dm p : ℝ) : ℂ) = A.tC Dp Dm p :=
  Complex.conj_eq_iff_re.mp (A.tC_conj h p)

lemma conj_Uterm (T : Nat.Primes → ℝ) (i : ι) (z : ℂ) (p : Nat.Primes) (k : ℕ) :
    conj (A.Uterm T i z p k) = A.Uterm T (A.X.bar i) (conj z) p k := by
  unfold Uterm
  simp only [map_div₀, map_mul, map_pow, Complex.conj_ofReal, conj_natCast_cpow, map_neg,
    map_add, map_natCast, map_ofNat, map_div₀, map_one, A.X.val_bar]

lemma conj_U (T : Nat.Primes → ℝ) (i : ι) (z : ℂ) :
    conj (A.U T i z) = A.U T (A.X.bar i) (conj z) := by
  unfold U
  rw [Complex.conj_tsum]
  simp_rw [Complex.conj_tsum, A.conj_Uterm]

lemma conj_Lin (i : ι) (z : ℂ) : conj (A.Lin i z) = A.Lin (A.X.bar i) (conj z) := by
  unfold Lin
  rw [Complex.conj_tsum]
  simp only [map_mul, Complex.conj_ofReal, conj_natCast_cpow, map_neg, map_add, map_div₀,
    map_one, map_ofNat, A.X.val_bar]

lemma conj_Iint {Dp Dm : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) (i : ι) {z : ℂ} (hz : A.lo ≤ z.re)
    (ν : ι) (t : ℝ) :
    conj (A.Iint Dp Dm i z ν t) = A.Iint Dp Dm (A.X.bar i) (conj z) (A.X.bar ν) (-t) := by
  unfold Iint
  have h1 := A.Γ.conj_fb h ν t
  have h2 := A.Γ.conj_fb h (A.X.bar ν) t
  rw [A.X.bar_bar] at h2
  have k1 := A.K.H_bar i ν _ (A.half_lt_of_ge (A.re_sub_ge hz t))
  have k2 := A.K.H_bar i ν _ (A.half_lt_of_ge (A.re_add_ge hz t))
  simp only [map_sub, map_add, map_one, conj_pt] at k1 k2
  simp only [map_mul, map_sub, map_inv₀, h1, h2, ← k1, ← k2, A.X.bar_bar, Complex.conj_ofReal,
    map_ofNat]

lemma conj_Int {Dp Dm : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) (i : ι) {z : ℂ} (hz : A.lo ≤ z.re) :
    conj (A.Int Dp Dm i z) = A.Int Dp Dm (A.X.bar i) (conj z) := by
  unfold Int
  rw [Complex.conj_tsum]
  simp_rw [← integral_conj, A.conj_Iint h i hz]
  rw [A.X.tsum_bar (fun ν => ∫ t, A.Iint Dp Dm (A.X.bar i) (conj z) ν (-t))]
  congr 1
  funext ν
  exact integral_neg_eq_self (fun t => A.Iint Dp Dm (A.X.bar i) (conj z) ν t) volume

lemma conj_T {Dp Dm : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) (i : ι) {z : ℂ} (hz : A.lo ≤ z.re) :
    conj (A.T Dp Dm i z) = A.T Dp Dm (A.X.bar i) (conj z) := by
  unfold T
  rw [map_add, map_add, A.conj_U, A.conj_Lin, A.conj_Int h i hz]

end Data

end Selberg.Reflection
