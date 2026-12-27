-- Changed for B0159: F has a continuation with pole order H.mF (it was 0).
module

public import SelbergOrthogonality.TwistPrimitive.MovingAsym
public import SelbergOrthogonality.TwistPrimitive.Data

@[expose] public section

noncomputable section

open Complex Filter Set Finset MeasureTheory
open scoped Topology ENNReal

namespace Selberg.Explicit

lemma step_change (p : ℤ → ℕ) {n₁ n₂ : ℤ} (h : n₁ ≤ n₂) (hp : p n₁ ≠ p n₂) :
    ∃ a, n₁ ≤ a ∧ a < n₂ ∧ p a ≠ p (a + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n₂ = n₁ + k := ⟨(n₂ - n₁).toNat, by omega⟩
  clear h
  induction k with
  | zero => simp at hp
  | succ k ih =>
    have e : n₁ + ((k + 1 : ℕ) : ℤ) = n₁ + k + 1 := by push_cast; ring
    rw [e] at hp
    by_cases hk' : p (n₁ + k) = p (n₁ + k + 1)
    · obtain ⟨a, h1, h2, h3⟩ := ih (fun h' => hp (h'.trans hk'))
      exact ⟨a, h1, by rw [e]; omega, h3⟩
    · exact ⟨n₁ + k, by omega, by rw [e]; omega, hk'⟩

namespace Moving

variable {ι : Type*} {H : Moving ι}

variable (H) in
def rh (y : ι → ℝ) (n : ℤ) : ℂ := ((1 / 2 : ℝ) : ℂ) + (H.γ y n : ℂ) * I

lemma rh_re (y : ι → ℝ) (n : ℤ) : (H.rh y n).re = 1 / 2 := by simp [rh]

lemma rh_im (y : ι → ℝ) (n : ℤ) : (H.rh y n).im = H.γ y n := by simp [rh]

lemma rh_ne_zero (y : ι → ℝ) (n : ℤ) : H.rh y n ≠ 0 := fun h => by
  have := congrArg Complex.re h
  rw [rh_re] at this
  norm_num at this

lemma rh_ne_one (y : ι → ℝ) (n : ℤ) : H.rh y n ≠ 1 := fun h => by
  have := congrArg Complex.re h
  rw [rh_re] at this
  norm_num at this

lemma rh_inj {y : ι → ℝ} (hy : y ∈ cube ι) : Function.Injective (H.rh y) := fun n m h => by
  have := congrArg Complex.im h
  rw [rh_im, rh_im] at this
  exact (H.mono y hy).injective this

section Factor

variable {y : ι → ℝ} {b c : Coeff} {Ab Ac : Archimedean} {mb mc : ℕ} {gb gc : ℂ → ℂ}

variable (H) in
lemma Mz_fin (s : ℂ) : analyticOrderAt H.Mz s ≠ ⊤ := by
  obtain ⟨c, hc⟩ := H.Mz_ne
  have han : AnalyticOnNhd ℂ H.Mz univ := fun z _ => H.Mz_diff.analyticAt z
  have hc' : analyticOrderAt H.Mz c ≠ ⊤ := by
    rw [(H.Mz_diff.analyticAt c).analyticOrderAt_eq_zero.mpr hc]
    exact ENat.zero_ne_top
  exact han.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ c)
    (mem_univ s) hc'

lemma ordF_mov (hy : y ∈ cube ι) (n : ℤ) :
    analyticOrderNatAt (xi H.A H.mF (H.g y)) (H.rh y n) = analyticOrderNatAt H.Mz (H.rh y n) + 1 := by
  have h := H.ord_mov y hy n
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (H.Mz_fin (H.rh y n))
  unfold analyticOrderNatAt
  rw [show ((1 / 2 : ℝ) : ℂ) + (H.γ y n : ℂ) * I = H.rh y n from rfl] at h
  rw [h, ← hk]
  simp

lemma ordF_fix (hy : y ∈ cube ι) {s : ℂ} (hs : ∀ n, s ≠ H.rh y n) :
    analyticOrderNatAt (xi H.A H.mF (H.g y)) s = analyticOrderNatAt H.Mz s := by
  unfold analyticOrderNatAt
  rw [H.ord_fix y hy s hs]

lemma xiF_line (hy : y ∈ cube ι) {s : ℂ} (hs : xi H.A H.mF (H.g y) s = 0) : s.re = 1 / 2 := by
  by_cases hm : ∃ n, s = H.rh y n
  · obtain ⟨n, rfl⟩ := hm
    exact rh_re y n
  · push Not at hm
    have h1 := H.ord_fix y hy s hm
    have h2 := ((xi_differentiable (H.cont y hy)).analyticAt s).analyticOrderAt_ne_zero.2 hs
    rw [h1] at h2
    exact H.Mz_line s ((H.Mz_diff.analyticAt s).analyticOrderAt_ne_zero.1 h2)

lemma bzero_line (hy : y ∈ cube ι) (hb : Continuation b Ab mb gb) (hc : Continuation c Ac mc gc)
    (hbc : H.F y = b * c) (hEb : GlobalEuler b) {z : ℂ} (hz : xi Ab mb gb z = 0) (h0 : z ≠ 0)
    (h1 : z ≠ 1) : z.re = 1 / 2 :=
  xiF_line hy (zero_of_factor (H.cont y hy) hb hc hbc hEb hz h0 h1)

lemma split (hy : y ∈ cube ι) (hb : Continuation b Ab mb gb) (hc : Continuation c Ac mc gc)
    (hbc : H.F y = b * c) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    analyticOrderNatAt (xi Ab mb gb) s + analyticOrderNatAt (xi Ac mc gc) s =
      analyticOrderNatAt (xi H.A H.mF (H.g y)) s :=
  label_add (H.cont y hy) hb hc hbc hs hs1
    (ZeroCount.xi_order_ne_top (H.cont y hy) (H.sel y hy).2.2.1 s)

lemma ordNat_xi_eq (hb : Continuation b Ab mb gb) {ρ : ℂ} (hρ : 0 < ρ.re) :
    analyticOrderNatAt (xi Ab mb gb) ρ = analyticOrderNatAt gb ρ := by
  unfold analyticOrderNatAt
  rw [order_xi_eq hb hρ]

lemma poleSet_im {A : Archimedean} {s : ℂ} (hs : s ∈ poleSet A) :
    |s.im| ≤ ∑ j, |(A.shift j).im| / A.weight j := by
  obtain ⟨j, k, rfl⟩ := hs
  have hw := A.hw j
  have e : (-(A.shift j + (k : ℕ)) / (A.weight j : ℂ)).im = -(A.shift j).im / A.weight j := by
    rw [Complex.div_ofReal_im]
    simp
  rw [e, abs_div, abs_neg, abs_of_pos hw]
  exact Finset.single_le_sum (f := fun j => |(A.shift j).im| / A.weight j)
    (fun i _ => div_nonneg (abs_nonneg _) (A.hw i).le) (Finset.mem_univ j)

lemma win (hy : y ∈ cube ι) (hsm : SmallAt H.F H.γ H.Mz H.degM y)
    (hb : Continuation b Ab mb gb) (hc : Continuation c Ac mc gc)
    (hbc : H.F y = b * c) (hSb : SelbergClass b) (hSc : SelbergClass c) (hb1 : b ≠ 1)
    (hc1 : c ≠ 1) :
    ∃ W₀ : ℝ, ∀ W, W₀ ≤ W → ∃ n, analyticOrderNatAt H.Mz (H.rh y n) <
      analyticOrderNatAt (xi Ab mb gb) (H.rh y n) ∧ |H.γ y n - W ^ 4| ≤ W ^ 2 / 4 := by
  have hrp : ∀ n, 0 < (H.rh y n).re := fun n => by rw [rh_re]; norm_num
  by_cases hd : Ab.degree ≤ H.degM
  · obtain ⟨W₀, hW⟩ := hsm b c Ab Ac mb mc gb gc hSb hSc hb hc hbc hb1 hc1 hd
    refine ⟨W₀, fun W hW' => ?_⟩
    obtain ⟨n, h1, h2⟩ := hW W hW'
    refine ⟨n, ?_, h2⟩
    rw [ordNat_xi_eq hb (hrp n)]
    exact h1
  · push Not at hd
    obtain ⟨C₀, T₁, hMr⟩ := H.Mz_rvm
    obtain ⟨T₀, hT₀⟩ := extra_zero hb hSb.1 hSb.2.2.1 H.Mz_diff H.Mz_ne H.Mz_line hMr hd
    set Bp := ∑ j, |(H.A.shift j).im| / H.A.weight j with hBp
    set T₂ := max T₀ (Bp + 1) with hT₂
    refine ⟨max 1 (2 * |T₂|), fun W hW => ?_⟩
    have hW1 : 1 ≤ W := le_trans (le_max_left _ _) hW
    have hW2 : 2 * |T₂| ≤ W := le_trans (le_max_right _ _) hW
    have hW4 : W ≤ W ^ 4 := by
      have h1 : 1 ≤ W ^ 3 := one_le_pow₀ hW1
      nlinarith
    have hW24 : W ^ 2 ≤ W ^ 4 := by
      have h1 : 1 ≤ W ^ 2 := one_le_pow₀ hW1
      nlinarith
    set t₀ := W ^ 4 - W ^ 2 / 4 with ht₀def
    set U := W ^ 2 / 2 with hUdef
    have ht₀ : T₂ ≤ t₀ := by
      have := le_abs_self T₂
      have := abs_nonneg T₂
      nlinarith
    have hsq : Real.sqrt t₀ ≤ 4 * U := by
      have h1 : t₀ ≤ (2 * W ^ 2) ^ 2 := by
        have : 0 ≤ W ^ 2 := by positivity
        nlinarith
      calc Real.sqrt t₀ ≤ Real.sqrt ((2 * W ^ 2) ^ 2) := Real.sqrt_le_sqrt h1
        _ = 2 * W ^ 2 := Real.sqrt_sq (by positivity)
        _ = 4 * U := by rw [hUdef]; ring
    have hUt : U ≤ t₀ := by
      have : 1 ≤ W ^ 2 := one_le_pow₀ hW1
      nlinarith
    obtain ⟨ρ, hgz, him1, him2, hord⟩ := hT₀ t₀ U (le_trans (le_max_left _ _) ht₀) hsq hUt
    have hBp1 : Bp + 1 ≤ ρ.im := le_trans (le_max_right _ _) (ht₀.trans him1)
    have hρ1 : ρ ≠ 1 := fun h => by
      rw [h] at hBp1
      have : 0 ≤ Bp := Finset.sum_nonneg fun j _ => div_nonneg (abs_nonneg _) (H.A.hw j).le
      simp at hBp1
      linarith
    have hre : 0 < ρ.re := by
      by_contra hneg
      push Not at hneg
      have hg : H.g y ρ = 0 := by
        have h := prod_relation (H.cont y hy) hb hc hbc ρ
        rw [hgz, zero_mul, zero_mul] at h
        have hne : (ρ - 1) ^ (mb + mc) ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hρ1)
        exact (mul_eq_zero.1 h).resolve_right hne
      have hp := zero_mem_poleSet (H.cont y hy) (fun s hs => xiF_line hy hs) hneg hg
      have := poleSet_im hp
      linarith [le_abs_self ρ.im]
    have hox := ordNat_xi_eq hb hre
    by_cases hmov : ∃ n, ρ = H.rh y n
    · obtain ⟨n, rfl⟩ := hmov
      refine ⟨n, by rw [hox]; exact hord, ?_⟩
      rw [rh_im] at him1 him2
      rw [abs_le]
      constructor <;> linarith
    · push Not at hmov
      exfalso
      have hs := split hy hb hc hbc hre hρ1
      rw [ordF_fix hy hmov] at hs
      rw [← hox] at hord
      omega

lemma find_a (hy : y ∈ cube ι) (hsm : SmallAt H.F H.γ H.Mz H.degM y)
    (hb : Continuation b Ab mb gb) (hc : Continuation c Ac mc gc)
    (hbc : H.F y = b * c) (hSb : SelbergClass b) (hSc : SelbergClass c) (hb1 : b ≠ 1)
    (hc1 : c ≠ 1) : ∃ W₀ : ℝ, ∀ W, W₀ ≤ W → ∃ a : ℤ,
      (analyticOrderNatAt (xi Ab mb gb) (H.rh y a) = 0 ↔
        analyticOrderNatAt (xi Ab mb gb) (H.rh y (a + 1)) ≠ 0) ∧
      |H.γ y a - W ^ 4| ≤ W ^ 2 / 4 := by
  have hcb : H.F y = c * b := by rw [hbc, mul_comm]
  obtain ⟨W₁, h1⟩ := win hy hsm hb hc hbc hSb hSc hb1 hc1
  obtain ⟨W₂, h2⟩ := win hy hsm hc hb hcb hSc hSb hc1 hb1
  refine ⟨max W₁ W₂, fun W hW => ?_⟩
  obtain ⟨n₁, hz₁, hn₁⟩ := h1 W ((le_max_left _ _).trans hW)
  obtain ⟨n₂, hz₂, hn₂⟩ := h2 W ((le_max_right _ _).trans hW)
  have l₂ : analyticOrderNatAt (xi Ab mb gb) (H.rh y n₂) = 0 := by
    have hs := split hy hb hc hbc (s := H.rh y n₂) (by rw [rh_re]; norm_num) (rh_ne_one y n₂)
    rw [ordF_mov hy n₂] at hs
    omega
  set p : ℤ → ℕ := fun n => if analyticOrderNatAt (xi Ab mb gb) (H.rh y n) = 0 then 0 else 1
    with hpdef
  have hp1 : p n₁ = 1 := by
    simp only [hpdef]
    split_ifs with h
    · omega
    · rfl
  have hp2 : p n₂ = 0 := by simp only [hpdef, l₂, ↓reduceIte]
  have hmono := (H.mono y hy).monotone
  have key : ∀ u v : ℤ, u ≤ v → p u ≠ p v → |H.γ y u - W ^ 4| ≤ W ^ 2 / 4 →
      |H.γ y v - W ^ 4| ≤ W ^ 2 / 4 → ∃ a : ℤ,
        (analyticOrderNatAt (xi Ab mb gb) (H.rh y a) = 0 ↔
          analyticOrderNatAt (xi Ab mb gb) (H.rh y (a + 1)) ≠ 0) ∧
        |H.γ y a - W ^ 4| ≤ W ^ 2 / 4 := by
    intro u v huv hp hu hv
    obtain ⟨a, ha1, ha2, ha3⟩ := step_change p huv hp
    refine ⟨a, ?_, ?_⟩
    · simp only [hpdef] at ha3
      by_cases h₁ : analyticOrderNatAt (xi Ab mb gb) (H.rh y a) = 0 <;>
        by_cases h₂ : analyticOrderNatAt (xi Ab mb gb) (H.rh y (a + 1)) = 0 <;>
          simp [h₁, h₂] at ha3 ⊢
    · have g1 := hmono ha1
      have g2 := hmono ha2.le
      rw [abs_le] at hu hv ⊢
      constructor <;> linarith [hu.1, hv.2]
  rcases le_total n₁ n₂ with h | h
  · exact key n₁ n₂ h (by rw [hp1, hp2]; norm_num) hn₁ hn₂
  · exact key n₂ n₁ h (by rw [hp1, hp2]; norm_num) hn₂ hn₁

variable (H) in
open Classical in
def lz (y : ι → ℝ) (o : ℂ → ℕ) (z : ℂ) : ℕ := if (∃ n, z = H.rh y n) ∧ o z ≠ 0 then 1 else 0

variable (H) in
def qz (y : ι → ℝ) (o : ℂ → ℕ) (z : ℂ) : ℕ := o z - H.lz y o z

variable (H) in
def qT (y : ι → ℝ) (o : ℂ → ℕ) (T : ℕ) : H.ZT T → ℕ := fun ρ => H.qz y o ρ.1

lemma lz_le (o : ℂ → ℕ) (z : ℂ) : H.lz y o z ≤ o z := by
  unfold lz
  split_ifs with h
  · have := h.2
    omega
  · omega

lemma o_eq (o : ℂ → ℕ) (z : ℂ) : o z = H.qz y o z + H.lz y o z := by
  unfold qz
  have := lz_le (H := H) (y := y) o z
  omega

lemma q_le (hy : y ∈ cube ι) (hb : Continuation b Ab mb gb) (hc : Continuation c Ac mc gc)
    (hbc : H.F y = b * c) {z : ℂ} (hz : 0 < z.re) (hz1 : z ≠ 1) :
    H.qz y (analyticOrderNatAt (xi Ab mb gb)) z ≤ analyticOrderNatAt H.Mz z := by
  have hs := split hy hb hc hbc hz hz1
  unfold qz lz
  by_cases hm : ∃ n, z = H.rh y n
  · obtain ⟨n, rfl⟩ := hm
    rw [ordF_mov hy n] at hs
    split_ifs with h
    · have := h.2
      omega
    · have : analyticOrderNatAt (xi Ab mb gb) (H.rh y n) = 0 := by
        by_contra h'
        exact h ⟨⟨n, rfl⟩, h'⟩
      omega
  · push Not at hm
    rw [ordF_fix hy hm] at hs
    split_ifs <;> omega

lemma q_zero (hy : y ∈ cube ι) (hb : Continuation b Ab mb gb) (hc : Continuation c Ac mc gc)
    (hbc : H.F y = b * c) (hEb : GlobalEuler b) {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1)
    (hq : H.qz y (analyticOrderNatAt (xi Ab mb gb)) z ≠ 0) : H.Mz z = 0 := by
  have ho : analyticOrderNatAt (xi Ab mb gb) z ≠ 0 := by
    unfold qz at hq
    omega
  have hz := apply_eq_zero_of_analyticOrderNatAt_ne_zero ho
  have hre := bzero_line hy hb hc hbc hEb hz h0 h1
  have hs := split hy hb hc hbc (s := z) (by rw [hre]; norm_num) h1
  have hM : analyticOrderNatAt H.Mz z ≠ 0 := by
    unfold qz lz at hq
    by_cases hm : ∃ n, z = H.rh y n
    · obtain ⟨n, rfl⟩ := hm
      rw [ordF_mov hy n] at hs
      split_ifs at hq with h
      · omega
      · exact absurd ⟨⟨n, rfl⟩, ho⟩ h
    · push Not at hm
      rw [ordF_fix hy hm] at hs
      split_ifs at hq <;> omega
  exact apply_eq_zero_of_analyticOrderNatAt_ne_zero hM

end Factor

variable (H) in
def Kt : ℝ := 16 * Lam 4 * ((3 * H.C + |H.c₀|) / Real.pi) ^ 2

def S₀ : ℝ := ∑' n : ℤ, 1 / (n : ℝ) ^ 2

lemma tail_gen {y : ι → ℝ} (hy : y ∈ cube ι) {T : ℕ} (hT : (16 : ℝ) ≤ T) (w : ℤ → ℝ)
    (hw : ∀ n, |w n| ≤ 1) {x : ℝ} (hx : x ∈ Icc (T : ℝ) (2 * T)) {a : ℝ}
    (hs : HasSum (fun n => w n * famR T (H.γ y n - x)) a) :
    |a - ∑ n ∈ H.IT T, w n * famR T (H.γ y n - x)| ≤ H.Kt * S₀ * (1 - 1 / 500) ^ (2 * T) := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hTpos : 0 < T := by exact_mod_cast hT0
  have hC := H.C_pos
  have hpi := Real.pi_pos
  have hLam := Lam_nonneg 4
  set β : ℝ := 1 - 1 / 500 with hβ
  have hβ0 : 0 ≤ β ^ (2 * T) := by rw [hβ]; positivity
  set r : ℤ → ℝ := fun n => w n * famR T (H.γ y n - x) with hr
  set r' : ℤ → ℝ := fun n => if n ∈ H.IT T then 0 else r n with hr'
  have hs' : HasSum r' (a - ∑ n ∈ H.IT T, r n) := by
    have h1 : HasSum (fun n => if n ∈ H.IT T then r n else 0) (∑ n ∈ H.IT T, r n) := by
      have h : HasSum (fun n : ℤ => if n ∈ H.IT T then r n else 0)
          (∑ n ∈ H.IT T, if n ∈ H.IT T then r n else 0) :=
        hasSum_sum_of_ne_finset_zero (fun n hn => by simp [hn])
      convert h using 1
      exact sum_congr rfl fun n hn => by simp [hn]
    convert hs.sub h1 using 1
    funext n
    simp only [hr']
    split_ifs <;> simp
  set g : ℤ → ℝ := fun n => H.Kt * β ^ (2 * T) * (1 / (n : ℝ) ^ 2) with hg
  have hgs : HasSum g (H.Kt * S₀ * β ^ (2 * T)) := by
    have := ((Real.summable_one_div_int_pow (p := 2)).2 (by norm_num)).hasSum.mul_left
      (H.Kt * β ^ (2 * T))
    convert this using 1
    unfold S₀; ring
  have hKt : 0 ≤ H.Kt := by unfold Kt; positivity
  have hbd : ∀ n, |r' n| ≤ g n := by
    intro n
    simp only [hr', hg]
    split_ifs with hn
    · simp only [abs_zero]; positivity
    · have h4 : 4 * (T : ℝ) < |H.γ y n| := by
        by_contra h
        exact hn (H.mem_IT hy (not_lt.1 h))
      have hn0 : n ≠ 0 := fun h => hn (by rw [h]; unfold IT; simp)
      have hγ1 : 1 ≤ |H.γ y n| := by linarith
      have hsq := H.gamma_sq_ge hy hγ1
      have hxa : |x| ≤ 2 * T := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
      have ht1 : |H.γ y n| / 2 ≤ |H.γ y n - x| := by
        have := abs_sub_abs_le_abs_sub (H.γ y n) x
        linarith
      have ht2 : (T : ℝ) ≤ |H.γ y n - x| := by linarith
      have hsm := famR_small hTpos ht2 4
      have hf0 : 0 ≤ |famR T (H.γ y n - x)| := abs_nonneg _
      have h5 : (|H.γ y n| / 2) ^ 4 * |famR T (H.γ y n - x)| ≤ Lam 4 * β ^ (2 * T) :=
        le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht1 4) hf0) hsm
      have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ |(n : ℝ)| := by
          have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn0
          exact_mod_cast this
        nlinarith [sq_abs (n : ℝ)]
      have h6 : (n : ℝ) ^ 2 * Real.pi ^ 2 ≤ (3 * H.C + |H.c₀|) ^ 2 * (H.γ y n ^ 2) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hsq 2
        rw [mul_pow, mul_pow, sq_abs] at this
        exact this
      have h7 : (n : ℝ) ^ 2 ≤ ((3 * H.C + |H.c₀|) / Real.pi) ^ 2 * (|H.γ y n| ^ 4) := by
        rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have : |H.γ y n| ^ 4 = (H.γ y n ^ 2) ^ 2 := by rw [← sq_abs (H.γ y n)]; ring
        rw [this]
        linarith
      have h8 : |famR T (H.γ y n - x)| * (n : ℝ) ^ 2 ≤ H.Kt * β ^ (2 * T) := by
        calc |famR T (H.γ y n - x)| * (n : ℝ) ^ 2 ≤
            |famR T (H.γ y n - x)| * (((3 * H.C + |H.c₀|) / Real.pi) ^ 2 * (|H.γ y n| ^ 4)) :=
              mul_le_mul_of_nonneg_left h7 hf0
          _ = 16 * ((3 * H.C + |H.c₀|) / Real.pi) ^ 2 *
                ((|H.γ y n| / 2) ^ 4 * |famR T (H.γ y n - x)|) := by ring
          _ ≤ 16 * ((3 * H.C + |H.c₀|) / Real.pi) ^ 2 * (Lam 4 * β ^ (2 * T)) := by gcongr
          _ = H.Kt * β ^ (2 * T) := by unfold Kt; ring
      calc |r n| = |w n| * |famR T (H.γ y n - x)| := by simp only [hr]; rw [abs_mul]
        _ ≤ 1 * |famR T (H.γ y n - x)| := mul_le_mul_of_nonneg_right (hw n) hf0
        _ = |famR T (H.γ y n - x)| * (n : ℝ) ^ 2 * (1 / (n : ℝ) ^ 2) := by
            field_simp
        _ ≤ H.Kt * β ^ (2 * T) * (1 / (n : ℝ) ^ 2) := by gcongr
  have u1 := hasSum_le (fun n => (abs_le.1 (hbd n)).2) hs' hgs
  have u2 := hasSum_le (fun n => neg_le.1 (abs_le.1 (hbd n)).1) hs'.neg hgs
  rw [abs_le]
  constructor <;> linarith

variable (H) in
def SM : ℝ := ∑' ρ : {ρ : ℂ // H.Mz ρ = 0}, (analyticOrderNatAt H.Mz ρ.1 : ℝ) / (1 + |ρ.1.im|) ^ 2

variable (H) in
def KM : ℝ := 64 * Lam 4 * H.SM

lemma KM_nonneg : 0 ≤ H.KM := by
  unfold KM SM
  have := Lam_nonneg 4
  have : 0 ≤ ∑' ρ : {ρ : ℂ // H.Mz ρ = 0}, (analyticOrderNatAt H.Mz ρ.1 : ℝ) / (1 + |ρ.1.im|) ^ 2 :=
    tsum_nonneg fun ρ => by positivity
  positivity

lemma famR_bound {T : ℕ} (hT : 0 < T) (x t : ℝ) :
    (1 + |t|) ^ 2 * |famR T (t - x)| ≤ 2 * (1 + |x|) ^ 2 * (Lam 0 + Lam 2) := by
  have h0 := famR_decay hT 0 (t - x)
  have h2 := famR_decay hT 2 (t - x)
  simp only [pow_zero, one_mul] at h0
  have ht : 1 + |t| ≤ (1 + |x|) * (1 + |t - x|) := by
    have := abs_sub_abs_le_abs_sub t x
    nlinarith [abs_nonneg x, abs_nonneg (t - x), mul_nonneg (abs_nonneg x) (abs_nonneg (t - x))]
  have hsq : (1 + |t - x|) ^ 2 ≤ 2 * (1 + |t - x| ^ 2) := by nlinarith [sq_nonneg (|t - x| - 1)]
  have hf : 0 ≤ |famR T (t - x)| := abs_nonneg _
  calc (1 + |t|) ^ 2 * |famR T (t - x)| ≤ ((1 + |x|) * (1 + |t - x|)) ^ 2 * |famR T (t - x)| := by
        gcongr
    _ = (1 + |x|) ^ 2 * ((1 + |t - x|) ^ 2 * |famR T (t - x)|) := by ring
    _ ≤ (1 + |x|) ^ 2 * (2 * (1 + |t - x| ^ 2) * |famR T (t - x)|) := by gcongr
    _ = (1 + |x|) ^ 2 * (2 * (|famR T (t - x)| + |t - x| ^ 2 * |famR T (t - x)|)) := by ring
    _ ≤ (1 + |x|) ^ 2 * (2 * (Lam 0 + Lam 2)) := by gcongr
    _ = _ := by ring

lemma Mz_summable {T : ℕ} (hT : 0 < T) (x : ℝ) (w : ℂ → ℝ)
    (hw0 : ∀ z, w z ≠ 0 → H.Mz z = 0) (hw : ∀ z, |w z| ≤ analyticOrderNatAt H.Mz z) :
    Summable fun z => w z * famR T (z.im - x) := by
  set c := 2 * (1 + |x|) ^ 2 * (Lam 0 + Lam 2) with hc
  have hsub := H.Mz_summ.mul_left c
  have h2 : Summable fun ρ : {ρ : ℂ // H.Mz ρ = 0} => w ρ.1 * famR T (ρ.1.im - x) := by
    refine Summable.of_norm_bounded hsub fun ρ => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hf := famR_bound hT x ρ.1.im
    have hpos : 0 < (1 + |ρ.1.im|) ^ 2 := by positivity
    have hf0 := abs_nonneg (famR T (ρ.1.im - x))
    have hO : (0 : ℝ) ≤ analyticOrderNatAt H.Mz ρ.1 := Nat.cast_nonneg _
    calc |w ρ.1| * |famR T (ρ.1.im - x)| ≤
        (analyticOrderNatAt H.Mz ρ.1 : ℝ) * |famR T (ρ.1.im - x)| :=
          mul_le_mul_of_nonneg_right (hw _) hf0
      _ = (analyticOrderNatAt H.Mz ρ.1 : ℝ) * ((1 + |ρ.1.im|) ^ 2 * |famR T (ρ.1.im - x)|) /
          (1 + |ρ.1.im|) ^ 2 := by rw [mul_div_assoc, mul_div_cancel_left₀ _ hpos.ne']
      _ ≤ (analyticOrderNatAt H.Mz ρ.1 : ℝ) * c / (1 + |ρ.1.im|) ^ 2 := by gcongr
      _ = c * ((analyticOrderNatAt H.Mz ρ.1 : ℝ) / (1 + |ρ.1.im|) ^ 2) := by ring
  exact (Subtype.val_injective.summable_iff (f := fun z => w z * famR T (z.im - x)) fun z hz => by
    have : w z = 0 := by
      by_contra h
      exact hz ⟨⟨z, hw0 z h⟩, rfl⟩
    simp [this]).1 h2

lemma Mz_tail {T : ℕ} (hT : (16 : ℝ) ≤ T) {x : ℝ} (hx : x ∈ Icc (T : ℝ) (2 * T)) (w : ℂ → ℝ)
    (hw0 : ∀ z, w z ≠ 0 → H.Mz z = 0) (hw : ∀ z, |w z| ≤ analyticOrderNatAt H.Mz z) {a : ℝ}
    (hs : HasSum (fun z => w z * famR T (z.im - x)) a) :
    |a - ∑ ρ ∈ H.ZT T, w ρ * famR T (ρ.im - x)| ≤ H.KM * (1 - 1 / 500) ^ (2 * T) := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hTpos : 0 < T := by exact_mod_cast hT0
  have hLam := Lam_nonneg 4
  set β : ℝ := 1 - 1 / 500 with hβ
  have hβ0 : 0 ≤ β ^ (2 * T) := by rw [hβ]; positivity
  set r : ℂ → ℝ := fun z => w z * famR T (z.im - x) with hr
  set r' : ℂ → ℝ := fun z => if z ∈ H.ZT T then 0 else r z with hr'
  have hs' : HasSum r' (a - ∑ z ∈ H.ZT T, r z) := by
    have h1 : HasSum (fun z => if z ∈ H.ZT T then r z else 0) (∑ z ∈ H.ZT T, r z) := by
      have h : HasSum (fun z : ℂ => if z ∈ H.ZT T then r z else 0)
          (∑ z ∈ H.ZT T, if z ∈ H.ZT T then r z else 0) :=
        hasSum_sum_of_ne_finset_zero (fun z hz => by simp [hz])
      convert h using 1
      exact sum_congr rfl fun z hz => by simp [hz]
    convert hs.sub h1 using 1
    funext z
    simp only [hr']
    split_ifs <;> simp
  set g : ℂ → ℝ := fun z => if H.Mz z = 0 then
    64 * Lam 4 * β ^ (2 * T) * ((analyticOrderNatAt H.Mz z : ℝ) / (1 + |z.im|) ^ 2) else 0 with hg
  have hgs : HasSum g (H.KM * β ^ (2 * T)) := by
    have h1 := H.Mz_summ.hasSum.mul_left (64 * Lam 4 * β ^ (2 * T))
    have e : (g ∘ Subtype.val : {ρ : ℂ // H.Mz ρ = 0} → ℝ) = fun ρ =>
        64 * Lam 4 * β ^ (2 * T) * ((analyticOrderNatAt H.Mz ρ.1 : ℝ) / (1 + |ρ.1.im|) ^ 2) := by
      funext ρ
      simp only [Function.comp, hg, ρ.2, ↓reduceIte]
    rw [← e] at h1
    have h2 := (Subtype.val_injective.hasSum_iff (f := g) fun z hz => by
      have : H.Mz z ≠ 0 := fun h => hz ⟨⟨z, h⟩, rfl⟩
      simp only [hg, this, ↓reduceIte]).1 h1
    convert h2 using 1
    unfold KM SM
    ring
  have hg0 : ∀ z, 0 ≤ g z := fun z => by
    simp only [hg]
    split_ifs <;> positivity
  have hbd : ∀ z, |r' z| ≤ g z := by
    intro z
    simp only [hr']
    split_ifs with hz
    · simp only [abs_zero]; exact hg0 z
    · by_cases hw' : w z = 0
      · simp only [hr, hw', zero_mul, abs_zero]; exact hg0 z
      · have hM := hw0 z hw'
        have him : 4 * (T : ℝ) < |z.im| := by
          by_contra h
          push Not at h
          apply hz
          simp only [ZT, Set.Finite.mem_toFinset, mem_ofPred_eq]
          refine ⟨hM, ?_, ?_⟩
          · linarith [neg_abs_le z.im]
          · linarith [le_abs_self z.im]
        simp only [hg, hM, ↓reduceIte, hr]
        have hxa : |x| ≤ 2 * T := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
        have ht1 : |z.im| / 2 ≤ |z.im - x| := by
          have := abs_sub_abs_le_abs_sub z.im x
          linarith
        have ht2 : (T : ℝ) ≤ |z.im - x| := by linarith
        have hsm := famR_small hTpos ht2 4
        have hf0 := abs_nonneg (famR T (z.im - x))
        have hpos : 0 < (1 + |z.im|) ^ 2 := by positivity
        have hI1 : 1 ≤ |z.im| := by linarith
        have k1 : (1 + |z.im|) ^ 2 ≤ 64 * |z.im - x| ^ 4 := by
          have a1 : (1 + |z.im|) ^ 2 ≤ 4 * |z.im| ^ 4 := by
            have : |z.im| ^ 2 ≤ |z.im| ^ 4 := pow_le_pow_right₀ hI1 (by norm_num)
            nlinarith
          have a2 : |z.im| ^ 4 ≤ 16 * |z.im - x| ^ 4 := by
            have := pow_le_pow_left₀ (by positivity) ht1 4
            have e : (|z.im| / 2) ^ 4 = |z.im| ^ 4 / 16 := by ring
            rw [e] at this
            linarith
          linarith
        have k2 : (1 + |z.im|) ^ 2 * |famR T (z.im - x)| ≤ 64 * Lam 4 * β ^ (2 * T) := by
          calc (1 + |z.im|) ^ 2 * |famR T (z.im - x)| ≤ 64 * |z.im - x| ^ 4 * |famR T (z.im - x)| :=
                mul_le_mul_of_nonneg_right k1 hf0
            _ = 64 * (|z.im - x| ^ 4 * |famR T (z.im - x)|) := by ring
            _ ≤ 64 * (Lam 4 * β ^ (2 * T)) := by gcongr
            _ = _ := by ring
        rw [abs_mul]
        calc |w z| * |famR T (z.im - x)| ≤ (analyticOrderNatAt H.Mz z : ℝ) * |famR T (z.im - x)| :=
              mul_le_mul_of_nonneg_right (hw z) hf0
          _ = (analyticOrderNatAt H.Mz z : ℝ) * ((1 + |z.im|) ^ 2 * |famR T (z.im - x)|) /
              (1 + |z.im|) ^ 2 := by rw [mul_div_assoc, mul_div_cancel_left₀ _ hpos.ne']
          _ ≤ (analyticOrderNatAt H.Mz z : ℝ) * (64 * Lam 4 * β ^ (2 * T)) / (1 + |z.im|) ^ 2 := by
              gcongr
          _ = _ := by ring
  have u1 := hasSum_le (fun z => (abs_le.1 (hbd z)).2) hs' hgs
  have u2 := hasSum_le (fun z => neg_le.1 (abs_le.1 (hbd z)).1) hs'.neg hgs
  rw [abs_le]
  constructor <;> linarith

lemma ev_tail : ∀ᶠ T : ℕ in atTop, (H.Kt * S₀ + H.KM) * (1 - 1 / 500 : ℝ) ^ (2 * T) ≤ τT T := by
  set β : ℝ := 1 - 1 / 500
  set q : ℝ := 1 - 1 / 1000
  have hq : 0 < q := by norm_num [q]
  have hr0 : 0 ≤ β / q := by norm_num [β, q]
  have hr1 : β / q < 1 := by norm_num [β, q]
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (H.Kt * S₀ + H.KM)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds one_pos)] with T hT
  have e : β ^ (2 * T) = (β / q) ^ (2 * T) * q ^ (2 * T) := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hq.ne')]
  have h2 : (β / q) ^ (2 * T) ≤ (β / q) ^ T := pow_le_pow_of_le_one hr0 hr1.le (by omega)
  have hS : 0 ≤ S₀ := tsum_nonneg fun n => by positivity
  have hKt : 0 ≤ H.Kt := by
    unfold Kt; have := Lam_nonneg 4; have := H.C_pos; positivity
  have hKM := H.KM_nonneg
  have hq2 : 0 ≤ q ^ (2 * T) := by positivity
  show (H.Kt * S₀ + H.KM) * β ^ (2 * T) ≤ q ^ (2 * T)
  rw [e]
  calc (H.Kt * S₀ + H.KM) * ((β / q) ^ (2 * T) * q ^ (2 * T)) =
      ((H.Kt * S₀ + H.KM) * (β / q) ^ (2 * T)) * q ^ (2 * T) := by ring
    _ ≤ ((H.Kt * S₀ + H.KM) * (β / q) ^ T) * q ^ (2 * T) := by gcongr
    _ ≤ 1 * q ^ (2 * T) := by gcongr
    _ = q ^ (2 * T) := one_mul _

section Main

variable {y : ι → ℝ} {b c : Coeff} {Ab Ac : Archimedean} {mb mc : ℕ} {gb gc : ℂ → ℂ}

lemma tail_bound (hy : y ∈ cube ι) (hb : Continuation b Ab mb gb) (hc : Continuation c Ac mc gc)
    (hbc : H.F y = b * c) (hEb : GlobalEuler b) {T : ℕ} (hT : (16 : ℝ) ≤ T)
    (hτ : (H.Kt * S₀ + H.KM) * (1 - 1 / 500 : ℝ) ^ (2 * T) ≤ τT T) {x : ℝ}
    (hx : x ∈ Icc (T : ℝ) (2 * T)) :
    |H.V T ((H.IT T).filter fun n => analyticOrderNatAt (xi Ab mb gb) (H.rh y n) ≠ 0) y x -
      H.Bq (Ab.normal, mb, analyticOrderNatAt (xi Ab mb gb) 0,
        analyticOrderNatAt (xi Ab mb gb) 1) T (H.qT y (analyticOrderNatAt (xi Ab mb gb)) T) x| ≤
      τT T := by
  classical
  have hT0 : (0 : ℝ) < T := by linarith
  have hTpos : 0 < T := by exact_mod_cast hT0
  have hm := moment_all hb hEb hTpos x
  set o := analyticOrderNatAt (xi Ab mb gb) with ho
  have hline : ∀ z, z ≠ 0 → z ≠ 1 → o z ≠ 0 →
      z = ((1 / 2 : ℝ) : ℂ) + (z.im : ℂ) * I := fun z h0 h1 hz => by
    have hre := bzero_line hy hb hc hbc hEb (apply_eq_zero_of_analyticOrderNatAt_ne_zero hz) h0 h1
    apply Complex.ext <;> simp [hre]
  set w₁ : ℂ → ℝ := fun z => if z = 0 ∨ z = 1 then 0 else (H.lz y o z : ℝ) with hw₁
  set w₂ : ℂ → ℝ := fun z => if z = 0 ∨ z = 1 then 0 else (H.qz y o z : ℝ) with hw₂
  have hF : HasSum (fun z => w₁ z * famR T (z.im - x) + w₂ z * famR T (z.im - x))
      (momentB (Ab.normal, mb, o 0, o 1) T x).re := by
    have := Complex.hasSum_re hm
    convert this using 1
    funext z
    simp only [hw₁, hw₂]
    by_cases hz : z = 0 ∨ z = 1
    · rcases hz with rfl | rfl <;> simp
    · simp only [hz, ↓reduceIte]
      have hsplit := o_eq (H := H) (y := y) o z
      by_cases hoz : o z = 0
      · have hl : H.lz y o z = 0 := by have := lz_le (H := H) (y := y) o z; omega
        have hq : H.qz y o z = 0 := by omega
        simp [hl, hq, hoz]
      · push Not at hz
        have e := hline z hz.1 hz.2 hoz
        have hL : lap (modH T x) z = (famR T (z.im - x) : ℂ) := by
          have := lap_modH_line hTpos x z.im
          rwa [← e] at this
        rw [hL, Complex.mul_re, Complex.natCast_re, Complex.ofReal_re, Complex.natCast_im,
          Complex.ofReal_im, zero_mul, sub_zero, hsplit]
        push_cast
        ring
  have hw0 : ∀ z, w₂ z ≠ 0 → H.Mz z = 0 := fun z hz => by
    simp only [hw₂] at hz
    split_ifs at hz with h
    · exact absurd rfl hz
    · push Not at h
      exact q_zero hy hb hc hbc hEb h.1 h.2 (by exact_mod_cast hz)
  have hw : ∀ z, |w₂ z| ≤ analyticOrderNatAt H.Mz z := fun z => by
    simp only [hw₂]
    split_ifs with h
    · simp
    · push Not at h
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      by_cases hq : H.qz y o z = 0
      · simp [hq]
      · have hM := q_zero hy hb hc hbc hEb h.1 h.2 hq
        have hre := H.Mz_line z hM
        exact_mod_cast q_le hy hb hc hbc (by rw [hre]; norm_num) h.2
  have hS2 := H.Mz_summable hTpos x w₂ hw0 hw
  have hS1 : HasSum (fun z => w₁ z * famR T (z.im - x))
      ((momentB (Ab.normal, mb, o 0, o 1) T x).re - ∑' z, w₂ z * famR T (z.im - x)) := by
    have := hF.sub hS2.hasSum
    convert this using 1
    funext z
    ring
  have hsupp : ∀ z ∉ Set.range (H.rh y), w₁ z * famR T (z.im - x) = 0 := fun z hz => by
    have : w₁ z = 0 := by
      simp only [hw₁]
      split_ifs with h
      · rfl
      · unfold lz
        split_ifs with h'
        · obtain ⟨⟨n, rfl⟩, -⟩ := h'
          exact absurd ⟨n, rfl⟩ hz
        · simp
    rw [this, zero_mul]
  have hZ := ((rh_inj hy).hasSum_iff hsupp).2 hS1
  have hZ' : HasSum (fun n => (if o (H.rh y n) ≠ 0 then (1 : ℝ) else 0) * famR T (H.γ y n - x))
      ((momentB (Ab.normal, mb, o 0, o 1) T x).re - ∑' z, w₂ z * famR T (z.im - x)) := by
    convert hZ using 1
    funext n
    have h0 := rh_ne_zero (H := H) y n
    have h1 := rh_ne_one (H := H) y n
    have hex : ∃ n', H.rh y n = H.rh y n' := ⟨n, rfl⟩
    simp only [Function.comp, hw₁, h0, h1, or_self, ↓reduceIte, rh_im]
    congr 1
    unfold lz
    by_cases h : o (H.rh y n) = 0
    · simp [h]
    · simp [h, hex]
  have ht := H.tail_gen hy hT _ (fun n => by split_ifs <;> simp) hx hZ'
  have hM2 := H.Mz_tail hT hx w₂ hw0 hw hS2.hasSum
  have hFx : H.Fx T (H.qT y o T) x = ∑ ρ ∈ H.ZT T, w₂ ρ * famR T (ρ.im - x) := by
    unfold Fx qT
    rw [← Finset.sum_coe_sort (H.ZT T)]
    refine sum_congr rfl fun ρ _ => ?_
    have hM : H.Mz ρ.1 = 0 := by
      have := ρ.2
      simp only [ZT, Set.Finite.mem_toFinset, mem_ofPred_eq] at this
      exact this.1
    have hre := H.Mz_line _ hM
    have h0 : ρ.1 ≠ 0 := fun h => by rw [h] at hre; norm_num at hre
    have h1 : ρ.1 ≠ 1 := fun h => by rw [h] at hre; norm_num at hre
    simp only [hw₂, h0, h1, or_self, ↓reduceIte]
  have hV : H.V T ((H.IT T).filter fun n => o (H.rh y n) ≠ 0) y x =
      ∑ n ∈ H.IT T, (if o (H.rh y n) ≠ 0 then (1 : ℝ) else 0) * famR T (H.γ y n - x) := by
    unfold V
    refine sum_congr rfl fun n hn => ?_
    simp only [Finset.mem_filter, hn, true_and]
  unfold Bq
  rw [hV, hFx]
  have e : (H.Kt * S₀ + H.KM) * (1 - 1 / 500 : ℝ) ^ (2 * T) =
      H.Kt * S₀ * (1 - 1 / 500 : ℝ) ^ (2 * T) + H.KM * (1 - 1 / 500 : ℝ) ^ (2 * T) := by ring
  have h1 := abs_le.1 ht
  have h2 := abs_le.1 hM2
  rw [abs_le]
  constructor <;> linarith

lemma ev_mem (hy : y ∈ cube ι) (hsm : SmallAt H.F H.γ H.Mz H.degM y)
    (hb : Continuation b Ab mb gb) (hc : Continuation c Ac mc gc)
    (hbc : H.F y = b * c) (hSb : SelbergClass b) (hSc : SelbergClass c) (hb1 : b ≠ 1)
    (hc1 : c ≠ 1) : ∀ᶠ T : ℕ in atTop, y ∈ H.U (Ab.normal, mb,
      analyticOrderNatAt (xi Ab mb gb) 0, analyticOrderNatAt (xi Ab mb gb) 1) T := by
  have hEb : GlobalEuler b := hSb.2.2.1
  obtain ⟨W₀, hW₀⟩ := find_a hy hsm hb hc hbc hSb hSc hb1 hc1
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  filter_upwards [H.eventually_good, ev_T_ge (max W₀ 1 ^ 4), ev_tail (H := H),
    ev_small 6 hhalf 9 1 one_pos] with T hg hTW htail hsp
  have hT := hg.T_ge
  have hT0 : (0 : ℝ) < T := by linarith
  have hTpos : 0 < T := by exact_mod_cast hT0
  have hL := log_ge_of hT
  have hm := H.m_pos
  set sT := Real.sqrt T with hsTdef
  have hs0 : 0 ≤ sT := Real.sqrt_nonneg _
  have hs2 : sT ^ 2 = T := Real.sq_sqrt hT0.le
  have hs4 : 4 ≤ sT := by
    rw [hsTdef, show (4 : ℝ) = Real.sqrt (4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hMT := MT_le hT
  have hfit : (6 * Real.log T ^ 2 + 3) * sT ≤ T := by
    have e : (T : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / sT := by
      rw [Real.rpow_neg hT0.le, hsTdef, Real.sqrt_eq_rpow, inv_eq_one_div]
    rw [e] at hsp
    have h1 : 9 * Real.log T ^ 6 < sT := by
      have := hsp
      rw [mul_one_div, div_lt_one (by linarith)] at this
      exact this
    have h2 : 6 * Real.log T ^ 2 + 3 ≤ 9 * Real.log T ^ 6 := by
      have : Real.log T ^ 2 ≤ Real.log T ^ 6 := pow_le_pow_right₀ hL (by norm_num)
      have : 1 ≤ Real.log T ^ 6 := one_le_pow₀ hL
      linarith
    nlinarith
  set W₁ := max W₀ 1 with hW₁
  have hW₁1 : 1 ≤ W₁ := le_max_right _ _
  set Z : Fin (MT T) → ℝ := fun k => T + (2 + 3 * (k : ℕ)) * sT with hZdef
  have hZ : ∀ k : Fin (MT T), T + 2 * sT ≤ Z k ∧ Z k + sT ≤ 2 * T := by
    intro k
    have hk : ((k : ℕ) : ℝ) + 1 ≤ MT T := by exact_mod_cast k.isLt
    constructor
    · simp only [hZdef]
      have : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
      nlinarith
    · simp only [hZdef]
      nlinarith
  have hZ0 : ∀ k, 0 ≤ Z k := fun k => by linarith [(hZ k).1]
  have hW2 : ∀ k, Real.sqrt (Real.sqrt (Z k)) ^ 2 = Real.sqrt (Z k) := fun k =>
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have hW4 : ∀ k, Real.sqrt (Real.sqrt (Z k)) ^ 4 = Z k := fun k => by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hW2, Real.sq_sqrt (hZ0 k)]
  have hWge : ∀ k, W₀ ≤ Real.sqrt (Real.sqrt (Z k)) := by
    intro k
    have h1 : W₁ ^ 4 ≤ Z k := by linarith [(hZ k).1]
    have h2 : Real.sqrt (Real.sqrt (W₁ ^ 4)) = W₁ := by
      rw [show W₁ ^ 4 = (W₁ ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity),
        Real.sqrt_sq (by linarith)]
    calc W₀ ≤ W₁ := le_max_left _ _
      _ = Real.sqrt (Real.sqrt (W₁ ^ 4)) := h2.symm
      _ ≤ _ := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h1)
  have hex : ∀ k : Fin (MT T), ∃ a : ℤ, (analyticOrderNatAt (xi Ab mb gb) (H.rh y a) = 0 ↔
      analyticOrderNatAt (xi Ab mb gb) (H.rh y (a + 1)) ≠ 0) ∧
        |H.γ y a - Z k| ≤ Real.sqrt (Z k) / 4 := fun k => by
    obtain ⟨a, h1, h2⟩ := hW₀ _ (hWge k)
    rw [hW4, hW2] at h2
    exact ⟨a, h1, h2⟩
  choose nn hnn using hex
  have hsqZ : ∀ k, Real.sqrt (Z k) ≤ 3 / 2 * sT := by
    intro k
    have h1 : Z k ≤ (3 / 2 * sT) ^ 2 := by
      rw [mul_pow, hs2]; linarith [(hZ k).2]
    calc Real.sqrt (Z k) ≤ Real.sqrt ((3 / 2 * sT) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 3 / 2 * sT := Real.sqrt_sq (by positivity)
  have hγ : ∀ k, Z k - 3 / 8 * sT ≤ H.γ y (nn k) ∧ H.γ y (nn k) ≤ Z k + 3 / 8 * sT := by
    intro k
    have h1 := abs_le.1 (hnn k).2
    have h2 := hsqZ k
    constructor <;> linarith [h1.1, h1.2]
  have hγT : ∀ k, (T : ℝ) ≤ H.γ y (nn k) ∧ H.γ y (nn k) ≤ 2 * T := by
    intro k
    constructor <;> linarith [(hγ k).1, (hγ k).2, (hZ k).1, (hZ k).2]
  set kk : Fin (MT T) → ℕ := fun k => ⌊(H.γ y (nn k) - T) * T⌋₊ with hkkdef
  have hkk0 : ∀ k, 0 ≤ (H.γ y (nn k) - T) * T := fun k =>
    mul_nonneg (by linarith [(hγT k).1]) hT0.le
  have hY : ∀ k, 0 ≤ H.γ y (nn k) - Yg T (kk k) ∧ H.γ y (nn k) - Yg T (kk k) ≤ 1 / T := by
    intro k
    have h1 := Nat.floor_le (hkk0 k)
    have h2 := Nat.lt_floor_add_one ((H.γ y (nn k) - T) * T)
    have e : Yg T (kk k) = T + (kk k : ℝ) / T := rfl
    rw [e]
    constructor
    · have : (kk k : ℝ) / T ≤ H.γ y (nn k) - T := by
        rw [div_le_iff₀ hT0]; exact h1
      linarith
    · have : H.γ y (nn k) - T < (kk k : ℝ) / T + 1 / T := by
        rw [← add_div, lt_div_iff₀ hT0]; exact h2
      linarith
  have hkk : ∀ k, kk k ≤ T ^ 2 := by
    intro k
    have h1 := Nat.floor_le (hkk0 k)
    have h2 : (H.γ y (nn k) - T) * T ≤ (T : ℝ) * T :=
      mul_le_mul_of_nonneg_right (by linarith [(hγT k).2]) hT0.le
    have h3 : ((kk k : ℕ) : ℝ) ≤ ((T ^ 2 : ℕ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast h3
  have hsep1 : ∀ j k : Fin (MT T), (j : ℕ) < k → sT ≤ Yg T (kk k) - Yg T (kk j) := by
    intro j k hjk
    have h1 : ((j : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast hjk
    have h2 : 3 * sT ≤ Z k - Z j := by
      simp only [hZdef]; nlinarith
    have h3 : 1 / (T : ℝ) ≤ 1 := by rw [div_le_one hT0]; linarith
    linarith [(hY k).2, (hY j).1, (hγ k).1, (hγ j).2]
  have hsep : ∀ j k : Fin (MT T), j ≠ k → (T : ℝ) ≤ (Yg T (kk j) - Yg T (kk k)) ^ 2 := by
    intro j k hjk
    have hne : (j : ℕ) ≠ k := Fin.val_ne_of_ne hjk
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := hsep1 j k h
      nlinarith
    · have := hsep1 k j h
      nlinarith
  have hIT1 : ∀ k, nn k ∈ H.IT T := fun k => H.mem_IT hy (by
    rw [abs_le]; constructor <;> linarith [(hγT k).1, (hγT k).2])
  have hIT2 : ∀ k, nn k + 1 ∈ H.IT T := by
    intro k
    have hmem : H.γ y (nn k) ∈ Icc ((T : ℝ) - 1) (2 * T + 1) :=
      ⟨by linarith [(hγT k).1], by linarith [(hγT k).2]⟩
    have h1 := hg.next hy hmem
    have h2 := (H.mono y hy) (lt_add_one (nn k))
    have h3 := hg.gap
    exact H.mem_IT hy (by rw [abs_le]; constructor <;> linarith [(hγT k).1, (hγT k).2])
  set P := (H.IT T).filter fun n => analyticOrderNatAt (xi Ab mb gb) (H.rh y n) ≠ 0 with hP
  have hlab : ∀ k, (nn k ∈ P ↔ nn k + 1 ∉ P) := by
    intro k
    have h3 := (hnn k).1
    simp only [hP, Finset.mem_filter, hIT1 k, hIT2 k, true_and]
    tauto
  have hq : H.qT y (analyticOrderNatAt (xi Ab mb gb)) T ∈ H.Qset T := by
    refine Fintype.mem_piFinset.2 fun ρ => Finset.mem_range.2 (Nat.lt_succ_of_le ?_)
    have hM : H.Mz ρ.1 = 0 := by
      have := ρ.2
      simp only [ZT, Set.Finite.mem_toFinset, mem_ofPred_eq] at this
      exact this.1
    have hre := H.Mz_line _ hM
    have h1 : ρ.1 ≠ 1 := fun h => by rw [h] at hre; norm_num at hre
    exact q_le hy hb hc hbc (by rw [hre]; norm_num) h1
  unfold U
  simp only [Set.mem_iUnion, exists_prop]
  refine ⟨_, hq, P, Finset.mem_powerset.2 (Finset.filter_subset _ _), nn,
    Fintype.mem_piFinset.2 hIT1, kk, Fintype.mem_piFinset.2 fun k => Finset.mem_range.2
      (Nat.lt_succ_of_le (hkk k)), ⟨hkk, hsep, hlab⟩, hy, fun k => ⟨?_, ?_⟩⟩
  · exact tail_bound hy hb hc hbc hEb hT htail (Yg_mem hTpos (hkk k))
  · rw [abs_le]; constructor <;> linarith [(hY k).1, (hY k).2]

end Main

theorem ae_primitive [Countable ι] [DecidableEq ι] (H : Moving ι) :
    ∀ᵐ y ∂(Measure.infinitePi fun _ : ι => unif), PrimitiveFunction (H.F y) := by
  set μ := Measure.infinitePi fun _ : ι => unif with hμ
  set Bad : Archimedean × ℕ × ℕ × ℕ → Set (ι → ℝ) := fun D => {y | y ∈ cube ι ∧
    SmallAt H.F H.γ H.Mz H.degM y ∧
    ∃ (b c : Coeff) (Ab Ac : Archimedean) (mb mc : ℕ) (gb gc : ℂ → ℂ), SelbergClass b ∧
      SelbergClass c ∧ Continuation b Ab mb gb ∧ Continuation c Ac mc gc ∧ H.F y = b * c ∧
        b ≠ 1 ∧ c ≠ 1 ∧ D = (Ab.normal, mb, analyticOrderNatAt (xi Ab mb gb) 0,
          analyticOrderNatAt (xi Ab mb gb) 1)} with hBad
  have hB : ∀ D, μ (Bad D) = 0 := fun D => measure_null_of_eventually μ (E := H.U D)
    (fun y hy => by
      obtain ⟨hy, hsm, b, c, Ab, Ac, mb, mc, gb, gc, hSb, hSc, hb, hc, hbc, hb1, hc1, rfl⟩ := hy
      exact ev_mem hy hsm hb hc hbc hSb hSc hb1 hc1) (H.U_tendsto D)
  have hcube : μ (cube ι)ᶜ = 0 := by
    have e : (cube ι)ᶜ = ⋃ i, Function.eval i ⁻¹' {t : ℝ | 1 < |t|} := by
      ext y; simp [cube]
    rw [e]
    refine measure_iUnion_null fun i => ?_
    rw [(measurePreserving_eval_infinitePi (fun _ : ι => unif) i).measure_preimage
      (measurableSet_lt measurable_const continuous_abs.measurable).nullMeasurableSet, unif_apply]
    have : Icc (-1 : ℝ) 1 ∩ {t : ℝ | 1 < |t|} = ∅ := by
      ext t
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact absurd (abs_le.2 ⟨h1, h2⟩) (not_le.2 h3)
      · intro h
        exact h.elim
    rw [this, measure_empty, mul_zero]
  have hsmall := ae_iff.1 H.small
  rw [ae_iff]
  refine measure_mono_null (t := ((cube ι)ᶜ ∪ {y | ¬(y ∈ cube ι → SmallAt H.F H.γ H.Mz H.degM y)})
    ∪ ⋃ D ∈ dataSet H.A, Bad D) ?_
    (measure_union_null (measure_union_null hcube hsmall)
      ((measure_biUnion_null_iff (dataSet_countable H.A)).2 fun D _ => hB D))
  intro y hy
  by_cases hyc : y ∈ cube ι
  · by_cases hsm : SmallAt H.F H.γ H.Mz H.degM y
    · right
      simp only [mem_ofPred_eq, PrimitiveFunction, not_and] at hy
      have h := hy (H.sel y hyc) (H.ne_one y hyc)
      push Not at h
      obtain ⟨b, c, hSb, hSc, hbc, hb1, hc1⟩ := h
      obtain ⟨-, -, -, Ab, mb, gb, hb⟩ := id hSb
      obtain ⟨-, -, -, Ac, mc, gc, hc⟩ := id hSc
      refine mem_iUnion₂.2 ⟨(Ab.normal, mb, analyticOrderNatAt (xi Ab mb gb) 0,
        analyticOrderNatAt (xi Ab mb gb) 1), data_mem (H.cont y hyc)
          (fun s hs => xiF_line hyc hs) hb hc hbc _ _,
          hyc, hsm, b, c, Ab, Ac, mb, mc, gb, gc, hSb, hSc, hb, hc, hbc, hb1, hc1, rfl⟩
    · left
      right
      exact fun h => hsm (h hyc)
  · left
    left
    exact hyc

end Moving

end Selberg.Explicit
