module

public import SelbergDefinitions.FixedPoint.Contraction
public import SelbergOrthogonality.FixedPoint.Local
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section

open Filter Set Finset Real
open scoped Topology

namespace Selberg.FixedPoint

def InCorrectionBall {ι : Type*} {E : ι → Type*} [∀ p, Norm (E p)]
    (r : ι → ℝ) (c : ∀ p, E p) : Prop :=
  ∀ p, ‖c p‖ ≤ r p

def CorrectionDistLe {ι : Type*} {E : ι → Type*} [∀ p, Norm (E p)] [∀ p, Sub (E p)]
    (r : ι → ℝ) (c c' : ∀ p, E p) (D : ℝ) : Prop :=
  ∀ p, ‖c p - c' p‖ ≤ D * r p

theorem correction_fixed_point {ι : Type*} {E : ι → Type*}
    [∀ p, NormedAddCommGroup (E p)] [∀ p, CompleteSpace (E p)]
    {r : ι → ℝ} (hr : ∀ p, 0 ≤ r p) (F : (∀ p, E p) → (∀ p, E p))
    (hball : ∀ c, InCorrectionBall r c → InCorrectionBall r (F c))
    (hcontract : ∀ c c', InCorrectionBall r c → InCorrectionBall r c' →
      ∀ D : ℝ, 0 ≤ D → CorrectionDistLe r c c' D → CorrectionDistLe r (F c) (F c') (D / 2))
    (K : ∀ p, Set (E p)) (hK : ∀ p, IsClosed (K p)) (hzero : ∀ p, 0 ∈ K p)
    (hinv : ∀ c, InCorrectionBall r c → (∀ p, c p ∈ K p) → ∀ p, F c p ∈ K p) :
    ∃ c, InCorrectionBall r c ∧ F c = c ∧ (∀ p, c p ∈ K p) ∧
      ∀ c', InCorrectionBall r c' → F c' = c' → c' = c := by
  let c (n : ℕ) := F^[n] (0 : ∀ p, E p)
  have he (n : ℕ) : c (n+1) = F (c n) := Function.iterate_succ_apply' _ _ _
  have hb (n : ℕ) : InCorrectionBall r (c n) := by
    induction n with
    | zero => intro p; simp [c, hr p]
    | succ n ih => rw [he]; exact hball _ ih
  have hcK (n : ℕ) : ∀ p, c n p ∈ K p := by
    induction n with
    | zero => exact hzero
    | succ n ih => rw [he]; exact hinv _ (hb n) ih
  let R (n : ℕ) : ℝ := 2 * (1/2 : ℝ)^n
  have hR (n : ℕ) : 0 ≤ R n := by unfold R; positivity
  have hRs (n : ℕ) : R (n+1) = R n / 2 := by unfold R; rw [pow_succ]; ring
  have hbase (u v : ∀ p, E p) (hu : InCorrectionBall r u) (hv : InCorrectionBall r v) :
      CorrectionDistLe r u v (R 0) := by
    intro p
    have he := (norm_sub_le (u p) (v p)).trans (add_le_add (hu p) (hv p))
    change ‖u p - v p‖ ≤ R 0 * r p
    rw [show R 0 = 2 by simp [R], two_mul]
    exact he
  have hbound (N n m : ℕ) (hn : N ≤ n) (hm : N ≤ m) :
      CorrectionDistLe r (c n) (c m) (R N) := by
    induction N generalizing n m with
    | zero => exact hbase _ _ (hb n) (hb m)
    | succ N ih =>
      cases n with
      | zero => omega
      | succ n =>
        cases m with
        | zero => omega
        | succ m =>
          rw [he n, he m, hRs]
          exact hcontract _ _ (hb n) (hb m) _ (hR N) (ih _ _ (by omega) (by omega))
  have hlim (p : ι) : Tendsto (fun n => R n * r p) atTop (𝓝 0) := by
    have hh := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
    simpa [R] using (hh.const_mul 2).mul_const (r p)
  have hseq (p : ι) : CauchySeq fun n => c n p := by
    apply cauchySeq_of_le_tendsto_0 _ _ (hlim p)
    intro n m N hn hm
    simpa only [dist_eq_norm] using hbound N n m hn hm p
  choose f hf using fun p => cauchySeq_tendsto_of_complete (hseq p)
  have hfb : InCorrectionBall r f := fun p =>
    le_of_tendsto (hf p).norm (Eventually.of_forall fun n => hb n p)
  have hfk (p : ι) : f p ∈ K p := (hK p).mem_of_tendsto (hf p)
    (Eventually.of_forall fun n => hcK n p)
  have happ (n : ℕ) : CorrectionDistLe r (c n) f (R n) := by
    intro p
    exact le_of_tendsto ((hf p).const_sub (c n p)).norm
      ((eventually_ge_atTop n).mono fun m hm => hbound n n m le_rfl hm p)
  have hfixed : F f = f := by
    funext p
    have ht : Tendsto (fun n => c (n+1) p) atTop (𝓝 (F f p)) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim p)
        (fun _ => dist_nonneg)
      intro n
      simp only [dist_eq_norm, he]
      exact (hcontract _ _ (hb n) hfb _ (hR n) (happ n) p).trans
        (mul_le_mul_of_nonneg_right (half_le_self (hR _)) (hr p))
    exact tendsto_nhds_unique ht ((hf p).comp (tendsto_add_atTop_nat 1))
  refine ⟨f, hfb, hfixed, hfk, fun g hg hfg => ?_⟩
  have hunique : ∀ n, CorrectionDistLe r g f (R n) := by
    intro n
    induction n with
    | zero => exact hbase _ _ hg hfb
    | succ n ih =>
      have hh := hcontract _ _ hg hfb _ (hR n) ih
      rw [hfg, hfixed, ← hRs] at hh
      exact hh
  funext p
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds (hlim p)
      (Eventually.of_forall fun n => hunique n p)) (norm_nonneg _)))

def correctionMap {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (seed : ι → E) (row : ι → ℕ → ℂ →L[ℝ] E) (z : (ι → E) → ℕ → ℂ)
    (c : ι → E) (p : ι) : E :=
  seed p - ∑' n, row p n (z c n)

theorem solve_correction_equation {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {r : ι → ℝ} (hr : ∀ p, 0 ≤ r p)
    (seed : ι → E) (row : ι → ℕ → ℂ →L[ℝ] E) (z : (ι → E) → ℕ → ℂ)
    (u : ℕ → ℝ)
    (hz : ∀ c, InCorrectionBall r c → ∀ n, ‖z c n‖ ≤ u n)
    (hLip : ∀ c c', InCorrectionBall r c → InCorrectionBall r c' →
      ∀ D : ℝ, 0 ≤ D → CorrectionDistLe r c c' D →
      ∀ n, ‖z c n - z c' n‖ ≤ D * u n)
    (hseed : ∀ p, ‖seed p‖ ≤ r p/2)
    (hs : ∀ p, Summable (fun n => ‖row p n‖ * u n))
    (hrow : ∀ p, (∑' n, ‖row p n‖ * u n) ≤ r p/2)
    (K : ι → Set E) (hK : ∀ p, IsClosed (K p)) (hzero : ∀ p, 0 ∈ K p)
    (hinv : ∀ c, InCorrectionBall r c → (∀ p, c p ∈ K p) → ∀ p, correctionMap seed row z c p ∈ K p) :
    ∃ c, InCorrectionBall r c ∧ correctionMap seed row z c = c ∧ (∀ p, c p ∈ K p) ∧
      ∀ c', InCorrectionBall r c' → correctionMap seed row z c' = c' → c' = c := by
  have hterm (c : ι → E) (hc : InCorrectionBall r c) (p : ι) (n : ℕ) :
      ‖row p n (z c n)‖ ≤ ‖row p n‖ * u n :=
    ((row p n).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hz c hc n) (norm_nonneg _))
  have hsum (c : ι → E) (hc : InCorrectionBall r c) (p : ι) :
      Summable fun n => row p n (z c n) := Summable.of_norm_bounded (hs p) (hterm c hc p)
  refine correction_fixed_point hr (correctionMap seed row z) ?_ ?_ K hK hzero hinv
  · intro c hc p
    unfold correctionMap
    have hn : Summable (fun n => ‖row p n (z c n)‖) :=
      (hs p).of_nonneg_of_le (fun _ => norm_nonneg _) (hterm c hc p)
    have ht : ‖∑' n, row p n (z c n)‖ ≤ r p/2 :=
      (norm_tsum_le_tsum_norm hn).trans
        ((hn.tsum_le_tsum (hterm c hc p) (hs p)).trans (hrow p))
    exact (norm_sub_le _ _).trans ((add_le_add (hseed p) ht).trans_eq (by ring))
  · intro c c' hc hc' D hD hd p
    have hh (n : ℕ) : ‖row p n (z c' n) - row p n (z c n)‖ ≤ D * (‖row p n‖ * u n) := by
      rw [← map_sub]
      have hb : ‖z c' n - z c n‖ ≤ D * u n := by
        rw [norm_sub_rev]
        exact hLip c c' hc hc' D hD hd n
      exact ((row p n).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq (by ring))
    unfold correctionMap
    rw [sub_sub_sub_cancel_left, ← (hsum c' hc' p).tsum_sub (hsum c hc p)]
    have hnorm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hh ((hs p).mul_left D)
    refine (norm_tsum_le_tsum_norm hnorm).trans ?_
    apply (hnorm.tsum_le_tsum hh ((hs p).mul_left D)).trans
    rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left (hrow p) hD).trans_eq (by ring)

theorem mloc_mono {C C0 θ : ℝ} {L p k : ℕ} (hC : 0 ≤ C) (hk : 1 ≤ k) :
    mloc C C0 θ L p k ≤ mloc (2 * C) C0 θ L p k := by
  have h := mloc_two_mul (C0 := C0) (θ := θ) (L := L) (p := p) hC hk
  have h0 := mloc_nonneg (C0 := C0) (θ := θ) (L := L) hC p k
  linarith

theorem maj_mono {C C0 θ : ℝ} {L n : ℕ} (hC : 0 ≤ C) (hn : n ≠ 0) :
    maj C C0 θ L n ≤ maj (2 * C) C0 θ L n := by
  rw [maj_eq_prod hn, maj_eq_prod hn]
  apply Finset.prod_le_prod₀ (fun p _ => locmaj_nonneg hC)
  intro p hp
  unfold locmaj
  exact mul_le_mul_of_nonneg_left (mloc_mono hC (Nat.one_le_iff_ne_zero.mpr
    (Finsupp.mem_support_iff.mp hp))) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem norm_cOf_le {ι : Type*} {idx : ℕ → ι} {v : ℕ → ℝ} {u : ι → Fin 2 → ℂ} {p : ℕ}
    (hv : 0 ≤ v p ∧ v p ≤ 1) : ‖cOf idx v u p‖ ≤ 2 * ‖u (idx p)‖ := by
  unfold cOf
  have h0 : ‖u (idx p) 0‖ ≤ ‖u (idx p)‖ := norm_le_pi_norm (u (idx p)) 0
  have h1 : ‖u (idx p) 1‖ ≤ ‖u (idx p)‖ := norm_le_pi_norm (u (idx p)) 1
  have hv' : ‖(v p : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv.1]
    exact hv.2
  calc ‖u (idx p) 0 + u (idx p) 1 * (v p : ℂ)‖ ≤ ‖u (idx p) 0‖ + ‖u (idx p) 1‖ * ‖(v p : ℂ)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]
    _ ≤ ‖u (idx p)‖ + ‖u (idx p)‖ * 1 := by
        gcongr
    _ = 2 * ‖u (idx p)‖ := by ring

theorem cOf_sub {ι : Type*} (idx : ℕ → ι) (v : ℕ → ℝ) (u u' : ι → Fin 2 → ℂ) (p : ℕ) :
    cOf idx v u p - cOf idx v u' p = cOf idx v (u - u') p := by
  unfold cOf
  simp only [Pi.sub_apply]
  ring

theorem rcoef_norm_le {d : ℕ} {S : LocalData} {C₀ : ℝ} {L₀ L : ℕ}
    (hS : IsLocalData d S C₀ L₀) (hL : L₀ ≤ L) (ε : ℕ → ℤˣ) {C θ : ℝ} (hC : |C₀| ≤ C)
    {c : ℕ → ℂ} (hadm : ∀ p : ℕ, p.Prime → L ≤ p → Admissible p (c p))
    (hb : ∀ p : ℕ, p.Prime → L ≤ p → ‖c p‖ ≤ locmaj C |C₀| θ L p 1)
    (hloc1 : ∀ p : ℕ, p.Prime → L ≤ p → locmaj C |C₀| θ L p 1 ≤ 1) (n : ℕ) :
    ‖rcoef S L ε c n‖ ≤ maj (2 * C) |C₀| θ L n := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans hC
  unfold rcoef
  split_ifs with hn
  · rw [norm_zero]
    exact maj_nonneg (by linarith) n
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [ArithmeticFunction.map_zero, norm_zero]
    exact maj_nonneg (by linarith) 0
  exact (eulerCoeff_norm_le (corrFactor_bound hS hL ε hC hadm hb hloc1) hn0).trans
    (maj_mono hC0 hn0)

theorem twfixed_abstract {d : ℕ} {S : LocalData} {C₀ : ℝ} {L₀ L : ℕ}
    (hS : IsLocalData d S C₀ L₀) (hL : L₀ ≤ L) (ε : ℕ → ℤˣ) {C θ : ℝ} (hC : |C₀| ≤ C)
    {ι : Type*} (idx : ℕ → ι) (v : ℕ → ℝ)
    (hv : ∀ p : ℕ, p.Prime → L ≤ p → 0 ≤ v p ∧ v p ≤ 1)
    (ρ : ι → ℝ) (hρ : ∀ I, 0 ≤ ρ I)
    (hρp : ∀ p : ℕ, p.Prime → L ≤ p → 2 * ρ (idx p) ≤ locmaj C |C₀| θ L p 1)
    (hloc1 : ∀ p : ℕ, p.Prime → L ≤ p → locmaj C |C₀| θ L p 1 ≤ 1)
    (hadm : ∀ p : ℕ, p.Prime → L ≤ p → locmaj C |C₀| θ L p 1 ≤ 1 / Real.log p)
    (seed : ι → Fin 2 → ℂ) (row : ι → ℕ → ℂ →L[ℝ] (Fin 2 → ℂ))
    (hseed : ∀ I, ‖seed I‖ ≤ ρ I / 2)
    (hs : ∀ I, Summable fun n => ‖row I n‖ * maj (2 * C) |C₀| θ L n)
    (hrow : ∀ I, ∑' n, ‖row I n‖ * maj (2 * C) |C₀| θ L n ≤ ρ I / 2)
    (K : ι → Set (Fin 2 → ℂ)) (hK : ∀ I, IsClosed (K I)) (hzero : ∀ I, 0 ∈ K I)
    (hinv : ∀ u : ι → Fin 2 → ℂ, (∀ I, ‖u I‖ ≤ ρ I) → (∀ I, u I ∈ K I) → ∀ I,
      seed I - ∑' n, row I n (rcoef S L ε (cOf idx v u) n) ∈ K I) :
    ∃ u : ι → Fin 2 → ℂ, (∀ I, ‖u I‖ ≤ ρ I) ∧
      (∀ I, u I = seed I - ∑' n, row I n (rcoef S L ε (cOf idx v u) n)) ∧ (∀ I, u I ∈ K I) ∧
      ∀ u' : ι → Fin 2 → ℂ, (∀ I, ‖u' I‖ ≤ ρ I) →
        (∀ I, u' I = seed I - ∑' n, row I n (rcoef S L ε (cOf idx v u') n)) → u' = u := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans hC
  have hball : ∀ u : ι → Fin 2 → ℂ, InCorrectionBall ρ u →
      (∀ p : ℕ, p.Prime → L ≤ p → Admissible p (cOf idx v u p)) ∧
      ∀ p : ℕ, p.Prime → L ≤ p → ‖cOf idx v u p‖ ≤ locmaj C |C₀| θ L p 1 := by
    intro u hu
    have hb : ∀ p : ℕ, p.Prime → L ≤ p → ‖cOf idx v u p‖ ≤ locmaj C |C₀| θ L p 1 := by
      intro p hp hpL
      calc ‖cOf idx v u p‖ ≤ 2 * ‖u (idx p)‖ := norm_cOf_le (hv p hp hpL)
        _ ≤ 2 * ρ (idx p) := by linarith [hu (idx p)]
        _ ≤ _ := hρp p hp hpL
    exact ⟨fun p hp hpL => (hb p hp hpL).trans (hadm p hp hpL), hb⟩
  have hz : ∀ u : ι → Fin 2 → ℂ, InCorrectionBall ρ u →
      ∀ n, ‖rcoef S L ε (cOf idx v u) n‖ ≤ maj (2 * C) |C₀| θ L n := by
    intro u hu n
    obtain ⟨hadm', hb⟩ := hball u hu
    exact rcoef_norm_le hS hL ε hC hadm' hb hloc1 n
  have hLip : ∀ u u' : ι → Fin 2 → ℂ, InCorrectionBall ρ u → InCorrectionBall ρ u' →
      ∀ D : ℝ, 0 ≤ D → CorrectionDistLe ρ u u' D →
      ∀ n, ‖rcoef S L ε (cOf idx v u) n - rcoef S L ε (cOf idx v u') n‖ ≤
        D * maj (2 * C) |C₀| θ L n := by
    intro u u' hu hu' D hD hd n
    obtain ⟨hadm1, hb1⟩ := hball u hu
    obtain ⟨hadm2, hb2⟩ := hball u' hu'
    unfold rcoef
    split_ifs with hn
    · rw [sub_self, norm_zero]
      exact mul_nonneg hD (maj_nonneg (by linarith) n)
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [ArithmeticFunction.map_zero, ArithmeticFunction.map_zero, sub_self, norm_zero]
      exact mul_nonneg hD (maj_nonneg (by linarith) 0)
    have hcc : ∀ p : ℕ, p.Prime → L ≤ p →
        ‖cOf idx v u p - cOf idx v u' p‖ ≤ D * locmaj C |C₀| θ L p 1 := by
      intro p hp hpL
      rw [cOf_sub]
      calc ‖cOf idx v (u - u') p‖ ≤ 2 * ‖(u - u') (idx p)‖ := norm_cOf_le (hv p hp hpL)
        _ ≤ 2 * (D * ρ (idx p)) := by
            have := hd (idx p)
            simp only [Pi.sub_apply] at this ⊢
            linarith
        _ = D * (2 * ρ (idx p)) := by ring
        _ ≤ D * locmaj C |C₀| θ L p 1 := mul_le_mul_of_nonneg_left (hρp p hp hpL) hD
    exact eulerCoeff_sub_norm_le hC0 hD (corrFactor_bound hS hL ε hC hadm1 hb1 hloc1)
      (corrFactor_bound hS hL ε hC hadm2 hb2 hloc1)
      (corrFactor_sub_bound hS hL ε hC hD hadm1 hadm2 hcc hloc1) hn0
  obtain ⟨u, hu, hfix, huK, huniq⟩ := solve_correction_equation hρ seed row
    (fun u n => rcoef S L ε (cOf idx v u) n) (maj (2 * C) |C₀| θ L) hz hLip hseed hs hrow K hK hzero hinv
  refine ⟨u, hu, fun I => (congrFun hfix I).symm, huK, fun u' hu' hfix' => huniq u' hu' ?_⟩
  funext I
  exact (hfix' I).symm

end Selberg.FixedPoint
