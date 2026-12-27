module

public import SelbergDefinitions.Artin.ArtinGamma
public import SelbergOrthogonality.Artin.GammaGen
public import SelbergOrthogonality.Artin.Conductor
public import SelbergOrthogonality.Reflection.CharsP

@[expose] public section

noncomputable section

open Complex Filter Set Topology
open scoped ComplexConjugate

namespace Selberg.Artin

open Reflection PowerRH

lemma primChar_inj :
    Function.Injective (fun i : PrimChar => (⟨i.q, i.χ⟩ : Σ q : ℕ, DirichletCharacter ℂ q)) := by
  rintro ⟨q, hq, χ, hχ⟩ ⟨q', hq', χ', hχ'⟩ h
  simp only [Sigma.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  rw [heq_iff_eq] at h2
  subst h2
  rfl

lemma card_dirichlet_le (q : ℕ) [NeZero q] [Fintype (DirichletCharacter ℂ q)] :
    Fintype.card (DirichletCharacter ℂ q) ≤ q := by
  have : NeZero (Monoid.exponent (ZMod q)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
  exact Nat.totient_le q

def qpw (a : ℝ) (x : Σ q : ℕ, DirichletCharacter ℂ q) : ℝ := (x.1 : ℝ) ^ (-a)

lemma qpw_nonneg (a : ℝ) (x : Σ q : ℕ, DirichletCharacter ℂ q) : 0 ≤ qpw a x :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

lemma qpw_fiber {a : ℝ} (ha : 2 < a) (q : ℕ) :
    Summable fun y : DirichletCharacter ℂ q => qpw a ⟨q, y⟩ := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have : (fun y : DirichletCharacter ℂ 0 => qpw a ⟨0, y⟩) = fun _ => 0 := funext fun y => by
      simp only [qpw, Nat.cast_zero]
      exact Real.zero_rpow (by linarith)
    rw [this]
    exact summable_zero
  · have : NeZero q := ⟨hq.ne'⟩
    exact Summable.of_finite

lemma qpw_tsum_le {a : ℝ} (ha : 2 < a) (q : ℕ) :
    ∑' y : DirichletCharacter ℂ q, qpw a ⟨q, y⟩ ≤ (q : ℝ) ^ (1 - a) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have h0 : (0 : ℝ) ^ (-a) = 0 := Real.zero_rpow (by linarith)
    have h1 : (0 : ℝ) ^ (1 - a) = 0 := Real.zero_rpow (by linarith)
    simp only [qpw, Nat.cast_zero, h0, tsum_zero, h1, le_refl]
  · have : NeZero q := ⟨hq.ne'⟩
    have := Fintype.ofFinite (DirichletCharacter ℂ q)
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    simp only [qpw]
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : (Fintype.card (DirichletCharacter ℂ q) : ℝ) ≤ q := by
      exact_mod_cast card_dirichlet_le q
    calc (Fintype.card (DirichletCharacter ℂ q) : ℝ) * (q : ℝ) ^ (-a) ≤ q * (q : ℝ) ^ (-a) :=
          mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hq0.le _)
      _ = (q : ℝ) ^ (1 - a) := by
          rw [sub_eq_add_neg, Real.rpow_add hq0, Real.rpow_one]

lemma qpw_summable {a : ℝ} (ha : 2 < a) : Summable (qpw a) := by
  rw [summable_sigma_of_nonneg (qpw_nonneg a)]
  exact ⟨qpw_fiber ha, Summable.of_nonneg_of_le (fun q => tsum_nonneg fun _ => qpw_nonneg a _)
    (qpw_tsum_le ha) (Real.summable_nat_rpow.mpr (by linarith : 1 - a < -1))⟩

theorem summable_primChar {a : ℝ} (ha : 2 < a) :
    Summable (fun i : PrimChar => (i.q : ℝ) ^ (-a)) := by
  have h : Summable (qpw a ∘ fun i : PrimChar => (⟨i.q, i.χ⟩ : Σ q : ℕ, DirichletCharacter ℂ q)) :=
    Summable.comp_injective (f := qpw a) (qpw_summable ha) primChar_inj
  exact h

lemma parity_pbar (i : PrimChar) : parity (pbar i) = parity i := by
  have e : (pbar i).χ (-1) = (i.χ (-1))⁻¹ := MulChar.inv_apply_eq_inv' i.χ (-1)
  unfold parity
  rw [e]
  rcases i.χ.even_or_odd with h | h
  · have h' : i.χ (-1) = 1 := h
    rw [h', inv_one]
  · have h' : i.χ (-1) = -1 := h
    have hne : (-1 : ℂ) ≠ 1 := by norm_num
    rw [h', inv_neg, inv_one, ite_eq_right hne]

def par (i : PrimChar) : Bool := parity i == 1

lemma lprod_archTwists (d L : ℕ) (χ : PrimChar) (s : ℂ) :
    lprod (par χ) (archTwists d L) s = twistGammaFactor d L χ s := by
  unfold lprod archTwists twistGammaFactor
  rw [List.map_append, List.prod_append, mul_comm]
  congr 1
  · split_ifs with h
    · rw [h, pow_one]
      have hp : parity χ = 0 ∨ parity χ = 1 := by unfold parity; split_ifs <;> simp
      have hd : d / 2 % 2 = 0 ∨ d / 2 % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      have key : ((xor (d / 2 % 2 == 1) (par χ)).toNat : ℂ) = (twistE d χ : ℂ) := by
        unfold twistE par
        rcases hp with hp | hp <;> rcases hd with hd | hd <;> simp [hp, hd, Nat.add_mod]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, bF,
        WeilBlock.twistBy, WeilBlock.lFactor, add_zero]
      rw [key]
    · have : d % 2 = 0 := by omega
      rw [this, pow_zero]
      simp
  · rw [Nat.Icc_eq_range', Nat.add_sub_cancel]
    simp only [Finset.prod, Multiset.map_coe, Multiset.prod_coe, List.map_map]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    simp [bF, WeilBlock.twistBy, WeilBlock.lFactor]

lemma dim_archTwists (d L : ℕ) : ((archTwists d L).map WeilBlock.dim).sum = d := by
  unfold archTwists
  rw [List.map_append, List.sum_append, List.map_map]
  have h1 : ((List.range' 1 (d / 2)).map (WeilBlock.dim ∘ fun j => WeilBlock.two (weightK d L j) 0)).sum
      = 2 * (d / 2) := by
    have : (WeilBlock.dim ∘ fun j => WeilBlock.two (weightK d L j) 0) = fun _ => 2 := by
      funext j; rfl
    rw [this, List.map_const', List.sum_replicate, List.length_range', smul_eq_mul, mul_comm]
  rw [h1]
  split_ifs with h
  · simp [WeilBlock.dim]; omega
  · simp; omega

lemma adm_archTwists (d L : ℕ) : ∀ b ∈ archTwists d L, Adm b := by
  intro b hb
  unfold archTwists at hb
  rw [List.mem_append] at hb
  rcases hb with hb | hb
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    rw [List.mem_range'_1] at hj
    refine ⟨rfl, ?_⟩
    unfold weightK
    omega
  · split_ifs at hb
    · simp at hb
      subst hb
      rfl
    · simp at hb

lemma big_archTwists {d : ℕ} (hd : 2 ≤ d) (L : ℕ) :
    WeilBlock.two (weightK d L 1) 0 ∈ archTwists d L := by
  unfold archTwists
  refine List.mem_append_left _ (List.mem_map.mpr ⟨1, ?_, rfl⟩)
  rw [List.mem_range'_1]
  omega

lemma le_weightK (d L : ℕ) : L ≤ weightK d L 1 := by unfold weightK; omega

lemma Nf_pos {q : ℕ} (hq : q ≠ 0) : 0 < Nf q := by
  unfold Nf
  have := qc_pos hq
  positivity

lemma log_Nf_le {q : ℕ} (hq : q ≠ 0) : Real.log (Nf q) / 2 ≤ Real.log q + 5 / 2 * Real.log 3 := by
  have hqc : (0 : ℝ) < qc q := by exact_mod_cast qc_pos hq
  have hqe : (q : ℝ) = 3 ^ e3 q * qc q := by exact_mod_cast (q_eq q).symm
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have ha : (aexp q : ℝ) ≤ 2 * e3 q + 4 := by
    unfold aexp
    split_ifs <;> push_cast <;> [linarith [(Nat.cast_nonneg (e3 q) : (0 : ℝ) ≤ _)]; skip]
    have : 3 ≤ e3 q := by omega
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith
  unfold Nf
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, hqe,
    Real.log_mul (by positivity) hqc.ne', Real.log_pow]
  push_cast
  nlinarith

lemma Npow_hasDerivAt {N : ℝ} (hN : 0 < N) (s : ℂ) :
    HasDerivAt (fun s : ℂ => ((N : ℝ) : ℂ) ^ (s / 2))
      (((N : ℝ) : ℂ) ^ (s / 2) * Complex.log (N : ℝ) * (1 / 2)) s := by
  have hN' : ((N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h := ((hasDerivAt_id s).div_const (2 : ℂ)).const_cpow (c := ((N : ℝ) : ℂ)) (Or.inl hN')
  simpa using h

lemma Jf_diff {q : ℕ} (hq : q ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (Jf q) s ∧ Jf q s ≠ 0 := by
  have hN := Nf_pos hq
  have hN' : ((Nf q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hg := gC_diff (c := 0) le_rfl hs
  simp only [ofReal_zero, add_zero] at hg
  refine ⟨(Npow_hasDerivAt hN s).differentiableAt.mul hg.1, mul_ne_zero ?_ hg.2⟩
  exact cpow_ne_zero_iff.mpr (Or.inl hN')

lemma Jf_conj {q : ℕ} (hq : q ≠ 0) (s : ℂ) : conj (Jf q (conj s)) = Jf q s := by
  have hN := Nf_pos hq
  have harg : ((Nf q : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hN.le]
    exact Real.pi_ne_zero.symm
  unfold Jf
  rw [map_mul, ← Gammaℂ_conj, conj_conj]
  congr 1
  have e1 : (starRingEnd ℂ) s / 2 = (starRingEnd ℂ) (s / 2) := by rw [map_div₀, map_ofNat]
  rw [e1, Complex.cpow_conj _ _ harg, Complex.conj_ofReal, conj_conj]

lemma Jf_logDeriv {q : ℕ} (hq : q ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    logDeriv (Jf q) s = ((Real.log (Nf q) / 2 : ℝ) : ℂ) +
      (-((Real.log (2 * Real.pi) : ℝ) : ℂ) + Complex.digamma s) := by
  have hN := Nf_pos hq
  have hN' : ((Nf q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hp : ((Nf q : ℝ) : ℂ) ^ (s / 2) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hN')
  have hg := gC_diff (c := 0) le_rfl hs
  simp only [ofReal_zero, add_zero] at hg
  have hl := gC_logDeriv (c := 0) le_rfl hs
  simp only [ofReal_zero, add_zero] at hl
  have e : Jf q = (fun s : ℂ => ((Nf q : ℝ) : ℂ) ^ (s / 2)) * Gammaℂ := by
    funext z; rfl
  rw [e, logDeriv_mul (f := fun s : ℂ => ((Nf q : ℝ) : ℂ) ^ (s / 2)) (g := Gammaℂ) s hp hg.2
    (Npow_hasDerivAt hN s).differentiableAt hg.1]
  have hl' : logDeriv Gammaℂ s = -((Real.log (2 * Real.pi) : ℝ) : ℂ) + Complex.digamma s := hl
  rw [hl', logDeriv_apply, (Npow_hasDerivAt hN s).deriv, ← Complex.ofReal_log hN.le]
  congr 1
  field_simp
  push_cast
  ring

lemma Jf_low {q : ℕ} (hq : q ≠ 0) {s : ℂ} (h1 : 1 / 4 ≤ s.re) (h2 : s.re ≤ 3 / 4) :
    (logDeriv (Jf q) s).re ≤ Real.log q + Real.log (2 + |s.im|) + (5 / 2 * Real.log 3 + Bd) := by
  rw [Jf_logDeriv hq (by linarith)]
  simp only [add_re, ofReal_re, neg_re]
  have hd := Selberg.digamma_re_sub_log_le (z := s) (x0 := 1 / 8) (by norm_num) (by linarith)
  have hd' : (Complex.digamma s).re ≤ Real.log ‖s‖ + Bd := by
    have := (abs_le.1 hd).2
    unfold Bd
    linarith
  have hs0 : 0 < ‖s‖ := norm_pos_iff.mpr fun h => by rw [h] at h1; simp at h1; linarith
  have hsn : ‖s‖ ≤ 2 + |s.im| := by
    have := Complex.norm_le_abs_re_add_abs_im s
    have : |s.re| ≤ 3 / 4 := abs_le.2 ⟨by linarith, h2⟩
    linarith
  have hlog : Real.log ‖s‖ ≤ Real.log (2 + |s.im|) := Real.log_le_log hs0 hsn
  have h2π : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  have hN := log_Nf_le hq
  linarith

def artG (d L : ℕ) (i : PrimChar) (s : ℂ) : ℂ :=
  archG charsP par (archTwists d L) i s / Jf i.q s

lemma artG_mul (d L : ℕ) (i : PrimChar) {s : ℂ} (hs : 0 < s.re) :
    artG d L i s * Jf i.q s = (i.q : ℂ) ^ ((d : ℂ) * s / 2) * twistGammaFactor d L i s := by
  unfold artG
  rw [div_mul_cancel₀ _ (Jf_diff i.pos.ne' hs).2, archG, dim_archTwists, lprod_archTwists]
  simp [charsP]

lemma artG_diff (d L : ℕ) (i : PrimChar) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (artG d L i) s ∧ artG d L i s ≠ 0 := by
  have h1 := archG_diff charsP par (archTwists d L) (adm_archTwists d L) i hs
  have h2 := Jf_diff i.pos.ne' hs
  exact ⟨h1.1.div h2.1 h2.2, div_ne_zero h1.2 h2.2⟩

lemma artG_bar (d L : ℕ) (i : PrimChar) : artG d L (charsP.bar i) = artG d L i := by
  funext s
  unfold artG
  rw [archG_bar charsP par (archTwists d L) (fun _ => rfl)
    (fun j => by show (parity (pbar j) == 1) = (parity j == 1); rw [parity_pbar])]
  rfl

lemma artG_conj (d L : ℕ) (i : PrimChar) (s : ℂ) : conj (artG d L i (conj s)) = artG d L i s := by
  unfold artG
  rw [map_div₀, archG_conj charsP par (archTwists d L) (adm_archTwists d L) i s,
    Jf_conj i.pos.ne' s]

def Cart (d : ℕ) : ℝ := C0 * d + (5 / 2 * Real.log 3 + Bd)

lemma Cart_nonneg (d : ℕ) : 0 ≤ Cart d := by
  have h1 := C0_nonneg
  have h2 := Bd_nonneg
  have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  unfold Cart
  positivity

lemma artG_low {d : ℕ} (hd : 2 ≤ d) {L : ℕ} (hL : 1 ≤ L) (i : PrimChar) {s : ℂ}
    (h1 : 1 / 4 ≤ s.re) (h2 : s.re ≤ 3 / 4) :
    ((d : ℝ) - 2) / 2 * Real.log (charsP.q i) + Real.log (L + |s.im|) +
      (((d : ℝ) - 2) / 2 - 1) * Real.log (2 + |s.im|) - Cart d ≤ (logDeriv (artG d L i) s).re := by
  have hs : 0 < s.re := by linarith
  have ha := archG_diff charsP par (archTwists d L) (adm_archTwists d L) i hs
  have hj := Jf_diff i.pos.ne' hs
  have e : artG d L i = archG charsP par (archTwists d L) i / Jf i.q := by funext z; rfl
  rw [e, logDeriv_div s ha.2 hj.2 ha.1 hj.1, sub_re]
  have hlow := archG_low charsP par (archTwists d L) (adm_archTwists d L) (big_archTwists hd L)
    (L := (L : ℝ)) (by exact_mod_cast hL) (by exact_mod_cast le_weightK d L) i h1
  rw [dim_archTwists] at hlow
  have hJ := Jf_low i.pos.ne' h1 h2
  have hq : charsP.q i = (i.q : ℝ) := rfl
  rw [hq] at hlow ⊢
  unfold Cart
  linarith

theorem artinGamma (P : Params) (hr : P.r < 1 / 2) {d : ℕ}
    (ha : 2 < ((d : ℝ) - 2 - 2 * P.r) * P.θ) {ε : ℝ} (hε : 0 < ε) (ℓ0 : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ (ω : PrimChar → ℂ), (∀ i, ‖ω i‖ = 1) →
      (∀ i, ω (charsP.bar i) = conj (ω i)) → ∃ Γ : GammaData P charsP, (∀ i s, Γ.G i s = artG d L i s) ∧
      (∀ i, Γ.ω i = ω i) ∧ (∀ i t, Γ.ℓ i t = Real.log (charsP.q i * (L + |t|))) ∧
      (∀ i t, ℓ0 ≤ Γ.ℓ i t) ∧ Γ.η ≤ ε ∧
      ∀ i t, Γ.E i t ≤ Real.exp (2 * P.θ * Cart d) *
        (2 + |t|) ^ (-(((d : ℝ) - 2 - 2 * P.r) * P.θ)) := by
  have hθ0 := P.θ_pos
  have hθ := P.θ_lt
  have hd : 2 ≤ d := by
    by_contra h
    have h' : (d : ℝ) ≤ 1 := by exact_mod_cast (show d ≤ 1 by omega)
    have : ((d : ℝ) - 2 - 2 * P.r) * P.θ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [P.r_pos]) hθ0.le
    linarith
  filter_upwards [gammaGen P hr (D := (d : ℝ) - 2) (A := 2) (by linarith) ha (Cart_nonneg d) charsP
    (fun _ => rfl)
    (fun a ha => summable_primChar ha) hε ℓ0, eventually_ge_atTop 1] with L hL hL1
  intro ω hω hωb
  obtain ⟨Γ, e1, e2, e3, -, e5, e6, e7⟩ := hL ω hω hωb (artG d L)
    (fun i s hs => artG_diff d L i hs)
    (artG_bar d L) (artG_conj d L) (fun i s h1 h2 => artG_low hd hL1 i h1 h2)
  exact ⟨Γ, e1, e2, e3, e5, e6, e7⟩

end Selberg.Artin
