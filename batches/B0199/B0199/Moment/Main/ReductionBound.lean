module

public import B0198.RamifiedCharacters.Algebra.ReductionDimensionBound
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.GroupTheory.Index
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section

namespace B0199.Moment

open Filter Topology

section Multiples

variable (p : ℕ) [Fact p.Prime]

def pMultiples (d k : ℕ) : AddSubgroup (Fin d → ℤ_[p]) where
  carrier := {z | ∀ i, (p : ℤ_[p]) ^ k ∣ z i}
  zero_mem' := fun _ => dvd_zero _
  add_mem' := fun ha hb i => dvd_add (ha i) (hb i)
  neg_mem' := fun ha i => (dvd_neg).mpr (ha i)

variable {p}

theorem pMultiples_isOpen (d k : ℕ) : IsOpen (pMultiples p d k : Set (Fin d → ℤ_[p])) := by
  apply AddSubgroup.isOpen_of_mem_nhds (g := 0)
  have pos : (0 : ℝ) < (p : ℝ) ^ (-(k : ℤ)) :=
    zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  filter_upwards [Metric.ball_mem_nhds (0 : Fin d → ℤ_[p]) pos] with z hz i
  rw [mem_ball_zero_iff] at hz
  have le : ‖z i‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := (norm_le_pi_norm z i).trans hz.le
  have := (PadicInt.norm_le_pow_iff_mem_span_pow (z i) k).mp le
  rw [Ideal.mem_span_singleton] at this
  simpa using this

theorem card_le_index_of_le_pMultiples {d k : ℕ} {X : AddSubgroup (Fin d → ℤ_[p])}
    (hX : X.index ≠ 0) (hle : X ≤ pMultiples p d k) : (p ^ k) ^ d ≤ X.index := by
  have : Finite ((Fin d → ℤ_[p]) ⧸ X) := AddSubgroup.index_ne_zero_iff_finite.mp hX
  let f : (Fin d → Fin (p ^ k)) → (Fin d → ℤ_[p]) ⧸ X :=
    fun v => QuotientAddGroup.mk fun i => ((v i : ℕ) : ℤ_[p])
  have inj : Function.Injective f := by
    intro v v' e
    have mem := hle (QuotientAddGroup.eq.mp e)
    funext i
    have h := mem i
    have hk : PadicInt.toZModPow k (-((v i : ℕ) : ℤ_[p]) + ((v' i : ℕ) : ℤ_[p])) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
      simpa using h
    rw [map_add, map_neg, map_natCast, map_natCast, neg_add_eq_zero,
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (v i).isLt,
      Nat.mod_eq_of_lt (v' i).isLt] at hk
    exact Fin.ext hk
  have := Nat.card_le_card_of_injective f inj
  rwa [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this

end Multiples

theorem exists_pow_lt_pow (N P m : ℕ) (h : N < P) : ∃ k, N ^ (m + k) < P ^ k := by
  rcases Nat.eq_zero_or_pos N with rfl | pos
  · exact ⟨1, by rw [zero_pow (by omega), pow_one]; omega⟩
  have Npos : (0 : ℝ) < N := by exact_mod_cast pos
  have r0 : (0 : ℝ) < N / (N + 1) := by positivity
  have r1 : (N : ℝ) / (N + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (pow_pos Npos m)) r1
  refine ⟨k, ?_⟩
  have real : (N : ℝ) ^ m * (N : ℝ) ^ k < ((N : ℝ) + 1) ^ k := by
    rw [div_pow, div_lt_iff₀ (by positivity)] at hk
    have := mul_lt_mul_of_pos_left hk (pow_pos Npos m)
    rwa [← mul_assoc, mul_inv_cancel₀ (pow_pos Npos m).ne', one_mul] at this
  have nat : N ^ m * N ^ k < (N + 1) ^ k := by exact_mod_cast real
  calc N ^ (m + k) = N ^ m * N ^ k := pow_add N m k
    _ < (N + 1) ^ k := nat
    _ ≤ P ^ k := Nat.pow_le_pow_left h k

section Dimension

variable {p : ℕ} [Fact p.Prime] {G : Type} {n d : ℕ}
  (ρ : G → (Fin n → ℚ_[p]) →ₗ[ℚ_[p]] (Fin n → ℚ_[p]))
  (Zc : Submodule ℚ_[p] (G → Fin n → ℚ_[p])) (T : Submodule ℤ_[p] (Fin n → ℚ_[p]))
  (lam : Module.End ℚ_[p] (Fin n → ℚ_[p])) (u : Fin d → G → Fin n → ℚ_[p])

def lamCombinations (m : ℕ) : AddSubgroup (Fin d → ℤ_[p]) where
  carrier := {z | ∃ w ∈ Zc, (∀ g, w g ∈ T) ∧ ∃ x : Fin n → ℚ_[p],
    ∀ g, ∑ i, (z i : ℚ_[p]) • u i g = (lam ^ m) (w g) + (ρ g x - x)}
  zero_mem' := ⟨0, Zc.zero_mem, fun _ => T.zero_mem, 0, by simp⟩
  add_mem' := by
    rintro a b ⟨w, hw, iw, x, hx⟩ ⟨w', hw', iw', x', hx'⟩
    refine ⟨w + w', Zc.add_mem hw hw', fun g => T.add_mem (iw g) (iw' g), x + x',
      fun g => ?_⟩
    simp only [Pi.add_apply, PadicInt.coe_add, add_smul, Finset.sum_add_distrib, hx, hx',
      map_add]
    abel
  neg_mem' := by
    rintro a ⟨w, hw, iw, x, hx⟩
    refine ⟨-w, Zc.neg_mem hw, fun g => by simpa using T.neg_mem (iw g), -x, fun g => ?_⟩
    simp only [Pi.neg_apply, PadicInt.coe_neg, neg_smul, Finset.sum_neg_distrib, hx, map_neg]
    abel

variable {ρ Zc T lam u}

theorem coe_smul_mem (a : ℤ_[p]) {x : Fin n → ℚ_[p]} (hx : x ∈ T) : (a : ℚ_[p]) • x ∈ T := by
  rw [show (a : ℚ_[p]) • x = a • x from algebraMap_smul ℚ_[p] a x]
  exact T.smul_mem a hx

theorem combination_mem' (hu : ∀ i, u i ∈ Zc) (c : Fin d → ℚ_[p]) :
    (fun g => ∑ i, c i • u i g) ∈ Zc := by
  have e : (fun g => ∑ i, c i • u i g) = ∑ i, c i • u i := by
    funext g
    simp [Finset.sum_apply]
  rw [e]
  exact Zc.sum_mem fun i _ => Zc.smul_mem _ (hu i)

theorem combination_lat (hi : ∀ i g, u i g ∈ T) (z : Fin d → ℤ_[p]) (g : G) :
    ∑ i, (z i : ℚ_[p]) • u i g ∈ T :=
  T.sum_mem fun i _ => coe_smul_mem (z i) (hi i g)

theorem pow_mem_cocycles {e : Module.End ℚ_[p] (Fin n → ℚ_[p])}
    (he : ∀ w ∈ Zc, (fun g => e (w g)) ∈ Zc) (m : ℕ) :
    ∀ w ∈ Zc, (fun g => (e ^ m) (w g)) ∈ Zc := by
  induction m with
  | zero => intro w hw; simpa using hw
  | succ m ih =>
    intro w hw
    have := he _ (ih w hw)
    simpa only [pow_succ', mul_apply_eq_comp] using this

theorem pow_mem_lat {e : Module.End ℚ_[p] (Fin n → ℚ_[p])} (he : ∀ x ∈ T, e x ∈ T) (m : ℕ) :
    ∀ x ∈ T, (e ^ m) x ∈ T := by
  induction m with
  | zero => intro x hx; simpa using hx
  | succ m ih =>
    intro x hx
    rw [pow_succ', mul_apply_eq_comp]
    exact he _ (ih x hx)

theorem lam_pow_F_pow {F : Module.End ℚ_[p] (Fin n → ℚ_[p])}
    (hlamF : ∀ x, lam (F x) = (p : ℚ_[p]) • x) (hFlam : ∀ x, F (lam x) = lam (F x)) (m : ℕ)
    (x : Fin n → ℚ_[p]) : (lam ^ m) ((F ^ m) x) = (p : ℚ_[p]) ^ m • x := by
  have hc : ∀ (k : ℕ) y, lam ((F ^ k) y) = (F ^ k) (lam y) := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← hFlam, ih]
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [pow_succ lam, mul_apply_eq_comp, pow_succ F, mul_apply_eq_comp, hc, hlamF,
      map_smul, map_smul, ih, smul_smul, pow_succ']

theorem lam_pow_mul_eq {h : Module.End ℚ_[p] (Fin n → ℚ_[p])}
    (hlamh : ∀ x, (lam ^ (p - 1)) x = (p : ℚ_[p]) • h x) (k : ℕ) (x : Fin n → ℚ_[p]) :
    (lam ^ ((p - 1) * k)) x = (p : ℚ_[p]) ^ k • (h ^ k) x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [mul_add_one, pow_add, mul_apply_eq_comp, hlamh, map_smul, ih, smul_smul,
      pow_succ h, mul_apply_eq_comp, pow_succ']

theorem pMultiples_le_lamCombinations (hu : ∀ i, u i ∈ Zc) (hi : ∀ i g, u i g ∈ T)
    {F : Module.End ℚ_[p] (Fin n → ℚ_[p])} (hlamF : ∀ x, lam (F x) = (p : ℚ_[p]) • x)
    (hFlam : ∀ x, F (lam x) = lam (F x)) (hFT : ∀ x ∈ T, F x ∈ T)
    (hFZ : ∀ w ∈ Zc, (fun g => F (w g)) ∈ Zc) (m : ℕ) :
    pMultiples p d m ≤ lamCombinations ρ Zc T lam u m := by
  intro z hz
  choose y hy using hz
  refine ⟨fun g => (F ^ m) (∑ i, (y i : ℚ_[p]) • u i g),
    pow_mem_cocycles hFZ m _ (combination_mem' hu _),
    fun g => pow_mem_lat hFT m _ (combination_lat hi y g), 0, fun g => ?_⟩
  rw [lam_pow_F_pow hlamF hFlam, map_zero, sub_zero, add_zero, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hy i, smul_smul]
  simp

theorem lamCombinations_zero (hu : ∀ i, u i ∈ Zc) (hi : ∀ i g, u i g ∈ T) :
    lamCombinations ρ Zc T lam u 0 = ⊤ := by
  refine eq_top_iff.mpr fun z _ => ⟨fun g => ∑ i, (z i : ℚ_[p]) • u i g,
    combination_mem' hu _, combination_lat hi z, 0, fun g => ?_⟩
  simp

theorem lamCombinations_succ_le (hZlam : ∀ w ∈ Zc, (fun g => lam (w g)) ∈ Zc)
    (hTlam : ∀ x ∈ T, lam x ∈ T) (m : ℕ) :
    lamCombinations ρ Zc T lam u (m + 1) ≤ lamCombinations ρ Zc T lam u m := by
  rintro z ⟨w, hw, iw, x, hx⟩
  refine ⟨fun g => lam (w g), hZlam w hw, fun g => hTlam _ (iw g), x, fun g => ?_⟩
  rw [hx g, pow_succ, mul_apply_eq_comp]

theorem lamCombinations_antitone (hZlam : ∀ w ∈ Zc, (fun g => lam (w g)) ∈ Zc)
    (hTlam : ∀ x ∈ T, lam x ∈ T) : Antitone (lamCombinations ρ Zc T lam u) :=
  antitone_nat_of_succ_le (lamCombinations_succ_le hZlam hTlam)

theorem lamCombinations_relIndex {X : Type} (R : Set (G → X)) (hR : R.Finite)
    (red : (G → Fin n → ℚ_[p]) → G → X)
    (hred : ∀ w ∈ Zc, (∀ g, w g ∈ T) → red w ∈ R)
    (hfib : ∀ w ∈ Zc, ∀ w' ∈ Zc, (∀ g, w g ∈ T) → (∀ g, w' g ∈ T) → red w = red w' →
      ∃ t ∈ Zc, (∀ g, t g ∈ T) ∧ ∀ g, w' g - w g = lam (t g)) (m : ℕ) :
    (lamCombinations ρ Zc T lam u (m + 1)).relIndex (lamCombinations ρ Zc T lam u m) ≠ 0 ∧
      (lamCombinations ρ Zc T lam u (m + 1)).relIndex (lamCombinations ρ Zc T lam u m) ≤
        R.ncard := by
  have : Finite R := hR.to_subtype
  rw [← Nat.card_coe_set_eq]
  let φ : lamCombinations ρ Zc T lam u m → R := fun z =>
    ⟨red z.property.choose, hred _ z.property.choose_spec.1 z.property.choose_spec.2.1⟩
  refine B0198.RamifiedCharacters.relIndex_le_of_fibres φ fun a b e => ?_
  obtain ⟨hwa, iwa, xa, hxa⟩ := a.property.choose_spec
  obtain ⟨hwb, iwb, xb, hxb⟩ := b.property.choose_spec
  obtain ⟨t, ht, it, et⟩ := hfib _ hwa _ hwb iwa iwb (congrArg Subtype.val e)
  refine ⟨t, ht, it, xb - xa, fun g => ?_⟩
  simp only [Pi.add_apply, Pi.neg_apply, PadicInt.coe_add, PadicInt.coe_neg, add_smul, neg_smul,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, hxa g, hxb g, map_sub]
  rw [pow_succ, mul_apply_eq_comp, ← et g, map_sub]
  abel

theorem lamCombinations_index {X : Type} (R : Set (G → X)) (hR : R.Finite)
    (red : (G → Fin n → ℚ_[p]) → G → X)
    (hred : ∀ w ∈ Zc, (∀ g, w g ∈ T) → red w ∈ R)
    (hfib : ∀ w ∈ Zc, ∀ w' ∈ Zc, (∀ g, w g ∈ T) → (∀ g, w' g ∈ T) → red w = red w' →
      ∃ t ∈ Zc, (∀ g, t g ∈ T) ∧ ∀ g, w' g - w g = lam (t g))
    (hZlam : ∀ w ∈ Zc, (fun g => lam (w g)) ∈ Zc) (hTlam : ∀ x ∈ T, lam x ∈ T)
    (hu : ∀ i, u i ∈ Zc) (hi : ∀ i g, u i g ∈ T) (m : ℕ) :
    (lamCombinations ρ Zc T lam u m).index ≠ 0 ∧
      (lamCombinations ρ Zc T lam u m).index ≤ R.ncard ^ m := by
  induction m with
  | zero =>
    rw [lamCombinations_zero hu hi, AddSubgroup.index_top]
    simp
  | succ m ih =>
    obtain ⟨h0, h1⟩ := lamCombinations_relIndex (ρ := ρ) (u := u) R hR red hred hfib m
    rw [← AddSubgroup.relIndex_mul_index (lamCombinations_succ_le hZlam hTlam m)]
    refine ⟨mul_ne_zero h0 ih.1, ?_⟩
    rw [pow_succ']
    exact Nat.mul_le_mul h1 ih.2

theorem lamCombinations_descent {m : ℕ} {h : Module.End ℚ_[p] (Fin n → ℚ_[p])}
    (hlamh : ∀ x, (lam ^ (p - 1)) x = (p : ℚ_[p]) • h x) (hhT : ∀ x ∈ T, h x ∈ T)
    (hhZ : ∀ w ∈ Zc, (fun g => h (w g)) ∈ Zc)
    (hZlam : ∀ w ∈ Zc, (fun g => lam (w g)) ∈ Zc) (hTlam : ∀ x ∈ T, lam x ∈ T)
    (hdiv : ∀ z ∈ lamCombinations ρ Zc T lam u m, ∀ i, (p : ℤ_[p]) ∣ z i) (k : ℕ) :
    ∀ z ∈ lamCombinations ρ Zc T lam u (m + (p - 1) * k),
      ∃ y ∈ lamCombinations ρ Zc T lam u m, ∀ i, z i = (p : ℤ_[p]) ^ k * y i := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  induction k with
  | zero => exact fun z hz => ⟨z, by simpa using hz, fun i => by simp⟩
  | succ k ih =>
    intro z hz
    have hzm : z ∈ lamCombinations ρ Zc T lam u m :=
      lamCombinations_antitone hZlam hTlam (Nat.le_add_right m _) hz
    choose y hy using hdiv z hzm
    have hyk : y ∈ lamCombinations ρ Zc T lam u (m + (p - 1) * k) := by
      obtain ⟨w, hw, iw, x, hx⟩ := hz
      refine ⟨fun g => h (w g), hhZ w hw, fun g => hhT _ (iw g), (p : ℚ_[p])⁻¹ • x,
        fun g => ?_⟩
      have e : ∑ i, (z i : ℚ_[p]) • u i g = (p : ℚ_[p]) • ∑ i, (y i : ℚ_[p]) • u i g := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hy i, smul_smul]
        simp
      have e2 := hx g
      rw [e, show m + (p - 1) * (k + 1) = m + (p - 1) * k + (p - 1) by ring, pow_add,
        mul_apply_eq_comp, hlamh, map_smul] at e2
      have e3 := congrArg (fun v => (p : ℚ_[p])⁻¹ • v) e2
      simp only [smul_add, smul_smul, inv_mul_cancel₀ hp0, one_smul] at e3
      rw [e3, map_smul, smul_sub]
    obtain ⟨y', hy', ey⟩ := ih y hyk
    refine ⟨y', hy', fun i => ?_⟩
    rw [hy i, ey i, pow_succ]
    ring

theorem lamCombinations_nondivisible {X : Type} (R : Set (G → X)) (hR : R.Finite)
    (red : (G → Fin n → ℚ_[p]) → G → X)
    (hred : ∀ w ∈ Zc, (∀ g, w g ∈ T) → red w ∈ R)
    (hfib : ∀ w ∈ Zc, ∀ w' ∈ Zc, (∀ g, w g ∈ T) → (∀ g, w' g ∈ T) → red w = red w' →
      ∃ t ∈ Zc, (∀ g, t g ∈ T) ∧ ∀ g, w' g - w g = lam (t g))
    (hZlam : ∀ w ∈ Zc, (fun g => lam (w g)) ∈ Zc) (hTlam : ∀ x ∈ T, lam x ∈ T)
    {h : Module.End ℚ_[p] (Fin n → ℚ_[p])}
    (hlamh : ∀ x, (lam ^ (p - 1)) x = (p : ℚ_[p]) • h x) (hhT : ∀ x ∈ T, h x ∈ T)
    (hhZ : ∀ w ∈ Zc, (fun g => h (w g)) ∈ Zc)
    (hu : ∀ i, u i ∈ Zc) (hi : ∀ i g, u i g ∈ T) (hR1 : 1 ≤ R.ncard)
    (hN : R.ncard ^ (p - 1) < p ^ d) (m : ℕ) :
    ∃ z ∈ lamCombinations ρ Zc T lam u m, ¬ ∀ i, (p : ℤ_[p]) ∣ z i := by
  by_contra hc
  push Not at hc
  obtain ⟨k, hk⟩ := exists_pow_lt_pow (R.ncard ^ (p - 1)) (p ^ d) m hN
  have hle : lamCombinations ρ Zc T lam u (m + (p - 1) * k) ≤ pMultiples p d k := by
    intro z hz i
    obtain ⟨y, -, hy⟩ := lamCombinations_descent hlamh hhT hhZ hZlam hTlam hc k z hz
    exact ⟨y i, hy i⟩
  obtain ⟨h0, h1⟩ := lamCombinations_index R hR red hred hfib hZlam hTlam hu hi
    (m + (p - 1) * k)
  have h2 := card_le_index_of_le_pMultiples h0 hle
  have h3 : R.ncard ^ (m + (p - 1) * k) ≤ (R.ncard ^ (p - 1)) ^ (m + k) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hR1 (by
      have hp1 : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
      have := Nat.le_mul_of_pos_left m hp1
      rw [Nat.mul_add]
      exact Nat.add_le_add_right this _)
  have h4 : (p ^ k) ^ d = (p ^ d) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
  omega

theorem lamCombination_coboundary {h : Module.End ℚ_[p] (Fin n → ℚ_[p])}
    (hlamh : ∀ x, (lam ^ (p - 1)) x = (p : ℚ_[p]) • h x) (hhT : ∀ x ∈ T, h x ∈ T)
    (hTb : ∃ C, ∀ x ∈ T, ‖x‖ ≤ C)
    (z : Fin d → ℤ_[p]) (hz : ∀ m, z ∈ lamCombinations ρ Zc T lam u m) :
    ∃ x, ∀ g, ∑ i, (z i : ℚ_[p]) • u i g = ρ g x - x := by
  obtain ⟨C, hC⟩ := hTb
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 T.zero_mem)
  let δ : (Fin n → ℚ_[p]) →ₗ[ℚ_[p]] (G → Fin n → ℚ_[p]) :=
    { toFun := fun x g => ρ g x - x
      map_add' := fun x y => by
        funext g
        simp only [map_add, Pi.add_apply]
        abel
      map_smul' := fun c x => by
        funext g
        simp [smul_sub] }
  let B := LinearMap.range δ
  have closed : IsClosed (B : Set (G → Fin n → ℚ_[p])) := B.isClosed_of_finiteDimensional
  let U : G → Fin n → ℚ_[p] := fun g => ∑ i, (z i : ℚ_[p]) • u i g
  choose w hw iw x hx using fun k => hz ((p - 1) * k)
  have mem (k : ℕ) : (fun g => U g - (p : ℚ_[p]) ^ k • (h ^ k) (w k g)) ∈ B :=
    ⟨x k, funext fun g => by
      simp only [δ, LinearMap.coe_mk, AddHom.coe_mk, U, hx k g, lam_pow_mul_eq hlamh]
      abel⟩
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have lim : Tendsto (fun k => fun g => U g - (p : ℚ_[p]) ^ k • (h ^ k) (w k g)) atTop
      (𝓝 U) := by
    rw [tendsto_pi_nhds]
    intro g
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun k : ℕ => ((p : ℝ)⁻¹) ^ k * C) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hp1).mul_const C
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) h0
    rw [sub_sub_cancel_left, norm_neg, norm_smul, norm_pow, Padic.norm_p]
    exact mul_le_mul_of_nonneg_left (hC _ (pow_mem_lat hhT k _ (iw k g))) (by positivity)
  obtain ⟨y, hy⟩ := closed.mem_of_tendsto lim (Eventually.of_forall mem)
  exact ⟨y, fun g => (congrFun hy g).symm⟩

theorem lam_reduction_bound
    (hZlam : ∀ w ∈ Zc, (fun g => lam (w g)) ∈ Zc) (hTlam : ∀ x ∈ T, lam x ∈ T)
    {F : Module.End ℚ_[p] (Fin n → ℚ_[p])} (hlamF : ∀ x, lam (F x) = (p : ℚ_[p]) • x)
    (hFlam : ∀ x, F (lam x) = lam (F x)) (hFT : ∀ x ∈ T, F x ∈ T)
    (hFZ : ∀ w ∈ Zc, (fun g => F (w g)) ∈ Zc)
    {h : Module.End ℚ_[p] (Fin n → ℚ_[p])}
    (hlamh : ∀ x, (lam ^ (p - 1)) x = (p : ℚ_[p]) • h x) (hhT : ∀ x ∈ T, h x ∈ T)
    (hhZ : ∀ w ∈ Zc, (fun g => h (w g)) ∈ Zc) (hTb : ∃ C, ∀ x ∈ T, ‖x‖ ≤ C)
    (bounded : ∀ w ∈ Zc, ∃ c : ℚ_[p], c ≠ 0 ∧ ∀ g, c • w g ∈ T)
    {X : Type} (R : Set (G → X)) (hR : R.Finite) (red : (G → Fin n → ℚ_[p]) → G → X)
    (hred : ∀ w ∈ Zc, (∀ g, w g ∈ T) → red w ∈ R)
    (hfib : ∀ w ∈ Zc, ∀ w' ∈ Zc, (∀ g, w g ∈ T) → (∀ g, w' g ∈ T) → red w = red w' →
      ∃ t ∈ Zc, (∀ g, t g ∈ T) ∧ ∀ g, w' g - w g = lam (t g))
    (u : Fin d → G → Fin n → ℚ_[p]) (hu : ∀ i, u i ∈ Zc)
    (ind : ∀ c : Fin d → ℚ_[p], (∃ x, ∀ g, ∑ i, c i • u i g = ρ g x - x) → c = 0) :
    p ^ d ≤ R.ncard ^ (p - 1) := by
  choose c hc hci using fun i => bounded (u i) (hu i)
  let v : Fin d → G → Fin n → ℚ_[p] := fun i g => c i • u i g
  have hv : ∀ i, v i ∈ Zc := fun i => Zc.smul_mem (c i) (hu i)
  have hvi : ∀ i g, v i g ∈ T := fun i g => hci i g
  have indv : ∀ a : Fin d → ℚ_[p], (∃ x, ∀ g, ∑ i, a i • v i g = ρ g x - x) → a = 0 := by
    rintro a ⟨x, hx⟩
    have h0 := ind (fun i => a i * c i) ⟨x, fun g => by
      rw [← hx g]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [v, mul_smul]⟩
    funext i
    exact (mul_eq_zero.mp (congrFun h0 i)).resolve_right (hc i)
  have hR1 : 1 ≤ R.ncard :=
    (Set.ncard_pos hR).2 ⟨_, hred 0 Zc.zero_mem fun _ => T.zero_mem⟩
  by_contra hlt
  push Not at hlt
  have nonempty (m : ℕ) := lamCombinations_nondivisible (ρ := ρ) R hR red hred hfib hZlam hTlam
    hlamh hhT hhZ hv hvi hR1 hlt m
  have hclosed (m : ℕ) : IsClosed (lamCombinations ρ Zc T lam v m : Set (Fin d → ℤ_[p])) :=
    AddSubgroup.isClosed_of_isOpen _ (AddSubgroup.isOpen_mono
      (pMultiples_le_lamCombinations hv hvi hlamF hFlam hFT hFZ m) (pMultiples_isOpen d m))
  let t : ℕ → Set (Fin d → ℤ_[p]) := fun m =>
    (lamCombinations ρ Zc T lam v m : Set (Fin d → ℤ_[p])) ∩ (pMultiples p d 1 : Set _)ᶜ
  have closed (m : ℕ) : IsClosed (t m) :=
    (hclosed m).inter (pMultiples_isOpen d 1).isClosed_compl
  have inter := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t
    (fun m => Set.inter_subset_inter_left _ (lamCombinations_succ_le hZlam hTlam m))
    (fun m => by
      obtain ⟨z, hz, hnd⟩ := nonempty m
      exact ⟨z, hz, fun h => hnd fun i => by simpa using h i⟩)
    (closed 0).isCompact closed
  obtain ⟨z, hz⟩ := inter
  rw [Set.mem_iInter] at hz
  obtain ⟨x, hx⟩ := lamCombination_coboundary hlamh hhT hTb z fun m => (hz m).1
  have zero := indv (fun i => (z i : ℚ_[p])) ⟨x, hx⟩
  apply (hz 0).2
  intro i
  have : (z i : ℚ_[p]) = 0 := congrFun zero i
  have z0 : z i = 0 := PadicInt.ext this
  simp [z0]

end Dimension

end B0199.Moment
