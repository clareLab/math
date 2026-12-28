module

public import B0176.Series.PrincipalDimension
public import B0176.Series.PrincipalRank
public import B0176.Valuation.SphericalCriterion
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

@[expose] public section

noncomputable section

namespace B0176

open Matrix

universe u w

variable {K : Type u} [Field K] {Γ : AddSubgroup ℝ} {v : AddValuation K (WithTop Γ)}

section Discrete

variable {d : Γ} (hd : 0 < d) (hmin : ∀ g : Γ, 0 < g → d ≤ g)
include hd hmin

theorem eq_zsmul_of_least (g : Γ) : ∃ n : ℤ, g = n • d := by
  have hd' : (0 : ℝ) < d := hd
  let n : ℤ := ⌊(g : ℝ) / d⌋
  refine ⟨n, ?_⟩
  by_contra hne
  have h1 : (n : ℝ) ≤ (g : ℝ) / d := Int.floor_le _
  have h2 : (g : ℝ) / d < n + 1 := Int.lt_floor_add_one _
  have hr : ((g - n • d : Γ) : ℝ) = g - n * d := by
    rw [AddSubgroup.coe_sub, AddSubgroup.coe_zsmul, zsmul_eq_mul]
  have hpos : (0 : Γ) < g - n • d := by
    have h3 : (n : ℝ) * d ≤ g := by rwa [le_div_iff₀ hd'] at h1
    have h4 : ((g - n • d : Γ) : ℝ) ≠ 0 := by
      intro h0
      apply hne
      have : (g : ℝ) = ((n • d : Γ) : ℝ) := by
        rw [AddSubgroup.coe_zsmul, zsmul_eq_mul]
        rw [hr] at h0
        linarith
      exact Subtype.ext this
    show (0 : ℝ) < ((g - n • d : Γ) : ℝ)
    rw [hr] at h4 ⊢
    exact lt_of_le_of_ne (by linarith) (Ne.symm h4)
  have hle := hmin _ hpos
  have h5 : (d : ℝ) ≤ g - n * d := by rw [← hr]; exact hle
  have h6 : (g : ℝ) < (n + 1) * d := by rwa [div_lt_iff₀ hd'] at h2
  linarith

theorem exists_least_of_ideal (I : Ideal (integer v)) (hI : I ≠ ⊥) :
    ∃ x ∈ I, x ≠ 0 ∧ ∀ y ∈ I, y ≠ 0 → v (x : K) ≤ v (y : K) := by
  classical
  have hval : ∀ y : integer v, y ≠ 0 → ∃ n : ℕ, v (y : K) = ((n : ℤ) • d : Γ) := by
    intro y hy
    have hy0 : (y : K) ≠ 0 := fun h => hy (Subtype.ext h)
    obtain ⟨γ, hγ⟩ := WithTop.ne_top_iff_exists.mp ((v.ne_top_iff).mpr hy0)
    obtain ⟨n, hn⟩ := eq_zsmul_of_least hd hmin γ
    have hγ0 : (0 : Γ) ≤ γ := by
      have : (0 : WithTop Γ) ≤ v (y : K) := y.2
      rw [← hγ] at this
      exact_mod_cast this
    have hn0 : 0 ≤ n := by
      have h1 : (0 : ℝ) ≤ (γ : ℝ) := hγ0
      rw [hn, AddSubgroup.coe_zsmul, zsmul_eq_mul] at h1
      have hd' : (0 : ℝ) < d := hd
      by_contra hneg
      push Not at hneg
      have : (n : ℝ) < 0 := by exact_mod_cast hneg
      nlinarith
    refine ⟨n.toNat, ?_⟩
    rw [← hγ, hn, Int.toNat_of_nonneg hn0]
  obtain ⟨y₁, hy₁, hy₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hex : ∃ n : ℕ, ∃ y ∈ I, y ≠ 0 ∧ v (y : K) = ((n : ℤ) • d : Γ) := by
    obtain ⟨n, hn⟩ := hval y₁ hy₁0
    exact ⟨n, y₁, hy₁, hy₁0, hn⟩
  obtain ⟨x, hxI, hx0, hxv⟩ := Nat.find_spec hex
  refine ⟨x, hxI, hx0, fun y hyI hy0 => ?_⟩
  obtain ⟨m, hm⟩ := hval y hy0
  have hle : Nat.find hex ≤ m := Nat.find_min' hex ⟨y, hyI, hy0, hm⟩
  rw [hxv, hm, WithTop.coe_le_coe]
  show ((((Nat.find hex : ℕ) : ℤ) • d : Γ) : ℝ) ≤ (((m : ℤ) • d : Γ) : ℝ)
  rw [AddSubgroup.coe_zsmul, AddSubgroup.coe_zsmul, zsmul_eq_mul, zsmul_eq_mul]
  have hd' : (0 : ℝ) < d := hd
  have : ((Nat.find hex : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle
  push_cast
  nlinarith

theorem isPrincipalIdealRing_integer : IsPrincipalIdealRing (integer v) := by
  refine ⟨fun I => ?_⟩
  by_cases hI : I = ⊥
  · exact ⟨⟨0, by rw [hI, Submodule.span_singleton_eq_bot.mpr rfl]⟩⟩
  obtain ⟨x, hxI, hx0, hmin'⟩ := exists_least_of_ideal hd hmin I hI
  refine ⟨⟨x, le_antisymm (fun y hy => ?_) ((Ideal.span_singleton_le_iff_mem I).mpr hxI)⟩⟩
  rw [Ideal.submodule_span_eq, Ideal.mem_span_singleton']
  by_cases hy0 : y = 0
  · exact ⟨0, by rw [hy0, zero_mul]⟩
  exact exists_mul_eq_of_le v hx0 (hmin' y hy hy0)

end Discrete

theorem isFractionRing_integer : IsFractionRing (integer v) K := by
  refine (isLocalization_iff (nonZeroDivisors (integer v)) K).mpr
    ⟨fun y => ?_, fun z => ?_, fun {x y} h => ⟨1, ?_⟩⟩
  · refine Ne.isUnit fun h0 => nonZeroDivisors.ne_zero y.2 (Subtype.ext h0)
  · by_cases hz : z ∈ integer v
    · refine ⟨(⟨z, hz⟩, 1), ?_⟩
      simp only [OneMemClass.coe_one, map_one, mul_one]
      rfl
    · have hz0 : z ≠ 0 := fun h => hz (h ▸ (integer v).zero_mem)
      have hinv : z⁻¹ ∈ integer v := by
        by_contra hinv
        have h1 : v z < 0 := lt_of_not_ge hz
        have h2 : v z⁻¹ < 0 := lt_of_not_ge hinv
        have h3 : v (z * z⁻¹) = 0 := by rw [mul_inv_cancel₀ hz0, v.map_one]
        rw [v.map_mul] at h3
        obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp ((v.ne_top_iff).mpr hz0)
        obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp ((v.ne_top_iff).mpr (inv_ne_zero hz0))
        rw [← ha, ← hb, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_eq_coe] at h3
        rw [← ha, ← WithTop.coe_zero, WithTop.coe_lt_coe] at h1
        rw [← hb, ← WithTop.coe_zero, WithTop.coe_lt_coe] at h2
        have h4 := add_lt_add h1 h2
        rw [h3, add_zero] at h4
        exact lt_irrefl _ h4
      have hmem : (⟨z⁻¹, hinv⟩ : integer v) ∈ nonZeroDivisors (integer v) :=
        mem_nonZeroDivisors_of_ne_zero fun h => inv_ne_zero hz0 (congrArg Subtype.val h)
      refine ⟨(1, ⟨_, hmem⟩), ?_⟩
      show z * z⁻¹ = algebraMap (integer v) K 1
      rw [map_one, mul_inv_cancel₀ hz0]
  · have : x = y := Subtype.ext h
    rw [this]

theorem not_isField_integer {t : K} (ht : 0 < v t) (htop : v t ≠ ⊤) : ¬ IsField (integer v) := by
  intro hF
  have htV : t ∈ integer v := ht.le
  have ht0 : (⟨t, htV⟩ : integer v) ≠ 0 := fun h => (v.ne_top_iff).mp htop (congrArg Subtype.val h)
  obtain ⟨s, hs⟩ := hF.mul_inv_cancel ht0
  have h1 := congrArg (fun y : integer v => v (y : K)) hs
  simp only [Subring.coe_mul, Subring.coe_one, v.map_mul, v.map_one] at h1
  have h2 : 0 < v t + v (s : K) := lt_of_lt_of_le ht (le_add_of_nonneg_right s.2)
  rw [h1] at h2
  exact lt_irrefl _ h2

section Dense

theorem exists_pos_lt [Nontrivial Γ] (hnd : ¬ ∃ d : Γ, 0 < d ∧ ∀ g : Γ, 0 < g → d ≤ g) {ε : ℝ}
    (hε : 0 < ε) : ∃ g : Γ, (0 : ℝ) < g ∧ (g : ℝ) < ε := by
  push Not at hnd
  obtain ⟨g₀, hg₀⟩ : ∃ g : Γ, 0 < g := by
    obtain ⟨g, hg⟩ := exists_ne (0 : Γ)
    rcases lt_or_gt_of_ne hg with h | h
    · exact ⟨-g, neg_pos.mpr h⟩
    · exact ⟨g, h⟩
  have hhalf : ∀ n : ℕ, ∃ g : Γ, 0 < g ∧ (g : ℝ) ≤ g₀ / 2 ^ n := by
    intro n
    induction n with
    | zero => exact ⟨g₀, hg₀, by simp⟩
    | succ n ih =>
      obtain ⟨g, hg, hgle⟩ := ih
      obtain ⟨g', hg', hg'lt⟩ := hnd g hg
      refine ⟨min g' (g - g'), lt_min hg' (sub_pos.mpr hg'lt), ?_⟩
      have h1 : ((min g' (g - g') : Γ) : ℝ) ≤ g' := by exact_mod_cast min_le_left _ _
      have h2 : ((min g' (g - g') : Γ) : ℝ) ≤ (g : ℝ) - g' := by
        have := min_le_right g' (g - g')
        have h3 : ((min g' (g - g') : Γ) : ℝ) ≤ ((g - g' : Γ) : ℝ) := by exact_mod_cast this
        rwa [AddSubgroup.coe_sub] at h3
      rw [pow_succ]
      have h4 : ((min g' (g - g') : Γ) : ℝ) ≤ (g : ℝ) / 2 := by linarith
      calc ((min g' (g - g') : Γ) : ℝ) ≤ (g : ℝ) / 2 := h4
        _ ≤ g₀ / 2 ^ n / 2 := by linarith
        _ = g₀ / (2 ^ n * 2) := by ring
  have hg₀' : (0 : ℝ) < g₀ := hg₀
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((g₀ : ℝ) / ε) one_lt_two
  obtain ⟨g, hg, hgle⟩ := hhalf n
  refine ⟨g, hg, lt_of_le_of_lt hgle ?_⟩
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_lt_iff₀ h2n]
  rw [div_lt_iff₀ hε] at hn
  linarith

theorem exists_between_approx [Nontrivial Γ]
    (hnd : ¬ ∃ d : Γ, 0 < d ∧ ∀ g : Γ, 0 < g → d ≤ g) {t : ℝ} (ht : ∀ g : Γ, (g : ℝ) ≠ t)
    {ε : ℝ} (hε : 0 < ε) :
    (∃ g : Γ, t - ε < g ∧ (g : ℝ) < t) ∧ ∃ g : Γ, t < g ∧ (g : ℝ) < t + ε := by
  obtain ⟨h, hh, hhε⟩ := exists_pos_lt hnd hε
  let n : ℤ := ⌊t / h⌋
  have h1 : (n : ℝ) ≤ t / h := Int.floor_le _
  have h2 : t / h < n + 1 := Int.lt_floor_add_one _
  have h3 : (n : ℝ) * h ≤ t := by rwa [le_div_iff₀ hh] at h1
  have h4 : t < (n + 1) * h := by rwa [div_lt_iff₀ hh] at h2
  have hc : ((n • h : Γ) : ℝ) = n * h := by rw [AddSubgroup.coe_zsmul, zsmul_eq_mul]
  have hc' : ((n • h + h : Γ) : ℝ) = (n + 1) * h := by
    rw [AddSubgroup.coe_add, hc]
    ring
  refine ⟨⟨n • h, by rw [hc]; nlinarith, ?_⟩, ⟨n • h + h, ?_, by rw [hc']; nlinarith⟩⟩
  · rw [hc]
    exact lt_of_le_of_ne h3 (fun he => ht (n • h) (by rw [hc]; exact he))
  · rw [hc']
    exact h4

theorem not_interpolationOver_of_dense [Nontrivial Γ]
    (hnd : ¬ ∃ d : Γ, 0 < d ∧ ∀ g : Γ, 0 < g → d ≤ g) (hne : Γ ≠ ⊤) :
    ¬ InterpolationOver Γ ℕ := by
  intro hI
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t ∉ Γ := by
    by_contra h
    push Not at h
    exact hne (eq_top_iff.mpr fun x _ => h x)
  have ht' : ∀ g : Γ, (g : ℝ) ≠ t := fun g hg => ht (hg ▸ g.2)
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => by positivity
  choose α hα1 hα2 using fun n : ℕ => (exists_between_approx hnd ht' (hpos n)).1
  choose β hβ1 hβ2 using fun n : ℕ => (exists_between_approx hnd ht' (hpos n)).2
  obtain ⟨γ, hγ1, hγ2⟩ := hI α β fun i j => by
    have : (α i : ℝ) ≤ β j := by linarith [hα2 i, hβ1 j]
    exact_mod_cast this
  have hlow : t ≤ (γ : ℝ) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (t - γ))
    have hpos' : 0 < t - γ := by linarith
    have h1 : (α n : ℝ) ≤ γ := by exact_mod_cast hγ1 n
    have h2 : 1 / ((n : ℝ) + 1) < t - γ := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hpos'] at hn
      nlinarith
    linarith [hα1 n]
  have hup : (γ : ℝ) ≤ t := by
    by_contra hlt
    push Not at hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ((γ : ℝ) - t))
    have hpos' : 0 < (γ : ℝ) - t := by linarith
    have h1 : (γ : ℝ) ≤ β n := by exact_mod_cast hγ2 n
    have h2 : 1 / ((n : ℝ) + 1) < (γ : ℝ) - t := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hpos'] at hn
      nlinarith
    linarith [hβ2 n]
  exact ht' γ (le_antisymm hup hlow)

end Dense

section Chains

theorem ball_subset_of_le {T : Set (K × Γ)}
    (hT : IsChain (fun p q => closedBall v p.1 p.2 ⊆ closedBall v q.1 q.2) T) {p q : K × Γ}
    (hp : p ∈ T) (hq : q ∈ T) (hle : p.2 ≤ q.2) : closedBall v q.1 q.2 ⊆ closedBall v p.1 p.2 := by
  have hself : ∀ r : K × Γ, r.1 ∈ closedBall v r.1 r.2 := fun r => by
    show ((r.2 : Γ) : WithTop Γ) ≤ v (r.1 - r.1)
    rw [sub_self, v.map_zero]
    exact le_top
  by_cases hpq : p = q
  · rw [hpq]
  rcases hT hp hq hpq with h | h
  · exact closedBall_subset (h (hself p)) (hself p) hle
  · exact h

theorem not_nestedBallsCondition (hT : ¬ BoundedBallChainsIntersect v) :
    ¬ NestedBallsCondition v := by
  classical
  intro hN
  simp only [BoundedBallChainsIntersect, not_forall] at hT
  obtain ⟨T, hchain, hbdd, hno⟩ := hT
  push Not at hno
  have hne : T.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    obtain ⟨p, hp, -⟩ := hno 0
    rw [h] at hp
    exact hp
  have hnomax : ∀ p ∈ T, ∃ q ∈ T, p.2 < q.2 := by
    intro p hp
    by_contra h
    push Not at h
    obtain ⟨q, hq, hpq⟩ := hno p.1
    apply hpq
    have hsub := ball_subset_of_le hchain hq hp (h q hq)
    have hself : p.1 ∈ closedBall v p.1 p.2 := by
      show ((p.2 : Γ) : WithTop Γ) ≤ v (p.1 - p.1)
      rw [sub_self, v.map_zero]
      exact le_top
    rcases eq_or_ne p q with hpq' | hpq'
    · rw [← hpq']
      exact hself
    rcases hchain hp hq hpq' with h' | h'
    · exact h' hself
    · have hq1 : q.1 ∈ closedBall v p.1 p.2 := h' (by
        show ((q.2 : Γ) : WithTop Γ) ≤ v (q.1 - q.1)
        rw [sub_self, v.map_zero]
        exact le_top)
      have hq1' : (p.2 : WithTop Γ) ≤ v (q.1 - p.1) := hq1
      show ((q.2 : Γ) : WithTop Γ) ≤ v (p.1 - q.1)
      rw [v.map_sub_swap]
      exact le_trans (WithTop.coe_le_coe.mpr (h q hq)) hq1'
  let S : Set ℝ := (fun p : K × Γ => ((p.2 : Γ) : ℝ)) '' T
  have hSne : S.Nonempty := hne.image _
  have hSbdd : BddAbove S := by
    obtain ⟨B, hB⟩ := hbdd
    refine ⟨(B : ℝ), ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact_mod_cast hB ⟨p, hp, rfl⟩
  have hlt : ∀ p ∈ T, ((p.2 : Γ) : ℝ) < sSup S := by
    intro p hp
    obtain ⟨q, hq, hpq⟩ := hnomax p hp
    have h1 : ((q.2 : Γ) : ℝ) ≤ sSup S := le_csSup hSbdd ⟨q, hq, rfl⟩
    have h2 : ((p.2 : Γ) : ℝ) < q.2 := hpq
    linarith
  have hnext : ∀ p ∈ T, ∀ n : ℕ, ∃ q ∈ T, p.2 < q.2 ∧ sSup S - 1 / ((n : ℝ) + 1) < q.2 := by
    intro p hp n
    have hr : max ((p.2 : Γ) : ℝ) (sSup S - 1 / ((n : ℝ) + 1)) < sSup S :=
      max_lt (hlt p hp) (by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith)
    obtain ⟨_, ⟨q, hq, rfl⟩, hlt'⟩ := exists_lt_of_lt_csSup hSne hr
    refine ⟨q, hq, ?_, lt_of_le_of_lt (le_max_right _ _) hlt'⟩
    have : ((p.2 : Γ) : ℝ) < q.2 := lt_of_le_of_lt (le_max_left _ _) hlt'
    exact_mod_cast this
  choose nxt hnxtT hnxt1 hnxt2 using hnext
  obtain ⟨p₀, hp₀⟩ := hne
  let seq : ℕ → {p // p ∈ T} := fun n => Nat.rec ⟨p₀, hp₀⟩
    (fun k s => ⟨nxt s.1 s.2 k, hnxtT s.1 s.2 k⟩) n
  have hseq : ∀ n, (seq (n + 1)).1 = nxt (seq n).1 (seq n).2 n := fun n => rfl
  let c : ℕ → K := fun n => (seq n).1.1
  let ρ : ℕ → Γ := fun n => (seq n).1.2
  have hρ : ∀ n, ρ n < ρ (n + 1) := fun n => by
    show (seq n).1.2 < (seq (n + 1)).1.2
    rw [hseq]
    exact hnxt1 _ _ n
  have hρ2 : ∀ n : ℕ, sSup S - 1 / ((n : ℝ) + 1) < ((ρ (n + 1) : Γ) : ℝ) := fun n => by
    show sSup S - 1 / ((n : ℝ) + 1) < (((seq (n + 1)).1.2 : Γ) : ℝ)
    rw [hseq]
    exact hnxt2 _ _ n
  have hanti : Antitone fun n => closedBall v (c n) (ρ n) :=
    antitone_nat_of_succ_le fun n =>
      ball_subset_of_le hchain (seq n).2 (seq (n + 1)).2 (hρ n).le
  have hbddρ : BddAbove (Set.range ρ) := by
    obtain ⟨B, hB⟩ := hbdd
    exact ⟨B, by rintro _ ⟨n, rfl⟩; exact hB ⟨_, (seq n).2, rfl⟩⟩
  have hempty : (⋂ n, closedBall v (c n) (ρ n)) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨q, hq, hxq⟩ := hno x
    apply hxq
    have hq' := hlt q hq
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (sSup S - q.2))
    have hpos : 0 < sSup S - ((q.2 : Γ) : ℝ) := by linarith
    have h1 : 1 / ((n : ℝ) + 1) < sSup S - q.2 := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hpos] at hn
      nlinarith
    have h2 : ((q.2 : Γ) : ℝ) < ρ (n + 1) := by linarith [hρ2 n]
    exact ball_subset_of_le hchain hq (seq (n + 1)).2 (by exact_mod_cast h2.le) (hx (n + 1))
  obtain ⟨D, η, N, -, hD1, hD2⟩ := hN c ρ hanti hbddρ hempty
  have he : ρ (N + 1) - ρ N ∈ D := by
    have := D.sub_mem (hD1 (N + 1) (by omega)) (hD1 N le_rfl)
    rwa [sub_sub_sub_cancel_right] at this
  have hepos : (0 : ℝ) < ((ρ (N + 1) - ρ N : Γ) : ℝ) := by
    have := hρ N
    rw [AddSubgroup.coe_sub]
    have h' : ((ρ N : Γ) : ℝ) < ρ (N + 1) := this
    linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((sSup S - η) / ((ρ (N + 1) - ρ N : Γ) : ℝ))
  obtain ⟨n, -, hn⟩ := hD2 (k • (ρ (N + 1) - ρ N)) (D.nsmul_mem he k)
  have h1 : ((η + k • (ρ (N + 1) - ρ N) : Γ) : ℝ) ≤ ρ n := by exact_mod_cast hn
  rw [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, nsmul_eq_mul] at h1
  rw [div_lt_iff₀ hepos] at hk
  have h2 : ((ρ n : Γ) : ℝ) < sSup S := hlt _ (seq n).2
  linarith

end Chains

namespace Series

variable {X : Type w}

theorem isSylvesterDomain_of_innerRanksPreserved (h : InnerRanksPreserved v X) :
    IsSylvesterDomain (Series (integer v) X) := by
  refine ⟨⟨0, 1, fun h0 => ?_⟩, fun {a b c} P Q hPQ => ?_⟩
  · have h1 := congrArg (fun f : Series (integer v) X => f.coeff []) h0
    simp [coeff_one] at h1
  · have h2 := (isSylvesterDomain (K := K) (X := X)).2
      (P.map (map (Subtype.val : integer v → K))) (Q.map (map (Subtype.val : integer v → K)))
      (by rw [← matrix_map_val_mul, hPQ]; exact Matrix.map_zero _ (by ext w; rfl))
    rwa [← h, ← h] at h2

end Series

end B0176
