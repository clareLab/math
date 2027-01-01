module

public import B0177.Length.Threshold
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0177

open LinearMap Submodule

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]

theorem apply_eq_of_commutator {T J : Module.End R V} (h : (T + 1) * J = J * T) (x : V) :
    T (J x) = J ((T - 1) x) := by
  have hx := LinearMap.congr_fun h x
  simp only [mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self] at hx
  rw [LinearMap.sub_apply, one_apply_eq_self, map_sub, ← hx, add_sub_cancel_right]

theorem shift_apply_eq_of_commutator {T J : Module.End R V} (h : (T + 1) * J = J * T) (c : R)
    (x : V) : (T + (c + 1) • 1) (J x) = J ((T + c • 1) x) :=
  intertwine_shift_apply (by rw [h, sub_self, LinearMap.zero_apply]) c

theorem map_le_kerSqShift_of_commutator {T J : Module.End R V} (h : (T + 1) * J = J * T)
    (c : R) : (kerSqShift T c).map J ≤ kerSqShift T (c + 1) := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' : (T + c • 1) ((T + c • 1) x) = 0 := hx
  show (T + (c + 1) • 1) ((T + (c + 1) • 1) (J x)) = 0
  rw [shift_apply_eq_of_commutator h, shift_apply_eq_of_commutator h, hx', map_zero]

variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_logCard_rangeInfKer_eq_two_mul [Finite V] (hV : ∃ k, Nat.card V = p ^ k)
    (hu : ∀ j : ℕ, 0 < j → j < p → IsUnit (j : R)) (T J₁ J₂ : Module.End R V) {q : ℕ}
    (hq : q + 1 = p) (hq1 : 1 ≤ q)
    (hS : partialSup (fun j => kerSqShift T (j : R)) (q + 1) = ⊤)
    (h₁ : (T + 1) * J₁ = J₁ * T) (h₂ : (T + 1) * J₂ = J₂ * T)
    (hd : (range T).prod (range T) ⊓ ker (J₁.coprod J₂) = ⊥)
    (hb₁ : logCard p (kerSqShift T (q : R)) = 2 ^ p)
    (hb₂ : logCard p (kerSqShift T ((q + 1 : ℕ) : R)) = 2 ^ (p + 1)) :
    ∃ G : Submodule R V, logCard p (rangeInfKer T) = 2 * logCard p G := by
  obtain ⟨k, hk⟩ := hV
  have hV2 := pow_card_prod hk
  have hcast : ((q + 1 : ℕ) : R) = (q : R) + 1 := Nat.cast_add_one q
  have hcu : IsUnit (-(q : R)) := (hu q (by omega) (by omega)).neg
  have hTinj : kerSqShift T (q : R) ⊓ ker T = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
    refine eq_zero_of_mem_kerSqShift hcu hx1 ?_
    rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
    exact hx2
  have hTB : (kerSqShift T (q : R)).map T = kerSqShift T (q : R) :=
    eq_of_le_of_logCard_le ⟨k, hk⟩ (map_kerSqShift_le (Commute.refl T) _)
      (by rw [logCard_map_eq ⟨k, hk⟩ ⟨k, hk⟩ T hTinj])
  have hBrange : kerSqShift T (q : R) ≤ range T :=
    calc kerSqShift T (q : R) = (kerSqShift T (q : R)).map T := hTB.symm
      _ ≤ range T := LinearMap.map_le_range
  set B := kerSqShift T (q : R) with hBdef
  set Φ := J₁.coprod J₂ with hΦ
  have hPΦ : B.prod B ⊓ ker Φ = ⊥ :=
    le_bot_iff.1 ((inf_le_inf_right _ (prod_le_prod hBrange hBrange)).trans hd.le)
  have hmapP : (B.prod B).map Φ = kerSqShift T ((q + 1 : ℕ) : R) := by
    have hle : (B.prod B).map Φ ≤ kerSqShift T ((q + 1 : ℕ) : R) := by
      rw [hΦ, LinearMap.map_coprod_prod, hcast]
      exact sup_le (map_le_kerSqShift_of_commutator h₁ _) (map_le_kerSqShift_of_commutator h₂ _)
    refine eq_of_le_of_logCard_le ⟨k, hk⟩ hle ?_
    rw [logCard_map_eq hV2 ⟨k, hk⟩ Φ hPΦ, logCard_prod ⟨k, hk⟩ ⟨k, hk⟩, hb₂, hb₁,
      pow_succ]
    omega
  have hTΦ : ∀ u : V × V, T (Φ u) = Φ (((T - 1).prodMap (T - 1)) u) := by
    intro u
    rw [hΦ, LinearMap.coprod_apply, LinearMap.coprod_apply, LinearMap.prodMap_apply, map_add,
      apply_eq_of_commutator h₁, apply_eq_of_commutator h₂]
  have hcomm1 : Commute (T - 1) T := (Commute.refl T).sub_left (Commute.one_left T)
  have hB1 : B.map (T - 1) ≤ B := map_kerSqShift_le hcomm1 _
  set G := B.map (T - 1) ⊓ ker (T - 1) with hGdef
  have hGP : G.prod G ≤ B.prod B :=
    prod_le_prod (inf_le_left.trans hB1) (inf_le_left.trans hB1)
  have hcommTT : Commute (T * T) T := (Commute.refl T).mul_left (Commute.refl T)
  have hdisj1 : partialSup (fun j => kerSqShift T (j : R)) q ⊓
      kerSqShift T ((q + 1 : ℕ) : R) = ⊥ :=
    partialSup_inf_kerSqShift T q _ fun i h1 h2 =>
      isUnit_natCast_sub hu (by omega) (by omega) (by omega)
  have hdisj0 : partialSup (fun j => kerSqShift T (j : R)) q ⊓ kerSqShift T ((0 : ℕ) : R) = ⊥ :=
    partialSup_inf_kerSqShift T q _ fun i h1 h2 =>
      isUnit_natCast_sub hu (by omega) (by omega) (by omega)
  have hrange : rangeInfKer T = (G.prod G).map Φ := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
      obtain ⟨y, rfl⟩ := LinearMap.mem_range.1 hx1
      have hy : y ∈ partialSup (fun j => kerSqShift T (j : R)) q ⊔
          kerSqShift T ((q + 1 : ℕ) : R) := by
        have : y ∈ partialSup (fun j => kerSqShift T (j : R)) (q + 1) := by
          rw [hS]
          exact Submodule.mem_top
        exact this
      obtain ⟨s, hs, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
      have hTT : T (T s) + T (T b) = 0 := by
        have := LinearMap.mem_ker.1 hx2
        rwa [map_add, map_add] at this
      have hTTb : T (T b) ∈ kerSqShift T ((q + 1 : ℕ) : R) :=
        map_kerSqShift_le hcommTT _ (Submodule.mem_map_of_mem hb)
      have hTTs : T (T s) ∈ partialSup (fun j => kerSqShift T (j : R)) q :=
        map_partialSup_le hcommTT q (Submodule.mem_map_of_mem hs)
      have hTTs' : T (T s) ∈ kerSqShift T ((q + 1 : ℕ) : R) := by
        rw [eq_neg_of_add_eq_zero_left hTT]
        exact Submodule.neg_mem _ hTTb
      have hTTs0 : T (T s) = 0 := by
        have := Submodule.mem_inf.2 ⟨hTTs, hTTs'⟩
        rw [hdisj1] at this
        exact (Submodule.mem_bot R).1 this
      have hs0 : s = 0 := by
        have h0 : s ∈ kerSqShift T ((0 : ℕ) : R) := by
          show ((T + ((0 : ℕ) : R) • 1) * (T + ((0 : ℕ) : R) • 1)) s = 0
          simp only [Nat.cast_zero, zero_smul, add_zero, mul_apply_eq_comp]
          exact hTTs0
        have := Submodule.mem_inf.2 ⟨hs, h0⟩
        rw [hdisj0] at this
        exact (Submodule.mem_bot R).1 this
      subst hs0
      rw [zero_add] at hx2 ⊢
      rw [← hmapP] at hb
      obtain ⟨u, hu', rfl⟩ := hb
      have hMM : ((T - 1).prodMap (T - 1)) (((T - 1).prodMap (T - 1)) u) = 0 := by
        have hmem : ((T - 1).prodMap (T - 1)) (((T - 1).prodMap (T - 1)) u) ∈ B.prod B := by
          have hu1 := (Submodule.mem_prod.1 hu').1
          have hu2 := (Submodule.mem_prod.1 hu').2
          refine Submodule.mem_prod.2 ⟨?_, ?_⟩
          · exact hB1 (Submodule.mem_map_of_mem (hB1 (Submodule.mem_map_of_mem hu1)))
          · exact hB1 (Submodule.mem_map_of_mem (hB1 (Submodule.mem_map_of_mem hu2)))
        have hker : Φ (((T - 1).prodMap (T - 1)) (((T - 1).prodMap (T - 1)) u)) = 0 := by
          rw [← hTΦ, ← hTΦ]
          exact LinearMap.mem_ker.1 hx2
        have := Submodule.mem_inf.2 ⟨hmem, LinearMap.mem_ker.2 hker⟩
        rw [hPΦ] at this
        exact (Submodule.mem_bot R).1 this
      rw [hTΦ]
      refine Submodule.mem_map_of_mem (Submodule.mem_prod.2 ⟨?_, ?_⟩)
      · refine Submodule.mem_inf.2 ⟨Submodule.mem_map_of_mem (Submodule.mem_prod.1 hu').1, ?_⟩
        exact LinearMap.mem_ker.2 (congrArg Prod.fst hMM)
      · refine Submodule.mem_inf.2 ⟨Submodule.mem_map_of_mem (Submodule.mem_prod.1 hu').2, ?_⟩
        exact LinearMap.mem_ker.2 (congrArg Prod.snd hMM)
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨hw1, hw2⟩ := Submodule.mem_prod.1 hw
      obtain ⟨⟨u₁, -, hu₁⟩, hk₁⟩ := Submodule.mem_inf.1 hw1
      obtain ⟨⟨u₂, -, hu₂⟩, hk₂⟩ := Submodule.mem_inf.1 hw2
      have hw' : w = ((T - 1).prodMap (T - 1)) (u₁, u₂) := by
        simp [hu₁, hu₂]
      refine Submodule.mem_inf.2 ⟨LinearMap.mem_range.2 ⟨Φ (u₁, u₂), by rw [hTΦ, ← hw']⟩, ?_⟩
      rw [LinearMap.mem_ker, hTΦ, LinearMap.prodMap_apply, LinearMap.mem_ker.1 hk₁,
        LinearMap.mem_ker.1 hk₂, Prod.mk_zero_zero, map_zero]
  refine ⟨G, ?_⟩
  have hker : G.prod G ⊓ ker Φ = ⊥ := le_bot_iff.1 ((inf_le_inf_right _ hGP).trans hPΦ.le)
  rw [hrange, logCard_map_eq hV2 ⟨k, hk⟩ Φ hker, logCard_prod ⟨k, hk⟩ ⟨k, hk⟩, two_mul]

theorem le_of_defectBound_lt [Finite V] (hu : ∀ j : ℕ, 0 < j → j < p → IsUnit (j : R))
    (T J₁ J₂ : Module.End R V) {n : ℕ} (hn : Nat.card V = p ^ (2 * n))
    (h : defectBound p T J₁ J₂ < logCard p (rangeInfKer T)) : 2 ^ (p + 1) - 1 ≤ n := by
  have hV : ∃ k, Nat.card V = p ^ k := ⟨_, hn⟩
  obtain ⟨r, hr⟩ : ∃ r, p = r + 2 := ⟨p - 2, by have := hp.out.two_le; omega⟩
  have hchain := le_logCard_rangeInfKer hV hu T J₁ J₂ h
  have hb : ∀ j : ℕ, 2 * logCard p (rangeInfKer (T + (j : R) • 1)) ≤
      logCard p (kerSqShift T (j : R)) := fun j => two_mul_logCard_le_kerSqShift hV T j
  have hsum := logCard_partialSup hV T hu (le_refl p)
  have htop' : logCard p (⊤ : Submodule R V) = 2 * n := by
    rw [logCard_top, hn, Nat.log_pow hp.out.one_lt]
  have htop : logCard p (partialSup (fun j => kerSqShift T (j : R)) p) ≤ 2 * n :=
    htop' ▸ logCard_mono hV le_top
  have hgeom := sum_range_two_pow_succ p
  set C := defectBound p T J₁ J₂ with hCdef
  have hlow : ∑ i ∈ Finset.range p, (2 * C + 2 * 2 ^ (i + 1)) ≤
      ∑ i ∈ Finset.range p, logCard p (kerSqShift T ((i + 1 : ℕ) : R)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have := hchain (i + 1) (by simp at hi; omega)
    have := hb (i + 1)
    omega
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    ← Finset.mul_sum] at hlow
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨X, hX⟩ : ∃ X, X = p * (2 * C) := ⟨_, rfl⟩
  rw [← hX] at hlow
  have hX0 : X = 0 := by omega
  have hC0 : C = 0 := by
    rw [hX] at hX0
    rcases Nat.mul_eq_zero.1 hX0 with h0 | h0 <;> omega
  have hle : ∀ i ∈ Finset.range p, 2 * 2 ^ (i + 1) ≤
      logCard p (kerSqShift T ((i + 1 : ℕ) : R)) := by
    intro i hi
    have := hchain (i + 1) (by simp at hi; omega)
    have := hb (i + 1)
    omega
  have hEq : ∀ i ∈ Finset.range p, 2 * 2 ^ (i + 1) =
      logCard p (kerSqShift T ((i + 1 : ℕ) : R)) := by
    refine (Finset.sum_eq_sum_iff_of_le hle).1 (le_antisymm (Finset.sum_le_sum hle) ?_)
    rw [← Finset.mul_sum]
    omega
  have hsumEq : ∑ i ∈ Finset.range p, logCard p (kerSqShift T ((i + 1 : ℕ) : R)) =
      2 * ∑ i ∈ Finset.range p, 2 ^ (i + 1) := by
    rw [Finset.mul_sum]
    exact (Finset.sum_congr rfl hEq).symm
  have hStop : partialSup (fun j => kerSqShift T (j : R)) p = ⊤ :=
    eq_of_le_of_logCard_le hV le_top (by omega)
  have hV2 := pow_card_prod hn
  have hCdef' := hCdef
  unfold defectBound at hCdef'
  have hd : (range T).prod (range T) ⊓ ker (J₁.coprod J₂) = ⊥ :=
    eq_bot_of_logCard_eq_zero hV2 (by omega)
  have hR : ∀ J : Module.End R V, logCard p (range ((T + 1) * J - J * T)) = 0 →
      (T + 1) * J = J * T := by
    intro J hJ
    exact sub_eq_zero.1 (LinearMap.range_eq_bot.1 (eq_bot_of_logCard_eq_zero hV hJ))
  have h₁ := hR J₁ (by omega)
  have h₂ := hR J₂ (by omega)
  have hb₁ := hEq r (by simp; omega)
  have hb₂ := hEq (r + 1) (by simp; omega)
  have hg1 := hb 1
  have hg0 := two_mul_logCard_rangeInfKer_le hV T J₁ J₂ 0 (by
    simp only [zero_smul, add_zero]
    exact inf_le_left)
  have hc0 := hchain 0 (Nat.zero_le _)
  have hE0 := hEq 0 (by simp; omega)
  simp only [Nat.cast_zero, zero_smul, add_zero, zero_add] at hg0 hc0
  simp only [zero_add, Nat.cast_one, pow_one] at hE0
  rw [Nat.cast_one] at hg1
  have hlog : logCard p (rangeInfKer T) = 1 := by
    rw [← hCdef] at hg0
    simp only [pow_zero] at hc0
    omega
  obtain ⟨G, hG⟩ := exists_logCard_rangeInfKer_eq_two_mul hV hu T J₁ J₂ (q := r + 1)
    (by omega) (by omega) (by rw [show r + 1 + 1 = p by omega]; exact hStop) h₁ h₂ hd
    (by rw [← hb₁, hr]; ring) (by rw [← hb₂, hr]; ring)
  omega

end B0177
