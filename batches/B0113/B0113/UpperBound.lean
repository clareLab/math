module

public import B0113.Layer
public import B0113.LeastCoordinates
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0113

open Finset

def layerCapacity (T : ℕ) : ℕ → ℕ
  | 0 => 16384 * T
  | j + 1 => (T + 1) * layerCapacity T j

def layerHeight (T : ℕ) : ℕ → ℕ
  | 0 => 20000 * T
  | j + 1 => 2 * layerHeight T j + 10000 * T

theorem layerCapacity_ge (T j : ℕ) : 16384 * T ≤ layerCapacity T j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    simp only [layerCapacity]
    nlinarith

theorem pow_le_layerCapacity (T j : ℕ) : T ^ (j + 1) ≤ layerCapacity T j := by
  induction j with
  | zero => simp only [layerCapacity, zero_add, pow_one]; omega
  | succ j ih =>
    simp only [layerCapacity]
    calc T ^ (j + 1 + 1) = T * T ^ (j + 1) := by ring
      _ ≤ (T + 1) * layerCapacity T j := Nat.mul_le_mul (by omega) ih

theorem layerHeight_add (T j : ℕ) : layerHeight T j + 10000 * T = 2 ^ j * (30000 * T) := by
  induction j with
  | zero => simp only [layerHeight, pow_zero, one_mul]; omega
  | succ j ih =>
    simp only [layerHeight, pow_succ]
    nlinarith

theorem voteScheme_scale {w n a m k b Q g A : ℕ} (hrd : VoteScheme w n a m k) (hn : 0 < n)
    (hnA : n ≤ 2 ^ A) (hQg : Q + 1 ≤ 2 ^ g) (hQ1 : 1 ≤ Q) (hm1 : 16384 * (6 * g) ≤ m)
    (hmk : m ≤ 2 * k) (hb : b ≤ 6 * g * m) (hQ : b + m + w ≤ Q) :
    VoteScheme w (2 ^ (2 * A + 10000 * (6 * g))) (a + 1) (b + m) b := by
  set T := 6 * g with hT
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h0 | h0
    · rw [h0, pow_zero] at hQg
      omega
    · exact h0
  have hT1 : 1 ≤ T := by omega
  have hT6 : T / 6 = g := by omega
  set c := k / T with hc
  set t := m / 1024 with ht
  have hc1 : 1 ≤ c := by
    rw [hc, Nat.le_div_iff_mul_le (by omega)]
    nlinarith
  have ht1 : 1 ≤ t := by omega
  have hlc : T * c ≤ k := Nat.mul_div_le k T
  have hgQ : Q < 2 ^ g := by omega
  have hgT : 2 ^ g ≤ 2 ^ T := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine voteScheme_extend (l := T) (c := c) (t := t) (M := 2 ^ (A + 8195 * T)) hrd hn
    (by rw [hT6]; exact hgQ) hlc ?_ hQ ht1 (by omega) (by positivity) ?_ ?_
  · have h4X : T + 1 ≤ 4 * (T / 4 + 1) := by omega
    have h2Y : c ≤ 2 * ((c + 1) / 2) := by omega
    have hk : k < T * (c + 1) := by
      rw [hc]
      exact Nat.lt_mul_div_succ k (by omega)
    have hprod := Nat.mul_le_mul h4X h2Y
    have hTc : T ≤ T * c := by simpa using Nat.mul_le_mul_left T hc1
    have hmt : 1024 * t ≤ m := by omega
    have hXY := Nat.zero_le ((T / 4 + 1) * ((c + 1) / 2))
    nlinarith
  · have hQ2 : Q + 2 ≤ 2 ^ (2 * T) := by
      have : 2 ^ (g + 1) ≤ 2 ^ (2 * T) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ] at this
      omega
    have hbase : (Q + 1) * (n * 2 ^ T) * (Q + 1) ≤ 2 ^ (A + 3 * T) := by
      have h1 : Q + 1 ≤ 2 ^ T := hQg.trans hgT
      calc (Q + 1) * (n * 2 ^ T) * (Q + 1) ≤ 2 ^ T * (2 ^ A * 2 ^ T) * 2 ^ T :=
            Nat.mul_le_mul (Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ hnA)) h1
        _ = 2 ^ (A + 3 * T) := by rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
    have hexp : 2 * b + 2 * T + (A + 3 * T) * t ≤ (A + 8195 * T) * t := by
      have hm' : m ≤ 1024 * t + 1023 := by omega
      have h1 : T * m ≤ T * (1024 * t + 1023) := Nat.mul_le_mul_left T hm'
      have h2 : T ≤ T * t := by simpa using Nat.mul_le_mul_left T ht1
      nlinarith
    calc (2 ^ b) ^ 2 * (Q + 2) * ((Q + 1) * (n * 2 ^ T) * (Q + 1)) ^ t
        ≤ 2 ^ (2 * b) * 2 ^ (2 * T) * (2 ^ (A + 3 * T)) ^ t := by
          rw [← pow_mul, mul_comm b 2]
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hQ2) (Nat.pow_le_pow_left hbase t)
      _ = 2 ^ (2 * b + 2 * T + (A + 3 * T) * t) := by rw [← pow_mul, ← pow_add, ← pow_add]
      _ ≤ 2 ^ ((A + 8195 * T) * t) := Nat.pow_le_pow_right (by norm_num) hexp
      _ = (2 ^ (A + 8195 * T)) ^ t := pow_mul _ _ _
  · have h1 : n * 2 ^ T * 2 ^ (A + 8195 * T) ≤ 2 ^ (2 * A + 8196 * T) := by
      calc n * 2 ^ T * 2 ^ (A + 8195 * T) ≤ 2 ^ A * 2 ^ T * 2 ^ (A + 8195 * T) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hnA)
        _ = 2 ^ (2 * A + 8196 * T) := by rw [← pow_add, ← pow_add]; ring_nf
    have h2 : b < 2 ^ (2 * A + 8196 * T) := by
      have : 2 ^ g ≤ 2 ^ (2 * A + 8196 * T) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have h3 : 2 ^ (2 * A + 8196 * T) * 2 ≤ 2 ^ (2 * A + 10000 * T) := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

theorem voteScheme_build {w Q g : ℕ} (hw : 1 ≤ w) (hwQ : w ≤ Q) (hQg : Q + 1 ≤ 2 ^ g) :
    ∀ j h, h ≤ layerCapacity (6 * g) j → h + w ≤ Q →
      ∃ n k a, h + w ≤ n ∧ n ≤ 2 ^ layerHeight (6 * g) j ∧ a ≤ j ∧
        (h = layerCapacity (6 * g) j → h ≤ 2 * k) ∧ VoteScheme w n a h k := by
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h0 | h0
    · rw [h0, pow_zero] at hQg
      omega
    · exact h0
  have hgQ : Q < 2 ^ g := by omega
  intro j
  induction j with
  | zero =>
    intro h hh hQ
    simp only [layerCapacity] at hh
    refine ⟨h + 2 ^ h * w, h, 0, ?_, ?_, le_rfl, fun _ => by omega, voteScheme_base le_rfl⟩
    · have : w ≤ 2 ^ h * w := Nat.le_mul_of_pos_left w (by positivity)
      omega
    · simp only [layerHeight]
      have h1 : h < 2 ^ h := Nat.lt_two_pow_self
      have h2 : w < 2 ^ g := by omega
      have h3 : 2 ^ h * w ≤ 2 ^ h * 2 ^ g := Nat.mul_le_mul_left _ h2.le
      have h4 : 2 ^ h + 2 ^ h * 2 ^ g ≤ 2 ^ (20000 * (6 * g)) := by
        rw [← pow_add]
        have h5 : 2 ^ h ≤ 2 ^ (h + g) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h6 : 2 ^ (h + g) * 2 ≤ 2 ^ (20000 * (6 * g)) := by
          rw [← pow_succ]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      omega
  | succ j ih =>
    intro h hh hQ
    set T := 6 * g with hT
    have hcapT := layerCapacity_ge T j
    by_cases hle : h ≤ layerCapacity T j
    · obtain ⟨n, k, a, hn1, hn2, ha, hcap, hrd⟩ := ih h hle hQ
      refine ⟨n, k, a, hn1, hn2.trans (Nat.pow_le_pow_right (by norm_num)
        (by simp only [layerHeight]; omega)), by omega, fun heq => ?_, hrd⟩
      simp only [layerCapacity] at heq
      nlinarith
    · push Not at hle
      set mc := layerCapacity T j with hmc
      obtain ⟨n, k, a, hn1, hn2, ha, hcap, hrd⟩ := ih mc le_rfl (by omega)
      have hmk := hcap rfl
      have hhm : h ≤ (T + 1) * mc := by simpa only [layerCapacity] using hh
      have hb : h - mc ≤ T * mc := by
        have : (T + 1) * mc = T * mc + mc := by ring
        omega
      have hnew := voteScheme_scale (b := h - mc) (Q := Q) (g := g) (A := layerHeight T j) hrd
        (by omega) hn2 hQg (by omega) hcapT hmk hb (by omega)
      rw [Nat.sub_add_cancel hle.le] at hnew
      refine ⟨_, h - mc, a + 1, ?_, ?_, by omega, fun heq => ?_, hnew⟩
      · have : 2 ^ g ≤ 2 ^ (2 * layerHeight T j + 10000 * (6 * g)) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · simp only [layerHeight]
        exact le_rfl
      · simp only [layerCapacity, ← hmc] at heq
        have h1 : mc ≤ T * mc := by simpa using Nat.mul_le_mul_right mc (by omega : 1 ≤ T)
        have : (T + 1) * mc = T * mc + mc := by ring
        omega

theorem batch_upper {R h r g : ℕ} (hR : 2 ≤ R) (hg : IsLeast (exponentSet R h r) g) :
    ∃ N, Feasible R h r N ∧ Nat.clog 2 N ≤ 180000 * 2 ^ (R - 2) * g := by
  obtain ⟨⟨hq, hroot⟩, -⟩ := hg
  have hQg : h + (2 * r + 1) + 1 ≤ 2 ^ g := by omega
  have hcap : h ≤ layerCapacity (6 * g) (R - 2) := by
    have h1 := pow_le_layerCapacity (6 * g) (R - 2)
    rw [show R - 2 + 1 = R - 1 by omega] at h1
    have h2 : g ^ (R - 1) ≤ (6 * g) ^ (R - 1) := Nat.pow_le_pow_left (by omega) _
    omega
  obtain ⟨n, k, a, -, hn, ha, -, hrd⟩ :=
    voteScheme_build (w := 2 * r + 1) (by omega) (by omega) hQg (R - 2) h hcap le_rfl
  refine ⟨n, feasible_of_voteScheme (by omega) hrd, ?_⟩
  have h1 : Nat.clog 2 n ≤ layerHeight (6 * g) (R - 2) := by
    rw [Nat.clog_le_iff_le_pow (by norm_num)]
    exact hn
  have h2 := layerHeight_add (6 * g) (R - 2)
  calc Nat.clog 2 n ≤ layerHeight (6 * g) (R - 2) := h1
    _ ≤ 2 ^ (R - 2) * (30000 * (6 * g)) := by omega
    _ = 180000 * 2 ^ (R - 2) * g := by ring

end B0113
