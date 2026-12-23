module

public import B0079.Join.FlowBound
public import B0079.Join.Forward
public import B0079.Join.Cover
public import B0079.Group.ResidualFinite
public import B0079.Amplification.Main
public import B0079.Statements.Main
public import B0073.Code.LeafCut
public import Mathlib.NumberTheory.PrimeCounting

@[expose] public section

namespace B0079

open Statements B0073

noncomputable section

universe u

theorem separation_constant {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * (1 / (2 ^ (n + 1) * n)) + 2 * n / (((2 ^ (n + 2) * n + 1 : ℕ) : ℝ) - 1) =
      1 / 2 ^ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  push_cast
  rw [add_sub_cancel_right]
  field_simp
  ring

theorem first_primes_separation : FirstPrimesSeparation.{u} := by
  intro n hn
  have hε : (0 : ℝ) < 1 / (2 ^ (n + 1) * n) := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  choose D hDs hDc hDn hDf hDcode using fun t : Fin n =>
    amplification (Nat.nth Nat.Prime t) (Nat.prime_nth_prime t) _ hε
  let g : ℕ := 2 ^ (n + 2) * n + 1
  have hg : 2 ≤ g := by
    have : 1 ≤ 2 ^ (n + 2) * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  let X : Type := Gluing.Assignment D × Fin n
  let W := Gluing.cover (Equiv.Perm (WordBall X g)) (ballAction X g)
  have hcyc : ∀ (m : ℕ) (c : Fin (m + 1) → W.L × Fin n)
      (v : Fin (m + 1) → W.L ⊕ Σ t, W.R t), IsCycle W.gluingEnds c v → g ≤ m + 1 :=
    fun m c v hc => Gluing.cover_cycle (fun w hw hred hlen =>
      ballAction_ne_one w hw hred hlen.le) hc
  let u : W.L := (fun t => Classical.choice (hDn t), 1)
  have : Nonempty W.join.S := ⟨u⟩
  refine ⟨W.join, W.isSimple_join hDs, fun _ => rfl, W.hasLeafTerminals_join,
    fun F _ => ⟨?_, fun _ => ?_⟩⟩
  · rintro ⟨i, hi, hF⟩
    obtain ⟨b, hb, ⟨C⟩⟩ := hDcode ⟨i, hi⟩ F hF
    obtain ⟨C'⟩ := W.nonempty_joinCode ⟨i, hi⟩ C hDs le_rfl
    have hC : W.join.AchievesRate F b b := Underlying.achievesRate_listCode C' fun _ => rfl
    exact ⟨W.join.linearCodingCapacity_eq_one W.hasLeafTerminals_join (fun _ => rfl) u hb hC,
      b, hb, hC⟩
  · have hJ : FlowBound W.join (1 / 2 ^ n) :=
      (W.flowBound_join hg hcyc hDf).mono
        (le_of_eq (separation_constant hn))
    have hρ : (1 : ℝ) / 2 ^ n < 1 := by
      rw [div_lt_one (by positivity)]
      exact one_lt_pow₀ (by norm_num) (by omega)
    have h := capacity_le_of_flowBound W.join (fun _ => rfl) (by positivity) hρ Fintype.card_pos
      hJ F
    rwa [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat] at h

end

end B0079
