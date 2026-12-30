module

public import B0191.Hyperlinear.ConjugationAction

@[expose] public section

namespace B0191

noncomputable section

open Filter Topology SoficGroups SoficGroups.KunThomInvariantOrthogonal

theorem exists_diagonal_exponent (P : ℕ → ℕ → Prop)
    (h : ∀ i, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), P i n) :
    ∃ l : ℕ → ℕ, Tendsto l (hyperfilter ℕ) atTop ∧
      ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), P (l n) n := by
  classical
  refine ⟨fun n => Nat.findGreatest (fun i => P i n) n, ?_, ?_⟩
  · apply tendsto_atTop.mpr
    intro i
    filter_upwards [h i, (eventually_ge_atTop i).filter_mono Nat.hyperfilter_le_atTop] with n hn hi
    exact Nat.le_findGreatest hi hn
  · filter_upwards [h 0] with n hn
    exact Nat.findGreatest_spec (P := fun i => P i n) (Nat.zero_le n) hn

namespace UnitaryModel

variable {G : Type} [Group G] (U : UnitaryModel G) (S : Finset G) (hs : 1 ∈ S)

include hs in
theorem eventually_average_action (a g : G) {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ X,
      ‖orbitAverage S (U.orbit n X) m (a * g) -
        conjugationAction (U.unitary n a) (orbitAverage S (U.orbit n X) m g)‖ ≤ ε := by
  induction m generalizing g with
  | zero => exact U.eventually_action_error a g hε
  | succ m ih =>
    have he := (eventually_all_finset S).mpr fun s _ => ih (g * s)
    filter_upwards [he] with n hn
    intro X
    have hc : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨1, hs⟩
    rw [orbitAverage, orbitAverage, map_smul, map_sum, ← smul_sub,
      ← Finset.sum_sub_distrib, norm_smul, norm_inv, Complex.norm_natCast,
      inv_mul_le_iff₀ hc]
    refine (norm_sum_le _ _).trans ?_
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_assoc] using
      Finset.sum_le_sum (s := S) (fun s h => hn s h X)

variable (Q : KazhdanPair.{0,0} G) (hq : Q.generators ⊆ S)

include hs hq in
theorem exists_average_exponent :
    ∃ l : ℕ → ℕ, Tendsto l (hyperfilter ℕ) atTop ∧
      ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ X : UnitaryMatrix (U.size n),
      let v := U.orbit n X
      let r := kazhdanMarkovContractionFactor Q S
      let ε : ℝ := 1 / 2 ^ l n
      (∃ g ∈ S, Q.kazhdanConstant * ‖v 1 - orbitAverage S v (l n) 1‖ ≤
        (1 + r ^ l n) * ‖v g - v 1‖ + ε) ∧
      ∀ a ∈ S, Q.kazhdanConstant *
        ‖conjugationAction (U.unitary n a) (orbitAverage S v (l n) 1) -
          orbitAverage S v (l n) 1‖ ≤ 4 * r ^ l n + (Q.kazhdanConstant + 1) * ε := by
  let r := kazhdanMarkovContractionFactor Q S
  let ε (m : ℕ) := (1 : ℝ) / 2 ^ m
  let P (m n : ℕ) := ∀ X : UnitaryMatrix (U.size n),
    (∃ g ∈ S, AverageBound Q S (U.orbit n X) (ε m) (m + 1) S g) ∧
    ∀ a ∈ S, ‖orbitAverage S (U.orbit n X) m a -
      conjugationAction (U.unitary n a) (orbitAverage S (U.orbit n X) m 1)‖ ≤ ε m
  have he (m) : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), P m n := by
    have hp : 0 < ε m := by unfold ε; positivity
    have hh := uniform_average_bound Q S hs hq U.orbit (fun _ => 1)
      (fun n X g => (U.orbit_norm n X g).le) U.conjugation_gram hp (m + 1) S
    have ht := (eventually_all_finset S).mpr fun a _ => U.eventually_average_action S hs a 1 hp m
    filter_upwards [hh, ht] with n h₁ h₂
    exact fun X => ⟨h₁ X, fun a ha => by simpa using h₂ a ha X⟩
  obtain ⟨l, hl, hh⟩ := exists_diagonal_exponent P he
  refine ⟨l, hl, ?_⟩
  filter_upwards [hh] with n hu
  intro X
  obtain ⟨⟨g, hg, hb⟩, hc⟩ := hu X
  have hm : l n ∈ Finset.range (l n + 1) := Finset.mem_range.mpr (by omega)
  constructor
  · refine ⟨g, hg, ?_⟩
    have h := hb 0 (Finset.mem_range.mpr (Nat.succ_pos _)) _ hm 1 hs 1 hs
    rw [pow_zero] at h
    exact h.le
  · intro a ha
    let v := U.orbit n X
    let y := orbitAverage S v (l n) 1
    let z := orbitAverage S v (l n) a
    have ht := (norm_sub_le_norm_sub_add_norm_sub (conjugationAction (U.unitary n a) y) z y)
    have h₁ : ‖conjugationAction (U.unitary n a) y - z‖ ≤ ε (l n) :=
      (norm_sub_rev _ _).le.trans (hc a ha)
    have h₂ : Q.kazhdanConstant * ‖z - y‖ ≤
        (r ^ l n + r ^ l n) * ‖v g - v 1‖ + ε (l n) := (hb _ hm _ hm a ha 1 hs).le
    have h₃ : ‖v g - v 1‖ ≤ 2 := by
      simpa [v, U.orbit_norm, one_add_one_eq_two] using norm_sub_le (v g) (v 1)
    have hr : 0 ≤ r := kazhdanMarkovContractionFactor_nonneg Q S
    change Q.kazhdanConstant * ‖conjugationAction (U.unitary n a) y - y‖ ≤
      4 * r ^ l n + (Q.kazhdanConstant + 1) * ε (l n)
    linarith only [mul_le_mul_of_nonneg_left ht Q.positive.le,
      mul_le_mul_of_nonneg_left h₁ Q.positive.le, h₂,
      mul_le_mul_of_nonneg_left h₃ (pow_nonneg hr (l n))]

end UnitaryModel

end

end B0191
