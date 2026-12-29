module

public import B0179.Statements.Main
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public noncomputable section

namespace B0179

open B0177

namespace HaltingProbability

open Denumerable Nat.Partrec Nat.Partrec.Code Filter Topology

def haltsBy (s i : ℕ) := (evaln s (ofNat Code i) 0).isSome

theorem haltsBy_mono {s t i : ℕ} (h : s ≤ t) (hi : haltsBy s i) : haltsBy t i := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hi
  exact Option.isSome_iff_exists.mpr ⟨x, evaln_mono h hx⟩

theorem halts_iff (i : ℕ) : (eval (ofNat Code i) 0).Dom ↔ ∃ s, haltsBy s i := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨s, hs⟩ := evaln_complete.mp hx
    exact ⟨s, Option.isSome_iff_exists.mpr ⟨x, hs⟩⟩
  · rintro ⟨s, hs⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨x, evaln_sound hx⟩

def numerator (s k : ℕ) : ℕ :=
  Nat.rec 0 (fun i a => 2 * a + if haltsBy s i then 1 else 0) k

theorem numerator_lt (s k : ℕ) : numerator s k < 2 ^ k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    change 2 * numerator s k + (if haltsBy s k then 1 else 0) < _
    rw [pow_succ]
    split <;> omega

def weight (i : ℕ) : ℝ := 1 / 2 ^ (i + 1)

theorem weight_pos (i : ℕ) : 0 < weight i := by unfold weight; positivity

def term (s i : ℕ) : ℝ := if haltsBy s i then weight i else 0

theorem term_mono {s t : ℕ} (h : s ≤ t) (i : ℕ) : term s i ≤ term t i := by
  unfold term
  by_cases hi : haltsBy s i
  · rw [ite_eq_left hi, ite_eq_left (haltsBy_mono h hi)]
  · rw [ite_eq_right hi]
    split
    · exact (weight_pos i).le
    · exact le_rfl

theorem sum_eq (s k : ℕ) :
    ∑ i ∈ Finset.range k, term s i = (numerator s k : ℝ) / 2 ^ k := by
  induction k with
  | zero => simp [numerator]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, show numerator s (k + 1) =
      2 * numerator s k + (if haltsBy s k then 1 else 0) from rfl, term, weight, pow_succ]
    split <;> push_cast <;> field_simp
    ring

def upper (s : ℕ) := 2 - ∑ i ∈ Finset.range s, term s i

theorem one_le_upper (s : ℕ) : 1 ≤ upper s := by
  rw [upper, sum_eq]
  have h : (numerator s s : ℝ) < 2 ^ s := by exact_mod_cast numerator_lt s s
  linarith [(div_lt_one (show (0 : ℝ) < 2 ^ s by positivity)).mpr h]

theorem sum_le {s t : ℕ} (h : s ≤ t) :
    ∑ i ∈ Finset.range s, term s i ≤ ∑ i ∈ Finset.range t, term s i :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun i _ _ => by
    unfold term
    split
    · exact (weight_pos i).le
    · exact le_rfl

theorem upper_antitone : Antitone upper := by
  intro s t h
  exact sub_le_sub_left ((sum_le h).trans (Finset.sum_le_sum fun i _ => term_mono h i)) _

def limit : ℝ := ⨅ s, upper s

theorem limit_le (s : ℕ) : limit ≤ upper s :=
  ciInf_le ⟨1, Set.forall_mem_range.mpr one_le_upper⟩ _

theorem one_le_limit : 1 ≤ limit := le_ciInf one_le_upper

theorem upper_tendsto : Tendsto upper atTop (𝓝 limit) :=
  tendsto_atTop_ciInf upper_antitone ⟨1, Set.forall_mem_range.mpr one_le_upper⟩

theorem upper_sub_weight {s i : ℕ} (hn : haltsBy s i = false)
    (hi : (eval (ofNat Code i) 0).Dom) : limit ≤ upper s - weight i := by
  obtain ⟨k, hk⟩ := (halts_iff i).mp hi
  let t := max (max s k) (i + 1)
  have hs : s ≤ t := le_trans (le_max_left _ _) (le_max_left _ _)
  have hi' : i ∈ Finset.range t := Finset.mem_range.mpr
    (lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right _ _))
  have hk' : haltsBy t i := haltsBy_mono (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have he : weight i ≤ ∑ j ∈ Finset.range t, (term t j - term s j) := by
    have H := Finset.single_le_sum (f := fun j => term t j - term s j)
      (fun j _ => sub_nonneg.mpr (term_mono hs j)) hi'
    simpa [term, hk', hn] using H
  rw [Finset.sum_sub_distrib] at he
  refine (limit_le t).trans ?_
  unfold upper
  linarith [sum_le hs]

end HaltingProbability

end B0179
