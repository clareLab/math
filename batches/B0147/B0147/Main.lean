module

public import B0147.Charge
public import B0147.Selection
public import B0147.Statements.Main
public import B0089.Main
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0147

open B0009 B0009.Statements B0009.Resolution B0009.Pebbling B0009.Pebbling.XorPebbling
  B0009.Pebbling.Repeated B0009.Pebbling.Repeated.Bounds
  B0089 Finset

theorem mul_le_mul_sub {r x y β : Nat} (hx : x ≤ β) (hy : y + x ≤ β) (hβ : β < r) :
    r * (4 * x + 1) ≤ (4 * β + 1) * (r - y) := by
  obtain ⟨g, rfl⟩ : ∃ g, β = x + g := ⟨β - x, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, r = x + g + 1 + e := ⟨r - (x + g + 1), by omega⟩
  have first : (x + g + 1 + e) * (4 * x + 1) ≤ (4 * (x + g) + 1) * (x + 1 + e) := by
    nlinarith [Nat.zero_le (g * e)]
  exact first.trans (Nat.mul_le_mul_left _ (by omega))

variable {p : Shape} {k s : Nat}

theorem downloads_lower_bound (hk : 0 < k) (small : supportBound k (k+1) s < p.r)
    (T : B0089.Statements.Refutation (problem p.graph k) k s Semantic) :
    (4 * supportBound k (k+1) s + 1) * (p.h * p.r) + p.b * (p.r * (p.h + 1)) ≤
      (4 * supportBound k (k+1) s + 1) * (T.downloads T.last + p.b * p.r) := by
  obtain ⟨J, hJ, sep, cover⟩ := exists_separated (levelRows T) (range (p.h + 1))
  rw [card_range] at cover
  have each : ∀ j ∈ J, p.r * (4 * levelRows T j + 1) ≤
      (4 * supportBound k (k+1) s + 1) * (levelAbsent T j).card := by
    intro j _
    have both := rows_add_chains_le_bound (T := T) hk (levelTime_le_last j)
    have absent := card_absentChains p k (T.config (levelTime T j))
    have arith := mul_le_mul_sub (r := p.r) (x := levelRows T j)
      (y := (boundaryChains p k (T.config (levelTime T j))).card) (by unfold levelRows; omega)
      (by unfold levelRows; omega) small
    exact arith.trans (Nat.mul_le_mul_left _ absent)
  have sum : p.r * (p.h + 1) ≤
      (4 * supportBound k (k+1) s + 1) * ∑ j ∈ J, (levelAbsent T j).card := by
    rw [mul_sum]
    exact (Nat.mul_le_mul_left _ cover).trans (by rw [mul_sum]; exact sum_le_sum each)
  have count := downloads_ge hk hJ sep
  have m₁ := Nat.mul_le_mul_left (4 * supportBound k (k+1) s + 1) count
  have m₂ := Nat.mul_le_mul_left p.b sum
  have e₁ := Nat.mul_add (4 * supportBound k (k+1) s + 1) (p.h * p.r)
    (p.b * ∑ j ∈ J, (levelAbsent T j).card)
  have e : p.b * ((4 * supportBound k (k+1) s + 1) * ∑ j ∈ J, (levelAbsent T j).card) =
      (4 * supportBound k (k+1) s + 1) * (p.b * ∑ j ∈ J, (levelAbsent T j).card) := by
    ring
  omega

theorem length_lower_bound {r n : Nat} (hk : 0 < k) (small : supportBound k (k+1) s < r)
    {d l : Nat} (h : Refutes (B0089.Statements.substitutedPebblingFormula k r n) k s Semantic d l) :
    r * n * (n + 1) ≤ (4 * supportBound k (k+1) s + 1) * d := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hr : 0 < r := by omega
  rw [substitutedPebblingFormula_eq k hr hn] at h
  obtain ⟨T, rfl, -⟩ := refutes_iff.mp h
  have key := downloads_lower_bound hk small T
  change (4 * supportBound k (k+1) s + 1) * (n * r) + n * (r * (n + 1)) ≤
    (4 * supportBound k (k+1) s + 1) * (T.downloads T.last + n * r) at key
  have e₁ := Nat.mul_add (4 * supportBound k (k+1) s + 1) (T.downloads T.last) (n * r)
  have e : n * (r * (n + 1)) = r * n * (n + 1) := by ring
  omega

theorem nodes_add_one (m : Nat) : nodes m + 1 = 2 ^ (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [nodes]
    rw [pow_succ]
    omega

theorem threshold_eq (k : Nat) : threshold k = 8 * 2 ^ (3 * (k + 1)) + 18 * (k + 1) + 1 := by
  unfold threshold Batch.capacity Batch.bandSpace Batch.stepVars lineWidth expansionSize
  ring

theorem factor_eq (k : Nat) : factor k =
    14 * threshold k * 2 ^ (3 * (k + 1)) * (2 ^ (9 * (k + 1) + 1) + 2) := by
  have e : Batch.stepVars k = 9 * (k + 1) := by
    unfold Batch.stepVars lineWidth
    ring
  unfold factor Batch.stepLength expansionSize
  rw [e, ← nodes_add_one]
  ring

theorem lengthBelowSpace : B0147.Statements.LengthBelowSpace := by
  intro k r n s hk hr hn t C K b
  have hC : threshold k = C := threshold_eq k
  have hK : factor k = K := by rw [factor_eq, hC]
  refine ⟨fun small d l h => ⟨?_, source_downloads h⟩, fun hs hsn => ?_⟩
  · exact length_lower_bound hk small h
  · rw [substitutedPebblingFormula_eq k hr hn, ← hK]
    exact upper (hr := hr) (hn := hn) hsn (hC ▸ hs)

theorem lengthSpaceCurve : ∃ C K : Nat, 0 < C ∧ ∀ r n s : Nat, s < r →
    (∀ d l, Refutes (B0089.Statements.substitutedPebblingFormula 1 r n) 1 s Semantic d l →
      r * n * (n + 1) ≤ (4 * s + 1) * d ∧ d ≤ l) ∧
    (C ≤ s → s ≤ n → ∃ d l,
      Refutes (B0089.Statements.substitutedPebblingFormula 1 r n) 1 s Syntax d l ∧
        s * l ≤ K * (r * n * n)) := by
  refine ⟨threshold 1, factor 1, threshold_pos 1, fun r n s small => ⟨?_, ?_⟩⟩
  · intro d l h
    have e : supportBound 1 (1+1) s = s := by simp [supportBound]
    have small' : supportBound 1 (1+1) s < r := by rwa [e]
    refine ⟨?_, source_downloads h⟩
    have := length_lower_bound (by decide) small' h
    rwa [e] at this
  · intro hs hsn
    have hr : 0 < r := by omega
    have hn : 0 < n := ((threshold_pos 1).trans_le hs).trans_le hsn
    rw [substitutedPebblingFormula_eq 1 hr hn]
    exact upper (hr := hr) (hn := hn) hsn hs

theorem linearLengthHeight : ∀ k A r s n : Nat, 0 < k → 0 < A →
    let b := (1 + k + k * 2 ^ (k + 1)) ^ (k - 1) * s ^ k
    b < r → A * (4 * b + 1) ≤ n →
    ∀ d l, Refutes (B0089.Statements.substitutedPebblingFormula k r n) k s Semantic d l →
      A * (r * n) < d ∧ d ≤ l := by
  intro k A r s n hk hA b small height d l h
  refine ⟨?_, source_downloads h⟩
  have lower := length_lower_bound hk small h
  change r * n * (n + 1) ≤ (4 * b + 1) * d at lower
  have hn : 0 < n := (Nat.mul_pos hA (by omega : 0 < 4 * b + 1)).trans_le height
  have rn : 0 < r * n := Nat.mul_pos (by omega) hn
  have gap : r * n * (A * (4 * b + 1)) < r * n * (n + 1) :=
    (Nat.mul_lt_mul_left rn).mpr (by omega)
  have e : r * n * (A * (4 * b + 1)) = (4 * b + 1) * (A * (r * n)) := by ring
  rw [e] at gap
  exact Nat.lt_of_mul_lt_mul_left (gap.trans_le lower)

theorem height_le {A r b : Nat} :
    A * (4 * b + 1) ≤ 32 * A * (2 * r + 1) ^ 3 * (b + 1) := by
  have one : 1 ≤ (2 * r + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  calc A * (4 * b + 1) ≤ 32 * A * 1 * (b + 1) := by nlinarith [Nat.zero_le (A * b)]
    _ ≤ 32 * A * (2 * r + 1) ^ 3 * (b + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ one)

theorem linearLengthSpaceRange_of_linearLengthHeight :
    B0089.Statements.LinearLengthSpaceRange :=
  ⟨linearLengthSpaceRange.1, fun k A r s n hk hA small height =>
    linearLengthHeight k A r s n hk hA small (height_le.trans height)⟩

end B0147
