module

public import B0197.Profile.Orthogonal
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Order.Filter.Cofinite

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Metric

noncomputable section

variable {k : ℕ}

def scaleGap (c c' : ℕ → Heis k × ℤ) (n : ℕ) : ℤ := (c n).2 - (c' n).2

def relativeCenter (c c' : ℕ → Heis k × ℤ) (n : ℕ) : Heis k :=
  relativeShift (c n).1 (c' n).1 (c n).2

def IsOrthogonal (c c' : ℕ → Heis k × ℤ) : Prop :=
  Tendsto (scaleGap c c') atTop atBot ∨ Tendsto (scaleGap c c') atTop atTop ∨
    ((∃ a₀, ∀ n, scaleGap c c' n = a₀) ∧
      Tendsto (fun n => heisDist 1 (relativeCenter c c' n)) atTop atTop)

def IsComparable (c c' : ℕ → Heis k × ℤ) : Prop :=
  (∃ a₀, ∀ n, scaleGap c c' n = a₀) ∧ ∃ q₀, Tendsto (relativeCenter c c') atTop (𝓝 q₀)

theorem IsOrthogonal.comp {c c' : ℕ → Heis k × ℤ} (h : IsOrthogonal c c') {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : IsOrthogonal (c ∘ φ) (c' ∘ φ) := by
  rcases h with h | h | ⟨⟨a₀, ha⟩, hq⟩
  · exact Or.inl (h.comp hφ.tendsto_atTop)
  · exact Or.inr (Or.inl (h.comp hφ.tendsto_atTop))
  · exact Or.inr (Or.inr ⟨⟨a₀, fun n => ha (φ n)⟩, hq.comp hφ.tendsto_atTop⟩)

theorem IsComparable.comp {c c' : ℕ → Heis k × ℤ} (h : IsComparable c c') {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : IsComparable (c ∘ φ) (c' ∘ φ) := by
  obtain ⟨⟨a₀, ha⟩, q₀, hq⟩ := h
  exact ⟨⟨a₀, fun n => ha (φ n)⟩, q₀, hq.comp hφ.tendsto_atTop⟩

theorem heisDist_one_inv (g : Heis k) : heisDist 1 g⁻¹ = heisDist 1 g := by
  rw [← heisDist_mul_left g 1 g⁻¹, mul_one, mul_inv_cancel, heisDist_comm]

theorem relativeCenter_swap (c c' : ℕ → Heis k × ℤ) (n : ℕ) :
    relativeCenter c' c n =
      dilation ((2 : ℝ) ^ (scaleGap c c' n)) (relativeCenter c c' n)⁻¹ := by
  rw [relativeCenter, relativeCenter, relativeShift, relativeShift, ← dilation_inv,
    dilation_dilation, ← zpow_add₀ two_ne_zero, scaleGap, mul_inv_rev, inv_inv,
    show (c n).2 - (c' n).2 + -(c n).2 = -(c' n).2 by ring]

theorem IsOrthogonal.symm (hk : 0 < k) {c c' : ℕ → Heis k × ℤ} (h : IsOrthogonal c c') :
    IsOrthogonal c' c := by
  have hs : ∀ n, scaleGap c' c n = -scaleGap c c' n := fun n => by
    simp only [scaleGap]
    ring
  rcases h with h | h | ⟨⟨a₀, ha⟩, hq⟩
  · exact Or.inr (Or.inl ((tendsto_neg_atBot_atTop.comp h).congr fun n => (hs n).symm))
  · exact Or.inl ((tendsto_neg_atTop_atBot.comp h).congr fun n => (hs n).symm)
  · refine Or.inr (Or.inr ⟨⟨-a₀, fun n => by rw [hs, ha]⟩, ?_⟩)
    refine ((tendsto_id.const_mul_atTop (zpow_pos (two_pos : (0 : ℝ) < 2) a₀)).comp hq).congr
      fun n => ?_
    show 2 ^ a₀ * heisDist 1 (relativeCenter c c' n) = _
    rw [relativeCenter_swap c c' n, ha, heisDist_one_dilation_eq hk (zpow_pos two_pos _),
      heisDist_one_inv]

theorem exists_subseq_comparable_or_orthogonal [Fact (0 < k)] (c c' : ℕ → Heis k × ℤ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (IsComparable (c ∘ φ) (c' ∘ φ) ∨ IsOrthogonal (c ∘ φ) (c' ∘ φ)) := by
  set a := scaleGap c c'
  set q := relativeCenter c c'
  by_cases hB : ∃ B : ℤ, ∃ᶠ n in atTop, -B ≤ a n ∧ a n ≤ B
  · obtain ⟨B, hBf⟩ := hB
    obtain ⟨φ₁, hφ₁, hφ₁B⟩ := extraction_of_frequently_atTop hBf
    let f : ℕ → Finset.Icc (-B) B := fun n => ⟨a (φ₁ n), Finset.mem_Icc.2 (hφ₁B n)⟩
    obtain ⟨t, ht⟩ := Finite.exists_infinite_fiber f
    have hfr : ∃ᶠ n in atTop, f n = t :=
      Nat.frequently_atTop_iff_infinite.2 (Set.infinite_coe_iff.1 ht)
    obtain ⟨φ₂, hφ₂, hφ₂t⟩ := extraction_of_frequently_atTop hfr
    have hconst : ∀ n, a (φ₁ (φ₂ n)) = t := fun n => congrArg Subtype.val (hφ₂t n)
    by_cases hb : ∃ R, ∃ᶠ n in atTop, heisDist 1 (q (φ₁ (φ₂ n))) ≤ R
    · obtain ⟨R, hR⟩ := hb
      obtain ⟨φ₃, hφ₃, hφ₃R⟩ := extraction_of_frequently_atTop hR
      have hmem : ∀ n, q (φ₁ (φ₂ (φ₃ n))) ∈ closedBall (1 : Heis k) R := fun n => by
        rw [mem_closedBall, dist_eq_heisDist, heisDist_comm]
        exact hφ₃R n
      obtain ⟨q₀, -, φ₄, hφ₄, hlim⟩ := (isCompact_closedBall (1 : Heis k) R).tendsto_subseq hmem
      refine ⟨fun n => φ₁ (φ₂ (φ₃ (φ₄ n))), hφ₁.comp (hφ₂.comp (hφ₃.comp hφ₄)),
        Or.inl ⟨⟨t, fun n => hconst _⟩, q₀, hlim⟩⟩
    · simp only [not_exists, not_frequently, not_le] at hb
      exact ⟨fun n => φ₁ (φ₂ n), hφ₁.comp hφ₂, Or.inr (Or.inr (Or.inr
        ⟨⟨t, hconst⟩, tendsto_atTop.2 fun R => (hb R).mono fun n h => h.le⟩))⟩
  · simp only [not_exists, not_frequently, not_and, not_le] at hB
    by_cases hpos : ∃ᶠ n in atTop, 0 ≤ a n
    · obtain ⟨φ, hφ, hφpos⟩ := extraction_of_frequently_atTop hpos
      refine ⟨φ, hφ, Or.inr (Or.inr (Or.inl (?_ : Tendsto (a ∘ φ) atTop atTop)))⟩
      rw [Filter.tendsto_atTop]
      intro b
      obtain ⟨B, hB1, hB2⟩ : ∃ B : ℤ, b ≤ B ∧ 0 ≤ B := ⟨max b 0, le_max_left _ _, le_max_right _ _⟩
      filter_upwards [hφ.tendsto_atTop.eventually (hB B)] with n hn
      show b ≤ a (φ n)
      have h0 := hφpos n
      have h1 := hn (by omega)
      omega
    · simp only [not_frequently, not_le] at hpos
      refine ⟨fun n => n, strictMono_id, Or.inr (Or.inl (?_ : Tendsto a atTop atBot))⟩
      rw [Filter.tendsto_atBot]
      intro b
      obtain ⟨B, hB1, hB2⟩ : ∃ B : ℤ, -b ≤ B ∧ 0 ≤ B :=
        ⟨max (-b) 0, le_max_left _ _, le_max_right _ _⟩
      filter_upwards [hpos, hB B] with n h1 h2
      rcases le_or_gt (-B) (a n) with h3 | h3
      · have := h2 h3
        omega
      · omega

theorem exists_subseq_forall_mem {ι : Type*} (S : Finset ι) (Good : ι → (ℕ → ℕ) → Prop)
    (hext : ∀ i (φ : ℕ → ℕ), StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Good i (φ ∘ ψ))
    (hher : ∀ i (φ ψ : ℕ → ℕ), StrictMono ψ → Good i φ → Good i (φ ∘ ψ)) :
    ∃ φ, StrictMono φ ∧ ∀ i ∈ S, Good i φ := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert i S hi ih =>
    obtain ⟨φ, hφ, hS⟩ := ih
    obtain ⟨ψ, hψ, hg⟩ := hext i φ hφ
    refine ⟨φ ∘ ψ, hφ.comp hψ, fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact hg
    · exact hher j φ ψ hψ (hS j hj)

end

end B0197
