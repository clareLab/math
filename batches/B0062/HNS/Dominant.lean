module

public import HNS.Complete
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The dominant colour of an expanding system

Let `ρ` be a permutation system on `V` that expands at rate `h`, and colour the
points of `V`.  If the number `Ch` of pairs `(i, x)` with `ρ i x` and `x` of
different colours is less than `h |V|`, then one colour is carried by all but
`Ch / h` points.
-/

@[expose] public section

namespace HNS

open Finset

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]

/-- The class of a colour. -/
def colourClass {C : Type*} [DecidableEq C] (col : V → C) (c : C) : Finset V :=
  univ.filter fun x ↦ col x = c

omit [DecidableEq V] in
theorem mem_colourClass {C : Type*} [DecidableEq C] {col : V → C} {c : C} {x : V} :
    x ∈ colourClass col c ↔ col x = c := by
  simp [colourClass]

/-- **Dominant colour.** -/
theorem exists_dominant_colour {C : Type*} [DecidableEq C] (ρ : ι → Equiv.Perm V) {h : ℝ}
    (hexp : ∀ A : Finset V, h * min (A.card : ℝ) ((Fintype.card V : ℝ) - A.card) ≤
      (bdry ρ A : ℝ))
    (col : V → C)
    (hCh : ((∑ i, (univ.filter fun x ↦ col (ρ i x) ≠ col x).card : ℕ) : ℝ) <
      h * Fintype.card V) :
    ∃ c₀ : C, h * ((univ.filter fun x ↦ col x ≠ c₀).card : ℝ) ≤
      ((∑ i, (univ.filter fun x ↦ col (ρ i x) ≠ col x).card : ℕ) : ℝ) := by
  obtain ⟨Ch, hChdef⟩ : ∃ Ch : ℕ,
      Ch = ∑ i, (univ.filter fun x ↦ col (ρ i x) ≠ col x).card := ⟨_, rfl⟩
  rw [← hChdef] at hCh ⊢
  -- colour-changing pairs, counted colour by colour
  have hfib : ∀ i, ∑ c ∈ univ.image col,
      ((colourClass col c).filter fun x ↦ ρ i x ∉ colourClass col c).card =
        (univ.filter fun x ↦ col (ρ i x) ≠ col x).card := by
    intro i
    have hmaps : ((univ.filter fun x ↦ col (ρ i x) ≠ col x : Finset V) : Set V).MapsTo col
        (univ.image col : Finset C) :=
      fun x _ ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem col (Finset.mem_univ x))
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_congr rfl
    intro c _
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_colourClass]
    constructor
    · rintro ⟨hx, hne⟩
      exact ⟨fun hEq ↦ hne (hEq.trans hx), hx⟩
    · rintro ⟨hne, hx⟩
      exact ⟨hx, fun hEq ↦ hne (hEq.trans hx.symm)⟩
  have hsum : ∑ c ∈ univ.image col, bdry ρ (colourClass col c) = Ch := by
    rw [hChdef]
    unfold bdry
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ ↦ hfib i)
  have hV : ∑ c ∈ univ.image col, (colourClass col c).card = Fintype.card V := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_image col univ]
    rfl
  by_cases hbig : ∃ c ∈ univ.image col, Fintype.card V < 2 * (colourClass col c).card
  · obtain ⟨c₀, hc₀, hlt⟩ := hbig
    refine ⟨c₀, ?_⟩
    have he := hexp (colourClass col c₀)
    have hcompl : (colourClass col c₀).card + (univ.filter fun x ↦ col x ≠ c₀).card =
        Fintype.card V := by
      rw [← Finset.card_univ]
      exact Finset.card_filter_add_card_filter_not (s := univ) (fun x ↦ col x = c₀)
    have h1 : ((colourClass col c₀).card : ℝ) + (univ.filter fun x ↦ col x ≠ c₀).card =
        Fintype.card V := by
      exact_mod_cast hcompl
    have h2 : (Fintype.card V : ℝ) < 2 * (colourClass col c₀).card := by exact_mod_cast hlt
    rw [min_eq_right (by linarith)] at he
    have hle : bdry ρ (colourClass col c₀) ≤ Ch := by
      rw [← hsum]
      exact Finset.single_le_sum (f := fun c ↦ bdry ρ (colourClass col c))
        (fun _ _ ↦ Nat.zero_le _) hc₀
    have hleR : (bdry ρ (colourClass col c₀) : ℝ) ≤ Ch := by exact_mod_cast hle
    have h3 : ((univ.filter fun x ↦ col x ≠ c₀).card : ℝ) =
        (Fintype.card V : ℝ) - (colourClass col c₀).card := by linarith
    rw [h3]
    linarith
  · exfalso
    push Not at hbig
    have hterm : ∀ c ∈ univ.image col,
        h * ((colourClass col c).card : ℝ) ≤ (bdry ρ (colourClass col c) : ℝ) := by
      intro c hc
      have he := hexp (colourClass col c)
      have h2 : 2 * ((colourClass col c).card : ℝ) ≤ Fintype.card V := by
        exact_mod_cast hbig c hc
      rw [min_eq_left (by linarith)] at he
      exact he
    have hs := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hs
    have h1 : (∑ c ∈ univ.image col, ((colourClass col c).card : ℝ)) = Fintype.card V := by
      exact_mod_cast hV
    have h2 : (∑ c ∈ univ.image col, (bdry ρ (colourClass col c) : ℝ)) = Ch := by
      exact_mod_cast hsum
    rw [h1, h2] at hs
    linarith

end HNS
