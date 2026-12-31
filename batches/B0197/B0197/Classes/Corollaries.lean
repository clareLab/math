module

public import B0197.Heis.Dilation
public import B0197.Heis.Lattice
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Module.LinearMap.Defs

@[expose] public section

namespace B0197

open Statements

noncomputable section

variable {k : ℕ}

theorem wordDist_triangle (g h m : lattice k) : wordDist g m ≤ wordDist g h + wordDist h m := by
  refine wordDist_le ?_
  have := (isWord_wordDist g h).mul (isWord_wordDist h m)
  rwa [mul_assoc, mul_inv_cancel_left] at this

theorem wordDist_comm (g h : lattice k) : wordDist g h = wordDist h g := by
  refine le_antisymm (wordDist_le ?_) (wordDist_le ?_)
  · have := (isWord_wordDist h g).inv
    rwa [mul_inv_rev, inv_inv] at this
  · have := (isWord_wordDist g h).inv
    rwa [mul_inv_rev, inv_inv] at this

theorem latticeEmbeds_of_groupEmbeds (hk : 0 < k) {X : Type*} [NormedAddCommGroup X]
    (h : GroupEmbeds k X) : LatticeEmbeds k X := by
  obtain ⟨f, c, C, hc, hf⟩ := h
  have hK : (0 : ℝ) < 2 * k + 10 := by positivity
  refine ⟨fun g => f g, c / (2 * k + 10), max C 0, div_pos hc hK, fun g g' => ?_⟩
  obtain ⟨h1, h2⟩ := hf g g'
  have e1 := heisDist_le_wordDist g g'
  have e2 := wordDist_le_heisDist hk g g'
  have hD := heisDist_nonneg (g : Heis k) g'
  refine ⟨?_, ?_⟩
  · have h3 := mul_le_mul_of_nonneg_left e2 (div_pos hc hK).le
    have e : c / (2 * k + 10) * ((2 * k + 10) * heisDist (g : Heis k) g') =
        c * heisDist (g : Heis k) g' := by
      field_simp
    linarith
  · have h3 := mul_le_mul_of_nonneg_right (le_max_left C 0) hD
    have h4 := mul_le_mul_of_nonneg_left e1 (le_max_right C 0)
    linarith

theorem ballsEmbedUniformly_of_latticeEmbeds {X : Type*} [NormedAddCommGroup X]
    (h : LatticeEmbeds k X) : BallsEmbedUniformly k X := by
  obtain ⟨f, c, C, hc, hf⟩ := h
  refine ⟨C / c, fun R => ⟨f, c, hc, fun g g' _ _ => ⟨(hf g g').1, ?_⟩⟩⟩
  rw [div_mul_cancel₀ C hc.ne']
  exact (hf g g').2

theorem ballsEmbedUniformly_of_unbounded {X : Type*} [NormedAddCommGroup X]
    (h : ∀ C : ℝ, ∃ R : ℕ, ¬ BallDistortionLE k X R C) : ¬ BallsEmbedUniformly k X := by
  rintro ⟨C, hC⟩
  obtain ⟨R, hR⟩ := h C
  exact hR (hC R)

theorem not_latticeEmbeds_of_unbounded {X : Type*} [NormedAddCommGroup X]
    (h : ∀ C : ℝ, ∃ R : ℕ, ¬ BallDistortionLE k X R C) : ¬ LatticeEmbeds k X :=
  fun hl => ballsEmbedUniformly_of_unbounded h (ballsEmbedUniformly_of_latticeEmbeds hl)

theorem not_groupEmbeds_of_unbounded (hk : 0 < k) {X : Type*} [NormedAddCommGroup X]
    (h : ∀ C : ℝ, ∃ R : ℕ, ¬ BallDistortionLE k X R C) : ¬ GroupEmbeds k X :=
  fun hg => not_latticeEmbeds_of_unbounded h (latticeEmbeds_of_groupEmbeds hk hg)

def letter (a : Fin k × Bool × Bool) : Heis k :=
  match a with
  | (i, false, false) => ⟨Pi.single i 1, 0, 0⟩
  | (i, true, false) => ⟨0, Pi.single i 1, 0⟩
  | (i, false, true) => ⟨-Pi.single i 1, 0, 0⟩
  | (i, true, true) => ⟨0, -Pi.single i 1, 0⟩

theorem exists_letter {s : Heis k} (hs : s ∈ latticeGens k ∨ s⁻¹ ∈ latticeGens k) :
    ∃ a, letter a = s := by
  rcases hs with ⟨i, h | h⟩ | ⟨i, h | h⟩
  · exact ⟨(i, false, false), h.symm⟩
  · exact ⟨(i, true, false), h.symm⟩
  · refine ⟨(i, false, true), ?_⟩
    rw [← inv_inv s, h]
    ext j <;> simp [letter, Heis.inv_x, Heis.inv_y, Heis.inv_t]
  · refine ⟨(i, true, true), ?_⟩
    rw [← inv_inv s, h]
    ext j <;> simp [letter, Heis.inv_x, Heis.inv_y, Heis.inv_t]

theorem finite_wordBall (R : ℕ) : {g : lattice k | wordDist 1 g ≤ R}.Finite := by
  have hfin : {w : List (Fin k × Bool × Bool) | w.length ≤ R}.Finite := List.finite_length_le _ R
  refine (hfin.image fun w => (w.map letter).prod).preimage
    (Subtype.val_injective.injOn) |>.subset ?_
  intro g hg
  obtain ⟨l, hl, hs, hp⟩ := isWord_wordDist 1 g
  have : ∀ l : List (Heis k), (∀ s ∈ l, s ∈ latticeGens k ∨ s⁻¹ ∈ latticeGens k) →
      ∃ w : List (Fin k × Bool × Bool), w.length = l.length ∧ w.map letter = l := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨[], rfl, rfl⟩
    | cons s l ih =>
      intro h
      obtain ⟨a, ha⟩ := exists_letter (h s (List.mem_cons_self))
      obtain ⟨w, hw1, hw2⟩ := ih fun s' hs' => h s' (List.mem_cons_of_mem _ hs')
      exact ⟨a :: w, by simp [hw1], by simp [ha, hw2]⟩
  obtain ⟨w, hw1, hw2⟩ := this l hs
  refine ⟨w, ?_, ?_⟩
  · show w.length ≤ R
    rw [hw1, hl]
    exact hg
  · show (w.map letter).prod = (g : Heis k)
    rw [hw2, hp]
    show ((1 : lattice k) : Heis k)⁻¹ * g = g
    simp

theorem ballDistortionLE_of_linear_copies {X : Type*} [NormedAddCommGroup X] [Module ℝ X]
    {c : ℝ} (h : ∀ N : ℕ, ∃ T : (Fin N → ℝ) →ₗ[ℝ] X, ∀ v, ‖v‖ ≤ ‖T v‖ ∧ ‖T v‖ ≤ c * ‖v‖)
    (R : ℕ) : BallDistortionLE k X R c := by
  set S := (finite_wordBall (k := k) R).toFinset
  set e := S.equivFin
  obtain ⟨T, hT⟩ := h S.card
  set v : lattice k → Fin S.card → ℝ := fun g i => (wordDist g (e.symm i).1 : ℝ)
  have hv : ∀ g h : lattice k, ‖v g - v h‖ ≤ wordDist g h := by
    intro g h
    refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 fun i => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    have h1 := wordDist_triangle g h (e.symm i).1
    have h2 := wordDist_triangle h g (e.symm i).1
    rw [wordDist_comm h g] at h2
    constructor
    · have : (wordDist h (e.symm i).1 : ℝ) ≤ wordDist g h + wordDist g (e.symm i).1 := by
        exact_mod_cast h2
      simp only [v]
      linarith
    · have : (wordDist g (e.symm i).1 : ℝ) ≤ wordDist g h + wordDist h (e.symm i).1 := by
        exact_mod_cast h1
      simp only [v]
      linarith
  refine ⟨fun g => T (v g), 1, one_pos, fun g h _ hh => ?_⟩
  have hlow : (wordDist g h : ℝ) ≤ ‖v g - v h‖ := by
    have hmem : h ∈ S := (finite_wordBall R).mem_toFinset.2 hh
    have hc : (v g - v h) (e ⟨h, hmem⟩) = wordDist g h := by
      simp [v, wordDist_self]
    have h2 := norm_le_pi_norm (v g - v h) (e ⟨h, hmem⟩)
    rw [hc, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)] at h2
    exact h2
  refine ⟨?_, ?_⟩
  · have h1 := (hT (v g - v h)).1
    rw [map_sub] at h1
    rw [one_mul]
    exact hlow.trans h1
  · rw [← map_sub, mul_one]
    rcases le_or_gt 0 c with hc | hc
    · exact (hT _).2.trans (mul_le_mul_of_nonneg_left (hv g h) hc)
    · have h1 := (hT (v g - v h)).1
      have h2 := (hT (v g - v h)).2
      have h0 : ‖v g - v h‖ = 0 := by
        nlinarith [norm_nonneg (v g - v h), norm_nonneg (T (v g - v h))]
      have hd : (wordDist g h : ℝ) = 0 := le_antisymm (h0 ▸ hlow) (Nat.cast_nonneg _)
      rw [hd, mul_zero]
      rw [h0, mul_zero] at h2
      exact h2

end

end B0197
