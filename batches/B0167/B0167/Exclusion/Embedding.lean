module

public import B0167.Exclusion.Selection
public import B0167.Permanent.Labelling
public import B0167.Metric.EuclideanEmbedding
public import B0167.Subset.Radius
public import B0118.Comparison.InterchangeComparison

@[expose] public section

namespace B0167

open Finset Real
open B0118 (IsWeight laplacian swapEnergy sum_mul_swapEnergy_le
  kronReductionInequality)

noncomputable section

variable {n s : ℕ}

def swapDefect (k : Fin s → ℕ) (f : (Fin n → Fin s) → ℝ) (x y : Fin n) : ℝ :=
  (∑ σ, fieldLaw k (fun _ _ => 1) σ * (f σ - f (σ ∘ Equiv.swap x y)) ^ 2) / 2

theorem fieldLaw_one_eq {k : Fin s → ℕ} (σ : Fin n → Fin s) :
    fieldLaw k (fun _ _ => 1) σ =
      if σ ∈ colourings k then ((colourings (n := n) k).card : ℝ)⁻¹ else 0 := by
  unfold fieldLaw
  simp only [Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one, one_div]

theorem swapDefect_nonneg (k : Fin s → ℕ) (f : (Fin n → Fin s) → ℝ) (x y : Fin n) :
    0 ≤ swapDefect k f x y := by
  unfold swapDefect
  refine div_nonneg (Finset.sum_nonneg fun σ _ => mul_nonneg ?_ (sq_nonneg _)) zero_le_two
  rw [fieldLaw_one_eq]
  split_ifs
  · positivity
  · exact le_rfl

theorem swapDefect_symm (k : Fin s → ℕ) (f : (Fin n → Fin s) → ℝ) (x y : Fin n) :
    swapDefect k f x y = swapDefect k f y x := by
  unfold swapDefect
  rw [Equiv.swap_comm]

theorem swapDefect_self (k : Fin s → ℕ) (f : (Fin n → Fin s) → ℝ) (x : Fin n) :
    swapDefect k f x x = 0 := by
  unfold swapDefect
  simp

theorem swapEnergy_indicator (k : Fin s → ℕ) (f : (Fin n → Fin s) → ℝ) (x y : Fin n) :
    swapEnergy s (fun c => (((if c ∈ colourings k then f c else 0 : ℝ)) : ℂ)) x y =
      ((colourings (n := n) k).card : ℝ) * swapDefect k f x y := by
  set g : (Fin n → Fin s) → ℝ := fun c => if c ∈ colourings k then f c else 0 with hg
  unfold swapEnergy
  have e1 : (∑ c, star ((g c : ℂ)) * ((g c : ℂ) - (g (c ∘ Equiv.swap x y) : ℂ))).re =
      ∑ c, g c * (g c - g (c ∘ Equiv.swap x y)) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  rw [e1]
  have hsym : ∑ c, g c * (g c - g (c ∘ Equiv.swap x y)) =
      (∑ c, (g c - g (c ∘ Equiv.swap x y)) ^ 2) / 2 := by
    have h1 : ∑ c, g (c ∘ Equiv.swap x y) * (g (c ∘ Equiv.swap x y) - g c) =
        ∑ c, g c * (g c - g (c ∘ Equiv.swap x y)) := by
      have := sum_comp_swap_eq (fun c => g c * (g c - g (c ∘ Equiv.swap x y))) x y
      simp only [comp_swap_comp_swap] at this
      exact this
    have h2 : ∑ c, (g c - g (c ∘ Equiv.swap x y)) ^ 2 =
        ∑ c, g c * (g c - g (c ∘ Equiv.swap x y)) +
          ∑ c, g (c ∘ Equiv.swap x y) * (g (c ∘ Equiv.swap x y) - g c) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [h2, h1]
    ring
  rw [hsym]
  unfold swapDefect
  have hpt : ∀ c, (g c - g (c ∘ Equiv.swap x y)) ^ 2 =
      ((colourings (n := n) k).card : ℝ) *
        (fieldLaw k (fun _ _ => 1) c * (f c - f (c ∘ Equiv.swap x y)) ^ 2) := fun c => by
    rw [fieldLaw_one_eq]
    simp only [hg]
    by_cases hc : c ∈ colourings k
    · have hc' : c ∘ Equiv.swap x y ∈ colourings k := comp_mem_colourings hc _
      have hpos : (0 : ℝ) < (colourings (n := n) k).card :=
        by exact_mod_cast Finset.card_pos.2 ⟨c, hc⟩
      rw [ite_eq_left hc, ite_eq_left hc', ite_eq_left hc]
      field_simp
    · have hc' : c ∘ Equiv.swap x y ∉ colourings k := fun h => hc (by
        have := comp_mem_colourings h (Equiv.swap x y)
        rwa [comp_swap_comp_swap] at this)
      rw [ite_eq_right hc, ite_eq_right hc', ite_eq_right hc]
      ring
  rw [Finset.sum_congr rfl fun c _ => hpt c, ← Finset.mul_sum]
  ring

theorem sum_mul_swapDefect_le {k : Fin s → ℕ} (hs : 1 ≤ s) (hk : ∑ a, k a = n)
    (f : (Fin n → Fin s) → ℝ) {a b : Matrix (Fin n) (Fin n) ℝ} (hb : IsWeight b)
    (ha : IsWeight a) (h : (laplacian a - laplacian b).PosSemidef) :
    ∑ x, ∑ y, b x y * swapDefect k f x y ≤ 146 * ∑ x, ∑ y, a x y * swapDefect k f x y := by
  have hc := sum_mul_swapEnergy_le (kronReductionInequality s) hs hb ha h
    (fun c => (((if c ∈ colourings k then f c else 0 : ℝ)) : ℂ))
  simp only [swapEnergy_indicator] at hc
  have hpos : (0 : ℝ) < (colourings (n := n) k).card := by
    exact_mod_cast Finset.card_pos.2 (colourings_nonempty hk)
  have e : ∀ w : Matrix (Fin n) (Fin n) ℝ, ∑ x, ∑ y, w x y *
      (((colourings (n := n) k).card : ℝ) * swapDefect k f x y) =
      ((colourings (n := n) k).card : ℝ) * ∑ x, ∑ y, w x y * swapDefect k f x y := fun w => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [e, e] at hc
  nlinarith

theorem exists_embedding_swapDefect {k : Fin s → ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s)
    (hk : ∑ a, k a = n) (f : (Fin n → Fin s) → ℝ) :
    ∃ v : Fin n → Pt n, ∀ x y, swapDefect k f x y ≤ ‖v x - v y‖ ^ 2 ∧
      ‖v x - v y‖ ^ 2 ≤ 146 * swapDefect k f x y :=
  exists_embedding_of_comparison hn (swapDefect k f) (swapDefect_nonneg k f)
    (swapDefect_symm k f) (swapDefect_self k f) (by norm_num)
    fun b a hb ha h => sum_mul_swapDefect_le hs hk f hb ha h

end

end B0167
