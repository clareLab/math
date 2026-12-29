module

public import B0183.Series.WeightedShift
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183.Series

universe u v w

variable {k : Type u} [Field k] {K : Type v} [Field K] {X : Type w}

theorem finrank_range_ge_of_shift {m d : ℕ} (T : Module.End K (Fin m → K))
    (h : ∀ (i : ℕ) (hi : i + d < m) (z : Fin m → K),
      (∀ j : Fin m, i + d < j.val → z j = 0) → T z ⟨i, by omega⟩ = 0 →
        z ⟨i + d, hi⟩ = 0) :
    m - d ≤ Module.finrank K (LinearMap.range T) := by
  let L : (Fin m → K) →ₗ[K] (Fin d → K) :=
    LinearMap.pi fun i => if hi : i.val < m then LinearMap.proj ⟨i.val, hi⟩ else 0
  have hinj : Function.Injective (L.comp (LinearMap.ker T).subtype) := by
    refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
    have hT := LinearMap.mem_ker.mp z.property
    suffices ∀ n : ℕ, ∀ j : Fin m, m - j.val = n → z.val j = 0 from
      Subtype.ext (funext fun j => this _ j rfl)
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro j hj
      by_cases hjd : j.val < d
      · have he := congrFun hz ⟨j.val, hjd⟩
        simpa [L, j.isLt] using he
      have he := h (j.val - d) (by omega) z.val (fun t ht => ih _ (by omega) t rfl)
        (by rw [hT]; rfl)
      simpa [Nat.sub_add_cancel (le_of_not_gt hjd)] using he
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  have he := T.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at hle he
  omega

variable [Algebra k K] (m : ℕ) (J : Finset X) (g : ℕ × X → K)

theorem shiftEvaluation_eq_zero (f : Series k X)
    (hf : ∀ w : List X, w.length < m → (∀ x ∈ w, x ∈ J) → f.coeff w = 0) :
    shiftEvaluation m J g f = 0 := by
  refine LinearMap.ext fun z => funext fun i => ?_
  rw [shiftEvaluation_apply]
  refine Finset.sum_eq_zero fun n _ => ?_
  split_ifs with h
  · have he : homogeneousPolynomial J f i.val n = 0 := by
      refine Finset.sum_eq_zero fun w hw => ?_
      obtain ⟨hw, hJ⟩ := mem_words.mp hw
      rw [hf w (by omega) hJ, map_zero, zero_mul]
    rw [he, map_zero, zero_mul]
  · rfl

theorem finrank_shiftEvaluation {f : Series k X} {d : ℕ} {v : List X}
    (hinj : Function.Injective (MvPolynomial.aeval g : MvPolynomial (ℕ × X) k →ₐ[k] K))
    (hv : v ∈ words J d) (hf : f.coeff v ≠ 0)
    (hl : ∀ w, w.length < d → f.coeff w = 0) :
    m - d ≤ Module.finrank K (LinearMap.range (shiftEvaluation m J g f)) := by
  refine finrank_range_ge_of_shift _ fun i hi z hz he => ?_
  rw [shiftEvaluation_apply, Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr (by omega))]
    at he
  · rw [dite_eq_left hi] at he
    exact (mul_eq_zero.mp he).resolve_left fun h =>
      homogeneousPolynomial_ne_zero hv hf i (hinj (h.trans (map_zero _).symm))
  · intro n _ hn
    split_ifs with h
    · rcases lt_or_gt_of_ne hn with hlt | hgt
      · have h0 : homogeneousPolynomial J f i n = 0 := by
          refine Finset.sum_eq_zero fun w hw => ?_
          rw [hl w ((mem_words.mp hw).1.trans_lt hlt), map_zero, zero_mul]
        rw [h0, map_zero, zero_mul]
      · rw [hz _ (by simp [hgt]), mul_zero]
    · rfl

end B0183.Series
