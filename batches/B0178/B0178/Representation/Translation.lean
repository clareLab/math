module

public import B0178.Representation.Prism
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

noncomputable section

namespace B0178

variable {α ι K : Type} [Field K]

theorem detThree_swap (x y z : Fin 3 → K) :
    detThree x y z = -detThree y x z := by
  simp only [detThree_eq]
  ring

theorem detThree_swap_right (x y z : Fin 3 → K) :
    detThree x y z = -detThree x z y := by
  simp only [detThree_eq]
  ring

theorem detThree_cycle (x y z : Fin 3 → K) :
    detThree x y z = detThree y z x := by
  rw [detThree_swap, detThree_swap_right y x z, neg_neg]

def translate (f : α → Option ι) (v : α → Fin 3 → K) (d : ι → Fin 3 → K)
    (x : α) : Fin 3 → K :=
  match f x with
  | none => v x
  | some i => v x + d i

theorem detThree_translation (x y z w : Fin 3 → K) :
    detThree (x + x 2 • w) (y + y 2 • w) (z + z 2 • w) = (1 + w 2) * detThree x y z := by
  simp only [detThree_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem translate_of_mem {f : α → Option ι} {v : α → Fin 3 → K} (d : ι → Fin 3 → K)
    (h : ∀ x, v x 2 = if (f x).isSome then 1 else 0)
    {i : ι} {x : α} (hx : f x = none ∨ f x = some i) :
    translate f v d x = v x + v x 2 • d i := by
  rcases hx with hx | hx <;> simp [translate, h, hx]

open MvPolynomial in
def translationEntry (f : α → Option ι) (v : α → Fin 3 → K) (x : α) (j : Fin 3) :
    MvPolynomial (ι × Fin 3) K :=
  match f x with
  | none => C (v x j)
  | some i => C (v x j) + X (i, j)

open MvPolynomial in
theorem eval_translationEntry (f : α → Option ι) (v : α → Fin 3 → K)
    (d : ι → Fin 3 → K) (x : α) (j : Fin 3) :
    eval (Function.uncurry d) (translationEntry f v x j) = translate f v d x j := by
  cases h : f x <;> simp [translationEntry, h, translate]

open MvPolynomial in
theorem exists_translation [Finite α] [Infinite K] (f : α → Option ι) (v : α → Fin 3 → K) :
    ∃ d : ι → Fin 3 → K, ∀ x y z,
      detThree (translate f v d x) (translate f v d y) (translate f v d z) = 0 →
      ∀ e : ι → Fin 3 → K,
        detThree (translate f v e x) (translate f v e y) (translate f v e z) = 0 := by
  classical
  let w := translationEntry f v
  let F (a : α × α × α) : MvPolynomial (ι × Fin 3) K :=
    let x := w a.1
    let y := w a.2.1
    let z := w a.2.2
    x 0 * y 1 * z 2 - x 0 * y 2 * z 1 - x 1 * y 0 * z 2 +
      x 1 * y 2 * z 0 + x 2 * y 0 * z 1 - x 2 * y 1 * z 0
  have he (d : ι → Fin 3 → K) (x y z : α) :
      eval (Function.uncurry d) (F (x, y, z)) =
        detThree (translate f v d x) (translate f v d y) (translate f v d z) := by
    simp only [F, w, map_sub, map_mul, map_add, eval_translationEntry, detThree_eq]
  let s := (Set.finite_range F).toFinset.erase 0
  have hn : ∏ p ∈ s, p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ hp => (Finset.mem_erase.mp hp).1
  obtain ⟨d, hd⟩ : ∃ d : ι × Fin 3 → K, eval d (∏ p ∈ s, p) ≠ 0 := by
    by_contra! h
    exact hn (MvPolynomial.funext fun d => by rw [h, map_zero])
  rw [map_prod, Finset.prod_ne_zero_iff] at hd
  refine ⟨Function.curry d, fun x y z h e => ?_⟩
  rw [← he] at h ⊢
  by_cases hz : F (x, y, z) = 0
  · rw [hz, map_zero]
  · have hm : F (x, y, z) ∈ s :=
      Finset.mem_erase.mpr ⟨hz, (Set.finite_range F).mem_toFinset.mpr (Set.mem_range_self _)⟩
    exact (hd _ hm h).elim

end B0178
