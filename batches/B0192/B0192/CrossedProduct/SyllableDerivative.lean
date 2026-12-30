module

public import B0192.CrossedProduct.PowerBoundary

@[expose] public section

namespace B0192

open MonoidAlgebra TensorProduct

universe u

variable {ι k G : Type u} [Group G] [Field k] (p : FreeGroup ι →* G)

theorem fox_derivative_eq_on_closure (s : Set ι)
    {d d' : FreeGroup ι → MonoidAlgebra k G}
    (hd : ∀ a b, d (a * b) = d a + of k G (p a) * d b)
    (hd' : ∀ a b, d' (a * b) = d' a + of k G (p a) * d' b)
    (ho : ∀ i ∈ s, d (FreeGroup.of i) = d' (FreeGroup.of i))
    (x : FreeGroup ι) (hx : x ∈ Subgroup.closure (FreeGroup.of '' s)) : d x = d' x := by
  have h : d 1 = 0 := by simpa only [one_mul, map_one, left_eq_add] using hd 1 1
  have h' : d' 1 = 0 := by simpa only [one_mul, map_one, left_eq_add] using hd' 1 1
  induction hx using Subgroup.closure_induction with
  | mem y hy => obtain ⟨i, hi, rfl⟩ := hy; exact ho i hi
  | one => exact h.trans h'.symm
  | mul a b _ _ ha hb => rw [hd, hd', ha, hb]
  | inv a _ ha =>
    rw [fox_derivative_inv (p := p) (k := k) h hd,
      fox_derivative_inv (p := p) (k := k) h' hd', ha]

theorem exists_syllable_derivative (k : Type u) [Field k] (s : Set ι)
    (a b t : ℕ → FreeGroup ι) (m : ℕ) (ht : t 0 = 1)
    (ha : ∀ i < m, a i ∈ Subgroup.closure (FreeGroup.of '' s))
    (hb : ∀ i < m, b i ∈ Subgroup.closure (FreeGroup.of '' sᶜ))
    (hm : ∀ i < m, t (i + 1) = t i * a i * b i) :
    ∃ d : FreeGroup ι → MonoidAlgebra k G,
      (∀ x y, d (x * y) = d x + of k G (p x) * d y) ∧
      d (t m) = ∑ i ∈ Finset.range m, (of k G (p (t i * a i)) - of k G (p (t (i + 1)))) := by
  classical
  let f (x) := 1 - of k G (p x)
  have hf (x y) : f (x * y) = f x + of k G (p x) * f y := by
    unfold f
    rw [map_mul, map_mul, mul_sub, mul_one]
    abel
  obtain ⟨d, h1, ho, hd⟩ := exists_fox_derivative (k := k) p
    (fun i => if i ∈ s then 0 else f (FreeGroup.of i))
  have hl (i) (hi : i < m) : d (a i) = 0 :=
    fox_derivative_eq_on_closure p s (d' := fun _ => 0) hd (by simp)
      (fun j hj => by rw [ho, ite_eq_left hj]) _ (ha i hi)
  have hr (i) (hi : i < m) : d (b i) = f (b i) :=
    fox_derivative_eq_on_closure p sᶜ hd hf
      (fun j hj => by rw [ho, ite_eq_right hj]) _ (hb i hi)
  refine ⟨d, hd, ?_⟩
  suffices ∀ j ≤ m, d (t j) = ∑ i ∈ Finset.range j,
      (of k G (p (t i * a i)) - of k G (p (t (i + 1)))) from this m le_rfl
  intro j hj
  induction j with
  | zero => simp [ht, h1]
  | succ j ih =>
    rw [Finset.sum_range_succ, hm j hj, hd, hd, hl j hj, hr j hj, smul_zero, add_zero,
      ih (Nat.le_of_succ_le hj), smul_eq_mul]
    unfold f
    rw [mul_sub, mul_one, ← map_mul, ← map_mul]

end B0192
