module

public import B0177.Criteria
public import Mathlib.Tactic.NoncommRing

@[expose] public noncomputable section

namespace B0177

universe u

namespace IsVonNeumannRegular

variable {U W : Type u} [Ring U] [Ring W] (hU : IsVonNeumannRegular U)

include hU

theorem exists_coefficients {ι : Type*} (s : Finset ι) (a : ι → U) :
    ∃ c : ι → U, ∀ i ∈ s, a i * (∑ j ∈ s, c j * a j) = a i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨c, hc⟩ := ih
    let e := ∑ j ∈ s, c j * a j
    let x := a i * (1 - e)
    obtain ⟨y, hy⟩ := hU x
    let d := (1 - e) * y
    let b (j : ι) := if j = i then d else (1 - d * a i) * c j
    have hb : ∑ j ∈ insert i s, b j * a j = e + d * x := by
      rw [Finset.sum_insert hi, show b i = d by simp [b]]
      have hs : ∑ j ∈ s, b j * a j = (1 - d * a i) * e := by
        unfold e
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        unfold b
        rw [ite_eq_right (show j ≠ i by
          intro h
          exact hi (h ▸ hj)), mul_assoc]
      rw [hs]
      unfold x
      noncomm_ring
    refine ⟨b, fun j hj => ?_⟩
    rw [hb, mul_add, ← mul_assoc, show d = (1 - e) * y from rfl, ← mul_assoc (a j) (1 - e) y]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · change a j * e + x * y * x = _
      rw [hy, show x = a j * (1 - e) from rfl, mul_sub, mul_one]
      abel
    · have he : a j * e = a j := hc j hj
      rw [he, mul_sub (a j) 1 e, mul_one, he, sub_self, zero_mul, zero_mul, add_zero]

theorem solve {ι κ : Type*} (j : U →+* W) (hj : Function.Injective j)
    (s : Finset ι) (t : Finset κ) (A : ι → κ → U) (b : ι → U) (x : κ → W)
    (hx : ∀ i ∈ s, (∑ l ∈ t, j (A i l) * x l) = j (b i)) :
    ∃ y : κ → U, ∀ i ∈ s, (∑ l ∈ t, A i l * y l) = b i := by
  classical
  induction t using Finset.induction_on generalizing A b with
  | empty =>
    refine ⟨0, fun i hi => hj ?_⟩
    simpa using hx i hi
  | @insert k t hk ih =>
    obtain ⟨c, hc⟩ := hU.exists_coefficients s (fun i => A i k)
    let D (l : κ) := ∑ i ∈ s, c i * A i l
    let d := ∑ i ∈ s, c i * b i
    have hd : (∑ l ∈ insert k t, j (D l) * x l) = j d := by
      unfold d D
      simp only [map_sum, map_mul, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.mul_sum, hx i hi]
    rw [Finset.sum_insert hk] at hd
    let A' (i : ι) (l : κ) := A i l - A i k * D l
    let b' (i : ι) := b i - A i k * d
    have h' (i : ι) (hi : i ∈ s) : (∑ l ∈ t, j (A' i l) * x l) = j (b' i) := by
      have he : A i k * D k = A i k := hc i hi
      have hi' := hx i hi
      rw [Finset.sum_insert hk] at hi'
      simp only [A', b', map_sub, map_mul, sub_mul, mul_assoc, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
      rw [← hi', ← hd, mul_add, ← mul_assoc, ← map_mul, he]
      abel
    obtain ⟨y, hy⟩ := ih A' b' h'
    let z := d - ∑ l ∈ t, D l * y l
    refine ⟨fun l => if l = k then z else y l, fun i hi => ?_⟩
    simp only [Finset.sum_insert hk, ↓reduceIte]
    have ht : (∑ l ∈ t, A i l * (if l = k then z else y l)) = ∑ l ∈ t, A i l * y l :=
      Finset.sum_congr rfl fun l hl => by
        rw [ite_eq_right (show l ≠ k by intro h; exact hk (h ▸ hl))]
    rw [ht]
    have hi' := hy i hi
    simp only [A', b', sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum] at hi'
    unfold z
    rw [mul_sub]
    rw [sub_eq_iff_eq_add.mp hi']
    abel

end IsVonNeumannRegular

end B0177
