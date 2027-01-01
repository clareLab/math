module

public import B0194.Lemmas

@[expose] public noncomputable section

namespace B0194

open scoped Classical

variable {α β : Type*} [Fintype β]

theorem submodular_cover (f : Finset α → ℤ) (h0 : f ∅ = 0)
    (hs : ∀ s t, f (s ∪ t) + f (s ∩ t) ≤ f s + f t)
    (A : β → Finset α) (k : ℕ)
    (hc : ∀ x, (Finset.univ.filter fun i => x ∈ A i).card = k) (s : Finset α) :
    k * f s ≤ ∑ i, f (s ∩ A i) := by
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | @insert x s hx ih =>
    have h (i : β) : f (s ∩ A i) + (if x ∈ A i then f (insert x s) - f s else 0) ≤
        f (insert x s ∩ A i) := by
      by_cases hi : x ∈ A i
      · rw [ite_eq_left hi]
        have hu : s ∪ (insert x s ∩ A i) = insert x s := by
          ext y
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert]
          by_cases h : y = x
          · simp [h, hi]
          · simp [h]; tauto
        have he : s ∩ (insert x s ∩ A i) = s ∩ A i := by
          ext y
          simp only [Finset.mem_inter, Finset.mem_insert]
          tauto
        have hh := hs s (insert x s ∩ A i)
        rw [hu, he] at hh
        linarith
      · have he : insert x s ∩ A i = s ∩ A i := by
          ext y
          by_cases h : y = x <;> simp [h, hi]
        simp [hi, he]
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, hc, nsmul_eq_mul] at hh
    linarith

variable {Q : Type*} [Group Q] [Fintype Q]

def rightShift (s : Finset Q) (g : Q) : Finset Q :=
  s.map (Equiv.mulRight g).toEmbedding

omit [Fintype Q] in
theorem mem_rightShift {x g : Q} {s : Finset Q} :
    x ∈ rightShift s g ↔ x * g⁻¹ ∈ s := by
  simp [rightShift]

theorem rightShift_cover (s : Finset Q) (x : Q) :
    (Finset.univ.filter fun g => x ∈ rightShift s g).card = s.card := by
  refine Finset.card_bij (fun g _ => x * g⁻¹) ?_ ?_ ?_
  · exact fun g hg => mem_rightShift.mp (Finset.mem_filter.mp hg).2
  · intro g _ h _ he
    exact inv_injective (mul_left_cancel he)
  · intro y hy
    refine ⟨y⁻¹ * x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_rightShift.mpr ?_⟩, ?_⟩
    · simpa [← mul_assoc] using hy
    · simp [← mul_assoc]

theorem submodular_translate (f : Finset Q → ℤ) (h0 : f ∅ = 0)
    (hs : ∀ s t, f (s ∪ t) + f (s ∩ t) ≤ f s + f t) (s : Finset Q)
    (r : ℤ) (hr : ∀ g, f (rightShift s g) ≤ r) :
    (s.card : ℤ) * f Finset.univ ≤ Fintype.card Q * r := by
  have h := submodular_cover f h0 hs (rightShift s) _ (rightShift_cover s) Finset.univ
  simp only [Finset.univ_inter] at h
  refine h.trans ((Finset.sum_le_sum (fun i _ => hr i)).trans ?_)
  simp

end B0194
