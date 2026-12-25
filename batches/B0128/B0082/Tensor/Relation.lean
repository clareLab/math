module

public import B0082.Tensor.Restriction

@[expose] public section

namespace B0082

namespace Tensor

variable {F : Type*} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem isRestriction_of_relation {S T : Tensor F ι} (P : ((i : ι) → S.index i) → Prop)
    (Q : ((i : ι) → T.index i) → Prop) (hS1 : ∀ b, P b → S.entry b = 1)
    (hS0 : ∀ b, ¬P b → S.entry b = 0) (hT1 : ∀ a, Q a → T.entry a = 1)
    (hT0 : ∀ a, ¬Q a → T.entry a = 0)
    (R : ∀ i, S.index i → T.index i → Prop) (f : ((i : ι) → S.index i) → (i : ι) → T.index i)
    (hf : ∀ b, P b → Q (f b) ∧ ∀ i, R i (b i) (f b i))
    (hu : ∀ b a, Q a → (∀ i, R i (b i) (a i)) → P b ∧ a = f b) : S.IsRestriction T := by
  classical
  refine ⟨fun i b a => if R i b a then 1 else 0, fun b => ?_⟩
  have key : ∀ a, (∏ i, (if R i (b i) (a i) then (1 : F) else 0)) * T.entry a =
      if Q a ∧ ∀ i, R i (b i) (a i) then 1 else 0 := by
    intro a
    by_cases hR : ∀ i, R i (b i) (a i)
    · rw [Finset.prod_eq_one fun i _ => ite_eq_left (hR i), one_mul]
      by_cases hQ : Q a
      · rw [hT1 a hQ, ite_eq_left ⟨hQ, hR⟩]
      · rw [hT0 a hQ, ite_eq_right fun h => hQ h.1]
    · push Not at hR
      obtain ⟨i, hi⟩ := hR
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), zero_mul, ite_eq_right]
      exact fun h => hi (h.2 i)
  simp_rw [key]
  by_cases hP : P b
  · rw [hS1 b hP, Finset.sum_eq_single (f b)]
    · rw [ite_eq_left (hf b hP)]
    · intro a _ ha
      rw [ite_eq_right]
      exact fun h => ha (hu b a h.1 h.2).2
    · simp
  · rw [hS0 b hP, Finset.sum_eq_zero]
    intro a _
    rw [ite_eq_right]
    exact fun h => hP (hu b a h.1 h.2).1

end Tensor

end B0082
