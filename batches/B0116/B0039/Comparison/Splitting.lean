module

public import B0039.Hadamard.Barycenter

@[expose] public section

namespace B0039

noncomputable section

section Split

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]

def mixAt (T : Finset ι) (u u' : ι → A) : ι → A := fun i => if i ∈ T then u' i else u i

omit [Fintype ι] [Fintype A] in
theorem mixAt_apply (T : Finset ι) (u u' : ι → A) (i : ι) :
    mixAt T u u' i = if i ∈ T then u' i else u i := rfl

def swapAt (T : Finset ι) : Equiv.Perm ((ι → A) × (ι → A)) where
  toFun p := (mixAt T p.1 p.2, mixAt T p.2 p.1)
  invFun p := (mixAt T p.1 p.2, mixAt T p.2 p.1)
  left_inv p := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      simp only [mixAt_apply] <;> split_ifs <;> rfl
  right_inv p := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      simp only [mixAt_apply] <;> split_ifs <;> rfl

omit [Fintype ι] [Fintype A] in
theorem swapAt_fst (T : Finset ι) (p : (ι → A) × (ι → A)) :
    (swapAt T p).1 = mixAt T p.1 p.2 := rfl

omit [Fintype ι] [Fintype A] in
theorem swapAt_snd (T : Finset ι) (p : (ι → A) × (ι → A)) :
    (swapAt T p).2 = mixAt T p.2 p.1 := rfl

omit [Fintype ι] [Fintype A] in
theorem mixAt_empty (u u' : ι → A) : mixAt ∅ u u' = u := by
  funext i
  simp [mixAt_apply]

omit [Fintype ι] [Fintype A] in
theorem mixAt_single (c : ι) (u u' : ι → A) : mixAt {c} u u' = Function.update u c (u' c) := by
  funext i
  by_cases h : i = c
  · subst h
    simp [mixAt_apply]
  · simp [mixAt_apply, h]

omit [Fintype ι] [Fintype A] in
theorem mixAt_ins_c {c : ι} {S : Finset ι} (hc : c ∉ S) (u u' : ι → A) :
    mixAt (insert c S) (mixAt {c} u u') (mixAt {c} u' u) = mixAt S u u' := by
  funext i
  by_cases h : i = c
  · subst h
    simp [mixAt_apply, hc]
  · by_cases hS : i ∈ S
    · simp [mixAt_apply, h, hS]
    · simp [mixAt_apply, h, hS]

omit [Fintype ι] [Fintype A] in
theorem mixAt_S_c {c : ι} {S : Finset ι} (hc : c ∉ S) (u u' : ι → A) :
    mixAt S (mixAt {c} u u') (mixAt {c} u' u) = mixAt (insert c S) u u' := by
  funext i
  by_cases h : i = c
  · subst h
    simp [mixAt_apply, hc]
  · by_cases hS : i ∈ S
    · simp [mixAt_apply, h, hS]
    · simp [mixAt_apply, h, hS]

omit [Fintype ι] [Fintype A] in
theorem mixAt_c_S {c : ι} {S : Finset ι} (hc : c ∉ S) (u u' : ι → A) :
    mixAt {c} (mixAt S u u') (mixAt S u' u) = mixAt (insert c S) u u' := by
  funext i
  by_cases h : i = c
  · subst h
    simp [mixAt_apply, hc]
  · by_cases hS : i ∈ S
    · simp [mixAt_apply, h, hS]
    · simp [mixAt_apply, h, hS]

omit [Fintype A] in
theorem prod_swapAt {w : A → A → ℝ} (hw : ∀ a b, w a b = w b a) (T : Finset ι)
    (p : (ι → A) × (ι → A)) :
    ∏ i, w ((swapAt T p).1 i) ((swapAt T p).2 i) = ∏ i, w (p.1 i) (p.2 i) := by
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [swapAt_fst, swapAt_snd, mixAt_apply, mixAt_apply]
  split_ifs
  · exact hw _ _
  · rfl

theorem sum_swapAt {w : A → A → ℝ} (hw : ∀ a b, w a b = w b a) (T : Finset ι)
    (f : (ι → A) × (ι → A) → ℝ) :
    ∑ p, (∏ i, w (p.1 i) (p.2 i)) * f (swapAt T p) = ∑ p, (∏ i, w (p.1 i) (p.2 i)) * f p := by
  rw [← Equiv.sum_comp (swapAt T) (fun p => (∏ i, w (p.1 i) (p.2 i)) * f p)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [prod_swapAt hw]

theorem split_energy {X : Type*} [MetricSpace X] [CompleteSpace X] [IsHadamard X]
    {w : A → A → ℝ} (hw0 : ∀ a b, 0 ≤ w a b) (hw : ∀ a b, w a b = w b a) (G : (ι → A) → X)
    (S : Finset ι) :
    ∑ p : (ι → A) × (ι → A), (∏ i, w (p.1 i) (p.2 i)) *
        dist (G p.1) (G (mixAt S p.1 p.2)) ^ 2 ≤
      ∑ c ∈ S, ∑ p : (ι → A) × (ι → A), (∏ i, w (p.1 i) (p.2 i)) *
        dist (G p.1) (G (mixAt {c} p.1 p.2)) ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp [mixAt_empty]
  | insert c S hc ih =>
    rw [Finset.sum_insert hc]
    have hW0 : ∀ p : (ι → A) × (ι → A), 0 ≤ ∏ i, w (p.1 i) (p.2 i) := fun p =>
      Finset.prod_nonneg fun i _ => hw0 _ _
    have hq : ∀ p : (ι → A) × (ι → A),
        (∏ i, w (p.1 i) (p.2 i)) * dist (G p.1) (G (mixAt (insert c S) p.1 p.2)) ^ 2 +
          (∏ i, w (p.1 i) (p.2 i)) * dist (G (mixAt {c} p.1 p.2)) (G (mixAt S p.1 p.2)) ^ 2 ≤
        (∏ i, w (p.1 i) (p.2 i)) * dist (G p.1) (G (mixAt {c} p.1 p.2)) ^ 2 +
          (∏ i, w (p.1 i) (p.2 i)) *
            dist (G (mixAt {c} p.1 p.2)) (G (mixAt (insert c S) p.1 p.2)) ^ 2 +
          (∏ i, w (p.1 i) (p.2 i)) *
            dist (G (mixAt (insert c S) p.1 p.2)) (G (mixAt S p.1 p.2)) ^ 2 +
          (∏ i, w (p.1 i) (p.2 i)) * dist (G (mixAt S p.1 p.2)) (G p.1) ^ 2 := by
      intro p
      have h := mul_le_mul_of_nonneg_left (quadrilateral (G p.1) (G (mixAt {c} p.1 p.2))
        (G (mixAt (insert c S) p.1 p.2)) (G (mixAt S p.1 p.2))) (hW0 p)
      linarith
    have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hq p
    simp only [Finset.sum_add_distrib] at hsum
    have e24 := sum_swapAt hw {c}
      (fun p => dist (G p.1) (G (mixAt (insert c S) p.1 p.2)) ^ 2)
    simp only [swapAt_fst, swapAt_snd, mixAt_ins_c hc] at e24
    have e23 := sum_swapAt hw {c} (fun p => dist (G p.1) (G (mixAt S p.1 p.2)) ^ 2)
    simp only [swapAt_fst, swapAt_snd, mixAt_S_c hc] at e23
    have e34 := sum_swapAt hw S (fun p => dist (G p.1) (G (mixAt {c} p.1 p.2)) ^ 2)
    simp only [swapAt_fst, swapAt_snd, mixAt_c_S hc] at e34
    have e41 : ∑ p : (ι → A) × (ι → A), (∏ i, w (p.1 i) (p.2 i)) *
        dist (G (mixAt S p.1 p.2)) (G p.1) ^ 2 =
        ∑ p : (ι → A) × (ι → A), (∏ i, w (p.1 i) (p.2 i)) *
          dist (G p.1) (G (mixAt S p.1 p.2)) ^ 2 :=
      Finset.sum_congr rfl fun p _ => by rw [dist_comm]
    have e43 : ∑ p : (ι → A) × (ι → A), (∏ i, w (p.1 i) (p.2 i)) *
        dist (G (mixAt (insert c S) p.1 p.2)) (G (mixAt S p.1 p.2)) ^ 2 =
        ∑ p : (ι → A) × (ι → A), (∏ i, w (p.1 i) (p.2 i)) *
          dist (G (mixAt S p.1 p.2)) (G (mixAt (insert c S) p.1 p.2)) ^ 2 :=
      Finset.sum_congr rfl fun p _ => by rw [dist_comm]
    linarith

end Split

end

end B0039
