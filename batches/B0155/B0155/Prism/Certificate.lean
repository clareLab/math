module

public import B0155.Prism.Lumping

@[expose] public section

namespace B0155

open Finset

noncomputable section

def dotList : List ℤ → List ℤ → ℤ
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: l, b :: m => a * b + dotList l m

theorem dotList_comm : ∀ l m : List ℤ, dotList l m = dotList m l
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: l, b :: m => by rw [dotList, dotList, dotList_comm l m, mul_comm]

theorem dotList_eq_sum : ∀ (N : ℕ) (l m : List ℤ), l.length ≤ N →
    dotList l m = ∑ k : Fin N, l.getD k 0 * m.getD k 0
  | N, [], m, _ => by simp [dotList]
  | 0, a :: l, m, h => by simp at h
  | N + 1, a :: l, [], _ => by simp [dotList]
  | N + 1, a :: l, b :: m, h => by
    rw [dotList, Fin.sum_univ_succ, dotList_eq_sum N l m (by simpa using h)]
    simp

def certificateMatrix (i j : Fin 84) : ℤ :=
  2000 * classSize i * ((if i = j then 9 else 0) - ((neighbourClasses i).count j.val : ℤ)) -
    (if i = j then 5000 * classSize i else 0) + 20 * classSize i * classSize j +
      2 * (classSize i * classLayer i) * (classSize j * classLayer j)

def choleskyColumn (i : Fin 84) : List ℤ := prismCholeskyColumns.getD i []

def certificateError (i j : Fin 84) : ℤ :=
  prismCholeskyScale * certificateMatrix i j - dotList (choleskyColumn i) (choleskyColumn j)

theorem certificateMatrix_symm : ∀ i j : Fin 84, certificateMatrix i j = certificateMatrix j i := by
  decide +kernel

theorem choleskyColumn_length : ∀ i : Fin 84, (choleskyColumn i).length ≤ 84 := by
  decide +kernel

theorem certificateError_dominant :
    ∀ i : Fin 84, ∑ j, |certificateError i j| ≤ 2 * certificateError i i := by
  decide +kernel

theorem neighbourClasses_lt : ∀ i : Fin 84, ∀ n ∈ neighbourClasses i, n < 84 := by
  decide +kernel

theorem quadratic_nonneg_of_dominant {m : ℕ} (E : Fin m → Fin m → ℝ) (hs : ∀ i j, E i j = E j i)
    (hd : ∀ i, ∑ j, |E i j| ≤ 2 * E i i) (c : Fin m → ℝ) :
    0 ≤ ∑ i, ∑ j, E i j * c i * c j := by
  have hdiag : ∀ i, 0 ≤ E i i := fun i => by
    have h1 : |E i i| ≤ ∑ j, |E i j| :=
      Finset.single_le_sum (f := fun j => |E i j|) (fun j _ => abs_nonneg _) (mem_univ i)
    have h2 := neg_abs_le (E i i)
    linarith [hd i]
  have hpt : ∀ i j, 2 * (if i = j then E i i * c i ^ 2 else 0) - |E i j| * c i ^ 2 / 2 -
      |E i j| * c j ^ 2 / 2 ≤ E i j * c i * c j := by
    intro i j
    split_ifs with h
    · subst h
      rw [abs_of_nonneg (hdiag i)]
      nlinarith
    · have h1 : |c i * c j| ≤ (c i ^ 2 + c j ^ 2) / 2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|c i| - |c j|), sq_abs (c i), sq_abs (c j)]
      have h2 : -(|E i j| * |c i * c j|) ≤ E i j * (c i * c j) := by
        rw [← abs_mul]
        exact neg_abs_le _
      have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (E i j))
      have e : E i j * c i * c j = E i j * (c i * c j) := by ring
      rw [e]
      nlinarith
  have key := Finset.sum_le_sum fun i (_ : i ∈ univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ univ) => hpt i j
  have s1 : ∑ i, ∑ j, (if i = j then E i i * c i ^ 2 else (0 : ℝ)) = ∑ i, E i i * c i ^ 2 := by
    simp
  have s2 : ∑ i, ∑ j, |E i j| * c j ^ 2 = ∑ i, ∑ j, |E i j| * c i ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs]
  have s3 : ∑ i, ∑ j, |E i j| * c i ^ 2 = ∑ i, c i ^ 2 * ∑ j, |E i j| := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have s4 : 0 ≤ 2 * ∑ i, E i i * c i ^ 2 - ∑ i, c i ^ 2 * ∑ j, |E i j| := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun i _ => ?_
    have := mul_nonneg (sq_nonneg (c i)) (sub_nonneg.2 (hd i))
    nlinarith
  have s5 : ∑ i, ∑ j, (2 * (if i = j then E i i * c i ^ 2 else 0) - |E i j| * c i ^ 2 / 2 -
      |E i j| * c j ^ 2 / 2) = 2 * ∑ i, ∑ j, (if i = j then E i i * c i ^ 2 else (0 : ℝ)) -
        (∑ i, ∑ j, |E i j| * c i ^ 2) / 2 - (∑ i, ∑ j, |E i j| * c j ^ 2) / 2 := by
    simp only [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
  linarith

theorem cast_dotList (l m : List ℤ) (hl : l.length ≤ 84) :
    (dotList l m : ℝ) = ∑ k : Fin 84, (l.getD k 0 : ℝ) * (m.getD k 0 : ℝ) := by
  rw [dotList_eq_sum 84 l m hl]
  push_cast
  rfl

theorem certificate_nonneg (c : Fin 84 → ℝ) :
    0 ≤ ∑ i, ∑ j, (certificateMatrix i j : ℝ) * c i * c j := by
  have hE := quadratic_nonneg_of_dominant (fun i j => (certificateError i j : ℝ))
    (fun i j => by
      simp only [certificateError, certificateMatrix_symm i j, dotList_comm (choleskyColumn i)])
    (fun i => by exact_mod_cast certificateError_dominant i) c
  have hR : 0 ≤ ∑ i, ∑ j, (dotList (choleskyColumn i) (choleskyColumn j) : ℝ) * c i * c j := by
    set R : Fin 84 → Fin 84 → ℝ := fun i k => ((choleskyColumn i).getD k 0 : ℝ) with hR
    have h : ∑ i, ∑ j, (dotList (choleskyColumn i) (choleskyColumn j) : ℝ) * c i * c j =
        ∑ k : Fin 84, (∑ i, R i k * c i) ^ 2 := by
      calc _ = ∑ i, ∑ j, ∑ k : Fin 84, R i k * R j k * c i * c j := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [cast_dotList _ _ (choleskyColumn_length i), Finset.sum_mul, Finset.sum_mul]
        _ = ∑ i, ∑ k : Fin 84, ∑ j, R i k * R j k * c i * c j :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ k : Fin 84, ∑ i, ∑ j, R i k * R j k * c i * c j := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [sq, Finset.sum_mul_sum]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h]
    exact Finset.sum_nonneg fun k _ => sq_nonneg _
  have hsplit : (prismCholeskyScale : ℝ) * ∑ i, ∑ j, (certificateMatrix i j : ℝ) * c i * c j =
      ∑ i, ∑ j, (dotList (choleskyColumn i) (choleskyColumn j) : ℝ) * c i * c j +
        ∑ i, ∑ j, (certificateError i j : ℝ) * c i * c j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [certificateError]
    push_cast
    ring
  have hscale : (0 : ℝ) < prismCholeskyScale := by norm_num [prismCholeskyScale]
  have h0 : 0 ≤ (prismCholeskyScale : ℝ) * ∑ i, ∑ j, (certificateMatrix i j : ℝ) * c i * c j := by
    rw [hsplit]
    exact add_nonneg hR hE
  exact (mul_nonneg_iff_of_pos_left hscale).1 h0

theorem sum_map_liftClass (l : List ℕ) (hl : ∀ n ∈ l, n < 84) (c : Fin 84 → ℝ) :
    (l.map (liftClass c)).sum = ∑ j, (l.count j.val : ℝ) * c j := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a < 84 := hl a List.mem_cons_self
    rw [List.map_cons, List.sum_cons, ih fun n hn => hl n (List.mem_cons_of_mem a hn)]
    have h1 : ∑ j : Fin 84, ((a :: l).count j.val : ℝ) * c j =
        ∑ j : Fin 84, (l.count j.val : ℝ) * c j +
          ∑ j : Fin 84, (if a = j.val then (1 : ℝ) else 0) * c j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [List.count_cons]
      by_cases h : a = j.val <;> simp [h, add_mul]
    have h2 : ∑ j : Fin 84, (if a = j.val then (1 : ℝ) else 0) * c j = c ⟨a, ha⟩ := by
      rw [Fintype.sum_eq_single ⟨a, ha⟩]
      · simp
      · intro j hj
        have : a ≠ j.val := fun h => hj (Fin.ext h.symm)
        simp [this]
    rw [h1, h2, liftClass, dite_eq_left ha]
    ring

theorem certificate_identity (c : Fin 84 → ℝ) :
    ∑ i, ∑ j, (certificateMatrix i j : ℝ) * c i * c j =
      2000 * ∑ i, (classSize i : ℝ) * c i *
          (9 * c i - ∑ j, ((neighbourClasses i).count j.val : ℝ) * c j) -
        5000 * ∑ i, (classSize i : ℝ) * c i ^ 2 + 20 * (∑ i, (classSize i : ℝ) * c i) ^ 2 +
          2 * (∑ i, (classSize i : ℝ) * (classLayer i : ℝ) * c i) ^ 2 := by
  have r1 : 2000 * ∑ i, (classSize i : ℝ) * c i *
      (9 * c i - ∑ j, ((neighbourClasses i).count j.val : ℝ) * c j) =
      ∑ i, ∑ j, 2000 * ((classSize i : ℝ) * c i *
        ((if i = j then 9 * c j else 0) - ((neighbourClasses i).count j.val : ℝ) * c j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : 9 * c i - ∑ j, ((neighbourClasses i).count j.val : ℝ) * c j =
        ∑ j, ((if i = j then 9 * c j else 0) - ((neighbourClasses i).count j.val : ℝ) * c j) := by
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq]
      simp
    rw [e, Finset.mul_sum, Finset.mul_sum]
  have r2 : 5000 * ∑ i, (classSize i : ℝ) * c i ^ 2 =
      ∑ i, ∑ j, (if i = j then 5000 * ((classSize i : ℝ) * c i * c j) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
    ring
  have r3 : 20 * (∑ i, (classSize i : ℝ) * c i) ^ 2 =
      ∑ i, ∑ j, 20 * ((classSize i : ℝ) * c i * ((classSize j : ℝ) * c j)) := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  have r4 : 2 * (∑ i, (classSize i : ℝ) * (classLayer i : ℝ) * c i) ^ 2 =
      ∑ i, ∑ j, 2 * ((classSize i : ℝ) * (classLayer i : ℝ) * c i *
        ((classSize j : ℝ) * (classLayer j : ℝ) * c j)) := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  rw [r1, r2, r3, r4, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [certificateMatrix]
  push_cast
  split_ifs with h
  · subst h
    ring
  · ring

end

end B0155
