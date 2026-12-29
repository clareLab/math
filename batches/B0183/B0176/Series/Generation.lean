module

public import B0176.Series.Basic
public import Mathlib.Data.Matrix.Mul

@[expose] public section

noncomputable section

namespace B0176

open Matrix

namespace Series

universe u w

variable {B : Type u} {X : Type w}

def rightQuotient (x : X) (f : Series B X) : Series B X := ⟨fun w => f.coeff (w ++ [x])⟩

theorem coeff_rightQuotient (x : X) (f : Series B X) (w : List X) :
    (rightQuotient x f).coeff w = f.coeff (w ++ [x]) := rfl

variable [Ring B]

def coeffHom (w : List X) : Series B X →+ B where
  toFun f := f.coeff w
  map_zero' := rfl
  map_add' _ _ := rfl

theorem coeff_sum {ι : Type*} (s : Finset ι) (g : ι → Series B X) (w : List X) :
    (∑ i ∈ s, g i).coeff w = ∑ i ∈ s, (g i).coeff w :=
  map_sum (coeffHom w) g s

theorem rightQuotient_mul (x : X) (f g : Series B X) :
    rightQuotient x (f * g) = f * rightQuotient x g + rightQuotient x f * C (g.coeff []) := by
  ext w
  rw [coeff_rightQuotient, coeff_add, coeff_mul_C, coeff_rightQuotient, coeff_mul, coeff_mul,
    List.length_append, List.length_singleton, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [List.take_append_of_le_length hi', List.drop_append_of_le_length hi', coeff_rightQuotient]
  · rw [show w.length + 1 = (w ++ [x]).length by simp, List.take_length, List.drop_length]

def coeffVec {b : ℕ} (y : Fin b → Series B X) (w : List X) : Fin b → B := fun i => (y i).coeff w

def coeffMatrix {m n : ℕ} (U : Matrix (Fin m) (Fin n) (Series B X)) (w : List X) :
    Matrix (Fin m) (Fin n) B :=
  Matrix.of fun i j => (U i j).coeff w

theorem coeffVec_sub {b : ℕ} (y z : Fin b → Series B X) (w : List X) :
    coeffVec (y - z) w = coeffVec y w - coeffVec z w := rfl

theorem coeffVec_mulVec {b l : ℕ} (U : Matrix (Fin b) (Fin l) (Series B X))
    (f : Fin l → Series B X) (w : List X) :
    coeffVec (U *ᵥ f) w = ∑ i ∈ Finset.range (w.length + 1),
      coeffMatrix U (w.take i) *ᵥ coeffVec f (w.drop i) := by
  funext k
  simp only [coeffVec, coeffMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, coeff_sum,
    coeff_mul, Finset.sum_apply]
  exact Finset.sum_comm

theorem coeffVec_mulVec_C {b l : ℕ} (U : Matrix (Fin b) (Fin l) (Series B X)) (d : Fin l → B)
    (w : List X) : coeffVec (U *ᵥ fun j => C (d j)) w = coeffMatrix U w *ᵥ d := by
  funext k
  simp only [coeffVec, coeffMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, coeff_sum,
    coeff_mul_C]

theorem rightQuotient_mulVec {b l : ℕ} (x : X) (U : Matrix (Fin b) (Fin l) (Series B X))
    (y : Fin l → Series B X) :
    (fun i => rightQuotient x ((U *ᵥ y) i)) = U *ᵥ (fun j => rightQuotient x (y j)) +
      U.map (rightQuotient x) *ᵥ fun j => C ((y j).coeff []) := by
  funext i
  ext w
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, coeff_add, coeff_rightQuotient, coeff_sum,
    Matrix.map_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← coeff_rightQuotient, rightQuotient_mul, coeff_add]

theorem rightQuotient_eq_zero_of_mulVec {a b : ℕ} (x : X) {A : Matrix (Fin a) (Fin b) (Series B X)}
    {y : Fin b → Series B X} (hy : A *ᵥ y = 0) (h0 : coeffVec y [] = 0) :
    A *ᵥ (fun j => rightQuotient x (y j)) = 0 := by
  have h := rightQuotient_mulVec x A y
  have hC : (fun j => C ((y j).coeff [] : B)) = (0 : Fin b → Series B X) := by
    funext j
    have hj : (y j).coeff [] = 0 := congrFun h0 j
    rw [hj]
    ext w
    simp [coeff_C]
  rw [hC, Matrix.mulVec_zero, add_zero, hy] at h
  rw [← h]
  funext i
  ext w
  rfl

def residual {b : ℕ} (M : Set (Fin b → Series B X)) (next : ∀ y ∈ M, X → M) (y : M) :
    List X → M
  | [] => y
  | x :: w => next _ (residual M next y w).2 x

theorem exists_eq_mulVec {b l : ℕ} (M : Set (Fin b → Series B X))
    (U : Matrix (Fin b) (Fin l) (Series B X))
    (step : ∀ y ∈ M, ∃ d : Fin l → B, coeffVec y [] = coeffMatrix U [] *ᵥ d ∧
      ∀ x, (fun i => rightQuotient x ((y - U *ᵥ fun j => C (d j)) i)) ∈ M)
    {y : Fin b → Series B X} (hy : y ∈ M) : ∃ f : Fin l → Series B X, y = U *ᵥ f := by
  choose d hd hM using step
  let next : ∀ z ∈ M, X → M := fun z hz x => ⟨_, hM z hz x⟩
  let res := residual M next ⟨y, hy⟩
  let dd : List X → Fin l → B := fun v => d (res v).1 (res v).2
  have claim : ∀ (v z : List X), coeffVec (res v).1 z = coeffVec y (z ++ v) -
      ∑ k ∈ Finset.range v.length, coeffMatrix U (z ++ v.take (k + 1)) *ᵥ dd (v.drop (k + 1)) := by
    intro v
    induction v with
    | nil =>
      intro z
      simp only [List.append_nil, List.length_nil, Finset.range_zero, Finset.sum_empty, sub_zero]
      rfl
    | cons x v ih =>
      intro z
      have e1 : coeffVec (res (x :: v)).1 z =
          coeffVec (res v).1 (z ++ [x]) - coeffMatrix U (z ++ [x]) *ᵥ dd v := by
        show coeffVec ((res v).1 - U *ᵥ fun j => C (dd v j)) (z ++ [x]) = _
        rw [coeffVec_sub, coeffVec_mulVec_C]
      rw [e1, ih, List.length_cons, Finset.sum_range_succ', List.append_assoc,
        List.singleton_append]
      simp only [List.take_succ_cons, List.drop_succ_cons, List.take_zero, List.drop_zero,
        List.append_assoc, List.singleton_append]
      abel
  refine ⟨fun j => ⟨fun v => dd v j⟩, ?_⟩
  funext i
  ext v
  have h1 := congrFun (claim v []) i
  have h2 := congrFun (hd (res v).1 (res v).2) i
  have h3 := congrFun (coeffVec_mulVec U (fun j => (⟨fun v => dd v j⟩ : Series B X)) v) i
  simp only [List.nil_append] at h1
  rw [Finset.sum_range_succ', List.take_zero, List.drop_zero] at h3
  have h4 : coeffVec (U *ᵥ fun j => (⟨fun v => dd v j⟩ : Series B X)) v i =
      ((U *ᵥ fun j => (⟨fun v => dd v j⟩ : Series B X)) i).coeff v := rfl
  rw [← h4, h3]
  have h5 : (y i).coeff v = coeffVec y v i := rfl
  rw [h5]
  have h6 : coeffVec y v i = coeffVec (res v).1 [] i + (∑ k ∈ Finset.range v.length,
      coeffMatrix U (v.take (k + 1)) *ᵥ dd (v.drop (k + 1))) i := by
    rw [h1]
    simp
  rw [h6, h2]
  simp only [Pi.add_apply, Finset.sum_apply]
  rw [add_comm]
  rfl

theorem eq_zero_of_mulVec_eq_zero {b l : ℕ} (U : Matrix (Fin b) (Fin l) (Series B X))
    (hU : ∀ d : Fin l → B, coeffMatrix U [] *ᵥ d = 0 → d = 0) {f : Fin l → Series B X}
    (hf : U *ᵥ f = 0) : f = 0 := by
  have key : ∀ n (v : List X), v.length < n → coeffVec f v = 0 := by
    intro n
    induction n with
    | zero => intro v hv; exact absurd hv (Nat.not_lt_zero _)
    | succ n ih =>
      intro v hv
      have h := coeffVec_mulVec U f v
      rw [hf, Finset.sum_range_succ', List.take_zero, List.drop_zero] at h
      have hs : ∑ k ∈ Finset.range v.length,
          coeffMatrix U (v.take (k + 1)) *ᵥ coeffVec f (v.drop (k + 1)) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk' := Finset.mem_range.mp hk
        rw [ih (v.drop (k + 1)) (by rw [List.length_drop]; omega), Matrix.mulVec_zero]
      rw [hs, zero_add] at h
      exact hU _ h.symm
  funext j
  ext v
  exact congrFun (key (v.length + 1) v (Nat.lt_succ_self _)) j

theorem exists_eq_mulVec_of_surjective {b l : ℕ} (U : Matrix (Fin b) (Fin l) (Series B X))
    (hU : ∀ e : Fin b → B, ∃ d : Fin l → B, coeffMatrix U [] *ᵥ d = e)
    (y : Fin b → Series B X) : ∃ f : Fin l → Series B X, y = U *ᵥ f := by
  refine exists_eq_mulVec Set.univ U (fun z _ => ?_) (Set.mem_univ y)
  obtain ⟨d, hd⟩ := hU (coeffVec z [])
  exact ⟨d, hd.symm, fun _ => Set.mem_univ _⟩

end Series

end B0176
