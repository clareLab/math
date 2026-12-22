module

public import B0021.Tensor.Rows
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace B0021

open Statements Finset

noncomputable section

variable {K ι κ : Type*}

def flatten (S : Tensor ι K) (i : Fin 4) : Matrix ι (Fin 4 → ι) K :=
  fun a x => S (Function.update x i a)

variable [Field K] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private theorem rank_add_le_add {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n K) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

private theorem rank_sum_le {m n F : Type*} [Fintype m] [Fintype n] [DecidableEq F]
    (t : Finset F) (A : F → Matrix m n K) : (∑ f ∈ t, A f).rank ≤ ∑ f ∈ t, (A f).rank := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (rank_add_le_add _ _).trans (Nat.add_le_add_left ih _)

private theorem sum_update_eq {M : Type*} [AddCommMonoid M] (i : Fin 4) (b c : ι)
    (G : (Fin 4 → ι) → M) :
    ∑ x, (if x i = c then G (Function.update x i b) else 0) = ∑ z, if z i = b then G z else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun x => Function.update x i b) (fun z => Function.update z i c)
    ?_ ?_ ?_ ?_ ?_
  · intro x _
    simp
  · intro z _
    simp
  · intro x hx
    rw [Finset.mem_filter] at hx
    show Function.update (Function.update x i b) i c = x
    rw [Function.update_idem, ← hx.2, Function.update_eq_self]
  · intro z hz
    rw [Finset.mem_filter] at hz
    show Function.update (Function.update z i c) i b = z
    rw [Function.update_idem, ← hz.2, Function.update_eq_self]
  · intro x _
    rfl

set_option linter.unusedSectionVars false in
theorem rank_flatten_le_of_restricts [Nonempty ι] {S : Tensor ι K} {T : Tensor κ K}
    (h : Restricts S T) (i : Fin 4) : (flatten T i).rank ≤ (flatten S i).rank := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨c⟩ := ‹Nonempty ι›
  let N : Matrix (Fin 4 → ι) (Fin 4 → κ) K := Matrix.of fun x y =>
    if x i = c then ∏ j ∈ univ.erase i, A j (y j) (x j) else 0
  have hT : flatten T i = Matrix.of (A i) * flatten S i * N := by
    ext a y
    let G : (Fin 4 → ι) → K := fun z => ∏ j ∈ univ.erase i, A j (y j) (z j)
    have hG : ∀ z b, G (Function.update z i b) = G z := fun z b =>
      prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
    have hP : ∀ z : Fin 4 → ι, ∏ j, A j (Function.update y i a j) (z j) = A i a (z i) * G z := by
      intro z
      rw [← mul_prod_erase univ _ (mem_univ i), Function.update_self]
      congr 1
      exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
    have hL : T (Function.update y i a) = ∑ z, A i a (z i) * S z * G z := by
      rw [hA]
      refine sum_congr rfl fun z _ => ?_
      rw [hP]
      ring
    have hR : (Matrix.of (A i) * flatten S i * N) a y =
        ∑ x, ∑ b, if x i = c then A i a ((Function.update x i b) i) *
          S (Function.update x i b) * G (Function.update x i b) else 0 := by
      rw [Matrix.mul_apply]
      refine sum_congr rfl fun x _ => ?_
      rw [Matrix.mul_apply, sum_mul]
      refine sum_congr rfl fun b _ => ?_
      by_cases hx : x i = c
      · rw [ite_eq_left hx, Function.update_self, hG]
        change A i a b * S (Function.update x i b) * (if x i = c then G x else 0) = _
        rw [ite_eq_left hx]
      · simp only [N, Matrix.of_apply, ite_eq_right hx, mul_zero]
    have hS : ∀ z : Fin 4 → ι, A i a (z i) * S z * G z =
        ∑ b, if z i = b then A i a (z i) * S z * G z else 0 := by
      intro z
      rw [Finset.sum_ite_eq, ite_eq_left (mem_univ _)]
    change T (Function.update y i a) = _
    rw [hL, hR]
    calc ∑ z, A i a (z i) * S z * G z
        = ∑ z, ∑ b, if z i = b then A i a (z i) * S z * G z else 0 :=
          sum_congr rfl fun z _ => hS z
      _ = ∑ b, ∑ z, if z i = b then A i a (z i) * S z * G z else 0 := Finset.sum_comm
      _ = ∑ b, ∑ x, if x i = c then A i a ((Function.update x i b) i) *
            S (Function.update x i b) * G (Function.update x i b) else 0 :=
          sum_congr rfl fun b _ => (sum_update_eq i b c fun z => A i a (z i) * S z * G z).symm
      _ = _ := Finset.sum_comm
  rw [hT]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

omit [Fintype κ] [DecidableEq κ] in
private theorem directSum_eq_sum {F : Type*} [Fintype F] [DecidableEq F] (B : F → Tensor κ K)
    (z : Fin 4 → F × κ) :
    directSum B z = ∑ f, if ∀ j, (z j).1 = f then B f (fun j => (z j).2) else 0 := by
  rw [Fintype.sum_eq_single (z 0).1]
  · rfl
  · intro f hf
    exact ite_eq_right fun h => hf (h 0).symm

theorem rank_flatten_directSum_le {F : Type*} [Fintype F] [DecidableEq F] (B : F → Tensor κ K)
    (i : Fin 4) : (flatten (directSum B) i).rank ≤ ∑ f, (flatten (B f) i).rank := by
  let P : F → Matrix (F × κ) κ K := fun f => Matrix.of fun ga b =>
    if ga.1 = f then (if ga.2 = b then 1 else 0) else 0
  let N : F → Matrix (Fin 4 → κ) (Fin 4 → F × κ) K := fun f => Matrix.of fun y x =>
    if y = (fun j => (x j).2) then (if ∀ j, j ≠ i → (x j).1 = f then 1 else 0) else 0
  have hD : flatten (directSum B) i = ∑ f, P f * flatten (B f) i * N f := by
    ext ⟨g, a⟩ x
    rw [Matrix.sum_apply]
    change directSum B (Function.update x i (g, a)) = _
    rw [directSum_eq_sum]
    refine sum_congr rfl fun f _ => ?_
    have hfun : (fun j => (Function.update x i (g, a) j).2) =
        Function.update (fun j => (x j).2) i a := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
    have hiff : (∀ j, (Function.update x i (g, a) j).1 = f) ↔
        g = f ∧ ∀ j, j ≠ i → (x j).1 = f := by
      constructor
      · intro h
        exact ⟨by simpa using h i, fun j hj => by simpa [hj] using h j⟩
      · rintro ⟨h1, h2⟩ j
        by_cases hj : j = i
        · subst hj
          simpa using h1
        · simpa [hj] using h2 j hj
    have hR : (P f * flatten (B f) i * N f) (g, a) x =
        (if g = f then B f (Function.update (fun j => (x j).2) i a) else 0) *
          (if ∀ j, j ≠ i → (x j).1 = f then 1 else 0) := by
      rw [Matrix.mul_apply, Fintype.sum_eq_single (fun j => (x j).2)]
      · by_cases h1 : g = f
        · subst h1
          simp [P, N, Matrix.mul_apply, flatten]
        · simp [P, Matrix.mul_apply, h1]
      · intro y hy
        simp [N, hy]
    rw [hR, hfun]
    by_cases h1 : g = f
    · by_cases h2 : ∀ j, j ≠ i → (x j).1 = f
      · rw [ite_eq_left (hiff.2 ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2, mul_one]
      · rw [ite_eq_right fun h => h2 (hiff.1 h).2, ite_eq_right h2, mul_zero]
    · rw [ite_eq_right fun h => h1 (hiff.1 h).1, ite_eq_right h1, zero_mul]
  rw [hD]
  exact (rank_sum_le univ _).trans (sum_le_sum fun f _ =>
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))

private theorem prod_split (s : ℕ) {M : Type*} [CommMonoid M] (f : Fin 4 → LocalIndex s → M)
    (i : Fin 4) (b : LocalIndex s) (z : Fin 4 → LocalIndex s) :
    ∏ j, f j (if j = i then b else z j) = f i b * ∏ j ∈ univ.erase i, f j (z j) := by
  rw [← mul_prod_erase univ _ (mem_univ i), ite_eq_left rfl]
  congr 1
  exact prod_congr rfl fun j hj => by rw [ite_eq_right (ne_of_mem_erase hj)]

private theorem rowFactor_split (s : ℕ) (t : Option (Fin 6)) (i : Fin 4)
    (ht : ∀ e, t = some e → touches e i = false) (z : Fin 4 → LocalIndex s) (a : LocalIndex s) :
    (rowFactor s t fun j => if j = i then a else z j) =
      sndZero s a * rowFactor s t fun j => if j = i then 0 else z j := by
  cases t with
  | none =>
    have k : ∀ b : LocalIndex s, ∏ j, sndZero s (if j = i then b else z j) =
        sndZero s b * ∏ j ∈ univ.erase i, sndZero s (z j) :=
      fun b => prod_split s (fun _ x => sndZero s x) i b z
    change ∏ j, sndZero s (if j = i then a else z j) =
      sndZero s a * ∏ j, sndZero s (if j = i then 0 else z j)
    rw [k a, k 0, sndZero_zero, one_mul]
  | some e =>
    have he := ht e rfl
    have h1 : (ends e).1 ≠ i := fun h => by simp [touches, h] at he
    have h2 : (ends e).2 ≠ i := fun h => by simp [touches, h] at he
    have k : ∀ b : LocalIndex s,
        (∏ j, if touches e j then 1 else sndZero s (if j = i then b else z j)) =
        sndZero s b * ∏ j ∈ univ.erase i, if touches e j then 1 else sndZero s (z j) := by
      intro b
      refine (prod_split s (fun j x => if touches e j then 1 else sndZero s x) i b z).trans ?_
      simp [he]
    simp only [rowFactor, ite_eq_right h1, ite_eq_right h2]
    rw [k a, k 0, sndZero_zero, one_mul]
    ring

private theorem rowFactor_touch (s : ℕ) (e : Fin 6) (i : Fin 4) (hi : touches e i = true)
    (a b : LocalIndex s) :
    (rowFactor s (some e) fun j => if j = i then a else if touches e j then b else 0) =
      if a = b then 1 else 0 := by
  have hne := ends_ne e
  have h1 : touches e (ends e).1 = true := by simp [touches]
  have h2 : touches e (ends e).2 = true := by simp [touches]
  have hp : (∏ j, if touches e j then 1 else
      sndZero s (if j = i then a else if touches e j then b else 0)) = 1 := by
    refine prod_eq_one fun j _ => ?_
    by_cases hj : touches e j = true
    · rw [ite_eq_left hj]
    · have hji : j ≠ i := fun h => hj (by rw [h]; exact hi)
      rw [ite_eq_right hj, ite_eq_right hji, ite_eq_right hj, sndZero_zero]
  simp only [rowFactor]
  rw [hp, mul_one]
  simp only [touches, Bool.or_eq_true, decide_eq_true_eq] at hi
  rcases hi with h | h
  · have h3 : (ends e).2 ≠ i := fun h' => hne (h.trans h'.symm)
    simp only [ite_eq_left h, ite_eq_right h3, ite_eq_left h2]
  · have h3 : (ends e).1 ≠ i := fun h' => hne (h'.trans h.symm)
    simp only [ite_eq_right h3, ite_eq_left h1, ite_eq_left h]
    exact if_congr eq_comm rfl rfl

private theorem rowFactor_zero (s : ℕ) (t : Option (Fin 6)) : rowFactor s t (fun _ => 0) = 1 := by
  cases t with
  | none => simp [rowFactor, sndZero]
  | some e => simp [rowFactor, sndZero]

private theorem flatten_rowTensor_apply (s : ℕ) {R : Type*} [Fintype R]
    (ℓ : R → Option (Fin 6)) (i : Fin 4) (a : R → LocalIndex s) (x : Fin 4 → R → LocalIndex s) :
    flatten (castTensor K (rowTensor s ℓ)) i a x =
      ∏ r, ((rowFactor s (ℓ r) fun j => if j = i then a r else x j r : ℕ) : K) := by
  simp only [flatten, castTensor, rowTensor, Nat.cast_prod]
  refine prod_congr rfl fun r _ => ?_
  have hf : (fun j => Function.update x i a j r) = fun j => if j = i then a r else x j r := by
    funext j
    by_cases h : j = i
    · subst h
      simp
    · simp [h]
  rw [hf]

private theorem card_touch (s : ℕ) [NeZero s] {R : Type*} [Fintype R] [DecidableEq R]
    (ℓ : R → Option (Fin 6)) (i : Fin 4) :
    Fintype.card ({r // ∃ e, ℓ r = some e ∧ touches e i = true} → LocalIndex s) =
      (s ^ 2) ^ degree ℓ i := by
  rw [Fintype.card_fun, Fintype.card_subtype, Fintype.card_prod, ZMod.card, sq]
  rfl

private theorem rank_le_aux (s : ℕ) [NeZero s] {R : Type*} [Fintype R] [DecidableEq R]
    (ℓ : R → Option (Fin 6)) (i : Fin 4) (P : R → Prop) [DecidablePred P]
    (hP : ∀ r, ¬P r → ∀ e, ℓ r = some e → touches e i = false) :
    (flatten (castTensor K (rowTensor s ℓ)) i).rank ≤ Fintype.card ({r // P r} → LocalIndex s) := by
  let ext : ({r // P r} → LocalIndex s) → R → LocalIndex s := fun t r =>
    if h : P r then t ⟨r, h⟩ else 0
  let U : Matrix (R → LocalIndex s) ({r // P r} → LocalIndex s) K := Matrix.of fun a t =>
    (if (fun r : {r // P r} => a r.1) = t then 1 else 0) *
      ∏ r, if P r then 1 else ((sndZero s (a r) : ℕ) : K)
  let V : Matrix ({r // P r} → LocalIndex s) (Fin 4 → R → LocalIndex s) K := Matrix.of fun t x =>
    flatten (castTensor K (rowTensor s ℓ)) i (ext t) x
  have hM : flatten (castTensor K (rowTensor s ℓ)) i = U * V := by
    ext a x
    rw [Matrix.mul_apply, Fintype.sum_eq_single (fun r : {r // P r} => a r.1)]
    · have hU : U a (fun r : {r // P r} => a r.1) =
          ∏ r, if P r then 1 else ((sndZero s (a r) : ℕ) : K) := by
        change (if (fun r : {r // P r} => a r.1) = (fun r => a r.1) then (1 : K) else 0) * _ = _
        rw [ite_eq_left rfl, one_mul]
      rw [hU, show V (fun r : {r // P r} => a r.1) x =
          flatten (castTensor K (rowTensor s ℓ)) i (ext fun r : {r // P r} => a r.1) x from rfl,
        flatten_rowTensor_apply, flatten_rowTensor_apply, ← prod_mul_distrib]
      refine prod_congr rfl fun r _ => ?_
      by_cases h : P r
      · have he : ext (fun r : {r // P r} => a r.1) r = a r := dite_eq_left h
        rw [he, ite_eq_left h, one_mul]
      · have he : ext (fun r : {r // P r} => a r.1) r = 0 := dite_eq_right h
        have hc : (rowFactor s (ℓ r) fun j => if j = i then a r else x j r) =
            sndZero s (a r) * rowFactor s (ℓ r) fun j => if j = i then 0 else x j r :=
          rowFactor_split s (ℓ r) i (hP r h) (fun j => x j r) (a r)
        rw [he, ite_eq_right h, hc, Nat.cast_mul]
    · intro t ht
      simp [U, Ne.symm ht]
  rw [hM]
  exact (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_card_width U)

private theorem le_rank_aux (s : ℕ) [NeZero s] {R : Type*} [Fintype R] [DecidableEq R]
    (ℓ : R → Option (Fin 6)) (i : Fin 4) (P : R → Prop) [DecidablePred P]
    (hP : ∀ r, P r → ∃ e, ℓ r = some e ∧ touches e i = true) :
    Fintype.card ({r // P r} → LocalIndex s) ≤ (flatten (castTensor K (rowTensor s ℓ)) i).rank := by
  let row : ({r // P r} → LocalIndex s) → R → LocalIndex s := fun t r =>
    if h : P r then t ⟨r, h⟩ else 0
  let col : ({r // P r} → LocalIndex s) → Fin 4 → R → LocalIndex s := fun t j r =>
    if h : P r then (if (ℓ r).any (fun e => touches e j) then t ⟨r, h⟩ else 0) else 0
  have hsub : (flatten (castTensor K (rowTensor s ℓ)) i).submatrix row col = 1 := by
    ext t t'
    rw [Matrix.submatrix_apply, flatten_rowTensor_apply, Matrix.one_apply]
    have hr : ∀ r, ((rowFactor s (ℓ r) fun j => if j = i then row t r else col t' j r : ℕ) : K) =
        if h : P r then (if t ⟨r, h⟩ = t' ⟨r, h⟩ then 1 else 0) else 1 := by
      intro r
      by_cases h : P r
      · obtain ⟨e, he, hi⟩ := hP r h
        have hc : (rowFactor s (ℓ r) fun j => if j = i then row t r else col t' j r) =
            rowFactor s (some e) fun j =>
              if j = i then t ⟨r, h⟩ else if touches e j then t' ⟨r, h⟩ else 0 := by
          simp [row, col, h, he]
        rw [hc, rowFactor_touch s e i hi, dite_eq_left h, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      · have hc : (rowFactor s (ℓ r) fun j => if j = i then row t r else col t' j r) =
            rowFactor s (ℓ r) fun _ => 0 := by
          simp [row, col, h]
        rw [hc, rowFactor_zero, dite_eq_right h, Nat.cast_one]
    rw [prod_congr rfl fun r _ => hr r]
    by_cases htt : t = t'
    · subst htt
      rw [ite_eq_left rfl]
      exact prod_eq_one fun r _ => by simp
    · obtain ⟨⟨r0, hr0⟩, hne⟩ := Function.ne_iff.mp htt
      rw [ite_eq_right htt]
      exact prod_eq_zero (mem_univ r0) (by simp [hr0, hne])
  have h1 := Matrix.rank_submatrix_le (flatten (castTensor K (rowTensor s ℓ)) i) row col
  rw [hsub, Matrix.rank_one] at h1
  exact h1

theorem rank_flatten_rowTensor_le (s : ℕ) [NeZero s] {R : Type*} [Fintype R] [DecidableEq R]
    (ℓ : R → Option (Fin 6)) (i : Fin 4) :
    (flatten (castTensor K (rowTensor s ℓ)) i).rank ≤ (s ^ 2) ^ degree ℓ i :=
  (rank_le_aux s ℓ i (fun r => ∃ e, ℓ r = some e ∧ touches e i = true)
    fun _ hr e he => Bool.eq_false_iff.mpr fun h => hr ⟨e, he, h⟩).trans_eq (card_touch s ℓ i)

theorem le_rank_flatten_rowTensor (s : ℕ) [NeZero s] {R : Type*} [Fintype R] [DecidableEq R]
    (ℓ : R → Option (Fin 6)) (i : Fin 4) :
    (s ^ 2) ^ degree ℓ i ≤ (flatten (castTensor K (rowTensor s ℓ)) i).rank :=
  (card_touch s ℓ i).symm.trans_le
    (le_rank_aux s ℓ i (fun r => ∃ e, ℓ r = some e ∧ touches e i = true) fun _ h => h)

end

end B0021
