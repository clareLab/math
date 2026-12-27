module

public import B0073.Graph.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

namespace B0073

open Finset Matrix

namespace Network

variable (N : Network) {J : Type*} [Fintype J] [DecidableEq J] (owner : J → N.S)

def orientationSign (R : Type*) [Ring R] {T : ℕ} (forward : Fin T → Bool) : Fin T → R :=
  fun i => if forward i then 1 else -1

def flowFamily {R : Type*} [CommRing R] {T : ℕ} (edge : Fin T → N.E) (σ : Fin T → R)
    (Y X : Matrix (Fin T) J R) : N.E ⊕ N.S → Matrix J J R
  | .inl e => -(Yᵀ * diagonal (fun i => if edge i = e then σ i else 0) * X)
  | .inr s => diagonal fun j => if owner j = s then 1 else 0

def codeMatrix {F : Type*} (C : List (N.Transmission F J)) : Matrix (Fin C.length) J F :=
  Matrix.of fun i j => C[i].codingVector j

variable {N owner} {F : Type*} [Field F]

omit [Fintype J] in
theorem exists_coefficients {C : List (N.Transmission F J)} {k : ℕ} {v : N.V} {x : J → F}
    (hx : x ∈ N.knowledge owner (C.take k) v) :
    ∃ (β : J → F) (α : Fin C.length → F), (∀ j, β j ≠ 0 → N.src (owner j) = v) ∧
      (∀ i, α i ≠ 0 → i.val < k ∧ N.receiver C[i] = v) ∧
      x = β + ∑ i, α i • C[i].codingVector := by
  let W : Submodule F (J → F) :=
    { carrier := {x | ∃ (β : J → F) (α : Fin C.length → F),
        (∀ j, β j ≠ 0 → N.src (owner j) = v) ∧
        (∀ i, α i ≠ 0 → i.val < k ∧ N.receiver C[i] = v) ∧
        x = β + ∑ i, α i • C[i].codingVector}
      add_mem' := by
        rintro _ _ ⟨β₁, α₁, h₁, g₁, rfl⟩ ⟨β₂, α₂, h₂, g₂, rfl⟩
        refine ⟨β₁ + β₂, α₁ + α₂, fun j hj => ?_, fun i hi => ?_, ?_⟩
        · by_contra h
          have z₁ : β₁ j = 0 := by by_contra h'; exact h (h₁ j h')
          have z₂ : β₂ j = 0 := by by_contra h'; exact h (h₂ j h')
          exact hj (by simp [z₁, z₂])
        · by_contra h
          have z₁ : α₁ i = 0 := by by_contra h'; exact h (g₁ i h')
          have z₂ : α₂ i = 0 := by by_contra h'; exact h (g₂ i h')
          exact hi (by simp [z₁, z₂])
        · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
          abel
      zero_mem' := ⟨0, 0, by simp, by simp, by simp⟩
      smul_mem' := by
        rintro r _ ⟨β, α, h, g, rfl⟩
        refine ⟨r • β, r • α, fun j hj => h j ?_, fun i hi => g i ?_, ?_⟩
        · exact right_ne_zero_of_mul hj
        · exact right_ne_zero_of_mul hi
        · simp [smul_add, Finset.smul_sum, smul_smul] }
  have hle : N.knowledge owner (C.take k) v ≤ W := by
    refine Submodule.span_le.2 ?_
    rintro y (⟨j, hj, rfl⟩ | ⟨t, ht, htv, rfl⟩)
    · refine ⟨Pi.single j 1, 0, fun j' hj' => ?_, by simp, by simp⟩
      by_cases h : j' = j
      · rw [h]
        exact hj
      · simp [h] at hj'
    · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 ht
      have hmk : m < k := by
        have := hm
        simp only [List.length_take] at this
        omega
      have hmC : m < C.length := by
        have := hm
        simp only [List.length_take] at this
        omega
      refine ⟨0, Pi.single ⟨m, hmC⟩ 1, by simp, fun i hi => ?_, ?_⟩
      · by_cases h : i = ⟨m, hmC⟩
        · subst h
          refine ⟨hmk, ?_⟩
          simpa using htv
        · simp [h] at hi
      · simp [Pi.single_apply, ite_smul]
  exact hle hx

omit [Fintype J] in
theorem IsLinearCode.mem_take {C : List (N.Transmission F J)} (h : N.IsLinearCode owner C)
    (i : Fin C.length) :
    C[i].codingVector ∈ N.knowledge owner (C.take i) (N.sender C[i]) := by
  have hC : C = C.take i ++ C[i.val] :: C.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons i.isLt, List.take_append_drop]
  exact h.1 _ _ _ hC

theorem diagonal_mul_eq_mul_diagonal {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (p : m → F) (q : n → F) (M : Matrix m n F)
    (h : ∀ i j, M i j ≠ 0 → p i = q j) : diagonal p * M = M * diagonal q := by
  ext i j
  rw [diagonal_mul, mul_diagonal]
  by_cases hM : M i j = 0
  · simp [hM]
  · rw [h i j hM, mul_comm]

theorem sum_ite_diagonal {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (g : κ → Prop) [DecidablePred g] (f : ι → κ) (w : ι → F) :
    ∑ e, (if g e then diagonal (fun i => if f i = e then w i else 0) else 0) =
      diagonal (fun i => if g (f i) then w i else 0) := by
  ext i i'
  rw [Matrix.sum_apply]
  by_cases hii : i = i'
  · subst hii
    rw [Finset.sum_eq_single (f i)]
    · by_cases hg : g (f i) <;> simp [hg]
    · intro b _ hb
      by_cases hg : g b <;> simp [hg, Ne.symm hb]
    · simp
  · rw [diagonal_apply_ne _ hii]
    refine Finset.sum_eq_zero fun c _ => ?_
    split_ifs <;> simp [diagonal_apply_ne _ hii]

theorem sum_indicator_diagonal {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (f : ι → κ) :
    ∑ v, diagonal (fun i => if f i = v then (1 : F) else 0) = 1 := by
  ext i i'
  rw [Matrix.sum_apply]
  by_cases hii : i = i'
  · subst hii
    simp
  · simp [diagonal_apply_ne _ hii, one_apply_ne hii]

theorem isUnit_det_one_sub {T : ℕ} (A : Matrix (Fin T) (Fin T) F)
    (hA : ∀ i i', A i i' ≠ 0 → i' < i) : IsUnit (1 - Aᵀ).det := by
  classical
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨z, hz, hz0⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 h0
  have hzA : ∀ i, z i = ∑ i', A i' i * z i' := by
    intro i
    have := congrFun hz0 i
    simp only [sub_mulVec, one_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
    rw [this]
    simp [mulVec, dotProduct, transpose_apply]
  apply hz
  by_contra hne
  have hsupp : (univ.filter fun i => z i ≠ 0).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    exact ⟨i, by simpa using hi⟩
  obtain ⟨i, hi, himax⟩ := Finset.exists_max_image _ id hsupp
  have hi' : z i ≠ 0 := by simpa using hi
  apply hi'
  rw [hzA i]
  refine Finset.sum_eq_zero fun i' _ => ?_
  by_cases ha : A i' i = 0
  · simp [ha]
  · have hlt := hA i' i ha
    have : z i' = 0 := by
      by_contra hz'
      have := himax i' (by simpa using hz')
      exact absurd hlt (not_lt.2 this)
    simp [this]

theorem isCirculation_of_relations {T : ℕ} (edge : Fin T → N.E) (fwd : Fin T → Bool)
    (X B : Matrix (Fin T) J F) (A : Matrix (Fin T) (Fin T) F) (B' : Matrix J J F)
    (D : Matrix J (Fin T) F) (hX : X = B + A * X) (hD : 1 = B' + D * X)
    (snd rcv : Fin T → N.V)
    (hsnd : ∀ i, snd i = if fwd i then (N.ends (edge i)).1 else (N.ends (edge i)).2)
    (hrcv : ∀ i, rcv i = if fwd i then (N.ends (edge i)).2 else (N.ends (edge i)).1)
    (hA : ∀ i i', A i i' ≠ 0 → i' < i ∧ rcv i' = snd i)
    (hB : ∀ i j, B i j ≠ 0 → N.src (owner j) = snd i)
    (hB' : ∀ j j', B' j j' ≠ 0 → N.src (owner j') = N.snk (owner j))
    (hDr : ∀ j i, D j i ≠ 0 → rcv i = N.snk (owner j)) :
    ∃ Y : Matrix (Fin T) J F,
      IsCirculation N.augmentedEnds (N.flowFamily owner edge (orientationSign F fwd) Y X) := by
  have hU := isUnit_det_one_sub A (fun i i' h => (hA i i' h).1)
  set Y : Matrix (Fin T) J F := (1 - Aᵀ)⁻¹ * Dᵀ
  have hY : Yᵀ = D + Yᵀ * A := by
    have h1 : (1 - Aᵀ) * Y = Dᵀ := mul_nonsing_inv_cancel_left (A := 1 - Aᵀ) Dᵀ hU
    have h2 : Y = Dᵀ + Aᵀ * Y := by
      rw [← h1, Matrix.sub_mul, Matrix.one_mul]
      abel
    calc Yᵀ = (Dᵀ + Aᵀ * Y)ᵀ := congrArg transpose h2
      _ = D + Yᵀ * A := by rw [transpose_add, transpose_mul, transpose_transpose,
          transpose_transpose]
  have hphys : ∀ w : N.V,
      Yᵀ * (diagonal fun i => if snd i = w then (1 : F) else 0) * X -
        Yᵀ * (diagonal fun i => if rcv i = w then (1 : F) else 0) * X =
      Yᵀ * B * (diagonal fun j => if N.src (owner j) = w then (1 : F) else 0) -
        (diagonal fun j => if N.snk (owner j) = w then (1 : F) else 0) +
        B' * (diagonal fun j => if N.src (owner j) = w then (1 : F) else 0) := by
    intro w
    set S' : Matrix (Fin T) (Fin T) F := diagonal fun i => if snd i = w then 1 else 0
    set R' : Matrix (Fin T) (Fin T) F := diagonal fun i => if rcv i = w then 1 else 0
    set K' : Matrix J J F := diagonal fun j => if N.snk (owner j) = w then 1 else 0
    set P' : Matrix J J F := diagonal fun j => if N.src (owner j) = w then 1 else 0
    have hSA' : S' * A = A * R' :=
      diagonal_mul_eq_mul_diagonal _ _ _ fun i i' h => by rw [(hA i i' h).2]
    have hKD' : K' * D = D * R' :=
      diagonal_mul_eq_mul_diagonal _ _ _ fun j i h => by rw [hDr j i h]
    have hSB' : S' * B = B * P' :=
      diagonal_mul_eq_mul_diagonal _ _ _ fun i j h => by rw [hB i j h]
    have hKB' : K' * B' = B' * P' :=
      diagonal_mul_eq_mul_diagonal _ _ _ fun j j' h => by rw [hB' j j' h]
    have e1 : Yᵀ * S' * X = Yᵀ * B * P' + Yᵀ * A * R' * X := by
      calc Yᵀ * S' * X = Yᵀ * S' * (B + A * X) := by rw [← hX]
        _ = Yᵀ * (S' * B) + Yᵀ * (S' * A) * X := by
          simp only [Matrix.mul_add, Matrix.mul_assoc]
        _ = Yᵀ * B * P' + Yᵀ * A * R' * X := by
          rw [hSB', hSA']
          simp only [Matrix.mul_assoc]
    have e2 : Yᵀ * R' * X = K' - K' * B' + Yᵀ * A * R' * X := by
      calc Yᵀ * R' * X = (D + Yᵀ * A) * R' * X := by rw [← hY]
        _ = K' * (D * X) + Yᵀ * A * R' * X := by
          rw [Matrix.add_mul, Matrix.add_mul, ← Matrix.mul_assoc K', hKD']
        _ = K' - K' * B' + Yᵀ * A * R' * X := by
          rw [show D * X = 1 - B' by rw [hD]; abel, Matrix.mul_sub, Matrix.mul_one]
    rw [e1, e2, hKB']
    abel
  have hsum : Yᵀ * B + B' = 1 := by
    have k1 : ∑ w : N.V, (Yᵀ * (diagonal fun i => if snd i = w then (1 : F) else 0) * X -
        Yᵀ * (diagonal fun i => if rcv i = w then (1 : F) else 0) * X) = 0 := by
      rw [Finset.sum_sub_distrib, ← Matrix.sum_mul, ← Matrix.sum_mul, ← Matrix.mul_sum,
        ← Matrix.mul_sum, sum_indicator_diagonal, sum_indicator_diagonal, sub_self]
    have k2 : ∑ w : N.V, (Yᵀ * B * (diagonal fun j => if N.src (owner j) = w then (1 : F)
        else 0) - (diagonal fun j => if N.snk (owner j) = w then (1 : F) else 0) +
        B' * (diagonal fun j => if N.src (owner j) = w then (1 : F) else 0)) =
        Yᵀ * B - 1 + B' := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Matrix.mul_sum, ← Matrix.mul_sum,
        sum_indicator_diagonal (fun j => N.src (owner j)),
        sum_indicator_diagonal (fun j => N.snk (owner j)), Matrix.mul_one, Matrix.mul_one]
    have h0 := k1.symm.trans ((Finset.sum_congr rfl fun w _ => hphys w).trans k2)
    calc Yᵀ * B + B' = (Yᵀ * B - 1 + B') + 1 := by abel
      _ = 1 := by rw [← h0, zero_add]
  refine ⟨Y, fun v => ?_⟩
  have hpart : ∀ (p : N.V × N.V → Prop) [DecidablePred p],
      ∑ a ∈ univ.filter (fun a => p (N.augmentedEnds a)),
        N.flowFamily owner edge (orientationSign F fwd) Y X a =
      -(Yᵀ * (diagonal fun i => if p (N.ends (edge i)) then orientationSign F fwd i else 0) *
        X) + diagonal fun j => if p (N.src (owner j), N.snk (owner j)) then (1 : F) else 0 := by
    intro p _
    rw [Finset.sum_filter, Fintype.sum_sum_type,
      ← sum_ite_diagonal (fun e => p (N.ends e)) edge (orientationSign F fwd),
      ← sum_ite_diagonal (fun s => p (N.src s, N.snk s)) owner (fun _ => (1 : F)),
      Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : p (N.ends e) <;> simp [h, flowFamily, augmentedEnds]
  have hdiff : ((diagonal fun i => if (N.ends (edge i)).1 = v then orientationSign F fwd i
        else 0) - diagonal fun i => if (N.ends (edge i)).2 = v then orientationSign F fwd i
        else 0) =
      (diagonal fun i => if snd i = v then (1 : F) else 0) -
        diagonal fun i => if rcv i = v then (1 : F) else 0 := by
    rw [diagonal_sub, diagonal_sub]
    congr 1
    ext i
    rw [hsnd, hrcv]
    by_cases hf : fwd i
    · simp [hf, orientationSign]
    · simp only [hf, orientationSign, Bool.false_eq_true, ite_false]
      split_ifs <;> simp
  unfold divergence
  rw [hpart (fun x => x.2 = v), hpart (fun x => x.1 = v)]
  dsimp only
  calc _ = (Yᵀ * (diagonal fun i => if snd i = v then (1 : F) else 0) * X -
        Yᵀ * (diagonal fun i => if rcv i = v then (1 : F) else 0) * X) +
        (diagonal fun j => if N.snk (owner j) = v then (1 : F) else 0) -
        diagonal fun j => if N.src (owner j) = v then (1 : F) else 0 := by
        rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← hdiff, Matrix.mul_sub, Matrix.sub_mul]
        abel
    _ = (Yᵀ * B + B') * (diagonal fun j => if N.src (owner j) = v then (1 : F) else 0) -
        diagonal fun j => if N.src (owner j) = v then (1 : F) else 0 := by
        rw [hphys v, Matrix.add_mul]
        abel
    _ = 0 := by rw [hsum, Matrix.one_mul, sub_self]

theorem IsLinearCode.exists_circulation {C : List (N.Transmission F J)}
    (h : N.IsLinearCode owner C) :
    ∃ Y : Matrix (Fin C.length) J F, IsCirculation N.augmentedEnds
      (N.flowFamily owner (fun i => C[i].edge) (orientationSign F fun i => C[i].forward) Y
        (N.codeMatrix C)) := by
  choose β α hβ hα hc using fun i : Fin C.length => exists_coefficients (h.mem_take i)
  choose β' δ hβ' hδ hd using fun j =>
    exists_coefficients (C := C) (k := C.length) (owner := owner) (x := Pi.single j (1 : F))
      (v := N.snk (owner j)) (by rw [List.take_length]; exact h.2 j)
  refine isCirculation_of_relations (fun i => C[i].edge) (fun i => C[i].forward)
    (N.codeMatrix C) (Matrix.of β) (Matrix.of α) (Matrix.of β') (Matrix.of δ) ?_ ?_
    (fun i => N.sender C[i]) (fun i => N.receiver C[i]) (fun i => rfl) (fun i => rfl)
    (fun i i' hne => ⟨(hα i i' hne).1, (hα i i' hne).2⟩) hβ hβ'
    (fun j i hne => (hδ j i hne).2)
  · ext i j
    have := congrFun (hc i) j
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [codeMatrix, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
    exact this
  · ext j j'
    have := congrFun (hd j) j'
    simp only [Pi.single_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at this
    rw [Matrix.one_apply]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, codeMatrix]
    rw [← this]
    by_cases hjj : j = j'
    · simp [hjj]
    · simp [hjj, Ne.symm hjj]

theorem countP_eq_card {α : Type*} (p : α → Bool) (l : List α) :
    l.countP p = (univ.filter fun i : Fin l.length => p l[i]).card := by
  rw [Finset.card_filter]
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.countP_cons, ih]
    show _ = ∑ i : Fin (l.length + 1), if p (a :: l)[i.val] = true then 1 else 0
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    exact Nat.add_comm _ _

omit [Fintype J] [DecidableEq J] [Field F] in
theorem load_eq_card (C : List (N.Transmission F J)) (e : N.E) :
    N.load C e = (univ.filter fun i : Fin C.length => C[i].edge = e).card := by
  rw [load, countP_eq_card]
  simp

end Network

end B0073
