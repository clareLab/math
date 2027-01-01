module

public import B0206.Base.Algebra.NilpotentExponential
public import B0206.Base.Definitions
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.FreeAlgebra
public import Mathlib.LinearAlgebra.Finsupp.Supported

@[expose] public section

namespace B0206.Base

open Finset

attribute [local instance 100] LieRing.ofAssociativeRing

variable {X : Type*}

noncomputable def word (w : List X) : FreeAlgebra ℝ X :=
  (w.map (FreeAlgebra.ι ℝ)).prod

noncomputable def bracketWord (w : List X) : FreeAlgebra ℝ X :=
  rightNormedBracket (w.map (FreeAlgebra.ι ℝ))

theorem word_nil : word ([] : List X) = 1 := rfl

theorem word_cons (x : X) (w : List X) : word (x :: w) = FreeAlgebra.ι ℝ x * word w := by
  simp [word]

theorem bracketWord_nil : bracketWord ([] : List X) = 0 := rfl

theorem bracketWord_cons_nil (x : X) : bracketWord [x] = FreeAlgebra.ι ℝ x := rfl

theorem bracketWord_cons_cons (x y : X) (w : List X) :
    bracketWord (x :: y :: w) = FreeAlgebra.ι ℝ x * bracketWord (y :: w) -
      bracketWord (y :: w) * FreeAlgebra.ι ℝ x := by
  show ⁅FreeAlgebra.ι ℝ x, bracketWord (y :: w)⁆ = _
  rw [Ring.lie_def]

theorem map_word {A : Type*} [Ring A] [Algebra ℝ A] (f : FreeAlgebra ℝ X →ₐ[ℝ] A) (w : List X) :
    f (word w) = (w.map (f ∘ FreeAlgebra.ι ℝ)).prod := by
  induction w with
  | nil => simp [word]
  | cons x w ih => rw [word_cons, map_mul, ih]; simp

theorem basisFreeMonoid_apply (w : FreeMonoid X) :
    FreeAlgebra.basisFreeMonoid ℝ X w = word (FreeMonoid.toList w) := by
  rw [FreeAlgebra.basisFreeMonoid, Module.Basis.map_apply]
  simp only [LinearEquiv.trans_symm, LinearEquiv.trans_apply, Finsupp.coe_basisSingleOne]
  change FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm
    ((MonoidAlgebra.coeffLinearEquiv ℝ).symm (Finsupp.single w 1)) = _
  have : (MonoidAlgebra.coeffLinearEquiv ℝ).symm (Finsupp.single w (1 : ℝ)) =
      MonoidAlgebra.single w 1 := rfl
  rw [this]
  simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.lift_single,
    FreeMonoid.lift_apply, word]

noncomputable def rightNormedBracketing : FreeAlgebra ℝ X →ₗ[ℝ] FreeAlgebra ℝ X :=
  (FreeAlgebra.basisFreeMonoid ℝ X).constr ℝ fun w => bracketWord (FreeMonoid.toList w)

noncomputable def homogeneousComponent (k : ℕ) : FreeAlgebra ℝ X →ₗ[ℝ] FreeAlgebra ℝ X :=
  (FreeAlgebra.basisFreeMonoid ℝ X).constr ℝ fun w =>
    if (FreeMonoid.toList w).length = k then word (FreeMonoid.toList w) else 0

theorem rightNormedBracketing_word (w : List X) :
    rightNormedBracketing (word w) = bracketWord w := by
  have := (FreeAlgebra.basisFreeMonoid ℝ X).constr_basis ℝ
    (fun w => bracketWord (FreeMonoid.toList w)) (FreeMonoid.ofList w)
  rwa [basisFreeMonoid_apply, FreeMonoid.toList_ofList] at this

theorem homogeneousComponent_word (k : ℕ) (w : List X) :
    homogeneousComponent k (word w) = if w.length = k then word w else 0 := by
  have := (FreeAlgebra.basisFreeMonoid ℝ X).constr_basis ℝ
    (fun w => if (FreeMonoid.toList w).length = k then word (FreeMonoid.toList w) else 0)
    (FreeMonoid.ofList w)
  rwa [basisFreeMonoid_apply, FreeMonoid.toList_ofList] at this

theorem linearMap_ext_word {M : Type*} [AddCommGroup M] [Module ℝ M]
    {f g : FreeAlgebra ℝ X →ₗ[ℝ] M} (h : ∀ w : List X, f (word w) = g (word w)) : f = g :=
  (FreeAlgebra.basisFreeMonoid ℝ X).ext fun w => by
    rw [basisFreeMonoid_apply]
    exact h _

def pairLength (p : List X × List X) : ℕ :=
  p.1.length + p.2.length

noncomputable def leftFactorMul (N : ℕ) (x : X) : Module.End ℝ (List X × List X →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun p =>
    if pairLength p < N then Finsupp.single (x :: p.1, p.2) 1 else 0

noncomputable def rightFactorMul (N : ℕ) (x : X) : Module.End ℝ (List X × List X →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun p =>
    if pairLength p < N then Finsupp.single (p.1, x :: p.2) 1 else 0

theorem leftFactorMul_single (N : ℕ) (x : X) (p : List X × List X) (c : ℝ) :
    leftFactorMul N x (Finsupp.single p c) =
      if pairLength p < N then Finsupp.single (x :: p.1, p.2) c else 0 := by
  rw [leftFactorMul, Finsupp.linearCombination_single]
  split_ifs <;> simp

theorem rightFactorMul_single (N : ℕ) (x : X) (p : List X × List X) (c : ℝ) :
    rightFactorMul N x (Finsupp.single p c) =
      if pairLength p < N then Finsupp.single (p.1, x :: p.2) c else 0 := by
  rw [rightFactorMul, Finsupp.linearCombination_single]
  split_ifs <;> simp

theorem commute_leftFactorMul_rightFactorMul (N : ℕ) (x y : X) :
    Commute (leftFactorMul N x) (rightFactorMul N y) := by
  refine Finsupp.lhom_ext fun p c => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, leftFactorMul_single, rightFactorMul_single]
  by_cases h : pairLength p < N
  · have hl : pairLength (x :: p.1, p.2) = pairLength p + 1 := by
      simp only [pairLength, List.length_cons]; omega
    have hr : pairLength (p.1, y :: p.2) = pairLength p + 1 := by
      simp only [pairLength, List.length_cons]; omega
    rw [ite_eq_left h, ite_eq_left h, rightFactorMul_single, leftFactorMul_single, hl, hr]
  · rw [ite_eq_right h, ite_eq_right h, map_zero, map_zero]

noncomputable def leftFactorRep (N : ℕ) :
    FreeAlgebra ℝ X →ₐ[ℝ] Module.End ℝ (List X × List X →₀ ℝ) :=
  FreeAlgebra.lift ℝ (leftFactorMul N)

noncomputable def rightFactorRep (N : ℕ) :
    FreeAlgebra ℝ X →ₐ[ℝ] Module.End ℝ (List X × List X →₀ ℝ) :=
  FreeAlgebra.lift ℝ (rightFactorMul N)

noncomputable def coproductRep (N : ℕ) :
    FreeAlgebra ℝ X →ₐ[ℝ] Module.End ℝ (List X × List X →₀ ℝ) :=
  FreeAlgebra.lift ℝ fun x => leftFactorMul N x + rightFactorMul N x

theorem commute_leftFactorRep_rightFactorRep (N : ℕ) (a b : FreeAlgebra ℝ X) :
    Commute (leftFactorRep N a) (rightFactorRep N b) := by
  induction a using FreeAlgebra.induction with
  | grade0 r => simp only [AlgHom.commutes]; exact Algebra.commutes r _
  | grade1 x =>
    induction b using FreeAlgebra.induction with
    | grade0 r => simp only [AlgHom.commutes]; exact (Algebra.commutes r _).symm
    | grade1 y =>
      simp only [leftFactorRep, rightFactorRep, FreeAlgebra.lift_ι_apply]
      exact commute_leftFactorMul_rightFactorMul N x y
    | mul b c hb hc => rw [map_mul]; exact hb.mul_right hc
    | add b c hb hc => rw [map_add]; exact hb.add_right hc
  | mul a c ha hc => rw [map_mul]; exact ha.mul_left hc
  | add a c ha hc => rw [map_add]; exact ha.add_left hc

noncomputable def lengthFiltration (j : ℕ) : Submodule ℝ (List X × List X →₀ ℝ) :=
  Finsupp.supported ℝ ℝ {p | j ≤ pairLength p}

noncomputable def lengthTruncation (N : ℕ) : Submodule ℝ (List X × List X →₀ ℝ) :=
  Finsupp.supported ℝ ℝ {p | pairLength p ≤ N}

def IsLengthRaising (N : ℕ) (T : Module.End ℝ (List X × List X →₀ ℝ)) : Prop :=
  (∀ j, ∀ q ∈ lengthFiltration j, T q ∈ lengthFiltration (j + 1)) ∧
    ∀ q, T q ∈ lengthTruncation N

def IsLengthPreserving (N : ℕ) (T : Module.End ℝ (List X × List X →₀ ℝ)) : Prop :=
  (∀ j, ∀ q ∈ lengthFiltration j, T q ∈ lengthFiltration j) ∧
    ∀ q ∈ lengthTruncation N, T q ∈ lengthTruncation N

theorem linearCombination_mem_of_mem_supported {α M : Type*} [AddCommGroup M] [Module ℝ M]
    {S : Submodule ℝ M} {s : Set α} {v : α → M} (hv : ∀ p ∈ s, v p ∈ S) {q : α →₀ ℝ}
    (hq : q ∈ Finsupp.supported ℝ ℝ s) : Finsupp.linearCombination ℝ v q ∈ S := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ (hv p (hq (Finset.mem_coe.2 hp)))

theorem lengthFiltration_mono {i j : ℕ} (h : i ≤ j) :
    lengthFiltration (X := X) j ≤ lengthFiltration i :=
  Finsupp.supported_mono fun _ hp => le_trans h hp

theorem isLengthRaising_leftFactorMul (N : ℕ) (x : X) :
    IsLengthRaising N (leftFactorMul N x) := by
  refine ⟨fun j q hq => linearCombination_mem_of_mem_supported (fun p hp => ?_) hq,
    fun q => linearCombination_mem_of_mem_supported (s := Set.univ) (fun p _ => ?_)
      (by simp)⟩
  · split_ifs
    · exact Finsupp.single_mem_supported ℝ _ (by
        simp only [Set.mem_ofPred_eq, pairLength, List.length_cons] at hp ⊢; omega)
    · exact zero_mem _
  · split_ifs with h
    · exact Finsupp.single_mem_supported ℝ _ (by
        simp only [Set.mem_ofPred_eq, pairLength, List.length_cons] at h ⊢; omega)
    · exact zero_mem _

theorem isLengthRaising_rightFactorMul (N : ℕ) (x : X) :
    IsLengthRaising N (rightFactorMul N x) := by
  refine ⟨fun j q hq => linearCombination_mem_of_mem_supported (fun p hp => ?_) hq,
    fun q => linearCombination_mem_of_mem_supported (s := Set.univ) (fun p _ => ?_)
      (by simp)⟩
  · split_ifs
    · exact Finsupp.single_mem_supported ℝ _ (by
        simp only [Set.mem_ofPred_eq, pairLength, List.length_cons] at hp ⊢; omega)
    · exact zero_mem _
  · split_ifs with h
    · exact Finsupp.single_mem_supported ℝ _ (by
        simp only [Set.mem_ofPred_eq, pairLength, List.length_cons] at h ⊢; omega)
    · exact zero_mem _

theorem IsLengthRaising.add {N : ℕ} {T U : Module.End ℝ (List X × List X →₀ ℝ)}
    (hT : IsLengthRaising N T) (hU : IsLengthRaising N U) : IsLengthRaising N (T + U) :=
  ⟨fun j q hq => add_mem (hT.1 j q hq) (hU.1 j q hq), fun q => add_mem (hT.2 q) (hU.2 q)⟩

theorem IsLengthRaising.smul {N : ℕ} {T : Module.End ℝ (List X × List X →₀ ℝ)}
    (hT : IsLengthRaising N T) (c : ℝ) : IsLengthRaising N (c • T) :=
  ⟨fun j q hq => Submodule.smul_mem _ c (hT.1 j q hq), fun q => Submodule.smul_mem _ c (hT.2 q)⟩

theorem isLengthRaising_zero (N : ℕ) :
    IsLengthRaising N (0 : Module.End ℝ (List X × List X →₀ ℝ)) :=
  ⟨fun _ _ _ => zero_mem _, fun _ => zero_mem _⟩

theorem isLengthRaising_sum {ι : Type*} (N : ℕ) (s : Finset ι)
    {T : ι → Module.End ℝ (List X × List X →₀ ℝ)} (h : ∀ i ∈ s, IsLengthRaising N (T i)) :
    IsLengthRaising N (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLengthRaising_zero N
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem IsLengthRaising.isLengthPreserving {N : ℕ} {T : Module.End ℝ (List X × List X →₀ ℝ)}
    (hT : IsLengthRaising N T) : IsLengthPreserving N T :=
  ⟨fun j q hq => lengthFiltration_mono (Nat.le_succ j) (hT.1 j q hq), fun q _ => hT.2 q⟩

theorem isLengthPreserving_one (N : ℕ) :
    IsLengthPreserving N (1 : Module.End ℝ (List X × List X →₀ ℝ)) :=
  ⟨fun _ _ hq => hq, fun _ hq => hq⟩

theorem IsLengthPreserving.mul {N : ℕ} {T U : Module.End ℝ (List X × List X →₀ ℝ)}
    (hT : IsLengthPreserving N T) (hU : IsLengthPreserving N U) :
    IsLengthPreserving N (T * U) :=
  ⟨fun j q hq => hT.1 j _ (hU.1 j q hq), fun q hq => hT.2 _ (hU.2 q hq)⟩

theorem IsLengthRaising.mul_preserving {N : ℕ} {T U : Module.End ℝ (List X × List X →₀ ℝ)}
    (hT : IsLengthRaising N T) (hU : IsLengthPreserving N U) : IsLengthRaising N (T * U) :=
  ⟨fun j q hq => hT.1 j _ (hU.1 j q hq), fun _ => hT.2 _⟩

theorem IsLengthRaising.preserving_mul {N : ℕ} {T U : Module.End ℝ (List X × List X →₀ ℝ)}
    (hT : IsLengthPreserving N T) (hU : IsLengthRaising N U) : IsLengthRaising N (T * U) :=
  ⟨fun j q hq => hT.1 (j + 1) _ (hU.1 j q hq), fun q => hT.2 _ (hU.2 q)⟩

theorem IsLengthPreserving.pow {N : ℕ} {T : Module.End ℝ (List X × List X →₀ ℝ)}
    (hT : IsLengthPreserving N T) (n : ℕ) : IsLengthPreserving N (T ^ n) := by
  induction n with
  | zero => simpa using isLengthPreserving_one N
  | succ n ih => rw [pow_succ]; exact ih.mul hT

theorem IsLengthRaising.pow_mem {N : ℕ} {T : Module.End ℝ (List X × List X →₀ ℝ)}
    (hT : IsLengthRaising N T) (n : ℕ) (q : List X × List X →₀ ℝ) :
    (T ^ (n + 1)) q ∈ lengthFiltration (n + 1) := by
  induction n with
  | zero => simpa using hT.1 0 q (by simp [lengthFiltration])
  | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact hT.1 _ _ ih

theorem IsLengthRaising.pow_eq_zero {N : ℕ} {T : Module.End ℝ (List X × List X →₀ ℝ)}
    (hT : IsLengthRaising N T) : T ^ (N + 1) = 0 := by
  refine LinearMap.ext fun q => ?_
  have h1 := hT.pow_mem N q
  have h2 : (T ^ (N + 1)) q ∈ lengthTruncation N := by
    rw [pow_succ', mul_apply_eq_comp]; exact hT.2 _
  have h3 : (T ^ (N + 1)) q ∈ Finsupp.supported ℝ ℝ
      ({p : List X × List X | N + 1 ≤ pairLength p} ∩ {p | pairLength p ≤ N}) := by
    rw [Finsupp.supported_inter]; exact ⟨h1, h2⟩
  have h4 : {p : List X × List X | N + 1 ≤ pairLength p} ∩ {p | pairLength p ≤ N} = ∅ := by
    ext p; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and, not_le]; omega
  rw [h4, Finsupp.supported_empty, Submodule.mem_bot] at h3
  simpa using h3

theorem IsLengthRaising.isNilpotent {N : ℕ} {T : Module.End ℝ (List X × List X →₀ ℝ)}
    (hT : IsLengthRaising N T) : IsNilpotent T :=
  ⟨N + 1, hT.pow_eq_zero⟩

theorem isLengthRaising_pow_mul_pow {N : ℕ} {T U : Module.End ℝ (List X × List X →₀ ℝ)}
    (hT : IsLengthRaising N T) (hU : IsLengthRaising N U) {p q : ℕ} (hpq : 0 < p + q) :
    IsLengthRaising N (T ^ p * U ^ q) := by
  rcases p with _ | p
  · rcases q with _ | q
    · omega
    · rw [pow_zero, one_mul, pow_succ]
      exact IsLengthRaising.preserving_mul (hU.isLengthPreserving.pow q) hU
  · rw [pow_succ]
    exact (IsLengthRaising.preserving_mul (hT.isLengthPreserving.pow p) hT).mul_preserving
      (hU.isLengthPreserving.pow q)

noncomputable def basePair : List X × List X →₀ ℝ :=
  Finsupp.single ([], []) 1

noncomputable def bracketPairing (k : ℕ) : (List X × List X →₀ ℝ) →ₗ[ℝ] FreeAlgebra ℝ X :=
  Finsupp.linearCombination ℝ fun p => if pairLength p = k then bracketWord p.1 * word p.2 else 0

noncomputable def emptyLeftPairing (k : ℕ) : (List X × List X →₀ ℝ) →ₗ[ℝ] FreeAlgebra ℝ X :=
  Finsupp.linearCombination ℝ fun p => if p.1 = [] ∧ p.2.length = k then word p.2 else 0

theorem bracketPairing_single (k : ℕ) (p : List X × List X) (c : ℝ) :
    bracketPairing k (Finsupp.single p c) =
      c • if pairLength p = k then bracketWord p.1 * word p.2 else 0 := by
  rw [bracketPairing, Finsupp.linearCombination_single]

theorem emptyLeftPairing_single (k : ℕ) (p : List X × List X) (c : ℝ) :
    emptyLeftPairing k (Finsupp.single p c) =
      c • if p.1 = [] ∧ p.2.length = k then word p.2 else 0 := by
  rw [emptyLeftPairing, Finsupp.linearCombination_single]

theorem bracketPairing_zero_coproduct (N : ℕ) (x : X) (q : List X × List X →₀ ℝ) :
    bracketPairing 0 ((leftFactorMul N x + rightFactorMul N x) q) = 0 := by
  induction q using Finsupp.induction_linear with
  | zero => simp
  | add q r hq hr => rw [map_add, map_add, hq, hr, add_zero]
  | single p c =>
    rw [LinearMap.add_apply, map_add, leftFactorMul_single, rightFactorMul_single]
    split_ifs <;> simp [bracketPairing_single, pairLength]

theorem emptyLeftPairing_zero_coproduct (N : ℕ) (x : X) (q : List X × List X →₀ ℝ) :
    emptyLeftPairing 0 ((leftFactorMul N x + rightFactorMul N x) q) = 0 := by
  induction q using Finsupp.induction_linear with
  | zero => simp
  | add q r hq hr => rw [map_add, map_add, hq, hr, add_zero]
  | single p c =>
    rw [LinearMap.add_apply, map_add, leftFactorMul_single, rightFactorMul_single]
    split_ifs <;> simp [emptyLeftPairing_single]

theorem pairLength_cons_left (x : X) (p : List X × List X) :
    pairLength (x :: p.1, p.2) = pairLength p + 1 := by
  simp only [pairLength, List.length_cons]; omega

theorem pairLength_cons_right (x : X) (p : List X × List X) :
    pairLength (p.1, x :: p.2) = pairLength p + 1 := by
  simp only [pairLength, List.length_cons]; omega

theorem bracketPairing_succ_coproduct (N k : ℕ) (x : X) (q : List X × List X →₀ ℝ) :
    bracketPairing (k + 1) ((leftFactorMul N x + rightFactorMul N x) q) =
      if k < N then FreeAlgebra.ι ℝ x * (bracketPairing k q + emptyLeftPairing k q) else 0 := by
  induction q using Finsupp.induction_linear with
  | zero => simp
  | add q r hq hr =>
    rw [map_add, map_add, hq, hr]
    split_ifs <;> simp [mul_add, add_add_add_comm]
  | single p c =>
    rw [LinearMap.add_apply, map_add, leftFactorMul_single, rightFactorMul_single,
      bracketPairing_single, emptyLeftPairing_single]
    by_cases hN : pairLength p < N
    · rw [ite_eq_left hN, ite_eq_left hN, bracketPairing_single, bracketPairing_single,
        pairLength_cons_left, pairLength_cons_right]
      by_cases hk : pairLength p = k
      · subst hk
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left hN, ite_eq_left rfl]
        rcases p with ⟨u, v⟩
        rcases u with _ | ⟨y, u⟩
        · simp [pairLength, bracketWord_cons_nil, bracketWord_nil, word_cons]
        · rw [ite_eq_right (show ¬ (y :: u = [] ∧ v.length = pairLength (y :: u, v)) from
              fun h => List.cons_ne_nil _ _ h.1), smul_zero, add_zero, bracketWord_cons_cons,
              word_cons,
            ← smul_add, mul_smul_comm]
          congr 1
          noncomm_ring
      · have hu : ¬ (p.1 = [] ∧ p.2.length = k) := fun h => hk (by simp [pairLength, h.1, h.2])
        have hk2 : ¬ pairLength p + 1 = k + 1 := by omega
        rw [ite_eq_right hk2, ite_eq_right hk2, ite_eq_right hk, ite_eq_right hu]
        simp
    · rw [ite_eq_right hN, ite_eq_right hN, map_zero, add_zero]
      by_cases hk : k < N
      · have hk1 : ¬ pairLength p = k := fun h => hN (by omega)
        have hu : ¬ (p.1 = [] ∧ p.2.length = k) := fun h => hk1 (by simp [pairLength, h.1, h.2])
        rw [ite_eq_left hk, ite_eq_right hk1, ite_eq_right hu, smul_zero, add_zero, mul_zero]
      · rw [ite_eq_right hk]

theorem emptyLeftPairing_succ_coproduct (N k : ℕ) (x : X) (q : List X × List X →₀ ℝ) :
    emptyLeftPairing (k + 1) ((leftFactorMul N x + rightFactorMul N x) q) =
      if k < N then FreeAlgebra.ι ℝ x * emptyLeftPairing k q else 0 := by
  induction q using Finsupp.induction_linear with
  | zero => simp
  | add q r hq hr =>
    rw [map_add, map_add, hq, hr]
    split_ifs <;> simp [mul_add]
  | single p c =>
    rw [LinearMap.add_apply, map_add, leftFactorMul_single, rightFactorMul_single,
      emptyLeftPairing_single]
    by_cases hN : pairLength p < N
    · rw [ite_eq_left hN, ite_eq_left hN, emptyLeftPairing_single, emptyLeftPairing_single,
        ite_eq_right (show ¬ (x :: p.1 = [] ∧ p.2.length = k + 1) from
          fun h => List.cons_ne_nil _ _ h.1), smul_zero, zero_add]
      by_cases hu : p.1 = [] ∧ p.2.length = k
      · have hk : k < N := by simp [pairLength, hu.1, hu.2] at hN; omega
        rw [ite_eq_left (show p.1 = [] ∧ (x :: p.2).length = k + 1 from
          ⟨hu.1, by simp [hu.2]⟩), ite_eq_left hk, ite_eq_left hu, word_cons,
          mul_smul_comm]
      · rw [ite_eq_right (show ¬ (p.1 = [] ∧ (x :: p.2).length = k + 1) from
          fun h => hu ⟨h.1, by simpa using h.2⟩), smul_zero, ite_eq_right hu,
          smul_zero, mul_zero, ite_self]
    · rw [ite_eq_right hN, ite_eq_right hN, map_zero, add_zero]
      by_cases hu : p.1 = [] ∧ p.2.length = k
      · have hk : ¬ k < N := by simp [pairLength, hu.1, hu.2] at hN; omega
        rw [ite_eq_right hk]
      · rw [ite_eq_right hu, smul_zero, mul_zero, ite_self]

theorem coproductRep_word_basePair (N : ℕ) (w : List X) (k : ℕ) :
    bracketPairing k (coproductRep N (word w) basePair) =
        (if k = w.length ∧ w.length ≤ N then (w.length : ℝ) • word w else 0) ∧
      emptyLeftPairing k (coproductRep N (word w) basePair) =
        (if k = w.length ∧ w.length ≤ N then word w else 0) := by
  induction w generalizing k with
  | nil =>
    rw [word_nil, map_one, one_apply_eq_self, basePair, bracketPairing_single,
      emptyLeftPairing_single]
    by_cases hk : k = 0
    · subst hk
      simp [pairLength, bracketWord_nil, word_nil]
    · simp [pairLength, hk, Ne.symm hk]
  | cons x w ih =>
    have hrep : coproductRep N (word (x :: w)) basePair =
        (leftFactorMul N x + rightFactorMul N x) (coproductRep N (word w) basePair) := by
      rw [word_cons, map_mul, mul_apply_eq_comp, coproductRep, FreeAlgebra.lift_ι_apply]
    rw [hrep]
    rcases k with _ | k
    · rw [bracketPairing_zero_coproduct, emptyLeftPairing_zero_coproduct]
      simp
    · rw [bracketPairing_succ_coproduct, emptyLeftPairing_succ_coproduct, (ih k).1, (ih k).2]
      simp only [List.length_cons, Nat.add_right_cancel_iff]
      by_cases hk : k = w.length
      · subst hk
        by_cases hN : w.length < N
        · rw [ite_eq_left hN, ite_eq_left hN,
            ite_eq_left (show w.length = w.length ∧ w.length ≤ N from ⟨rfl, hN.le⟩),
            ite_eq_left (show w.length = w.length ∧ w.length ≤ N from ⟨rfl, hN.le⟩),
            ite_eq_left (show w.length = w.length ∧ w.length + 1 ≤ N from ⟨rfl, hN⟩),
            ite_eq_left (show w.length = w.length ∧ w.length + 1 ≤ N from ⟨rfl, hN⟩), word_cons]
          refine ⟨?_, rfl⟩
          push_cast
          rw [add_smul, one_smul, mul_add, mul_smul_comm]
        · rw [ite_eq_right hN, ite_eq_right hN,
            ite_eq_right (show ¬ (w.length = w.length ∧ w.length + 1 ≤ N) from fun h => hN h.2),
            ite_eq_right (show ¬ (w.length = w.length ∧ w.length + 1 ≤ N) from fun h => hN h.2)]
          exact ⟨rfl, rfl⟩
      · simp [hk]

theorem leftFactorRep_word_basePair (N : ℕ) (w : List X) :
    leftFactorRep N (word w) basePair =
      if w.length ≤ N then Finsupp.single (w, []) 1 else 0 := by
  induction w with
  | nil => simp [word_nil, basePair]
  | cons x w ih =>
    rw [word_cons, map_mul, mul_apply_eq_comp, ih, leftFactorRep, FreeAlgebra.lift_ι_apply]
    by_cases h : w.length < N
    · rw [ite_eq_left h.le, leftFactorMul_single,
        ite_eq_left (show pairLength (w, ([] : List X)) < N by
          simp only [pairLength, List.length_nil]; omega),
        ite_eq_left (show (x :: w).length ≤ N by simp only [List.length_cons]; omega)]
    · by_cases h' : w.length ≤ N
      · rw [ite_eq_left h', leftFactorMul_single,
          ite_eq_right (show ¬ pairLength (w, ([] : List X)) < N by
            simp only [pairLength, List.length_nil]; omega),
          ite_eq_right (show ¬ (x :: w).length ≤ N by simp only [List.length_cons]; omega)]
      · rw [ite_eq_right h', map_zero,
          ite_eq_right (show ¬ (x :: w).length ≤ N by simp only [List.length_cons]; omega)]

theorem rightFactorRep_word_basePair (N : ℕ) (w : List X) :
    rightFactorRep N (word w) basePair =
      if w.length ≤ N then Finsupp.single ([], w) 1 else 0 := by
  induction w with
  | nil => simp [word_nil, basePair]
  | cons x w ih =>
    rw [word_cons, map_mul, mul_apply_eq_comp, ih, rightFactorRep, FreeAlgebra.lift_ι_apply]
    by_cases h : w.length < N
    · rw [ite_eq_left h.le, rightFactorMul_single,
        ite_eq_left (show pairLength (([] : List X), w) < N by
          simp only [pairLength, List.length_nil]; omega),
        ite_eq_left (show (x :: w).length ≤ N by simp only [List.length_cons]; omega)]
    · by_cases h' : w.length ≤ N
      · rw [ite_eq_left h', rightFactorMul_single,
          ite_eq_right (show ¬ pairLength (([] : List X), w) < N by
            simp only [pairLength, List.length_nil]; omega),
          ite_eq_right (show ¬ (x :: w).length ≤ N by simp only [List.length_cons]; omega)]
      · rw [ite_eq_right h', map_zero,
          ite_eq_right (show ¬ (x :: w).length ≤ N by simp only [List.length_cons]; omega)]

theorem bracketPairing_coproductRep {N k : ℕ} (hk : k ≤ N) (a : FreeAlgebra ℝ X) :
    bracketPairing k (coproductRep N a basePair) = (k : ℝ) • homogeneousComponent k a := by
  have := LinearMap.congr_fun (linearMap_ext_word (M := FreeAlgebra ℝ X)
    (f := bracketPairing k ∘ₗ (LinearMap.applyₗ basePair ∘ₗ (coproductRep N).toLinearMap))
    (g := (k : ℝ) • homogeneousComponent k) fun w => by
      simp only [LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, AlgHom.toLinearMap_apply,
        LinearMap.smul_apply, homogeneousComponent_word, (coproductRep_word_basePair N w k).1]
      by_cases h : k = w.length
      · subst h; simp [hk]
      · simp [h, Ne.symm h]) a
  simpa using this

theorem bracketPairing_leftFactorRep {N k : ℕ} (hk : k ≤ N) (a : FreeAlgebra ℝ X) :
    bracketPairing k (leftFactorRep N a basePair) =
      rightNormedBracketing (homogeneousComponent k a) := by
  have := LinearMap.congr_fun (linearMap_ext_word (M := FreeAlgebra ℝ X)
    (f := bracketPairing k ∘ₗ (LinearMap.applyₗ basePair ∘ₗ (leftFactorRep N).toLinearMap))
    (g := rightNormedBracketing ∘ₗ homogeneousComponent k) fun w => by
      simp only [LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, AlgHom.toLinearMap_apply,
        homogeneousComponent_word, leftFactorRep_word_basePair]
      by_cases h : w.length = k
      · subst h
        simp [hk, bracketPairing_single, pairLength, rightNormedBracketing_word, word_nil]
      · by_cases h' : w.length ≤ N
        · simp [h, h', bracketPairing_single, pairLength]
        · simp [h, h']) a
  simpa using this

theorem bracketPairing_rightFactorRep (N k : ℕ) (a : FreeAlgebra ℝ X) :
    bracketPairing k (rightFactorRep N a basePair) = 0 := by
  have := LinearMap.congr_fun (linearMap_ext_word (M := FreeAlgebra ℝ X)
    (f := bracketPairing k ∘ₗ (LinearMap.applyₗ basePair ∘ₗ (rightFactorRep N).toLinearMap))
    (g := 0) fun w => by
      simp only [LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, AlgHom.toLinearMap_apply,
        rightFactorRep_word_basePair, LinearMap.zero_apply]
      split_ifs <;> simp [bracketPairing_single, bracketWord_nil]) a
  simpa using this

theorem rightNormedBracketing_homogeneousComponent_of_coproductRep {N k : ℕ} (hk : k ≤ N)
    {a : FreeAlgebra ℝ X}
    (ha : coproductRep N a = leftFactorRep N a + rightFactorRep N a) :
    rightNormedBracketing (homogeneousComponent k a) = (k : ℝ) • homogeneousComponent k a := by
  have h := congrArg (fun T => bracketPairing k (T basePair)) ha
  simp only [LinearMap.add_apply, map_add, bracketPairing_coproductRep hk,
    bracketPairing_leftFactorRep hk, bracketPairing_rightFactorRep, add_zero] at h
  exact h.symm

end B0206.Base
