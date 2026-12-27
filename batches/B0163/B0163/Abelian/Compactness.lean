module

public import B0163.Rank.Minors
public import B0163.Polynomial.CommonZero
public import Mathlib.GroupTheory.NoncommPiCoprod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Int.Cast.Lemmas

@[expose] public section

namespace B0163

open Matrix

variable {k : Type*} [Field k] {d s : ℕ}

noncomputable def commutingPower (a : Fin s → GL (Fin d) k) (ha : ∀ i j, Commute (a i) (a j))
    (n : Fin s → ℤ) : GL (Fin d) k :=
  MonoidHom.noncommPiCoprod (fun i => zpowersHom _ (a i))
    (fun i j _ x y => by
      simp only [zpowersHom_apply]
      exact (ha i j).zpow_zpow _ _) (fun i => Multiplicative.ofAdd (n i))

theorem commutingPower_add (a : Fin s → GL (Fin d) k) (ha : ∀ i j, Commute (a i) (a j))
    (n m : Fin s → ℤ) :
    commutingPower a ha (n + m) = commutingPower a ha n * commutingPower a ha m := by
  unfold commutingPower
  rw [← map_mul]
  rfl

theorem commutingPower_eq_prod (a : Fin s → GL (Fin d) k) (ha : ∀ i j, Commute (a i) (a j))
    (n : Fin s → ℤ) :
    commutingPower a ha n = ((List.finRange s).map fun i => a i ^ n i).prod := by
  have e : (fun i => Multiplicative.ofAdd (n i)) =
      ((List.finRange s).map fun i => Pi.mulSingle i (Multiplicative.ofAdd (n i))).prod := by
    rw [← Fin.prod_univ_def, Finset.univ_prod_mulSingle]
  unfold commutingPower
  rw [e, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  exact (MonoidHom.noncommPiCoprod_mulSingle _ i _).trans (by simp)

theorem exists_hom_of_relations {Γ : Type*} [AddCommGroup Γ] (π : (Fin s → ℤ) →+ Γ)
    (hπ : Function.Surjective π) (a : Fin s → GL (Fin d) k) (ha : ∀ i j, Commute (a i) (a j))
    (hrel : ∀ n, π n = 0 → commutingPower a ha n = 1) :
    ∃ ρ : Multiplicative Γ →* GL (Fin d) k,
      ∀ n, ρ (Multiplicative.ofAdd (π n)) = commutingPower a ha n := by
  have key : ∀ n m, π n = π m → commutingPower a ha n = commutingPower a ha m := by
    intro n m h
    have h0 : π (n - m) = 0 := by rw [map_sub, h, sub_self]
    calc commutingPower a ha n = commutingPower a ha (m + (n - m)) := by rw [add_sub_cancel]
      _ = commutingPower a ha m * commutingPower a ha (n - m) := commutingPower_add a ha _ _
      _ = commutingPower a ha m := by rw [hrel _ h0, mul_one]
  refine ⟨{ toFun := fun x => commutingPower a ha (Function.surjInv hπ (Multiplicative.toAdd x))
            map_one' := hrel _ (by simp [Function.surjInv_eq hπ])
            map_mul' := fun x y => ?_ }, fun n => ?_⟩
  · show commutingPower a ha _ = commutingPower a ha _ * commutingPower a ha _
    rw [← commutingPower_add]
    apply key
    simp only [map_add, Function.surjInv_eq hπ, toAdd_mul]
  · show commutingPower a ha
      (Function.surjInv hπ (Multiplicative.toAdd (Multiplicative.ofAdd (π n)))) = _
    apply key
    simp only [Function.surjInv_eq hπ, toAdd_ofAdd]

theorem commute_map {G M : Type*} [CommMonoid G] [Monoid M] (ρ : G →* M) (x y : G) :
    Commute (ρ x) (ρ y) := by
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]

theorem commutingPower_hom {Γ : Type*} [AddCommGroup Γ] (π : (Fin s → ℤ) →+ Γ)
    (ρ : Multiplicative Γ →* GL (Fin d) k)
    (ha : ∀ i j, Commute (ρ (Multiplicative.ofAdd (π (Pi.single i 1))))
      (ρ (Multiplicative.ofAdd (π (Pi.single j 1))))) (n : Fin s → ℤ) :
    commutingPower (fun i => ρ (Multiplicative.ofAdd (π (Pi.single i 1)))) ha n =
      ρ (Multiplicative.ofAdd (π n)) := by
  rw [commutingPower_eq_prod]
  have hn : π n = ∑ i, n i • π (Pi.single i 1) := by
    conv_lhs => rw [← Finset.univ_sum_single n]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : (Pi.single i (n i) : Fin s → ℤ) = n i • (Pi.single i 1 : Fin s → ℤ) := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
    rw [e, map_zsmul]
  rw [hn, ofAdd_sum, Fin.prod_univ_def, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp [ofAdd_zsmul, map_zpow]

variable (k) in
noncomputable def variableMatrix (i : Fin s) (b : Bool) :
    Matrix (Fin d) (Fin d) (MvPolynomial (Fin s × Bool × Fin d × Fin d) k) :=
  Matrix.of fun x y => MvPolynomial.X (i, b, x, y)

variable (k) in
noncomputable def powerMatrix (i : Fin s) (z : ℤ) :
    Matrix (Fin d) (Fin d) (MvPolynomial (Fin s × Bool × Fin d × Fin d) k) :=
  if 0 ≤ z then variableMatrix k i false ^ z.toNat else variableMatrix k i true ^ (-z).toNat

variable (k) in
noncomputable def productMatrix (n : Fin s → ℤ) :
    Matrix (Fin d) (Fin d) (MvPolynomial (Fin s × Bool × Fin d × Fin d) k) :=
  ((List.finRange s).map fun i => powerMatrix k i (n i)).prod

theorem eval_productMatrix (p : Fin s × Bool × Fin d × Fin d → k) (a : Fin s → GL (Fin d) k)
    (ha : ∀ i j, Commute (a i) (a j))
    (h0 : ∀ i, (MvPolynomial.eval p).mapMatrix (variableMatrix k i false) = a i)
    (h1 : ∀ i, (MvPolynomial.eval p).mapMatrix (variableMatrix k i true) =
      ((a i)⁻¹ : GL (Fin d) k)) (n : Fin s → ℤ) :
    (MvPolynomial.eval p).mapMatrix (productMatrix k n) = commutingPower a ha n := by
  rw [commutingPower_eq_prod, productMatrix, map_list_prod, List.map_map,
    ← Units.coeHom_apply, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, powerMatrix, Units.coeHom_apply]
  split_ifs with hz
  · rw [map_pow, h0, ← Units.val_pow_eq_pow_val]
    congr 1
    rw [← zpow_natCast, Int.toNat_of_nonneg hz]
  · rw [map_pow, h1, ← Units.val_pow_eq_pow_val]
    congr 1
    rw [inv_pow, ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_neg, neg_neg]

noncomputable def evaluationPoint (a : Fin s → GL (Fin d) k) : Fin s × Bool × Fin d × Fin d → k :=
  fun q => (cond q.2.1 (((a q.1)⁻¹ : GL (Fin d) k) : Matrix (Fin d) (Fin d) k)
    (a q.1 : Matrix (Fin d) (Fin d) k)) q.2.2.1 q.2.2.2

theorem eval_variableMatrix_false (a : Fin s → GL (Fin d) k) (i : Fin s) :
    (MvPolynomial.eval (evaluationPoint a)).mapMatrix (variableMatrix k i false) = a i := by
  ext x y
  simp [variableMatrix, evaluationPoint]

theorem eval_variableMatrix_true (a : Fin s → GL (Fin d) k) (i : Fin s) :
    (MvPolynomial.eval (evaluationPoint a)).mapMatrix (variableMatrix k i true) =
      ((a i)⁻¹ : GL (Fin d) k) := by
  ext x y
  simp [variableMatrix, evaluationPoint]

variable (k) in
def baseMatrices {Γ : Type*} [AddCommGroup Γ] (π : (Fin s → ℤ) →+ Γ) :
    Set (Matrix (Fin d) (Fin d) (MvPolynomial (Fin s × Bool × Fin d × Fin d) k)) :=
  {M | (∃ i, M = variableMatrix k i false * variableMatrix k i true - 1) ∨
    (∃ i, M = variableMatrix k i true * variableMatrix k i false - 1) ∨
    (∃ i j, M = variableMatrix k i false * variableMatrix k j false -
      variableMatrix k j false * variableMatrix k i false) ∨
    ∃ n, π n = 0 ∧ M = productMatrix k n - 1}

variable (k) in
def baseEquations {Γ : Type*} [AddCommGroup Γ] (π : (Fin s → ℤ) →+ Γ) :
    Set (MvPolynomial (Fin s × Bool × Fin d × Fin d) k) :=
  {q | ∃ M ∈ baseMatrices k π, ∃ x y, q = M x y}

variable (k) in
def rankEquations (A : Matrix (Fin d) (Fin d) k) (n : Fin s → ℤ) (C : ℕ) :
    Set (MvPolynomial (Fin s × Bool × Fin d × Fin d) k) :=
  {q | ∃ r c : Fin (C + 1) → Fin d,
    q = ((A.map MvPolynomial.C - productMatrix k n).submatrix r c).det}

theorem eval_entry (p : Fin s × Bool × Fin d × Fin d → k)
    (M : Matrix (Fin d) (Fin d) (MvPolynomial (Fin s × Bool × Fin d × Fin d) k)) (x y : Fin d) :
    MvPolynomial.eval p (M x y) = (MvPolynomial.eval p).mapMatrix M x y :=
  rfl

theorem eval_rankEquations (p : Fin s × Bool × Fin d × Fin d → k) (A : Matrix (Fin d) (Fin d) k)
    (n : Fin s → ℤ) (C : ℕ) :
    (∀ q ∈ rankEquations k A n C, MvPolynomial.eval p q = 0) ↔
      (A - (MvPolynomial.eval p).mapMatrix (productMatrix k n)).rank ≤ C := by
  have e : ∀ r c : Fin (C + 1) → Fin d,
      MvPolynomial.eval p ((A.map MvPolynomial.C - productMatrix k n).submatrix r c).det =
        ((A - (MvPolynomial.eval p).mapMatrix (productMatrix k n)).submatrix r c).det := by
    intro r c
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp
  rw [rank_le_iff_det_submatrix_eq_zero]
  constructor
  · intro h r c
    rw [← e]
    exact h _ ⟨r, c, rfl⟩
  · rintro h q ⟨r, c, rfl⟩
    rw [e]
    exact h r c
theorem eval_baseMatrices_of_hom {Γ : Type*} [AddCommGroup Γ] (π : (Fin s → ℤ) →+ Γ)
    (ρ : Multiplicative Γ →* GL (Fin d) k) :
    ∀ M ∈ baseMatrices k π, (MvPolynomial.eval
      (evaluationPoint fun i => ρ (Multiplicative.ofAdd (π (Pi.single i 1))))).mapMatrix M = 0 := by
  set a : Fin s → GL (Fin d) k := fun i => ρ (Multiplicative.ofAdd (π (Pi.single i 1)))
  have ha : ∀ i j, Commute (a i) (a j) := fun i j => commute_map ρ _ _
  intro M hM
  simp only [baseMatrices, Set.mem_ofPred_eq] at hM
  rcases hM with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, rfl⟩ | ⟨n, hn, rfl⟩
  · rw [map_sub, map_mul, map_one, eval_variableMatrix_false, eval_variableMatrix_true,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, sub_self]
  · rw [map_sub, map_mul, map_one, eval_variableMatrix_false, eval_variableMatrix_true,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, sub_self]
  · rw [map_sub, map_mul, map_mul, eval_variableMatrix_false, eval_variableMatrix_false,
      ← Units.val_mul, ← Units.val_mul, (ha i j).eq, sub_self]
  · rw [map_sub, map_one,
      eval_productMatrix _ a ha (eval_variableMatrix_false a) (eval_variableMatrix_true a),
      commutingPower_hom π ρ ha n, hn, ofAdd_zero, map_one, Units.val_one, sub_self]

theorem exists_hom_of_forall_finset {Γ : Type*} [AddCommGroup Γ] [AddGroup.FG Γ]
    (F : Γ → Matrix (Fin d) (Fin d) k) (C : ℕ)
    (h : ∀ S : Finset Γ, ∃ ρ : Multiplicative Γ →* GL (Fin d) k,
      ∀ x ∈ S, (F x - ρ (Multiplicative.ofAdd x)).rank ≤ C) :
    ∃ ρ : Multiplicative Γ →* GL (Fin d) k, ∀ x, (F x - ρ (Multiplicative.ofAdd x)).rank ≤ C := by
  classical
  have : Module.Finite ℤ Γ := Module.Finite.iff_addGroup_fg.2 ‹_›
  obtain ⟨s, π, hπ⟩ := Module.Finite.exists_fin' ℤ Γ
  have hπ' : Function.Surjective π.toAddMonoidHom := hπ
  let T : Option Γ → Set (MvPolynomial (Fin s × Bool × Fin d × Fin d) k) := fun o =>
    match o with
    | none => baseEquations k π.toAddMonoidHom
    | some x => rankEquations k (F x) (Function.surjInv hπ' x) C
  obtain ⟨p, hp⟩ := exists_common_zero T (fun S => by
    obtain ⟨ρ, hρ⟩ := h (S.preimage Option.some (Option.some_injective _).injOn)
    set a : Fin s → GL (Fin d) k :=
      fun i => ρ (Multiplicative.ofAdd (π.toAddMonoidHom (Pi.single i 1)))
    have ha : ∀ i j, Commute (a i) (a j) := fun i j => commute_map ρ _ _
    refine ⟨evaluationPoint a, fun o ho q hq => ?_⟩
    cases o with
    | none =>
      change q ∈ baseEquations k π.toAddMonoidHom at hq
      simp only [baseEquations, Set.mem_ofPred_eq] at hq
      obtain ⟨M, hM, x, y, rfl⟩ := hq
      rw [eval_entry, eval_baseMatrices_of_hom π.toAddMonoidHom ρ M hM]
      rfl
    | some x =>
      have hx : x ∈ S.preimage Option.some (Option.some_injective _).injOn := by
        rw [Finset.mem_preimage]
        exact ho
      refine (eval_rankEquations (evaluationPoint a) (F x) (Function.surjInv hπ' x) C).2 ?_ q hq
      rw [eval_productMatrix _ a ha (eval_variableMatrix_false a) (eval_variableMatrix_true a),
        commutingPower_hom π.toAddMonoidHom ρ ha, Function.surjInv_eq hπ']
      exact hρ x hx)
  set P := MvPolynomial.eval p with hP
  have hentry : ∀ M ∈ baseMatrices k π.toAddMonoidHom, P.mapMatrix M = 0 := by
    intro M hM
    ext x y
    exact hp none (M x y)
      (show M x y ∈ baseEquations k π.toAddMonoidHom from ⟨M, hM, x, y, rfl⟩)
  have h1 : ∀ i, P.mapMatrix (variableMatrix k i false) * P.mapMatrix (variableMatrix k i true) =
      1 := fun i => by
    have := hentry (variableMatrix k i false * variableMatrix k i true - 1)
      (by simp only [baseMatrices, Set.mem_ofPred_eq]; exact Or.inl ⟨i, rfl⟩)
    rwa [map_sub, map_mul, map_one, sub_eq_zero] at this
  have h2 : ∀ i, P.mapMatrix (variableMatrix k i true) * P.mapMatrix (variableMatrix k i false) =
      1 := fun i => by
    have := hentry (variableMatrix k i true * variableMatrix k i false - 1)
      (by simp only [baseMatrices, Set.mem_ofPred_eq]; exact Or.inr (Or.inl ⟨i, rfl⟩))
    rwa [map_sub, map_mul, map_one, sub_eq_zero] at this
  let a : Fin s → GL (Fin d) k := fun i => ⟨_, _, h1 i, h2 i⟩
  have ha : ∀ i j, Commute (a i) (a j) := fun i j => by
    have := hentry (variableMatrix k i false * variableMatrix k j false -
      variableMatrix k j false * variableMatrix k i false)
      (by simp only [baseMatrices, Set.mem_ofPred_eq]; exact Or.inr (Or.inr (Or.inl ⟨i, j, rfl⟩)))
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at this
    exact Units.ext this
  have hev : ∀ n, P.mapMatrix (productMatrix k n) = commutingPower a ha n :=
    eval_productMatrix p a ha (fun i => rfl) (fun i => rfl)
  have hrel : ∀ n, π.toAddMonoidHom n = 0 → commutingPower a ha n = 1 := by
    intro n hn
    have := hentry (productMatrix k n - 1)
      (by simp only [baseMatrices, Set.mem_ofPred_eq]; exact Or.inr (Or.inr (Or.inr ⟨n, hn, rfl⟩)))
    rw [map_sub, map_one, sub_eq_zero, hev] at this
    exact Units.ext this
  obtain ⟨ρ, hρ⟩ := exists_hom_of_relations π.toAddMonoidHom hπ' a ha hrel
  refine ⟨ρ, fun x => ?_⟩
  have hx := (eval_rankEquations p (F x) (Function.surjInv hπ' x) C).1 (hp (some x))
  rw [hev, ← hρ, Function.surjInv_eq hπ'] at hx
  exact hx

end B0163
