module

public import B0080.Heisenberg.Group
public import B0080.Rank.Regular
public import Mathlib.Data.Matrix.Block

@[expose] public section

namespace B0080

open Matrix MonoidAlgebra

noncomputable section

variable (k : Type*) [Field k] (n : Type*) [Fintype n] [DecidableEq n]

def decompositionMatrix :
    Matrix (((n → ZMod 2) × (n → ZMod 2)) ⊕ ((n → ZMod 2) × (n → ZMod 2))) (HeisenbergGroup n) k :=
  Matrix.of fun t c => Sum.elim (fun ab => heisenbergRepresentation k c ab.1 ab.2)
    (fun w => if (c.x, c.z) = w then 1 else 0) t

def decompositionInverse :
    Matrix (HeisenbergGroup n) (((n → ZMod 2) × (n → ZMod 2)) ⊕ ((n → ZMod 2) × (n → ZMod 2))) k :=
  Matrix.of fun c t => Sum.elim
    (fun ab => if c.x = ab.1 + ab.2 then
      negOnePow k (c.phase + c.z ⬝ᵥ ab.2) * (2 * (Fintype.card (n → ZMod 2) : k))⁻¹ else 0)
    (fun w => if (c.x, c.z) = w then (2 : k)⁻¹ else 0) t

variable {k n}

def leftRegularMatrix (c : HeisenbergGroup n) : Matrix (HeisenbergGroup n) (HeisenbergGroup n) k :=
  Matrix.of fun a b => if a = c * b then 1 else 0

def translationMatrix (u v : n → ZMod 2) :
    Matrix ((n → ZMod 2) × (n → ZMod 2)) ((n → ZMod 2) × (n → ZMod 2)) k :=
  Matrix.of fun w w' => if w = (u, v) + w' then 1 else 0

omit [DecidableEq n] in
theorem translationMatrix_zero : translationMatrix (k := k) (0 : n → ZMod 2) 0 = 1 := by
  ext w w'
  simp only [translationMatrix, Matrix.of_apply, Matrix.one_apply, Prod.mk_zero_zero, zero_add]

def blockMatrix (c : HeisenbergGroup n) :
    Matrix (((n → ZMod 2) × (n → ZMod 2)) ⊕ ((n → ZMod 2) × (n → ZMod 2)))
      (((n → ZMod 2) × (n → ZMod 2)) ⊕ ((n → ZMod 2) × (n → ZMod 2))) k :=
  Matrix.fromBlocks (Matrix.blockDiagonal fun _ : n → ZMod 2 => heisenbergRepresentation k c) 0 0
    (translationMatrix c.x c.z)

omit [Fintype n] [DecidableEq n] in
theorem vector_add_eq_zero_iff (u v : n → ZMod 2) : u + v = 0 ↔ u = v := by
  constructor
  · intro h
    rw [← vector_add_add_self u v, h, zero_add]
  · rintro rfl
    exact vector_add_self u

theorem natCast_card_ne_zero (h2 : (2 : k) ≠ 0) :
    ((Fintype.card (n → ZMod 2) : ℕ) : k) ≠ 0 := by
  rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
  exact pow_ne_zero _ h2

theorem decompositionInverse_mul_first (h2 : (2 : k) ≠ 0) (c c' : HeisenbergGroup n) :
    ∑ ab : (n → ZMod 2) × (n → ZMod 2),
      (if c.x = ab.1 + ab.2 then
        negOnePow k (c.phase + c.z ⬝ᵥ ab.2) * (2 * (Fintype.card (n → ZMod 2) : k))⁻¹ else 0) *
        heisenbergRepresentation k c' ab.1 ab.2 =
      if c.x = c'.x ∧ c.z = c'.z then negOnePow k (c.phase + c'.phase) * (2 : k)⁻¹ else 0 := by
  have hd := natCast_card_ne_zero (n := n) h2
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [heisenbergRepresentation_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  have hb : ∀ b : n → ZMod 2, b + c'.x + b = c'.x := fun b => by
    rw [add_comm b, vector_add_add_self]
  simp only [hb]
  by_cases hx : c.x = c'.x
  · simp only [hx, ↓reduceIte, true_and]
    have hv : ∀ b : n → ZMod 2,
        negOnePow k (c.phase + c.z ⬝ᵥ b) * (2 * (Fintype.card (n → ZMod 2) : k))⁻¹ *
          negOnePow k (c'.phase + c'.z ⬝ᵥ b) =
        negOnePow k (c.phase + c'.phase) * (2 * (Fintype.card (n → ZMod 2) : k))⁻¹ *
          negOnePow k (b ⬝ᵥ (c.z + c'.z)) := by
      intro b
      have e : negOnePow k (c.phase + c.z ⬝ᵥ b) * negOnePow k (c'.phase + c'.z ⬝ᵥ b) =
          negOnePow k (c.phase + c'.phase) * negOnePow k (b ⬝ᵥ (c.z + c'.z)) := by
        rw [← negOnePow_add, ← negOnePow_add, dotProduct_add, dotProduct_comm b c.z,
          dotProduct_comm b c'.z]
        congr 1
        ring
      rw [mul_right_comm, e, mul_right_comm]
    simp only [hv]
    rw [← Finset.mul_sum, sum_negOnePow_dotProduct h2]
    by_cases hz : c.z = c'.z
    · rw [ite_eq_left ((vector_add_eq_zero_iff _ _).mpr hz), ite_eq_left hz, mul_assoc,
        mul_inv, mul_assoc, inv_mul_cancel₀ hd, mul_one]
    · rw [ite_eq_right (fun h => hz ((vector_add_eq_zero_iff _ _).mp h)), ite_eq_right hz,
        mul_zero]
  · simp only [hx, ↓reduceIte, zero_mul, Finset.sum_const_zero, false_and]

theorem decompositionInverse_mul_second (c c' : HeisenbergGroup n) :
    ∑ w : (n → ZMod 2) × (n → ZMod 2),
      (if (c.x, c.z) = w then (2 : k)⁻¹ else 0) * (if (c'.x, c'.z) = w then 1 else 0) =
      if c.x = c'.x ∧ c.z = c'.z then (2 : k)⁻¹ else 0 := by
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite,
    mul_one, mul_zero]
  by_cases h : c.x = c'.x ∧ c.z = c'.z
  · rw [ite_eq_left h, ite_eq_left (by rw [h.1, h.2])]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (by
      rw [Prod.mk.injEq] at h'
      exact ⟨by rw [h'.1], by rw [h'.2]⟩))]

theorem decompositionInverse_mul (h2 : (2 : k) ≠ 0) :
    decompositionInverse k n * decompositionMatrix k n = 1 := by
  ext c c'
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [decompositionInverse, decompositionMatrix, Matrix.of_apply, Sum.elim_inl,
    Sum.elim_inr]
  rw [decompositionInverse_mul_first h2, decompositionInverse_mul_second, Matrix.one_apply]
  by_cases hxz : c.x = c'.x ∧ c.z = c'.z
  · rw [ite_eq_left hxz, ite_eq_left hxz]
    rcases zmod_two_cases (c.phase + c'.phase) with hp | hp
    · have hph : c.phase = c'.phase := by
        linear_combination hp - CharTwo.add_self_eq_zero c'.phase
      have hc : c = c' := HeisenbergGroup.ext hph hxz.1 hxz.2
      rw [hp, negOnePow_zero, ite_eq_left hc, one_mul, ← two_mul, mul_inv_cancel₀ h2]
    · have hc : c ≠ c' := by
        rintro rfl
        rw [CharTwo.add_self_eq_zero] at hp
        exact absurd hp (by decide)
      rw [hp, negOnePow_one, ite_eq_right hc, neg_one_mul, neg_add_cancel]
  · rw [ite_eq_right hxz, ite_eq_right hxz, add_zero,
      ite_eq_right (fun h => hxz ⟨congrArg HeisenbergGroup.x h, congrArg HeisenbergGroup.z h⟩)]

theorem card_decompositionIndex :
    Fintype.card (HeisenbergGroup n) =
      Fintype.card (((n → ZMod 2) × (n → ZMod 2)) ⊕ ((n → ZMod 2) × (n → ZMod 2))) := by
  rw [HeisenbergGroup.card_eq, Fintype.card_sum, Fintype.card_prod]
  ring

theorem decompositionMatrix_mul_inverse (h2 : (2 : k) ≠ 0) :
    decompositionMatrix k n * decompositionInverse k n = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq card_decompositionIndex)).mp
    (decompositionInverse_mul h2)

theorem decompositionMatrix_mul_leftRegularMatrix (c₀ : HeisenbergGroup n) :
    decompositionMatrix k n * leftRegularMatrix (k := k) c₀ =
      blockMatrix (k := k) c₀ * decompositionMatrix k n := by
  ext (⟨a, b⟩ | w) c'
  · rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [decompositionMatrix, blockMatrix, leftRegularMatrix, Matrix.of_apply, Sum.elim_inl,
      Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
      zero_mul, add_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Fintype.sum_prod_type, Matrix.blockDiagonal_apply', ite_mul,
      Finset.sum_ite_eq]
    rw [map_mul, Matrix.mul_apply]
  · rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [decompositionMatrix, blockMatrix, leftRegularMatrix, translationMatrix,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, HeisenbergGroup.mul_x, HeisenbergGroup.mul_z, Prod.mk_add_mk]
    by_cases h : w = (c₀.x + c'.x, c₀.z + c'.z)
    · simp [h]
    · simp [h, Ne.symm h]

theorem decompositionMatrix_mul_mul_inverse (h2 : (2 : k) ≠ 0) (c₀ : HeisenbergGroup n) :
    decompositionMatrix k n * leftRegularMatrix (k := k) c₀ * decompositionInverse k n =
      blockMatrix c₀ := by
  rw [decompositionMatrix_mul_leftRegularMatrix, Matrix.mul_assoc,
    decompositionMatrix_mul_inverse h2, Matrix.mul_one]

section GroupAlgebra

variable {Q : Type*} [Group Q] [Fintype Q] [DecidableEq Q]

omit [Fintype n] [DecidableEq n] [Fintype Q] [DecidableEq Q] in
theorem map_mul_smul_map_mul {T A B T' : Type*} [Fintype A] [Fintype B]
    (X : Matrix T A k) (N : Matrix A B k) (Z : Matrix B T' k) (r : MonoidAlgebra k Q) :
    X.map (algebraMap k (MonoidAlgebra k Q)) * (r • N.map (algebraMap k (MonoidAlgebra k Q))) *
        Z.map (algebraMap k (MonoidAlgebra k Q)) =
      r • (X * N * Z).map (algebraMap k (MonoidAlgebra k Q)) := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply, smul_eq_mul, map_sum,
    map_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_assoc (algebraMap k (MonoidAlgebra k Q) (X i x)), Algebra.commutes]
  simp only [mul_assoc]

def component (y : MonoidAlgebra k (Q × HeisenbergGroup n)) (c : HeisenbergGroup n) :
    MonoidAlgebra k Q :=
  MonoidAlgebra.comapDomain (fun q => (q, c))
    (fun _ _ h => (Prod.mk.inj h).1 : Function.Injective fun q : Q => (q, c)) y

omit [Fintype n] [DecidableEq n] [Group Q] [Fintype Q] [DecidableEq Q] in
theorem coeff_component (y : MonoidAlgebra k (Q × HeisenbergGroup n)) (c : HeisenbergGroup n)
    (q : Q) : (component y c).coeff q = y.coeff (q, c) :=
  rfl

def heisenbergRegularMatrix (y : MonoidAlgebra k (Q × HeisenbergGroup n)) :
    Matrix (HeisenbergGroup n) (HeisenbergGroup n) (MonoidAlgebra k Q) :=
  Matrix.of fun c c' => component y (c * c'⁻¹)

def heisenbergImage (y : MonoidAlgebra k (Q × HeisenbergGroup n)) :
    Matrix (n → ZMod 2) (n → ZMod 2) (MonoidAlgebra k Q) :=
  ∑ c, component y c • (heisenbergRepresentation k c).map (algebraMap k (MonoidAlgebra k Q))

def translationImage (y : MonoidAlgebra k (Q × HeisenbergGroup n)) :
    Matrix ((n → ZMod 2) × (n → ZMod 2)) ((n → ZMod 2) × (n → ZMod 2)) (MonoidAlgebra k Q) :=
  ∑ c, component y c • (translationMatrix c.x c.z).map (algebraMap k (MonoidAlgebra k Q))

omit [Fintype Q] [DecidableEq Q] in
theorem heisenbergRegularMatrix_eq_sum (y : MonoidAlgebra k (Q × HeisenbergGroup n)) :
    heisenbergRegularMatrix y =
      ∑ c, component y c • (leftRegularMatrix c).map (algebraMap k (MonoidAlgebra k Q)) := by
  ext a b
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, Matrix.map_apply, leftRegularMatrix, Matrix.of_apply,
    heisenbergRegularMatrix, smul_eq_mul]
  rw [Finset.sum_eq_single (a * b⁻¹)]
  · rw [ite_eq_left (inv_mul_cancel_right a b).symm, map_one, mul_one]
  · intro c _ hc
    rw [ite_eq_right (fun h => hc (by rw [h, mul_inv_cancel_right])), map_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [Fintype Q] [DecidableEq Q] in
theorem sum_smul_blockMatrix (y : MonoidAlgebra k (Q × HeisenbergGroup n)) :
    ∑ c, component y c • (blockMatrix c).map (algebraMap k (MonoidAlgebra k Q)) =
      Matrix.fromBlocks (Matrix.blockDiagonal fun _ : n → ZMod 2 => heisenbergImage y) 0 0
        (translationImage y) := by
  ext (⟨a, b⟩ | w) (⟨a', b'⟩ | w')
  · by_cases h : b = b'
    · simp [blockMatrix, heisenbergImage, Matrix.sum_apply, h]
    · simp [blockMatrix, heisenbergImage, Matrix.sum_apply, Matrix.blockDiagonal_apply_ne _ _ _ h]
  · simp [blockMatrix, Matrix.sum_apply]
  · simp [blockMatrix, Matrix.sum_apply]
  · simp [blockMatrix, translationImage, Matrix.sum_apply]

omit [DecidableEq n] [Fintype Q] [DecidableEq Q] in
theorem regularMatrix_eq_submatrix (y : MonoidAlgebra k (Q × HeisenbergGroup n)) :
    regularMatrix (Matrix.of fun (_ : Unit) (_ : Unit) => y) =
      (regularMatrix (heisenbergRegularMatrix y)).submatrix (fun x => (x.2.2, x.2.1))
        (fun x => (x.2.2, x.2.1)) := by
  ext ⟨_, q, c⟩ ⟨_, q', c'⟩
  simp [regularMatrix, heisenbergRegularMatrix, coeff_component]

omit [DecidableEq Q] in
theorem rank_regularMatrix_heisenberg (h2 : (2 : k) ≠ 0)
    (y : MonoidAlgebra k (Q × HeisenbergGroup n)) :
    (regularMatrix (Matrix.of fun (_ : Unit) (_ : Unit) => y)).rank =
      Fintype.card (n → ZMod 2) * (regularMatrix (heisenbergImage y)).rank +
        (regularMatrix (translationImage y)).rank := by
  let e : Unit × (Q × HeisenbergGroup n) ≃ HeisenbergGroup n × Q :=
    { toFun := fun x => (x.2.2, x.2.1)
      invFun := fun x => ((), (x.2, x.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hZX : ((decompositionInverse k n).map (algebraMap k (MonoidAlgebra k Q)) *
      (decompositionMatrix k n).map (algebraMap k (MonoidAlgebra k Q)) :
        Matrix (HeisenbergGroup n) (HeisenbergGroup n) (MonoidAlgebra k Q)) = 1 := by
    rw [← Matrix.map_mul, decompositionInverse_mul h2,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have key : (decompositionMatrix k n).map (algebraMap k (MonoidAlgebra k Q)) *
      heisenbergRegularMatrix y *
        (decompositionInverse k n).map (algebraMap k (MonoidAlgebra k Q)) =
      Matrix.fromBlocks (Matrix.blockDiagonal fun _ : n → ZMod 2 => heisenbergImage y) 0 0
        (translationImage y) := by
    rw [heisenbergRegularMatrix_eq_sum, Matrix.mul_sum, Matrix.sum_mul, ← sum_smul_blockMatrix y]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_mul_smul_map_mul, decompositionMatrix_mul_mul_inverse h2]
  rw [regularMatrix_eq_submatrix,
    show (regularMatrix (heisenbergRegularMatrix y)).submatrix
      (fun x : Unit × (Q × HeisenbergGroup n) => (x.2.2, x.2.1)) (fun x => (x.2.2, x.2.1)) =
      (regularMatrix (heisenbergRegularMatrix y)).submatrix e e from rfl,
    Matrix.rank_submatrix, ← rank_regularMatrix_mul_mul _ _ hZX, key,
    rank_regularMatrix_fromBlocks_zero_zero, rank_regularMatrix_blockDiagonal]

omit [DecidableEq n] [Fintype Q] in
theorem component_single (q : Q) (c c' : HeisenbergGroup n) (r : k) :
    component (single (q, c') r) c = if c' = c then single q r else 0 := by
  apply MonoidAlgebra.coeff_injective
  ext q'
  rw [coeff_component, coeff_single, Finsupp.single_apply]
  by_cases h : c' = c
  · subst h
    rw [ite_eq_left rfl, coeff_single, Finsupp.single_apply]
    by_cases hq : q = q'
    · simp [hq]
    · simp [hq]
  · rw [ite_eq_right h, coeff_zero, Finsupp.zero_apply, ite_eq_right]
    intro h'
    exact h (Prod.mk.inj h').2

omit [DecidableEq n] [Fintype Q] in
theorem component_sum {ι : Type*} (s : Finset ι) (g : ι → Q × HeisenbergGroup n)
    (c : HeisenbergGroup n) :
    component (∑ i ∈ s, single (g i) (1 : k)) c =
      ∑ i ∈ s, if (g i).2 = c then single (g i).1 (1 : k) else 0 := by
  rw [show component (∑ i ∈ s, single (g i) (1 : k)) c = comapDomainAddMonoidHom
    (fun q : Q => (q, c)) (fun _ _ h => (Prod.mk.inj h).1) (∑ i ∈ s, single (g i) (1 : k))
    from rfl, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact component_single (g i).1 c (g i).2 1

omit [Fintype Q] in
theorem sum_component_smul {ι α β : Type*} (s : Finset ι) (g : ι → Q × HeisenbergGroup n)
    (M : HeisenbergGroup n → Matrix α β k) :
    ∑ c, component (∑ i ∈ s, single (g i) (1 : k)) c •
        (M c).map (algebraMap k (MonoidAlgebra k Q)) =
      ∑ i ∈ s, single (g i).1 (1 : k) • (M (g i).2).map (algebraMap k (MonoidAlgebra k Q)) := by
  simp only [component_sum, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

omit [Fintype Q] in
theorem heisenbergImage_sum {ι : Type*} (s : Finset ι) (g : ι → Q × HeisenbergGroup n) :
    heisenbergImage (∑ i ∈ s, single (g i) (1 : k)) =
      ∑ i ∈ s, single (g i).1 (1 : k) •
        (heisenbergRepresentation k (g i).2).map (algebraMap k (MonoidAlgebra k Q)) :=
  sum_component_smul s g _

omit [Fintype Q] in
theorem translationImage_sum {ι : Type*} (s : Finset ι) (g : ι → Q × HeisenbergGroup n) :
    translationImage (∑ i ∈ s, single (g i) (1 : k)) =
      ∑ i ∈ s, single (g i).1 (1 : k) •
        (translationMatrix (k := k) (g i).2.x (g i).2.z).map (algebraMap k (MonoidAlgebra k Q)) :=
  sum_component_smul s g _

end GroupAlgebra

end

end B0080
