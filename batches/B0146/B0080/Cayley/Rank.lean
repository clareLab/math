module

public import B0080.Cayley.GeneratingSet
public import B0080.GroupRing.Nilpotent
public import B0080.Heisenberg.Decomposition

@[expose] public section

namespace B0080

open MonoidAlgebra

open scoped Matrix

noncomputable section

theorem sum_ite_and_eq {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M]
    (P : α → Prop) [DecidablePred P] (a : α) (f : α → M) :
    (∑ x, if P x ∧ x = a then f x else 0) = if P a then f a else 0 := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem sum_ite_eq_and {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M]
    (P : α → Prop) [DecidablePred P] (a : α) (f : α → M) :
    (∑ x, if x = a ∧ P x then f x else 0) = if P a then f a else 0 := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

section Schur

variable {k Q : Type*} [Field k] [Group Q] {I J E₀ : Type*} [Fintype I] [Fintype J]
  [Fintype E₀] [DecidableEq I] [DecidableEq J] [DecidableEq E₀]

omit [Fintype J] in
theorem entryMatrix_eq_diagonal_mul (i₀ : E₀ → I) (j₀ : E₀ → J) (τ : Q) (q : E₀ → Q) :
    entryMatrix (entryRow i₀) (entryCol j₀)
        (fun e => single (entryLabel τ q e) (negOnePow k (entrySign e))) =
      (Matrix.diagonal fun _ : I ⊕ E₀ => single τ (1 : k)) *
        Matrix.fromBlocks 0 (Matrix.of fun i e => if i₀ e = i then (1 : MonoidAlgebra k Q) else 0)
          (Matrix.of fun e j => if j₀ e = j then -single (q e) (1 : k) else 0) 1 := by
  refine Matrix.ext fun x y => ?_
  rcases x with i | e <;> rcases y with j | e' <;>
    simp [Matrix.diagonal_mul, entryMatrix, Matrix.sum_apply, Matrix.single_apply,
      Fintype.sum_sum_type, entryRow, entryCol, entrySign, entryLabel, Matrix.one_apply,
      single_mul_single, sum_ite_and_eq, sum_ite_eq_and, single_neg, mul_ite]
  split_ifs <;> simp_all

theorem rank_regularMatrix_entryMatrix [Fintype Q] (i₀ : E₀ → I) (j₀ : E₀ → J) (τ : Q)
    (q : E₀ → Q) :
    (regularMatrix (entryMatrix (entryRow i₀) (entryCol j₀)
        (fun e => single (entryLabel τ q e) (negOnePow k (entrySign e))))).rank =
      (regularMatrix (entryMatrix i₀ j₀ fun e => single (q e) (1 : k))).rank +
        Fintype.card E₀ * Fintype.card Q := by
  have h : entryMatrix i₀ j₀ (fun e => single (q e) (1 : k)) +
      (Matrix.of fun i e => if i₀ e = i then (1 : MonoidAlgebra k Q) else 0) *
        (Matrix.of fun e j => if j₀ e = j then -single (q e) (1 : k) else 0) = 0 := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.add_apply, Matrix.mul_apply, entryMatrix, Matrix.sum_apply,
      ← Finset.sum_add_distrib, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun e _ => ?_
    simp only [Matrix.single_apply, Matrix.of_apply]
    by_cases h1 : i₀ e = i <;> by_cases h2 : j₀ e = j <;> simp [h1, h2]
  rw [entryMatrix_eq_diagonal_mul, rank_regularMatrix_diagonal_mul,
    rank_regularMatrix_schur _ _ _ h]

end Schur

section Heisenberg

variable {k Q : Type*} [Field k] [Group Q] {n : Type*} [Fintype n] [DecidableEq n]

theorem sum_heisenbergRepresentation_phase (u v : n → ZMod 2) :
    ∑ ε : ZMod 2, heisenbergRepresentation k (⟨ε, u, v⟩ : HeisenbergGroup n) = 0 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from by decide,
    Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  ext a b
  simp only [Matrix.add_apply, heisenbergRepresentation_apply, Matrix.zero_apply]
  split_ifs <;> simp [negOnePow_add]

theorem sum_heisenbergRepresentation_phase_prod (u : n → ZMod 2) :
    ∑ w : ZMod 2 × (n → ZMod 2),
      heisenbergRepresentation k (⟨w.1, u, w.2⟩ : HeisenbergGroup n) = 0 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_eq_zero fun v _ => sum_heisenbergRepresentation_phase u v

theorem sum_smul_map_algebraMap {ι α β : Type*} (s : Finset ι) (r : MonoidAlgebra k Q)
    (A : ι → Matrix α β k) :
    ∑ i ∈ s, r • (A i).map (algebraMap k (MonoidAlgebra k Q)) =
      r • (∑ i ∈ s, A i).map (algebraMap k (MonoidAlgebra k Q)) := by
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_sum,
    Finset.mul_sum]

theorem single_smul_map_single {α β : Type*} [DecidableEq α] [DecidableEq β] (g : Q) (c : k)
    (a : α) (b : β) :
    single g (1 : k) • ((c • Matrix.single a b (1 : k)).map (algebraMap k (MonoidAlgebra k Q))) =
      Matrix.single a b (single g c) := by
  refine Matrix.ext fun x y => ?_
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.single_apply, smul_eq_mul]
  split_ifs <;> simp [coe_algebraMap, single_mul_single]

end Heisenberg

section Generators

variable {G : Type*} [Group G] {r : ℕ} {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
  [DecidableEq J] (ι : FreeGroup (Fin (r + 1)) →* G)
  (D : MonomialDecomposition (FreeGroup (Fin (r + 1))) I J) (Λ : Finset G) (p : ℕ) [Fact p.Prime]
  {Q : Type*} [Group Q] [Fintype Q] [DecidableEq Q] (f : G →* Q)

omit [Fintype I] [Fintype J] in
theorem coordinateVector_injective : Function.Injective (coordinateVector D) := by
  intro x y h
  by_contra hne
  have h' := congrFun h (some x)
  rw [coordinateVector, coordinateVector, Pi.single_eq_same,
    Pi.single_eq_of_ne (by simpa using hne)] at h'
  exact absurd h' (by decide)

def entryCoefficient (e : MatrixEntry D) : MonoidAlgebra (ZMod p) Q :=
  single (f (ι (generatorLabel D e))) (negOnePow (ZMod p) (entrySign e))

theorem two_ne_zero_of_ne (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')

omit [Fintype Q] [DecidableEq Q] in
theorem sum_generators_heisenberg :
    ∑ x : ↥Λ × ZMod 2, single (f x.1) (1 : ZMod p) •
      (heisenbergRepresentation (ZMod p)
        (⟨x.2, 0, 0⟩ : HeisenbergGroup (Coordinate I J D.index))).map
        (algebraMap (ZMod p) (MonoidAlgebra (ZMod p) Q)) = 0 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun l _ => ?_
  dsimp only
  rw [sum_smul_map_algebraMap, sum_heisenbergRepresentation_phase, Matrix.map_zero _ (map_zero _),
    smul_zero]

omit [Fintype Q] [DecidableEq Q] in
theorem sum_paddings_heisenberg :
    ∑ x : PaddingIndex D p × Bool × ZMod 2 × (Coordinate I J D.index → ZMod 2),
      single (f (ι (paddingLabel D p x.1 x.2.1))) (1 : ZMod p) •
        (heisenbergRepresentation (ZMod p)
          (⟨x.2.2.1, paddingVector D p x.1, x.2.2.2⟩ :
            HeisenbergGroup (Coordinate I J D.index))).map
            (algebraMap (ZMod p) (MonoidAlgebra (ZMod p) Q)) = 0 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun σ _ => ?_
  dsimp only
  rw [sum_smul_map_algebraMap, sum_heisenbergRepresentation_phase_prod,
    Matrix.map_zero _ (map_zero _), smul_zero]

omit [Fintype Q] [DecidableEq Q] in
theorem sum_entries_heisenberg (hp : p ≠ 2) :
    ∑ x : MatrixEntry D × (Coordinate I J D.index → ZMod 2),
      single (f (entryGenerator ι D x).1) (1 : ZMod p) •
        (heisenbergRepresentation (ZMod p) (entryGenerator ι D x).2).map
          (algebraMap (ZMod p) (MonoidAlgebra (ZMod p) Q)) =
      (Fintype.card (Coordinate I J D.index → ZMod 2) : ZMod p) •
        entryMatrix (rowVector D) (colVector D) (entryCoefficient ι D p f) := by
  rw [Fintype.sum_prod_type, entryMatrix, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [entryGenerator, entryVector]
  rw [sum_smul_map_algebraMap, sum_heisenbergRepresentation (two_ne_zero_of_ne p hp),
    single_smul_map_single]
  simp only [Matrix.smul_single, entryCoefficient, MonoidAlgebra.smul_single, smul_eq_mul,
    mul_comm]

omit [Fintype Q] [DecidableEq Q] in
theorem sum_inverses_heisenberg (hp : p ≠ 2) :
    ∑ x : MatrixEntry D × (Coordinate I J D.index → ZMod 2),
      single (f (entryGenerator ι D x)⁻¹.1) (1 : ZMod p) •
        (heisenbergRepresentation (ZMod p) (entryGenerator ι D x)⁻¹.2).map
          (algebraMap (ZMod p) (MonoidAlgebra (ZMod p) Q)) =
      (Fintype.card (Coordinate I J D.index → ZMod 2) : ZMod p) •
        entryMatrix (colVector D) (rowVector D)
          (fun e => (entryCoefficient ι D p f e).mapDomain (·⁻¹)) := by
  rw [Fintype.sum_prod_type, entryMatrix, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [entryGenerator, entryVector, Prod.fst_inv, Prod.snd_inv, heisenbergRepresentation_inv,
    map_inv]
  rw [sum_smul_map_algebraMap, ← Matrix.transpose_sum,
    sum_heisenbergRepresentation (two_ne_zero_of_ne p hp), Matrix.transpose_smul,
    Matrix.transpose_single, single_smul_map_single]
  simp only [Matrix.smul_single, entryCoefficient, mapDomain_single, MonoidAlgebra.smul_single,
    smul_eq_mul, mul_comm]

omit [Fintype Q] in
theorem heisenbergImage_cayley (hp : p ≠ 2) :
    heisenbergImage (∑ i, single (f (cayleyGenerator ι D Λ p i).1, (cayleyGenerator ι D Λ p i).2)
      (1 : ZMod p)) =
      (Fintype.card (Coordinate I J D.index → ZMod 2) : ZMod p) •
        (entryMatrix (rowVector D) (colVector D) (entryCoefficient ι D p f) +
        entryMatrix (colVector D) (rowVector D)
          (fun e => (entryCoefficient ι D p f e).mapDomain (·⁻¹))) := by
  rw [heisenbergImage_sum, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [cayleyGenerator]
  rw [sum_generators_heisenberg, sum_entries_heisenberg ι D p f hp,
    sum_inverses_heisenberg ι D p f hp,
    sum_paddings_heisenberg, zero_add, add_zero, smul_add]

def translationSum (u : Coordinate I J D.index → ZMod 2) :
    Matrix ((Coordinate I J D.index → ZMod 2) × (Coordinate I J D.index → ZMod 2))
      ((Coordinate I J D.index → ZMod 2) × (Coordinate I J D.index → ZMod 2)) (ZMod p) :=
  ∑ v, translationMatrix u v

theorem nsmul_eq_zero_of_cast {α : Type*} [AddCommGroup α] [Module (ZMod p) α] (m : ℕ)
    (hm : (m : ZMod p) = 0) (X : α) : m • X = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), hm, zero_smul]

theorem sum_translationMatrix_cayley (hp : p % 2 = 1) :
    ∑ i, translationMatrix (k := ZMod p) (cayleyGenerator ι D Λ p i).2.x
      (cayleyGenerator ι D Λ p i).2.z = ((2 * Λ.card : ℕ) : ZMod p) • 1 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [cayleyGenerator, entryGenerator, Prod.snd_inv, HeisenbergGroup.inv_x,
    HeisenbergGroup.inv_z, translationMatrix_zero]
  have hA : ∑ _x : ↥Λ × ZMod 2, (1 : Matrix ((Coordinate I J D.index → ZMod 2) ×
      (Coordinate I J D.index → ZMod 2)) ((Coordinate I J D.index → ZMod 2) ×
        (Coordinate I J D.index → ZMod 2)) (ZMod p)) = (Λ.card * 2) • 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_coe, ZMod.card]
  have hB : ∑ x : MatrixEntry D × (Coordinate I J D.index → ZMod 2),
      translationMatrix (k := ZMod p) (entryVector D x.1) x.2 =
        ∑ e, translationSum D p (entryVector D e) :=
    Fintype.sum_prod_type _
  have hC : ∑ x : PaddingIndex D p × Bool × ZMod 2 × (Coordinate I J D.index → ZMod 2),
      translationMatrix (k := ZMod p) (paddingVector D p x.1) x.2.2.2 =
        ∑ e, ((p - 1) / 2 * 4) • translationSum D p (entryVector D e) +
          ∑ u : {u : Coordinate I J D.index → ZMod 2 // u ≠ 0},
            (p * 4) • translationSum D p u := by
    have h4 : ∀ x : PaddingIndex D p,
        ∑ y : Bool × ZMod 2 × (Coordinate I J D.index → ZMod 2),
          translationMatrix (k := ZMod p) (paddingVector D p x) y.2.2 =
          4 • translationSum D p (paddingVector D p x) := by
      intro x
      rw [Fintype.sum_prod_type]
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.sum_prod_type]
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_smul]
      rfl
    rw [Fintype.sum_prod_type]
    simp only [h4]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [paddingVector, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_smul]
  rw [hA, hB, hC]
  have hm : ((2 + (p - 1) / 2 * 4 : ℕ) : ZMod p) = 0 := by
    rw [show 2 + (p - 1) / 2 * 4 = 2 * p by omega, Nat.cast_mul, ZMod.natCast_self, mul_zero]
  have hp4 : ((p * 4 : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have e1 : ∑ e, translationSum D p (entryVector D e) + (∑ e, translationSum D p (entryVector D e) +
      ∑ e, ((p - 1) / 2 * 4) • translationSum D p (entryVector D e)) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [← nsmul_eq_zero_of_cast p _ hm (translationSum D p (entryVector D e)), add_smul, two_smul]
    abel
  have e2 : ∑ u : {u : Coordinate I J D.index → ZMod 2 // u ≠ 0},
      (p * 4) • translationSum D p u = 0 :=
    Finset.sum_eq_zero fun u _ => nsmul_eq_zero_of_cast p _ hp4 _
  rw [e2, add_zero, e1, add_zero, ← Nat.cast_smul_eq_nsmul (ZMod p), mul_comm]

theorem exists_translationImage_mul_eq_one (hp : p % 2 = 1) (hQ : IsPGroup p Q)
    (hΛ : ((2 * Λ.card : ℕ) : ZMod p) ≠ 0) :
    ∃ X, translationImage (∑ i, single (f (cayleyGenerator ι D Λ p i).1,
      (cayleyGenerator ι D Λ p i).2) (1 : ZMod p)) * X = 1 := by
  set c : ZMod p := ((2 * Λ.card : ℕ) : ZMod p)
  set T := translationImage (∑ i, single (f (cayleyGenerator ι D Λ p i).1,
    (cayleyGenerator ι D Λ p i).2) (1 : ZMod p))
  have hT : T = ∑ i, single (f (cayleyGenerator ι D Λ p i).1) (1 : ZMod p) •
      (translationMatrix (k := ZMod p) (cayleyGenerator ι D Λ p i).2.x
        (cayleyGenerator ι D Λ p i).2.z).map
        (algebraMap (ZMod p) (MonoidAlgebra (ZMod p) Q)) :=
    translationImage_sum _ _
  have hsum := sum_translationMatrix_cayley ι D Λ p hp
  have haug : ∀ a b, augmentation (ZMod p) Q ((c⁻¹ • T) a b) = if a = b then 1 else 0 := by
    intro a b
    have h1 := congrFun (congrFun hsum a) b
    rw [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h1
    rw [Matrix.smul_apply, hT, Matrix.sum_apply, Algebra.smul_def, map_mul, map_sum]
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, coe_algebraMap,
      Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply, augmentation_single,
      one_mul]
    rw [h1, ← mul_assoc, inv_mul_cancel₀ hΛ, one_mul]
  obtain ⟨e, he⟩ := exists_pow_eq_one_of_augmentation hQ (c⁻¹ • T) haug
  refine ⟨c⁻¹ • (c⁻¹ • T) ^ (p ^ e - 1), ?_⟩
  have hpe : p ^ e - 1 + 1 = p ^ e :=
    Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
  rw [Matrix.mul_smul, ← Matrix.smul_mul, ← pow_succ', hpe, he]

theorem normalizedAdjacencyRank_cayleyGeneratingSet (hι : Function.Injective ι) (hp : p ≠ 2)
    (hf : Function.Surjective f) (hQ : IsPGroup p Q) (hΛ : ((2 * Λ.card : ℕ) : ZMod p) ≠ 0) :
    normalizedAdjacencyRank (ZMod p)
        (f.prodMap (MonoidHom.id (HeisenbergGroup (Coordinate I J D.index)))).ker
        (cayleyGeneratingSet D Λ p hι) =
      1 / 2 + ((regularMatrix (entryMatrix D.row D.col
        fun e => single (f (ι (D.element e))) (1 : ZMod p))).rank / Fintype.card Q +
          Fintype.card D.index) / Fintype.card (Coordinate I J D.index → ZMod 2) := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp)
  have h2 := two_ne_zero_of_ne p hp
  have hsurj : Function.Surjective
      (f.prodMap (MonoidHom.id (HeisenbergGroup (Coordinate I J D.index)))) := by
    rintro ⟨q, c⟩
    obtain ⟨g, rfl⟩ := hf q
    exact ⟨(g, c), rfl⟩
  have hsum : ∑ s ∈ cayleyGeneratingSet D Λ p hι,
      single ((f.prodMap (MonoidHom.id (HeisenbergGroup (Coordinate I J D.index)))) s)
        (1 : ZMod p) =
        ∑ i, single (f (cayleyGenerator ι D Λ p i).1, (cayleyGenerator ι D Λ p i).2)
          (1 : ZMod p) := by
    rw [cayleyGeneratingSet, Finset.sum_map]
    rfl
  have hcoef : entryCoefficient ι D p f = fun e => single (entryLabel (f (ι (FreeGroup.of 0 ^
      labelExponent D))) (fun e => f (ι (D.element e))) e) (negOnePow (ZMod p) (entrySign e)) := by
    funext e
    rw [entryCoefficient, generatorLabel, ← MonoidHom.comp_apply f ι, map_entryLabel]
    rfl
  obtain ⟨X, hX⟩ := exists_translationImage_mul_eq_one ι D Λ p f hodd hQ hΛ
  rw [normalizedAdjacencyRank_ker _ hsurj, hsum, rank_regularMatrix_heisenberg h2,
    heisenbergImage_cayley ι D Λ p f hp, rank_regularMatrix_smul (natCast_card_ne_zero h2),
    rowVector, colVector, rank_regularMatrix_entryMatrix_add_adjoint _
      (coordinateVector_injective D), hcoef, rank_regularMatrix_entryMatrix,
    rank_regularMatrix_of_mul_eq_one hX, Fintype.card_prod, Fintype.card_prod,
    HeisenbergGroup.card_eq]
  have hQ0 : (0 : ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  have hd0 : (0 : ℝ) < Fintype.card (Coordinate I J D.index → ZMod 2) :=
    Nat.cast_pos.mpr Fintype.card_pos
  push_cast
  field_simp
  ring

end Generators

end

end B0080
