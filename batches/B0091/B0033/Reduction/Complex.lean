module

public import B0033.Reduction.FiniteRank
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Mathlib.RingTheory.Localization.Cardinality

@[expose] public section

namespace B0033

open Matrix Cardinal

noncomputable section

universe u

theorem exists_rank_factor {k : Type u} [Field k] {n : ℕ} (A : Matrix (Fin n) (Fin n) k) :
    ∃ (U : Matrix (Fin n) (Fin A.rank) k) (V : Matrix (Fin A.rank) (Fin n) k), A = U * V := by
  classical
  have hC : Module.finrank k (LinearMap.range A.mulVecLin) = A.rank := rfl
  let b : Module.Basis (Fin A.rank) k (LinearMap.range A.mulVecLin) :=
    Module.finBasisOfFinrankEq k _ hC
  let col : Fin n → LinearMap.range A.mulVecLin := fun j =>
    ⟨A *ᵥ Pi.single j 1, LinearMap.mem_range_self _ _⟩
  refine ⟨Matrix.of fun i l => (b l : Fin n → k) i, Matrix.of fun l j => b.repr (col j) l, ?_⟩
  ext i j
  have h := congrArg (fun v : LinearMap.range A.mulVecLin => (v : Fin n → k) i) (b.sum_repr (col j))
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  have hc : ((col j : LinearMap.range A.mulVecLin) : Fin n → k) i = A i j := by
    simp [col]
  rw [← hc, ← h]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem exists_injective_ringHom_complex (K : Type u) [Field K] [CharZero K] [Countable K] :
    ∃ σ : K →+* ℂ, Function.Injective σ := by
  let P := MvPolynomial ℂ K
  let Q := FractionRing P
  let Ω := AlgebraicClosure Q
  have hK : #K ≤ ℵ₀ := mk_le_aleph0
  have hP : #P = 𝔠 := by
    show #(MvPolynomial ℂ K) = 𝔠
    rw [MvPolynomial.cardinalMk_eq_max_lift, mk_complex, lift_continuum, lift_uzero,
      sup_eq_right.mpr (hK.trans aleph0_le_continuum), sup_eq_left.mpr aleph0_le_continuum]
  have hQ : #Q = 𝔠 := by
    show #(FractionRing P) = 𝔠
    rw [mk_fractionRing, hP]
  have hΩ : #Ω = 𝔠 := by
    apply le_antisymm
    · calc #Ω ≤ max #Q ℵ₀ := Algebra.IsAlgebraic.cardinalMk_le_max Q Ω
        _ = 𝔠 := by rw [hQ, max_eq_left aleph0_le_continuum]
    · rw [← hQ]
      exact mk_le_of_injective (algebraMap Q Ω).injective
  have hc : ℵ₀ < #Ω := by
    rw [hΩ]
    exact aleph0_lt_continuum
  have hiso : Nonempty (Ω ≃ ℂ) := by
    rw [← lift_mk_eq', hΩ, mk_complex, lift_continuum, lift_continuum]
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero hc hiso
  exact ⟨(e : Ω →+* ℂ).comp ((algebraMap Q Ω).comp ((algebraMap P Q).comp MvPolynomial.C)),
    RingHom.injective _⟩

theorem exists_complex_model {k : Type u} [Field k] [CharZero k] {n N r : ℕ}
    (f : ℕ → Matrix (Fin n) (Fin n) k) (h1 : f 1 = 0) (hN : IsUnit (f N))
    (hdef : ∀ a b, a ≤ N → b ≤ N → (f (a + b) - f a - f b).rank ≤ r) :
    ∃ f' : ℕ → Matrix (Fin n) (Fin n) ℂ, f' 1 = 0 ∧ IsUnit (f' N) ∧
      ∀ a b, a ≤ N → b ≤ N → (f' (a + b) - f' a - f' b).rank ≤ r := by
  classical
  let D : ℕ × ℕ → Matrix (Fin n) (Fin n) k := fun p => f (p.1 + p.2) - f p.1 - f p.2
  choose U V hUV using fun p : ℕ × ℕ => exists_rank_factor (D p)
  let S : Set k := (⋃ a : ℕ, Set.range (fun q : Fin n × Fin n => f a q.1 q.2)) ∪
    ((⋃ p : ℕ × ℕ, Set.range (fun q : Fin n × Fin (D p).rank => U p q.1 q.2)) ∪
      (⋃ p : ℕ × ℕ, Set.range (fun q : Fin (D p).rank × Fin n => V p q.1 q.2)))
  have hS : S.Countable :=
    (Set.countable_iUnion fun _ => Set.countable_range _).union
      ((Set.countable_iUnion fun _ => Set.countable_range _).union
        (Set.countable_iUnion fun _ => Set.countable_range _))
  let K := Subfield.closure S
  have hKc : Countable K := by
    have h2 : #S ≤ ℵ₀ := mk_le_aleph0_iff.mpr hS.to_subtype
    exact mk_le_aleph0_iff.mp ((Subfield.cardinalMk_closure_le_max S).trans (max_le h2 le_rfl))
  obtain ⟨σ, hσ⟩ := exists_injective_ringHom_complex K
  have mf : ∀ a i j, f a i j ∈ K := fun a i j =>
    Subfield.subset_closure (Or.inl (Set.mem_iUnion.mpr ⟨a, ⟨(i, j), rfl⟩⟩))
  have mU : ∀ p i l, U p i l ∈ K := fun p i l =>
    Subfield.subset_closure (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨p, ⟨(i, l), rfl⟩⟩)))
  have mV : ∀ p l j, V p l j ∈ K := fun p l j =>
    Subfield.subset_closure (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨p, ⟨(l, j), rfl⟩⟩)))
  let fK : ℕ → Matrix (Fin n) (Fin n) K := fun a => Matrix.of fun i j => ⟨f a i j, mf a i j⟩
  let UK : ∀ p, Matrix (Fin n) (Fin (D p).rank) K := fun p =>
    Matrix.of fun i l => ⟨U p i l, mU p i l⟩
  let VK : ∀ p, Matrix (Fin (D p).rank) (Fin n) K := fun p =>
    Matrix.of fun l j => ⟨V p l j, mV p l j⟩
  have hfK : ∀ a, (fK a).map K.subtype = f a := fun a => by
    ext i j
    rfl
  have hUK : ∀ p, (UK p).map K.subtype = U p := fun p => by
    ext i j
    rfl
  have hVK : ∀ p, (VK p).map K.subtype = V p := fun p => by
    ext i j
    rfl
  have hinj : ∀ {m l : Type} {A B : Matrix m l K}, A.map K.subtype = B.map K.subtype → A = B :=
    fun h => Matrix.map_injective Subtype.val_injective h
  have hDK : ∀ p : ℕ × ℕ, fK (p.1 + p.2) - fK p.1 - fK p.2 = UK p * VK p := by
    intro p
    apply hinj
    rw [Matrix.map_sub _ (map_sub K.subtype), Matrix.map_sub _ (map_sub K.subtype), Matrix.map_mul,
      hfK, hfK, hfK, hUK, hVK]
    exact hUV p
  have hf1 : fK 1 = 0 := by
    apply hinj
    rw [hfK, h1, Matrix.map_zero _ (map_zero K.subtype)]
  refine ⟨fun a => (fK a).map σ, ?_, ?_, ?_⟩
  · show (fK 1).map σ = 0
    rw [hf1, Matrix.map_zero _ (map_zero σ)]
  · show IsUnit ((fK N).map σ)
    have hd0 : (f N).det ≠ 0 := ((isUnit_iff_isUnit_det _).mp hN).ne_zero
    have hdK : (fK N).det ≠ 0 := by
      intro h0
      apply hd0
      rw [← hfK N, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
    have hdC : ((fK N).map σ).det ≠ 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact fun h0 => hdK (hσ (h0.trans (map_zero σ).symm))
    exact (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdC)
  · intro a b ha hb
    show ((fK (a + b)).map σ - (fK a).map σ - (fK b).map σ).rank ≤ r
    rw [← Matrix.map_sub _ (map_sub σ), ← Matrix.map_sub _ (map_sub σ)]
    have e := hDK (a, b)
    simp only at e
    rw [e, Matrix.map_mul]
    exact ((rank_mul_le_left _ _).trans (rank_le_width _)).trans (hdef a b ha hb)

end

end B0033
