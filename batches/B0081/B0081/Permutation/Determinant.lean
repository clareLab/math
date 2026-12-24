module

public import B0081.Permutation.Matrix
public import B0081.Burnside.Ideal
public import B0081.Burnside.Trace
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public noncomputable section

namespace B0081

universe u

open Matrix MulAction

variable {G : Type u} [Group G] {X Y : Type*} [MulAction G X] [MulAction G Y]

def orbitMatrix {R : Type*} (c : Quotient (orbitRel G (Y × X)) → R) : Matrix Y X R :=
  fun y x ↦ c ⟦(y, x)⟧

theorem isEquivariantMatrix_orbitMatrix {R : Type*} [CommRing R]
    (c : Quotient (orbitRel G (Y × X)) → R) : IsEquivariantMatrix G (orbitMatrix c) :=
  fun g _ _ ↦ congrArg c (Quotient.sound ⟨g, rfl⟩)

theorem exists_eq_orbitMatrix {R : Type*} [CommRing R] {M : Matrix Y X R}
    (hM : IsEquivariantMatrix G M) : ∃ c : Quotient (orbitRel G (Y × X)) → R, M = orbitMatrix c :=
  ⟨Quotient.lift (fun p ↦ M p.1 p.2) (by
    rintro ⟨y, x⟩ ⟨y', x'⟩ ⟨g, hg⟩
    rw [← hg]
    exact hM g y' x'), Matrix.ext fun _ _ ↦ rfl⟩

variable (G X Y) in
def HasNonsingularIntertwiner [Fintype Y] [DecidableEq Y] : Prop :=
  ∃ (f : Matrix Y X ℤ) (e : X ≃ Y), IsEquivariantMatrix G f ∧ (f.submatrix id e.symm).det ≠ 0

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

omit [DecidableEq X] in
theorem isUnit_det_of_mul_eq_one {R : Type*} [CommRing R] {M : Matrix Y X R} {N : Matrix X Y R}
    (h : M * N = 1) (e : X ≃ Y) : IsUnit (M.submatrix id e.symm).det :=
  Matrix.isUnit_det_of_right_inverse (B := N.submatrix e.symm id) (by
    rw [Matrix.submatrix_mul_equiv, h, Matrix.submatrix_id_id])

theorem exists_orbitMatrix_det_not_dvd
    (h : ∀ (p : ℕ) [Fact p.Prime], IsomorphicPermutationModules (PadicInt p) G X Y) (e : X ≃ Y)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∃ c : Quotient (orbitRel G (Y × X)) → ℤ,
      ∀ p ∈ P, ¬ (p : ℤ) ∣ ((orbitMatrix c).submatrix id e.symm).det := by
  classical
  have hloc : ∀ p : ℕ, p.Prime → ∃ c : Quotient (orbitRel G (Y × X)) → ZMod p,
      ((orbitMatrix c).submatrix id e.symm).det ≠ 0 := by
    intro p hp
    have := Fact.mk hp
    obtain ⟨M, N, hM, -, h₁, -⟩ := exists_matrix_of_isomorphicPermutationModules (h p)
    obtain ⟨c, rfl⟩ := exists_eq_orbitMatrix hM
    refine ⟨fun ω ↦ PadicInt.toZMod (c ω), ?_⟩
    have := ((isUnit_det_of_mul_eq_one h₁ e).map PadicInt.toZMod).ne_zero
    rw [RingHom.map_det] at this
    exact this
  choose c hc using hloc
  have hcrt : ∀ ω, ∃ n : ℕ, ∀ p (hp : p ∈ P), (n : ZMod p) = c p (hP p hp) ω := by
    intro ω
    let a : ℕ → ℕ := fun p ↦ if hp : p ∈ P then (c p (hP p hp) ω).val else 0
    obtain ⟨n, hn⟩ := Nat.chineseRemainderOfFinset a id P (fun p hp ↦ (hP p hp).ne_zero)
      (fun p hp q hq hpq ↦ (Nat.coprime_primes (hP p hp) (hP q hq)).mpr hpq)
    refine ⟨n, fun p hp ↦ ?_⟩
    have := Fact.mk (hP p hp)
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr (hn p hp)]
    simp [a, hp]
  choose k hk using hcrt
  refine ⟨fun ω ↦ (k ω : ℤ), fun p hp hdvd ↦ ?_⟩
  have := Fact.mk (hP p hp)
  apply hc p (hP p hp)
  have hmap : (Int.castRingHom (ZMod p)).mapMatrix
      ((orbitMatrix fun ω ↦ (k ω : ℤ)).submatrix id e.symm) =
        (orbitMatrix (c p (hP p hp))).submatrix id e.symm := by
    ext y y'
    simp [orbitMatrix, hk _ p hp]
  rw [← hmap, ← RingHom.map_det, eq_intCast]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd

theorem hasNonsingularIntertwiner_of_rat (h : IsomorphicPermutationModules ℚ G X Y) :
    HasNonsingularIntertwiner G X Y := by
  classical
  let e := Fintype.equivOfCardEq (card_eq_of_isomorphicPermutationModules h)
  obtain ⟨M, N, hM, -, h₁, -⟩ := exists_matrix_of_isomorphicPermutationModules h
  obtain ⟨c, rfl⟩ := exists_eq_orbitMatrix hM
  have : Fintype (Quotient (orbitRel G (Y × X))) := Fintype.ofFinite _
  obtain ⟨⟨b, hb⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors ℤ) (Finset.univ.image c)
  have hint' : ∀ ω, ∃ z : ℤ, (z : ℚ) = (b : ℚ) * c ω := fun ω ↦ by
    obtain ⟨z, hz⟩ := hint (c ω) (Finset.mem_image_of_mem c (Finset.mem_univ ω))
    exact ⟨z, by simpa [Submonoid.smul_def, zsmul_eq_mul] using hz⟩
  choose z hz using hint'
  have hb0 : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hb)
  refine ⟨orbitMatrix z, e, isEquivariantMatrix_orbitMatrix z, fun h0 ↦ ?_⟩
  have hmap : (Int.castRingHom ℚ).mapMatrix ((orbitMatrix z).submatrix id e.symm) =
      (b : ℚ) • (orbitMatrix c).submatrix id e.symm := by
    ext y y'
    simp [orbitMatrix, hz]
  have := congrArg (Int.castRingHom ℚ) h0
  rw [RingHom.map_det, hmap, Matrix.det_smul, map_zero] at this
  exact (mul_ne_zero (pow_ne_zero _ hb0) (isUnit_det_of_mul_eq_one h₁ e).ne_zero) this

theorem mul_mem_integralDifferences {S₁ T₁ S₂ T₂ : Type u} [MulAction G S₁] [MulAction G T₁]
    [MulAction G S₂] [MulAction G T₂] [Fintype S₁] [Fintype T₁] [Fintype S₂] [Fintype T₂]
    [DecidableEq S₁] [DecidableEq T₁] [DecidableEq S₂] [DecidableEq T₂]
    (h₁ : HasNonsingularIntertwiner G S₁ T₁)
    (h₂ : ∀ (p : ℕ) [Fact p.Prime], IsomorphicPermutationModules (PadicInt p) G S₂ T₂) :
    (burnsideClass G S₁ - burnsideClass G T₁) * (burnsideClass G S₂ - burnsideClass G T₂) ∈
      integralDifferences G := by
  obtain ⟨f, e₁, hf, ha⟩ := h₁
  obtain ⟨f', hf', hf'f, hff'⟩ := exists_equivariant_mul_eq_smul_one hf e₁ ha
  set a := (f.submatrix id e₁.symm).det
  let e₂ := Fintype.equivOfCardEq (card_eq_of_isomorphicPermutationModules (h₂ 2))
  obtain ⟨c, hc⟩ := exists_orbitMatrix_det_not_dvd h₂ e₂ (2 * a.natAbs).primeFactors
    (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)
  have hne : 2 * a.natAbs ≠ 0 := mul_ne_zero two_ne_zero (Int.natAbs_ne_zero.mpr ha)
  have hb : ((orbitMatrix c).submatrix id e₂.symm).det ≠ 0 := fun h0 ↦
    hc 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_right _ _, hne⟩)
      (by rw [h0]; exact dvd_zero _)
  obtain ⟨g', hg', hg'g, hgg'⟩ :=
    exists_equivariant_mul_eq_smul_one (isEquivariantMatrix_orbitMatrix c) e₂ hb
  have hcop : IsCoprime a ((orbitMatrix c).submatrix id e₂.symm).det := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    refine Nat.coprime_of_dvd fun p hp hpa hpb ↦ hc p
      (Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_right hpa 2, hne⟩) ?_
    exact Int.natCast_dvd.mpr hpb
  obtain ⟨u, v, huv⟩ := hcop
  have hiso := isomorphicPermutationModules_of_bezout hf hf' (isEquivariantMatrix_orbitMatrix c)
    hg' hf'f hff' hg'g hgg' huv
  have := sub_mem_integralDifferences G hiso
  rw [burnsideClass_sum, burnsideClass_sum, burnsideClass_prod, burnsideClass_prod,
    burnsideClass_prod, burnsideClass_prod] at this
  convert this using 1
  ring

end B0081
