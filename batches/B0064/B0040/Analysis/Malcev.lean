module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section

namespace B0040

theorem int_isJacobsonRing : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases h0 : P = ⊥
  · subst h0
    rw [eq_bot_iff]
    intro x hx
    rw [Ideal.mem_bot]
    by_contra hx0
    obtain ⟨l, hl1, hl2⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
    have hmax : (Ideal.span {(l : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hl2).irreducible
    rw [Ideal.jacobson, Ideal.mem_sInf] at hx
    have hmem := hx ⟨bot_le, hmax⟩
    rw [Ideal.mem_span_singleton] at hmem
    have h1 := Int.natAbs_dvd_natAbs.mpr hmem
    simp only [Int.natAbs_natCast] at h1
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hx0) h1
    omega
  · have : P.IsMaximal := IsPrime.to_maximal_ideal (hpi := hP) h0
    exact Ideal.jacobson_eq_self_of_isMaximal

theorem finite_of_field_fg_int (k : Type*) [Field k] [Module.Finite ℤ k] : Finite k := by
  have hint : Algebra.IsIntegral ℤ k := inferInstance
  have : (⊥ : Ideal k).IsMaximal := Ideal.bot_isMaximal
  have hmax : ((⊥ : Ideal k).comap (algebraMap ℤ k)).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap ℤ k)
      (fun x => Algebra.IsIntegral.isIntegral x) ⊥
  have hne : (⊥ : Ideal k).comap (algebraMap ℤ k) ≠ ⊥ := by
    intro h
    rw [h] at hmax
    have h2 : (Ideal.span {(2 : ℤ)}) ≠ ⊤ := by
      rw [Ne, Ideal.span_singleton_eq_top, Int.isUnit_iff]
      omega
    have := hmax.eq_of_le h2 bot_le
    have h2mem : (2 : ℤ) ∈ Ideal.span {(2 : ℤ)} := Ideal.mem_span_singleton_self 2
    rw [← this, Ideal.mem_bot] at h2mem
    norm_num at h2mem
  obtain ⟨N, hN, hN0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  rw [Ideal.mem_comap, Ideal.mem_bot, algebraMap_int_eq, eq_intCast] at hN
  set M := N.natAbs with hM
  have hMpos : 0 < M := Int.natAbs_pos.mpr hN0
  have hMk : (M : k) = 0 := by
    rcases Int.natAbs_eq N with h | h
    · rw [hM]
      have : ((N.natAbs : ℤ) : k) = 0 := by rw [← h]; exact hN
      rwa [Int.cast_natCast] at this
    · rw [hM]
      have : ((N.natAbs : ℤ) : k) = 0 := by
        rw [show (N.natAbs : ℤ) = -N by omega, Int.cast_neg, hN, neg_zero]
      rwa [Int.cast_natCast] at this
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := ℤ) (M := k)
  have hsurj : Function.Surjective
      (fun c : Fin n → Fin M => ∑ i, (((c i : ℕ) : ℤ)) • s i) := by
    intro x
    have hx : x ∈ Submodule.span ℤ (Set.range s) := by rw [hs]; exact Submodule.mem_top
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
    refine ⟨fun i => ⟨(c i % (M : ℤ)).toNat, ?_⟩, ?_⟩
    · have h1 := Int.emod_nonneg (c i) (by omega : (M : ℤ) ≠ 0)
      have h2 := Int.emod_lt_of_pos (c i) (by omega : (0 : ℤ) < M)
      omega
    · refine Finset.sum_congr rfl fun i _ => ?_
      have h1 := Int.emod_nonneg (c i) (by omega : (M : ℤ) ≠ 0)
      simp only
      rw [Int.toNat_of_nonneg h1, zsmul_eq_mul, zsmul_eq_mul]
      congr 1
      rw [Int.emod_def, Int.cast_sub, Int.cast_mul, Int.cast_natCast, hMk, zero_mul, sub_zero]
  exact Finite.of_surjective _ hsurj

theorem exists_max_finite {A : Type*} [CommRing A] [IsDomain A] [Algebra.FiniteType ℤ A]
    {a : A} (ha : a ≠ 0) : ∃ m : Ideal A, m.IsMaximal ∧ a ∉ m ∧ Finite (A ⧸ m) := by
  have := int_isJacobsonRing
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := ℤ)
  have hbot : (⊥ : Ideal A).jacobson = ⊥ :=
    (isJacobsonRing_iff_prime_eq.mp inferInstance) ⊥ Ideal.isPrime_bot
  have ha' : a ∉ (⊥ : Ideal A).jacobson := by
    rw [hbot, Ideal.mem_bot]
    exact ha
  rw [Ideal.jacobson, Ideal.mem_sInf] at ha'
  push Not at ha'
  obtain ⟨m, ⟨-, hm⟩, ham⟩ := ha'
  refine ⟨m, hm, ham, ?_⟩
  let _fld : Field (A ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite ℤ (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℤ (A ⧸ m)
  exact finite_of_field_fg_int (A ⧸ m)

theorem matrix_finite (d : ℕ) (R : Type*) [Finite R] : Finite (Matrix (Fin d) (Fin d) R) :=
  inferInstanceAs (Finite (Fin d → Fin d → R))

theorem malcev {G : Type*} [Group G] [hG : Group.FG G] {d : ℕ} (φ : G →* GL (Fin d) ℂ) {g : G}
    (hg : φ g ≠ 1) : ∃ (F : Type) (_ : Group F) (_ : Finite F) (ψ : G →* F), ψ g ≠ 1 := by
  obtain ⟨S, hS, hSf⟩ := Group.fg_iff.mp hG
  have := hSf.to_subtype
  let ent : S × Fin d × Fin d × Bool → ℂ := fun x =>
    if x.2.2.2 then (φ x.1 : Matrix (Fin d) (Fin d) ℂ) x.2.1 x.2.2.1
    else ((φ x.1)⁻¹ : GL (Fin d) ℂ) x.2.1 x.2.2.1
  let A : Subalgebra ℤ ℂ := Algebra.adjoin ℤ (Set.range ent)
  have : Algebra.FiniteType ℤ A := Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  have hent : ∀ x : G, ∀ i j, (φ x : Matrix (Fin d) (Fin d) ℂ) i j ∈ A ∧
      ((φ x)⁻¹ : GL (Fin d) ℂ) i j ∈ A := by
    intro x
    have hx : x ∈ Subgroup.closure S := by rw [hS]; exact Subgroup.mem_top x
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      intro i j
      refine ⟨Algebra.subset_adjoin ⟨(⟨x, hx⟩, i, j, true), rfl⟩,
        Algebra.subset_adjoin ⟨(⟨x, hx⟩, i, j, false), rfl⟩⟩
    | one =>
      intro i j
      simp only [map_one, inv_one, Units.val_one, Matrix.one_apply]
      constructor <;> split_ifs <;> simp [one_mem, zero_mem]
    | mul x y _ _ hx hy =>
      intro i j
      rw [map_mul, mul_inv_rev, Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply]
      exact ⟨Subalgebra.sum_mem _ fun k _ => Subalgebra.mul_mem _ (hx i k).1 (hy k j).1,
        Subalgebra.sum_mem _ fun k _ => Subalgebra.mul_mem _ (hy i k).2 (hx k j).2⟩
    | inv x _ hx =>
      intro i j
      rw [map_inv, inv_inv]
      exact ⟨(hx i j).2, (hx i j).1⟩
  let liftMat : G → Matrix (Fin d) (Fin d) A := fun x =>
    Matrix.of fun i j => ⟨(φ x : Matrix (Fin d) (Fin d) ℂ) i j, (hent x i j).1⟩
  have hlift : ∀ x, (liftMat x).map A.val = (φ x : Matrix (Fin d) (Fin d) ℂ) := fun x => by
    ext i j
    rfl
  have hinj : Function.Injective (fun M : Matrix (Fin d) (Fin d) A => M.map A.val) :=
    Matrix.map_injective (f := (A.val : A → ℂ)) Subtype.val_injective
  have hmul : ∀ x y, liftMat (x * y) = liftMat x * liftMat y := fun x y => by
    apply hinj
    show (liftMat (x * y)).map A.val.toRingHom = (liftMat x * liftMat y).map A.val.toRingHom
    rw [Matrix.map_mul]
    show (liftMat (x * y)).map A.val = (liftMat x).map A.val * (liftMat y).map A.val
    rw [hlift, hlift, hlift, map_mul, Units.val_mul]
  have hone : liftMat 1 = 1 := by
    apply hinj
    show (liftMat 1).map A.val = (1 : Matrix (Fin d) (Fin d) A).map A.val
    rw [hlift, Matrix.map_one _ (map_zero A.val) (map_one A.val), map_one, Units.val_one]
  let φA : G →* GL (Fin d) A :=
    { toFun := fun x => ⟨liftMat x, liftMat x⁻¹, by rw [← hmul, mul_inv_cancel, hone],
        by rw [← hmul, inv_mul_cancel, hone]⟩
      map_one' := Units.ext hone
      map_mul' := fun x y => Units.ext (hmul x y) }
  have hφA : ∀ x i j, (((φA x : GL (Fin d) A) : Matrix (Fin d) (Fin d) A) i j : ℂ) =
      (φ x : Matrix (Fin d) (Fin d) ℂ) i j := fun x i j => rfl
  have hne : ∃ i j, (φ g : Matrix (Fin d) (Fin d) ℂ) i j ≠ (1 : Matrix (Fin d) (Fin d) ℂ) i j := by
    by_contra hc
    push Not at hc
    exact hg (Units.ext (Matrix.ext hc))
  obtain ⟨i, j, hij⟩ := hne
  have h1A : ∀ i j, (((1 : Matrix (Fin d) (Fin d) A) i j : A) : ℂ) =
      (1 : Matrix (Fin d) (Fin d) ℂ) i j := by
    intro i j
    rw [Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> rfl
  set a : A := ((φA g : GL (Fin d) A) : Matrix (Fin d) (Fin d) A) i j -
    (1 : Matrix (Fin d) (Fin d) A) i j with ha
  have hac : (a : ℂ) =
      (φ g : Matrix (Fin d) (Fin d) ℂ) i j - (1 : Matrix (Fin d) (Fin d) ℂ) i j := by
    show ((((φA g : GL (Fin d) A) : Matrix (Fin d) (Fin d) A) i j : A) : ℂ) -
      (((1 : Matrix (Fin d) (Fin d) A) i j : A) : ℂ) = _
    rw [hφA, h1A]
  have ha0 : a ≠ 0 := fun h => hij (sub_eq_zero.mp (by rw [← hac, h]; rfl))
  obtain ⟨m, hm, ham, hfin⟩ := exists_max_finite ha0
  have := hfin
  refine ⟨GL (Fin d) (A ⧸ m), inferInstance, ?_,
    (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk m)).comp φA, ?_⟩
  · have := matrix_finite d (A ⧸ m)
    infer_instance
  · intro h1
    apply ham
    have h2 : (Ideal.Quotient.mk m) (((φA g : GL (Fin d) A) : Matrix (Fin d) (Fin d) A) i j) =
        (1 : Matrix (Fin d) (Fin d) (A ⧸ m)) i j :=
      congrArg (fun u : GL (Fin d) (A ⧸ m) => (u : Matrix (Fin d) (Fin d) (A ⧸ m)) i j) h1
    rw [← Ideal.Quotient.eq_zero_iff_mem, ha, map_sub]
    rw [sub_eq_zero]
    refine h2.trans ?_
    rw [Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp

theorem malcev_unitary {G : Type*} [Group G] [Group.FG G] {d : ℕ}
    (φ : G →* Matrix.unitaryGroup (Fin d) ℂ) {g : G} (hg : φ g ≠ 1) :
    ∃ (F : Type) (_ : Group F) (_ : Finite F) (ψ : G →* F), ψ g ≠ 1 := by
  refine malcev (Unitary.toUnits.comp φ) fun h => hg ?_
  have := congrArg (fun u : GL (Fin d) ℂ => (u : Matrix (Fin d) (Fin d) ℂ)) h
  exact Subtype.ext this

end B0040
