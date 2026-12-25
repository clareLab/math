module

public import B0112.Statements.Main
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.SimpleModule.Basic

@[expose] public section

namespace B0112

open Module

universe u

theorem dvd_finrank_of_dvd_finrank_residue {F : Type u} [Field F] {R : Type u} [CommRing R]
    [Algebra F R] (k : ℕ) (hk : ∀ M : Ideal R, M.IsMaximal → k ∣ finrank F (R ⧸ M)) (n : ℕ) :
    ∀ (V : Type u) [AddCommGroup V] [Module F V] [Module R V] [IsScalarTower F R V]
      [FiniteDimensional F V], finrank F V = n → k ∣ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ _ _ hV
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [hn]
    exact dvd_zero k
  classical
  have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos (R := F) (hV ▸ hn)
  have htop : (⊤ : Submodule R V) ≠ ⊥ := top_ne_bot
  have hp : ∃ t, ∃ N : Submodule R V, N ≠ ⊥ ∧ finrank F (N.restrictScalars F) = t :=
    ⟨_, ⊤, htop, rfl⟩
  obtain ⟨N, hN, hNt⟩ := Nat.find_spec hp
  have hmin : ∀ N' : Submodule R V, N' ≠ ⊥ → Nat.find hp ≤ finrank F (N'.restrictScalars F) :=
    fun N' h => Nat.find_min' hp ⟨N', h, rfl⟩
  have hatom : IsAtom N := by
    refine ⟨hN, fun N' hlt => ?_⟩
    by_contra hne
    have h₁ := hmin N' hne
    have h₂ : finrank F (N'.restrictScalars F) < finrank F (N.restrictScalars F) :=
      Submodule.finrank_lt_finrank_of_lt ((Submodule.restrictScalarsEmbedding F R V).strictMono hlt)
    omega
  have : IsSimpleModule R N := isSimpleModule_iff_isAtom.2 hatom
  obtain ⟨M, hM, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 this
  have hNk : k ∣ finrank F (N.restrictScalars F) := by
    have h₁ : finrank F (N.restrictScalars F) = finrank F (R ⧸ M) :=
      (e.restrictScalars F).finrank_eq
    rw [h₁]
    exact hk M hM
  have hNpos : 0 < finrank F (N.restrictScalars F) := by
    refine Nat.pos_of_ne_zero fun h0 => hN ?_
    have h₁ : N.restrictScalars F = ⊥ := Submodule.finrank_eq_zero.1 h0
    rwa [Submodule.restrictScalars_eq_bot_iff] at h₁
  have : FiniteDimensional F (V ⧸ N) :=
    Module.Finite.of_surjective ((N.mkQ).restrictScalars F) (Submodule.mkQ_surjective N)
  have hsum : finrank F (V ⧸ N) + finrank F (N.restrictScalars F) = n := by
    have h₁ := (Submodule.Quotient.restrictScalarsEquiv F N).finrank_eq
    have h₂ := Submodule.finrank_quotient_add_finrank (N.restrictScalars F)
    omega
  have hQ := ih (finrank F (V ⧸ N)) (by omega) (V ⧸ N) rfl
  rw [← hsum]
  exact dvd_add hQ hNk

theorem representationDimensionsGcd :
    ∀ (F : Type u) [Field F] (I : Ideal (MvPolynomial (Fin 2) F)),
      Nat.setGcd {m : ℕ | Nonempty (MvPolynomial (Fin 2) F ⧸ I →ₐ[F]
          Matrix (Fin m) (Fin m) F)} =
          Nat.setGcd {t : ℕ | ∃ M : Ideal (MvPolynomial (Fin 2) F ⧸ I), M.IsMaximal ∧
            finrank F ((MvPolynomial (Fin 2) F ⧸ I) ⧸ M) = t} ∧
        (Nat.setGcd {m : ℕ | Nonempty (MvPolynomial (Fin 2) F ⧸ I →ₐ[F]
          Matrix (Fin m) (Fin m) F)} = 0 ↔ I = ⊤) := by
  intro F _ I
  set S := {m : ℕ | Nonempty (MvPolynomial (Fin 2) F ⧸ I →ₐ[F] Matrix (Fin m) (Fin m) F)}
    with hS
  set T := {t : ℕ | ∃ M : Ideal (MvPolynomial (Fin 2) F ⧸ I), M.IsMaximal ∧
    finrank F ((MvPolynomial (Fin 2) F ⧸ I) ⧸ M) = t} with hT
  have hTS : ∀ t ∈ T, t ≠ 0 → t ∈ S := by
    rintro t ⟨M, hM, rfl⟩ ht
    have : Module.Finite F ((MvPolynomial (Fin 2) F ⧸ I) ⧸ M) :=
      Module.finite_of_finrank_pos (Nat.pos_of_ne_zero ht)
    exact ⟨(LinearMap.toMatrixAlgEquiv (Module.finBasis F _)).toAlgHom.comp
      ((Algebra.lmul F _).comp (Ideal.Quotient.mkₐ F M))⟩
  have hST : ∀ m ∈ S, ∀ k, (∀ t ∈ T, k ∣ t) → k ∣ m := by
    rintro m ⟨ρ⟩ k hk
    let σ : (MvPolynomial (Fin 2) F ⧸ I) →+* Module.End F (Fin m → F) :=
      (Matrix.toLinAlgEquiv' (R := F) (n := Fin m)).toRingEquiv.toRingHom.comp ρ.toRingHom
    let : Module (MvPolynomial (Fin 2) F ⧸ I) (Fin m → F) := Module.compHom (Fin m → F) σ
    have : IsScalarTower F (MvPolynomial (Fin 2) F ⧸ I) (Fin m → F) := by
      refine ⟨fun c x v => ?_⟩
      change σ (c • x) v = c • σ x v
      simp [σ, map_smul]
    exact dvd_finrank_of_dvd_finrank_residue (R := MvPolynomial (Fin 2) F ⧸ I) k
      (fun M hM => hk _ ⟨M, hM, rfl⟩) m (Fin m → F) (Module.finrank_fin_fun F)
  have heq : Nat.setGcd S = Nat.setGcd T := by
    refine Nat.dvd_antisymm (Nat.dvd_setGcd_iff.2 fun t ht => ?_)
      (Nat.dvd_setGcd_iff.2 fun m hm => hST m hm _ fun t ht => Nat.setGcd_dvd_of_mem ht)
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · rw [h0]
      exact dvd_zero _
    · exact Nat.setGcd_dvd_of_mem (hTS t ht hpos.ne')
  refine ⟨heq, ⟨fun h0 => ?_, fun hI => ?_⟩⟩
  · by_contra hI
    have : Nontrivial (MvPolynomial (Fin 2) F ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
    obtain ⟨M, hM⟩ := Ideal.exists_maximal (MvPolynomial (Fin 2) F ⧸ I)
    let := Ideal.Quotient.field M
    have : Algebra.FiniteType F ((MvPolynomial (Fin 2) F ⧸ I) ⧸ M) :=
      Algebra.FiniteType.of_surjective ((Ideal.Quotient.mkₐ F M).comp (Ideal.Quotient.mkₐ F I))
        ((Ideal.Quotient.mkₐ_surjective F M).comp (Ideal.Quotient.mkₐ_surjective F I))
    have : Module.Finite F ((MvPolynomial (Fin 2) F ⧸ I) ⧸ M) :=
      finite_of_finite_type_of_isJacobsonRing F _
    have hpos : 0 < finrank F ((MvPolynomial (Fin 2) F ⧸ I) ⧸ M) := Module.finrank_pos
    have h₁ := Nat.setGcd_eq_zero_iff.1 h0 (hTS _ ⟨M, hM, rfl⟩ hpos.ne')
    rw [Set.mem_singleton_iff] at h₁
    omega
  · rw [Nat.setGcd_eq_zero_iff]
    rintro m ⟨ρ⟩
    rw [Set.mem_singleton_iff]
    have : Subsingleton (MvPolynomial (Fin 2) F ⧸ I) := Ideal.Quotient.subsingleton_iff.2 hI
    have h₁ : (1 : Matrix (Fin m) (Fin m) F) = 0 := by
      rw [← map_one ρ, ← map_zero ρ, Subsingleton.elim (1 : MvPolynomial (Fin 2) F ⧸ I) 0]
    by_contra hm
    have h₂ := congrFun (congrFun h₁ ⟨0, Nat.pos_of_ne_zero hm⟩) ⟨0, Nat.pos_of_ne_zero hm⟩
    simp at h₂

end B0112
