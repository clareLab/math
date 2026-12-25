module

public import B0120.CharacterBound
public import B0120.NoncommutativeRank
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Algebra.Field.GeomSum

@[expose] public section

namespace B0120

open Module

theorem ncRank_identity (K : Type*) [Field K] (m r : ℕ) (hm : 0 < m) :
    ncRank (fun _ : Fin m => (LinearMap.id : (Fin r → K) →ₗ[K] Fin r → K)) = r := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine le_antisymm ?_ (le_ncRank _ fun U => ?_)
  · refine (ncRank_le_finrank_iSup _).trans ?_
    exact (Submodule.finrank_le _).trans (by simp)
  · have e : (⨆ _ : Fin m, U.map (LinearMap.id : (Fin r → K) →ₗ[K] Fin r → K)) = U := by
      rw [Submodule.map_id, iSup_const]
    rw [e, Module.finrank_fin_fun]
    have := Submodule.finrank_le U
    rw [Module.finrank_fin_fun] at this
    omega

theorem finrank_range_smul_id_of_ne (K : Type*) [Field K] (r : ℕ) {s : K} (hs : s ≠ 0) :
    finrank K ↥(LinearMap.range (s • (LinearMap.id : (Fin r → K) →ₗ[K] Fin r → K))) = r := by
  have : LinearMap.range (s • (LinearMap.id : (Fin r → K) →ₗ[K] Fin r → K)) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun y => ⟨s⁻¹ • y, ?_⟩
    simp [smul_smul, hs]
  rw [this, finrank_top, Module.finrank_fin_fun]

theorem finrank_range_smul_id_of_eq (K : Type*) [Field K] (r : ℕ) {s : K} (hs : s = 0) :
    finrank K ↥(LinearMap.range (s • (LinearMap.id : (Fin r → K) →ₗ[K] Fin r → K))) = 0 := by
  have : LinearMap.range (s • (LinearMap.id : (Fin r → K) →ₗ[K] Fin r → K)) = ⊥ := by
    rw [hs, zero_smul, LinearMap.range_zero]
  rw [this, finrank_bot]

theorem sum_pow_root_of_unity {K : Type*} [Field K] {m : ℕ} (x : K) (hx : x ^ m = 1)
    (hx1 : x ≠ 1) : ∑ i : Fin m, x ^ (i : ℕ) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => x ^ i) m, geom_sum_eq hx1, hx, sub_self, zero_div]

theorem rankUncertaintyCharactersSharp : Statements.RankUncertaintyCharactersSharp := by
  intro K _ m r ζ hm hζ
  classical
  have : NeZero m := ⟨hm.ne'⟩
  have hm0 : NeZero ((m : ℕ) : K) := hζ.neZero'
  let χ : Fin m → rootsOfUnity m K →* Kˣ := fun j =>
    (powMonoidHom (j : ℕ)).comp (rootsOfUnity m K).subtype
  have hχ : ∀ j t, ((χ j t : Kˣ) : K) = ((t : Kˣ) : K) ^ (j : ℕ) := fun j t => by
    simp [χ]
  let _ : Fintype (rootsOfUnity m K) := Fintype.ofFinite _
  have hcard : Fintype.card (rootsOfUnity m K) = m := by
    rw [← Nat.card_eq_fintype_card]; exact hζ.card_rootsOfUnity
  refine ⟨rootsOfUnity m K, inferInstance, inferInstance, χ, hcard, ?_, ?_⟩
  · intro j j' h
    have h1 := congrArg (fun φ : rootsOfUnity m K →* Kˣ => ((φ hζ.toRootsOfUnity : Kˣ) : K)) h
    simp only [hχ, IsPrimitiveRoot.val_toRootsOfUnity_coe] at h1
    exact Fin.ext (hζ.pow_inj j.isLt j'.isLt h1)
  · intro M hM
    have hMe : M = fun _ => LinearMap.id := funext hM
    subst hMe
    have hν := ncRank_identity K m r hm
    refine ⟨hν, ?_⟩
    rw [hν]
    have hsum : ∀ t : rootsOfUnity m K,
        finrank K ↥(LinearMap.range (∑ i : Fin m, ((χ i t : Kˣ) : K) •
          (LinearMap.id : (Fin r → K) →ₗ[K] Fin r → K))) = if t = 1 then r else 0 := by
      intro t
      rw [← Finset.sum_smul]
      by_cases ht : t = 1
      · rw [ite_eq_left ht]
        apply finrank_range_smul_id_of_ne
        subst ht
        simp only [hχ, OneMemClass.coe_one, Units.val_one, one_pow, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        exact hm0.ne
      · rw [ite_eq_right ht]
        apply finrank_range_smul_id_of_eq
        have hx1 : ((t : Kˣ) : K) ≠ 1 := by
          intro h1
          apply ht
          exact Subtype.ext (Units.ext h1)
        have hxm : ((t : Kˣ) : K) ^ m = 1 := by
          have := (mem_rootsOfUnity m (t : Kˣ)).1 t.2
          rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
        simp only [hχ]
        exact sum_pow_root_of_unity _ hxm hx1
    have e1 : finrank K ↥(LinearMap.range (LinearMap.id : (Fin r → K) →ₗ[K] Fin r → K)) = r := by
      rw [LinearMap.range_id, finrank_top, Module.finrank_fin_fun]
    simp only [hsum, e1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, hcard]
    ring

theorem rankUncertaintyCharacters : Statements.RankUncertaintyCharacters :=
  ⟨rankUncertaintyCharactersBound, rankUncertaintyCharactersSharp⟩

end B0120
