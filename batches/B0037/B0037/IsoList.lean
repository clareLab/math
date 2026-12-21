module

public import B0037.IsoDetect
public import Mathlib.Algebra.Module.PUnit

@[expose] public section

namespace B0037

open Module Statements

noncomputable section

universe u v w

variable {K : Type u} {R : Type v} [Field K] [Ring R] [Algebra K R]

def FinMod.zero : FinMod.{u, v, w} K R := ⟨PUnit.{w + 1}⟩

theorem FinMod.zero_dim : (FinMod.zero : FinMod.{u, v, w} K R).dim = 0 := by
  show finrank K PUnit.{w + 1} = 0
  exact Module.finrank_zero_of_subsingleton

theorem finrank_mono_restrictScalars {M : Type*} [AddCommGroup M] [Module R M] [Module K M]
    [IsScalarTower K R M] [FiniteDimensional K M] {p q : Submodule R M} (h : p ≤ q) :
    finrank K p ≤ finrank K q :=
  Submodule.finrank_mono (s := p.restrictScalars K) (t := q.restrictScalars K) h

theorem iSupIndep.eq_zero_of_sum {M : Type*} [AddCommGroup M] [Module R M] {s : ℕ}
    {P : Fin s → Submodule R M} (hP : iSupIndep P) (v : Fin s → M) (hv : ∀ i, v i ∈ P i)
    (hsum : ∑ i, v i = 0) (i : Fin s) : v i = 0 := by
  classical
  have hdis := iSupIndep_def.mp hP i
  have hrest : ∑ j ∈ Finset.univ.erase i, v j ∈ ⨆ (j) (_ : j ≠ i), P j :=
    Submodule.sum_mem _ fun j hj =>
      (le_iSup₂ (f := fun j (_ : j ≠ i) => P j) j (Finset.ne_of_mem_erase hj)) (hv j)
  have hvi : v i = -∑ j ∈ Finset.univ.erase i, v j := by
    rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase _ _ (Finset.mem_univ i), hsum]
  exact (Submodule.disjoint_def.mp hdis) (v i) (hv i)
    (hvi ▸ Submodule.neg_mem _ hrest)

section List

variable [Finite K] [FiniteDimensional K R]

def tagCode (L : ℕ) (X : FinMod.{u, v, w} K R) (hX : X.dim ≤ L) :
    Σ n : Fin (L + 1), (Fin (finrank K R) → Matrix (Fin n) (Fin n) K) :=
  ⟨⟨finrank K X.carrier, Nat.lt_succ_of_le hX⟩,
    code (Module.finBasis K R) (Module.finBasisOfFinrankEq K X.carrier rfl)⟩

omit [Finite K] in
theorem iso_of_tagCode_eq {L : ℕ} (X Y : FinMod.{u, v, w} K R) (hX : X.dim ≤ L) (hY : Y.dim ≤ L)
    (h : tagCode L X hX = tagCode L Y hY) : Nonempty (X.carrier ≃ₗ[R] Y.carrier) :=
  iso_of_tagged_code_eq (Module.finBasis K R) _ _ _ _ h

theorem exists_iso_list (Ps : Set (FinMod.{u, v, w} K R)) (L : ℕ) (h : ∀ X ∈ Ps, X.dim ≤ L) :
    ∃ (t : ℕ) (A : Fin t → FinMod.{u, v, w} K R), (∀ c, (A c).dim ≤ L) ∧
      ∀ X ∈ Ps, ∃ c, Nonempty ((A c).carrier ≃ₗ[R] X.carrier) := by
  classical
  let Code := Σ n : Fin (L + 1), (Fin (finrank K R) → Matrix (Fin n) (Fin n) K)
  let _ : Fintype Code := Fintype.ofFinite _
  let cls : Ps → Code := fun X => tagCode L X.1 (h X.1 X.2)
  let rep : Code → FinMod.{u, v, w} K R := fun c =>
    if hc : ∃ X : Ps, cls X = c then (hc.choose : FinMod.{u, v, w} K R) else FinMod.zero
  let e := Fintype.equivFin Code
  refine ⟨Fintype.card Code, fun i => rep (e.symm i), fun i => ?_, fun X hX => ?_⟩
  · dsimp only [rep]
    split_ifs with hc
    · exact h _ hc.choose.2
    · rw [FinMod.zero_dim]
      exact Nat.zero_le _
  · refine ⟨e (cls ⟨X, hX⟩), ?_⟩
    have key : ∀ c, (∃ Y : Ps, cls Y = c) → ∃ Y : Ps, cls Y = c ∧ rep c = Y.1 := by
      intro c hc
      exact ⟨hc.choose, hc.choose_spec, dite_eq_left hc⟩
    obtain ⟨Y, hY, hrep⟩ := key (cls ⟨X, hX⟩) ⟨⟨X, hX⟩, rfl⟩
    show Nonempty ((rep (e.symm (e (cls ⟨X, hX⟩)))).carrier ≃ₗ[R] X.carrier)
    rw [Equiv.symm_apply_apply, hrep]
    exact iso_of_tagCode_eq _ _ _ _ hY

theorem Hyperfinite.exists_list {H : Set (FinMod.{u, v, w} K R)} (hH : Hyperfinite H) {η : ℝ}
    (hη : 0 < η) :
    ∃ (t L : ℕ) (A : Fin t → FinMod.{u, v, w} K R), (∀ c, (A c).dim ≤ L) ∧
      ∀ M ∈ H, ∃ (s : ℕ) (τ : Fin s → Fin t) (j : Bs A τ →ₗ[R] M.carrier),
        Function.Injective j ∧ (1 - η) * M.dim ≤ finrank K (LinearMap.range j) := by
  classical
  obtain ⟨L, hL⟩ := hH η hη
  choose s P hind hdim hsum using hL
  let Ps : Set (FinMod.{u, v, w} K R) :=
    {X | ∃ (M : FinMod.{u, v, w} K R) (hM : M ∈ H) (i : Fin (s M hM)),
      X = M.ofSubmodule (P M hM i)}
  have hPs : ∀ X ∈ Ps, X.dim ≤ L := by
    rintro X ⟨M, hM, i, rfl⟩
    exact hdim M hM i
  obtain ⟨t, A, hA, hiso⟩ := exists_iso_list Ps L hPs
  refine ⟨t, L, A, hA, fun M hM => ?_⟩
  have hmem : ∀ i, M.ofSubmodule (P M hM i) ∈ Ps := fun i => ⟨M, hM, i, rfl⟩
  choose τ hσ using fun i => hiso _ (hmem i)
  let σ : ∀ i, (A (τ i)).carrier ≃ₗ[R] ↥(P M hM i) := fun i => (hσ i).some
  let j : Bs A τ →ₗ[R] M.carrier :=
    ∑ i, (P M hM i).subtype ∘ₗ (σ i : (A (τ i)).carrier →ₗ[R] ↥(P M hM i)) ∘ₗ
      LinearMap.proj i
  have hj : ∀ x, j x = ∑ i, ((σ i (x i) : ↥(P M hM i)) : M.carrier) := by
    intro x
    simp [j]
  refine ⟨s M hM, τ, j, fun x y hxy => ?_, ?_⟩
  · rw [← sub_eq_zero] at hxy ⊢
    rw [← map_sub, hj] at hxy
    funext i
    have h0 := iSupIndep.eq_zero_of_sum (hind M hM)
      (fun i => ((σ i ((x - y) i) : ↥(P M hM i)) : M.carrier)) (fun i => (σ i ((x - y) i)).2) hxy i
    have h1 : σ i ((x - y) i) = 0 := Subtype.ext h0
    rw [Pi.zero_apply]
    exact (σ i).map_eq_zero_iff.mp h1
  · refine (hsum M hM).trans ?_
    have hle : ⨆ i, P M hM i ≤ LinearMap.range j := by
      refine iSup_le fun i v hv => ?_
      refine ⟨Pi.single i ((σ i).symm ⟨v, hv⟩), ?_⟩
      rw [hj, Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk])
        (fun h => absurd (Finset.mem_univ i) h)]
      simp
    exact_mod_cast finrank_mono_restrictScalars (K := K) hle

end List

end

end B0037
