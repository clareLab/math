module

public import B0181.Flock.MatrixShift

@[expose] public section

open B0178

namespace B0181

variable {α K : Type} [Fintype α] [DecidableEq α] [Field K]
  {M : Matroid α} {ν : Finset α → ℤ}

def SatisfiesMatrixCriterion (M : Matroid α) (ν : Finset α → ℤ) (σ : K ≃+* K)
    (c : Finset α → α → α → K) : Prop :=
  ∀ a B, B ∈ initialBases M ν a →
    (∀ C : Finset α, Function.Bijective
      (restrictTo (matrixSpace B (normalizedMatrix M ν σ c a B)) ↑C) ↔
        C ∈ initialBases M ν a) ∧
    ∀ C ∈ initialBases M ν a, matrixSpace B (normalizedMatrix M ν σ c a B) =
      matrixSpace C (normalizedMatrix M ν σ c a C)

theorem isBase_iff_exists_mem_initialBases (hν : IsMatroidValuation M ν) (B : Finset α) :
    M.IsBase ↑B ↔ ∃ a, B ∈ initialBases M ν a := by
  constructor
  · intro hb
    obtain ⟨a, ha, -⟩ := exists_initialBases_of_bounds hν hb 0 0
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact ha.1

theorem exists_isFlock_iff_matrixCriterion (M : Matroid α) (σ : K ≃+* K) :
    (∃ (r : ℕ) (V : (α → ℤ) → Submodule K (α → K)), IsFlock K r V ∧
      (∀ a w, w ∈ V a ↔ σ ∘ w ∈ V (a + 1)) ∧
      ∀ B : Set α, M.IsBase B ↔ ∃ a, Function.Bijective (restrictTo (V a) B)) ↔
    ∃ (ν : Finset α → ℤ) (c : Finset α → α → α → K), IsMatroidValuation M ν ∧
      (∀ B i j, c B i j ≠ 0) ∧ SatisfiesMatrixCriterion M ν σ c := by
  constructor
  · rintro ⟨r, V, hV, hσ, hM⟩
    obtain ⟨c, hn, hc⟩ := exists_matrixSpace_eq_flock hV hM σ hσ
    refine ⟨_, c, isMatroidValuation_flockValuation hV hM, hn, fun a B hb => ?_⟩
    rw [hc _ _ hb]
    exact ⟨bijective_iff_mem_initialBases hV hM a, fun C hC => (hc _ _ hC).symm⟩
  · rintro ⟨ν, c, hν, -, h⟩
    choose B hB using fun a => initialBases_nonempty M ν a
    let V := fun a => matrixSpace (B a) (normalizedMatrix M ν σ c a (B a))
    have hb (a) (C : Finset α) :
        Function.Bijective (restrictTo (V a) ↑C) ↔ C ∈ initialBases M ν a :=
      (h a _ (hB a)).1 C
    have hc (a) (C : Finset α) (hC : C ∈ initialBases M ν a) :
        matrixSpace C (normalizedMatrix M ν σ c a C) = V a :=
      ((h a _ (hB a)).2 _ hC).symm
    have hr (a) : Module.finrank K (V a) = M.eRank.toNat := by
      rw [finrank_eq_ncard_of_bijective ((hb a _).mpr (hB a)),
        ← (hB a).1.encard_eq_eRank]
      rfl
    have hi := fun a C => (hb a C).mpr
    refine ⟨_, V, ⟨hr, inf_ker_eq_map_of_normalizedMatrix σ c hi hc⟩,
      mem_add_one_iff_of_normalizedMatrix σ c hi hc, ?_⟩
    intro D
    let C := (Set.toFinite D).toFinset
    have hd : (C : Set α) = D := Set.Finite.coe_toFinset _
    rw [← hd, isBase_iff_exists_mem_initialBases hν]
    exact exists_congr fun a => (hb a C).symm

theorem mem_flockCharacteristicSet_iff_matrixCriterion (M : Matroid α) (p : ℕ) [Fact p.Prime] :
    p ∈ flockCharacteristicSet M ↔
      ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (_ : CharP K p)
        (σ : K ≃+* K) (ν : Finset α → ℤ) (c : Finset α → α → α → K),
          (∀ x, σ x ^ p = x) ∧ IsMatroidValuation M ν ∧
          (∀ B i j, c B i j ≠ 0) ∧ SatisfiesMatrixCriterion M ν σ c := by
  constructor
  · rintro ⟨-, L, _, _, _, r, V, hV, hM⟩
    have : PerfectField L := IsAlgClosed.perfectField _
    have : PerfectRing L p := PerfectField.toPerfectRing p
    let σ := (frobeniusEquiv L p).symm
    have hσ (x : L) : σ x ^ p = x := (frobeniusEquiv L p).apply_symm_apply x
    have hw (a) (w : α → L) : w ∈ V a ↔ σ ∘ w ∈ V (a + 1) := by
      rw [hV.2.2]
      simp only [Function.comp_apply, hσ]
    obtain ⟨ν, c, hν, hn, hc⟩ := (exists_isFlock_iff_matrixCriterion M σ).mp
      ⟨r, V, hV.isFlock, hw, hM⟩
    exact ⟨L, inferInstance, inferInstance, inferInstance, σ, ν, c, hσ, hν, hn, hc⟩
  · rintro ⟨L, _, _, _, σ, ν, c, hσ, hν, hn, hc⟩
    obtain ⟨r, V, hV, hw, hM⟩ := (exists_isFlock_iff_matrixCriterion M σ).mpr ⟨ν, c, hν, hn, hc⟩
    refine ⟨Fact.out, L, inferInstance, inferInstance, inferInstance, r, V,
      ⟨hV.1, hV.2, fun a w => ?_⟩, hM⟩
    have he : σ ∘ (fun j => w j ^ p) = w := by
      funext j
      obtain ⟨x, hx⟩ := σ.surjective (w j)
      simp [← hx, hσ]
    rw [hw a (fun j => w j ^ p), he]

end B0181
