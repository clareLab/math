module

public import B0181.Flock.IdentityMatrix

@[expose] public section

open B0178

namespace B0181

open scoped Classical

variable {α K : Type} [Fintype α] [DecidableEq α] [Field K]
  {M : Matroid α} {ν : Finset α → ℤ} {σ : K ≃+* K} {c : Finset α → α → α → K}

def SatisfiesMatrixEquations (M : Matroid α) (ν : Finset α → ℤ) (σ : K ≃+* K)
    (c : Finset α → α → α → K) : Prop :=
  ∀ a B, B ∈ initialBases M ν a → ∀ C ∈ initialBases M ν a, ∀ i ∈ B, ∀ j,
    ∑ k ∈ C, normalizedMatrix M ν σ c a B i k * normalizedMatrix M ν σ c a C k j =
      normalizedMatrix M ν σ c a B i j

omit [Fintype α] in
theorem SatisfiesMatrixEquations.matrixSpace_eq (h : SatisfiesMatrixEquations M ν σ c)
    {a : α → ℤ} {B C : Finset α} (hb : B ∈ initialBases M ν a) (hc : C ∈ initialBases M ν a) :
    matrixSpace B (normalizedMatrix M ν σ c a B) =
      matrixSpace C (normalizedMatrix M ν σ c a C) :=
  le_antisymm
    ((matrixSpace_le_iff (normalizedMatrix_hasIdentityColumns _ _ _ _ _ _)).mpr (h a B hb C hc))
    ((matrixSpace_le_iff (normalizedMatrix_hasIdentityColumns _ _ _ _ _ _)).mpr (h a C hc B hb))

omit [Fintype α] in
theorem exists_nonzero_of_surjective {B C : Finset α} {A : α → α → K}
    (hA : HasIdentityColumns A B) (hc : Function.Surjective (restrictTo (matrixSpace B A) ↑C))
    {j : α} (hj : j ∈ C) (hj' : j ∉ B) : ∃ i ∈ B, i ∉ C ∧ A i j ≠ 0 := by
  obtain ⟨x, hx⟩ := hc fun k => if k.val = j then 1 else 0
  have he (k : α) (hk : k ∈ C) : (x : α → K) k = if k = j then 1 else 0 := congrFun hx ⟨k, hk⟩
  have h := (hA.mem_iff _).mp x.2 j
  rw [he j hj, ite_eq_left rfl] at h
  by_contra! hn
  have h0 : ∑ i ∈ B, (x : α → K) i * A i j = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hic : i ∈ C
    · have hij : i ≠ j := fun heq => hj' (heq ▸ hi)
      rw [he i hic, ite_eq_right hij, zero_mul]
    · rw [hn i hi hic, mul_zero]
  exact zero_ne_one (h0.symm.trans h)

theorem SatisfiesMatrixEquations.mem_initialBases (h : SatisfiesMatrixEquations M ν σ c)
    {a : α → ℤ} {B C : Finset α} (hb : B ∈ initialBases M ν a)
    (hc : Function.Bijective (restrictTo (matrixSpace B (normalizedMatrix M ν σ c a B)) ↑C)) :
    C ∈ initialBases M ν a := by
  let T := Finset.univ.filter fun D => D ∈ initialBases M ν a
  obtain ⟨D, hd, hm⟩ := T.exists_max_image (fun D => (C ∩ D).card) ⟨B, by simp [T, hb]⟩
  have hd' := (Finset.mem_filter.mp hd).2
  rw [h.matrixSpace_eq hb hd'] at hc
  have hi := normalizedMatrix_hasIdentityColumns M ν σ c a D
  have he := (finrank_eq_ncard_of_bijective hc).symm.trans
    (finrank_eq_ncard_of_bijective hi.bijective)
  rw [Set.ncard_coe_finset, Set.ncard_coe_finset] at he
  suffices hs : C ⊆ D by
    rwa [Finset.eq_of_subset_of_card_le hs he.ge]
  intro j hj
  by_contra hj'
  obtain ⟨i, hid, hic, hn⟩ := exists_nonzero_of_surjective hi hc.2 hj hj'
  have hex : insert j (D.erase i) ∈ initialBases M ν a := by
    by_contra ht
    exact hn (by simp [normalizedMatrix, hj', ht])
  have hlt : C ∩ D ⊂ C ∩ insert j (D.erase i) := by
    constructor
    · intro k hk
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_inter.mp hk
      exact Finset.mem_inter.mpr ⟨hk₁, Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨fun h => hic (h ▸ hk₁), hk₂⟩)⟩
    · intro h'
      exact hj' (Finset.mem_inter.mp (h' (Finset.mem_inter.mpr
        ⟨hj, Finset.mem_insert_self _ _⟩))).2
  exact (Finset.card_lt_card hlt).not_ge (hm _ (by simp [T, hex]))

theorem satisfiesMatrixCriterion_iff :
    SatisfiesMatrixCriterion M ν σ c ↔ SatisfiesMatrixEquations M ν σ c := by
  constructor
  · intro h a B hb C hc
    exact (matrixSpace_le_iff (normalizedMatrix_hasIdentityColumns _ _ _ _ _ _)).mp
      ((h a B hb).2 C hc).le
  · intro h a B hb
    refine ⟨fun C => ⟨h.mem_initialBases hb, fun hc => ?_⟩, fun C hc => h.matrixSpace_eq hb hc⟩
    rw [h.matrixSpace_eq hb hc]
    exact (normalizedMatrix_hasIdentityColumns _ _ _ _ _ _).bijective

end B0181
