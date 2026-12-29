module

public import B0181.Flock.Perturbation
public import B0181.Flock.HomogeneousEquations

@[expose] public section

open B0178

namespace B0181

open scoped Classical

variable {α K : Type} [Fintype α] [DecidableEq α] [Field K]
  {M : Matroid α} {W : Submodule K (α → K)}

theorem isMatroidValuation_zero_of_bijective
    (hw : ∀ B : Finset α, M.IsBase ↑B ↔ Function.Bijective (restrictTo W ↑B)) :
    IsMatroidValuation M (0 : Finset α → ℤ) := by
  intro B C hB hC i hi
  obtain ⟨hib, hic⟩ := Finset.mem_sdiff.mp hi
  have hb := (hw B).mp hB
  have hc := (hw C).mp hC
  have hd : HasIdentityColumns (normalizedRow hc) C :=
    fun k _ l hl => normalizedRow_apply hc k hl
  have he := (matrixSpace_le_iff hd).mp
    (show matrixSpace B (normalizedRow hb) ≤ matrixSpace C (normalizedRow hc) by
      rw [matrixSpace_normalizedRow hb, matrixSpace_normalizedRow hc]) i hib i
  rw [normalizedRow_apply hb i hib, ite_eq_left rfl] at he
  obtain ⟨j, hj, hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (he.symm ▸ one_ne_zero)
  obtain ⟨ha, hb'⟩ := mul_ne_zero_iff.mp hj'
  have hjb : j ∉ B := by
    intro h
    have hji : j ≠ i := fun h' => hic (h' ▸ hj)
    exact ha ((normalizedRow_apply hb i h).trans (ite_eq_right hji))
  exact ⟨j, Finset.mem_sdiff.mpr ⟨hj, hjb⟩,
    (hw _).mpr ((normalizedRow_ne_zero_iff hb hib hjb).mp ha),
    (hw _).mpr ((normalizedRow_ne_zero_iff hc hj hic).mp hb'), le_rfl⟩

theorem exists_matrixCriterion_zero
    (hw : ∀ B : Finset α, M.IsBase ↑B ↔ Function.Bijective (restrictTo W ↑B)) :
    ∃ c : Finset α → α → α → K, (∀ B i j, c B i j ≠ 0) ∧ SatisfiesMatrixCriterion M 0 1 c := by
  let T : Set (Finset α) := {B | M.IsBase ↑B}
  let c (B : Finset α) (i j : α) : K :=
    if h : M.IsBase ↑B ∧ i ∈ B ∧ j ∉ B ∧ M.IsBase ↑(insert j (B.erase i)) then
      normalizedRow ((hw B).mp h.1) i j else 1
  have hn (B : Finset α) (i j : α) : c B i j ≠ 0 := by
    unfold c
    split_ifs with h
    · exact (normalizedRow_ne_zero_iff _ h.2.1 h.2.2.1).mpr ((hw _).mp h.2.2.2)
    exact one_ne_zero
  have he (B : Finset α) (hb : B ∈ T) (i : α) (hi : i ∈ B) (j : α) :
      exchangeCoefficient T c B i j = normalizedRow ((hw B).mp hb) i j := by
    have h₀ : M.IsBase ↑B := hb
    by_cases hj : j ∈ B
    · rw [normalizedRow_apply _ _ hj]
      simp [exchangeCoefficient, hj]
    by_cases h : M.IsBase ↑(insert j (B.erase i))
    · simp [exchangeCoefficient, c, T, h₀, hi, hj, h, -Finset.coe_insert]
    · have h' := mt ((hw _).mpr ∘ (normalizedRow_ne_zero_iff ((hw B).mp h₀) hi hj).mp) h
      simp [exchangeCoefficient, T, hj, h, not_ne_iff.mp h', -Finset.coe_insert]
  have ht : SatisfiesExchangeEquations T 0 (1 : K ≃+* K) c := by
    intro B hb C hc i hi j
    have hb' := (hw B).mp hb
    have hc' := (hw C).mp hc
    have hd : HasIdentityColumns (normalizedRow hc') C :=
      fun k _ l hl => normalizedRow_apply hc' k hl
    have H := (matrixSpace_le_iff hd).mp
      (show matrixSpace B (normalizedRow hb') ≤ matrixSpace C (normalizedRow hc') by
        rw [matrixSpace_normalizedRow hb', matrixSpace_normalizedRow hc']) i hi j
    rw [he B hb i hi j, ← H]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [he B hb i hi k, he C hc k hk j, one_zpow]
    rfl
  refine ⟨c, hn, ?_⟩
  rw [satisfiesMatrixCriterion_iff, satisfiesMatrixEquations_iff_exchange]
  rintro _ ⟨a, rfl⟩
  have hs : initialBases M (0 : Finset α → ℤ) a ⊆ T := fun _ h => h.1
  refine ht.restrict a hs (fun B hb i hi j => ?_)
  by_cases hj : j ∈ B
  · by_cases hij : j = i <;> simp [exchangeCoefficient, hj, hij, hi]
  by_cases h : M.IsBase ↑(insert j (B.erase i))
  · have hl := exchange_cost_le hb hi hj h
    have hh : insert j (B.erase i) ∈ initialBases M (0 : Finset α → ℤ) a ↔ a j = a i := by
      rw [mem_initialBases_iff_of_mem hb, and_iff_right h, sum_insert_erase_of_mem a hi hj]
      simp only [Pi.zero_apply]
      omega
    have hle : a j ≤ a i := by simpa using hl
    simp [exchangeCoefficient, T, hj, hh, h, hle, -Finset.coe_insert]
  have hn' : insert j (B.erase i) ∉ initialBases M (0 : Finset α → ℤ) a := fun h' => h h'.1
  simp [exchangeCoefficient, T, hj, h, hn', -Finset.coe_insert]

theorem exists_identity_shift_of_bijective
    (hw : ∀ B : Finset α, M.IsBase ↑B ↔ Function.Bijective (restrictTo W ↑B)) :
    ∃ (r : ℕ) (V : (α → ℤ) → Submodule K (α → K)), IsFlock K r V ∧
      (∀ a w, w ∈ V a ↔ (1 : K ≃+* K) ∘ w ∈ V (a + 1)) ∧
      (∀ B : Set α, M.IsBase B ↔ ∃ a, Function.Bijective (restrictTo (V a) B)) ∧
      ∀ B : Finset α, M.IsBase ↑B → Function.Bijective (restrictTo (V 0) ↑B) := by
  obtain ⟨c, -, h⟩ := exists_matrixCriterion_zero hw
  let ν : Finset α → ℤ := 0
  choose B hB using fun a => initialBases_nonempty M ν a
  let V := fun a => matrixSpace (B a) (normalizedMatrix M ν 1 c a (B a))
  have hb (a) (C : Finset α) :
      Function.Bijective (restrictTo (V a) ↑C) ↔ C ∈ initialBases M ν a :=
    (h a _ (hB a)).1 C
  have hc (a) (C : Finset α) (hC : C ∈ initialBases M ν a) :
      matrixSpace C (normalizedMatrix M ν 1 c a C) = V a :=
    ((h a _ (hB a)).2 _ hC).symm
  have hr (a) : Module.finrank K (V a) = M.eRank.toNat := by
    rw [finrank_eq_ncard_of_bijective ((hb a _).mpr (hB a)),
      ← (hB a).1.encard_eq_eRank]
    rfl
  have hi := fun a C => (hb a C).mpr
  have h₀ (C : Finset α) (hC : M.IsBase ↑C) : Function.Bijective (restrictTo (V 0) ↑C) :=
    (hb 0 C).mpr ⟨hC, fun _ _ => by simp [ν]⟩
  refine ⟨_, V, ⟨hr, inf_ker_eq_map_of_normalizedMatrix 1 c hi hc⟩,
    mem_add_one_iff_of_normalizedMatrix 1 c hi hc, ?_, h₀⟩
  intro D
  let C := (Set.toFinite D).toFinset
  have hd : (C : Set α) = D := Set.Finite.coe_toFinset _
  rw [← hd]
  exact ⟨fun h => ⟨0, h₀ C h⟩, fun ⟨a, ha⟩ => ((hb a _).mp ha).1⟩

theorem GateSystem.exists_equations_of_linear {Λ A T : Type}
    [Finite Λ] [Finite A] [Finite T] {S : GateSystem Λ A T} {hS : S.IsAdmissible}
    {p : ℕ} (h : p ∈ linearCharacteristicSet (S.matroid hS))
    {d : GatePoint Λ A T} (hd : ¬ GatePoint.IsLinePoint d) :
    ∃ (L : Type) (_ : Field L) (w : Λ → ℤ) (c : Λ → L),
      ringChar L = p ∧ S.SatisfiesHomogeneousEquations 1 w c := by
  classical
  let : Fintype (GatePoint Λ A T) := Fintype.ofFinite _
  obtain ⟨L, _, m, v, rfl, hv⟩ := h
  have hw (B : Finset (GatePoint Λ A T)) :
      (S.matroid hS).IsBase ↑B ↔ Function.Bijective (restrictTo (rowSpace v) ↑B) := by
    rw [isBase_iff_of_linear (M := S.matroid hS) rfl hv, bijective_restrictTo_rowSpace_iff]
  obtain ⟨r, V, hV, hσ, hM, -⟩ := exists_identity_shift_of_bijective hw
  obtain ⟨w, c, hc⟩ := exists_homogeneousEquations_of_isFlock hV hM hσ hd
  exact ⟨L, inferInstance, w, c, rfl, hc⟩

end B0181
