module

public import B0181.Flock.UniformShift
public import B0178.Flock.ValuatedMatroid

@[expose] public section

noncomputable section

open B0178

namespace B0181

open scoped Classical

variable {α K : Type} [Fintype α] [DecidableEq α] [Field K]
  {V : (α → ℤ) → Submodule K (α → K)} {r : ℕ} {M : Matroid α}

def normalizedMatrix (M : Matroid α) (ν : Finset α → ℤ) (σ : K ≃+* K)
    (c : Finset α → α → α → K) (a : α → ℤ) (B : Finset α) (i j : α) : K :=
  if j ∈ B then (if j = i then 1 else 0)
  else if insert j (B.erase i) ∈ initialBases M ν a then (σ ^ a i) (c B i j) else 0

theorem exists_normalizedMatrix (hV : IsFlock K r V)
    (hM : ∀ B : Set α, M.IsBase B ↔ ∃ a, Function.Bijective (restrictTo (V a) B))
    (σ : K ≃+* K) (hσ : ∀ a w, w ∈ V a ↔ σ ∘ w ∈ V (a + 1)) :
    ∃ c : Finset α → α → α → K, (∀ B i j, c B i j ≠ 0) ∧
      ∀ a (B : Finset α) (hB : Function.Bijective (restrictTo (V a) ↑B)) i, i ∈ B →
        normalizedRow hB i = normalizedMatrix M (flockValuation V r) σ c a B i := by
  let ν := flockValuation V r
  have he (B : Finset α) (i j : α) : ∃ c : K, c ≠ 0 ∧
      ∀ (a : α → ℤ) (hB : Function.Bijective (restrictTo (V a) ↑B)), i ∈ B → j ∉ B →
        insert j (B.erase i) ∈ initialBases M ν a → normalizedRow hB i j = (σ ^ a i) c := by
    by_cases h : M.IsBase ↑B ∧ i ∈ B ∧ j ∉ B ∧ M.IsBase ↑(insert j (B.erase i))
    · obtain ⟨hb, hi, hj, hc⟩ := h
      obtain ⟨b, hb', hb''⟩ := exists_initialBases_exchange
        (isMatroidValuation_flockValuation hV hM) hb hj
      have hB := (bijective_iff_mem_initialBases hV hM b B).mpr hb'
      have hC := (bijective_iff_mem_initialBases hV hM b _).mpr (hb'' i hi hc)
      have hn := (normalizedRow_ne_zero_iff hB hi hj).mpr hC
      refine ⟨(σ ^ (-b i)) (normalizedRow hB i j), (map_ne_zero_iff _ (σ ^ _).injective).mpr hn,
        fun a ha _ _ hac => ?_⟩
      have hca := (bijective_iff_mem_initialBases hV hM a _).mpr hac
      have hn' := (normalizedRow_ne_zero_iff ha hi hj).mpr hca
      have hd := (normalizedRow_ne_zero_iff_eq hV hB hi hj ((hM _).mp hc)).mp hn
      have hd' := (normalizedRow_ne_zero_iff_eq hV ha hi hj ((hM _).mp hc)).mp hn'
      rw [← RingAut.mul_apply, ← zpow_add, ← sub_eq_add_neg]
      exact normalizedRow_eq_zpow hV σ hσ hB ha (hd.trans hd'.symm)
    · refine ⟨1, one_ne_zero, fun a ha hi hj hc => ?_⟩
      exact (h ⟨(hM _).mpr ⟨a, ha⟩, hi, hj, hc.1⟩).elim
  choose c hn hc using he
  refine ⟨c, hn, fun a B hB i hi => funext fun j => ?_⟩
  unfold normalizedMatrix
  by_cases hj : j ∈ B
  · rw [ite_eq_left hj]
    exact normalizedRow_apply hB i hj
  rw [ite_eq_right hj]
  split_ifs with ht
  · exact hc B i j a hB hi hj ht
  · by_contra h
    exact ht ((bijective_iff_mem_initialBases hV hM a _).mp
      ((normalizedRow_ne_zero_iff hB hi hj).mp h))

omit [Fintype α] in
theorem sum_smul_normalizedRow {W : Submodule K (α → K)} {B : Finset α}
    (hB : Function.Bijective (restrictTo W ↑B)) {w : α → K} (hw : w ∈ W) :
    ∑ i ∈ B, w i • normalizedRow hB i = w := by
  have hm : ∑ i ∈ B, w i • normalizedRow hB i ∈ W :=
    W.sum_mem fun i _ => W.smul_mem _ (normalizedRow_mem hB i)
  suffices he : (⟨_, hm⟩ : W) = ⟨w, hw⟩ from congrArg Subtype.val he
  apply hB.1
  funext j
  change (∑ i ∈ B, w i • normalizedRow hB i : α → K) j = w j
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem j.val j.2]
  · simp [normalizedRow_apply hB _ j.2]
  · intro i _ hi
    simp [normalizedRow_apply hB _ j.2, hi.symm]

def matrixSpace (B : Finset α) (A : α → α → K) : Submodule K (α → K) :=
  Submodule.span K (A '' (B : Set α))

omit [Fintype α] in
theorem matrixSpace_normalizedRow {W : Submodule K (α → K)} {B : Finset α}
    (hB : Function.Bijective (restrictTo W ↑B)) :
    matrixSpace B (normalizedRow hB) = W := by
  apply le_antisymm
  · exact Submodule.span_le.mpr (by rintro _ ⟨i, -, rfl⟩; exact normalizedRow_mem hB i)
  · intro w hw
    rw [← sum_smul_normalizedRow hB hw]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, hi, rfl⟩)

theorem exists_matrixSpace_eq_flock (hV : IsFlock K r V)
    (hM : ∀ B : Set α, M.IsBase B ↔ ∃ a, Function.Bijective (restrictTo (V a) B))
    (σ : K ≃+* K) (hσ : ∀ a w, w ∈ V a ↔ σ ∘ w ∈ V (a + 1)) :
    ∃ c : Finset α → α → α → K, (∀ B i j, c B i j ≠ 0) ∧
      ∀ a B, B ∈ initialBases M (flockValuation V r) a →
        matrixSpace B (normalizedMatrix M (flockValuation V r) σ c a B) = V a := by
  obtain ⟨c, hn, hc⟩ := exists_normalizedMatrix hV hM σ hσ
  refine ⟨c, hn, fun a B h => ?_⟩
  have hb := (bijective_iff_mem_initialBases hV hM a B).mpr h
  have he : normalizedRow hb '' (B : Set α) =
      normalizedMatrix M (flockValuation V r) σ c a B '' (B : Set α) :=
    Set.EqOn.image_eq (fun i hi => hc a B hb i hi)
  exact (congrArg (Submodule.span K) he.symm).trans (matrixSpace_normalizedRow hb)

end B0181
