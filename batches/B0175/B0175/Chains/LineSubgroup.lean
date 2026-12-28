module

public import B0175.Chains.CrossPair
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section

namespace B0175

open Polynomial Lueck

theorem hasPowerIndex_iInf {Γ ι : Type*} [Group Γ] [Fintype ι] {p : ℕ} [Fact p.Prime]
    (N : ι → Subgroup Γ) [∀ i, (N i).Normal] (h : ∀ i, HasPowerIndex p (N i)) :
    HasPowerIndex p (⨅ i, N i) := by
  classical
  suffices H : ∀ s : Finset ι, (s.inf N).Normal ∧ HasPowerIndex p (s.inf N) by
    rw [← Finset.inf_univ_eq_iInf]
    exact (H _).2
  intro s
  refine Finset.induction_on s ⟨by rw [Finset.inf_empty]; infer_instance, ⟨0, by simp⟩⟩ ?_
  intro i s _ ih
  obtain ⟨h1, h2⟩ := ih
  rw [Finset.inf_insert]
  exact ⟨inferInstance, (h i).inf h2⟩

theorem H_le_ker_of_u₁ (S : Lueck.Setting) {Q : Type*} [Group Q] (θ : S.G →* Q)
    (h : ∀ t, θ (S.u₁ t) = 1) : S.H ≤ θ.ker := by
  intro g hg
  have e : θ = (θ.comp Monoid.Coprod.inr).comp Monoid.Coprod.snd := by
    refine Monoid.Coprod.hom_ext (MonoidHom.ext fun t => ?_) (MonoidHom.ext fun t => ?_)
    · simpa [Setting.u₁] using h (Multiplicative.toAdd t)
    · simp
  have hg' : Monoid.Coprod.snd g = 1 := by
    have hg2 : S.position g = 1 := hg
    have := congrArg Prod.snd hg2
    simpa [Setting.position] using this
  rw [MonoidHom.mem_ker, e, MonoidHom.comp_apply, hg', map_one]

theorem H_le_ker_of_u₂ (S : Lueck.Setting) {Q : Type*} [Group Q] (θ : S.G →* Q)
    (h : ∀ t, θ (S.u₂ t) = 1) : S.H ≤ θ.ker := by
  intro g hg
  have e : θ = (θ.comp Monoid.Coprod.inl).comp Monoid.Coprod.fst := by
    refine Monoid.Coprod.hom_ext (MonoidHom.ext fun t => ?_) (MonoidHom.ext fun t => ?_)
    · simp
    · simpa [Setting.u₂] using h (Multiplicative.toAdd t)
  have hg' : Monoid.Coprod.fst g = 1 := by
    have hg2 : S.position g = 1 := hg
    have := congrArg Prod.fst hg2
    simpa [Setting.position] using this
  rw [MonoidHom.mem_ker, e, MonoidHom.comp_apply, hg', map_one]

variable (S : Lueck.Setting) {P : Type*} [Group P]

noncomputable def labelTranslation (c : P) :
    Monoid.CoprodI (fun _ : P × Bool => Multiplicative S.F) →*
      Monoid.CoprodI fun _ : P × Bool => Multiplicative S.F :=
  Monoid.CoprodI.lift fun f =>
    Monoid.CoprodI.of (M := fun _ : P × Bool => Multiplicative S.F) (i := (c * f.1, f.2))

theorem labelTranslation_of (c : P) (f : P × Bool) (t : Multiplicative S.F) :
    labelTranslation S c (Monoid.CoprodI.of (i := f) t) =
      Monoid.CoprodI.of (M := fun _ : P × Bool => Multiplicative S.F) (i := (c * f.1, f.2)) t := by
  simp [labelTranslation]

theorem labelTranslation_one : labelTranslation S (1 : P) = MonoidHom.id _ :=
  Monoid.CoprodI.ext_hom _ _ fun f => MonoidHom.ext fun t => by
    simp [labelTranslation_of]

theorem labelTranslation_comp (c c' : P) :
    (labelTranslation S c).comp (labelTranslation S c') = labelTranslation S (c * c') :=
  Monoid.CoprodI.ext_hom _ _ fun f => MonoidHom.ext fun t => by
    simp [labelTranslation_of, mul_assoc]

theorem labelTranslation_one_comp_eraseFactors_empty :
    (labelTranslation S (1 : P)).comp (eraseFactors ∅) = MonoidHom.id _ :=
  Monoid.CoprodI.ext_hom _ _ fun f => MonoidHom.ext fun t => by
    simp [labelTranslation_of, eraseFactors]

theorem eraseFactors_comp_labelTranslation (c : P) (s : Set (P × Bool)) :
    (eraseFactors s).comp (labelTranslation S c) =
      (labelTranslation S c).comp
        (eraseFactors ((fun f : P × Bool => (c * f.1, f.2)) ⁻¹' s)) := by
  classical
  refine Monoid.CoprodI.ext_hom _ _ fun f => MonoidHom.ext fun t => ?_
  by_cases hf : (c * f.1, f.2) ∈ s
  · simp [labelTranslation_of, eraseFactors, hf]
  · simp [labelTranslation_of, eraseFactors, hf]

variable {K : Type*} [Field K] [Algebra S.F K]

noncomputable def lineSubgroup (ℓ : P × Bool → K) (m : ℕ) :
    Subgroup (Monoid.CoprodI fun _ : P × Bool => Multiplicative S.F) :=
  ⨅ cs : P × Set (P × Bool),
    ((reductionModPow m).comp ((lineRepresentation (letterCoefficient S K) ℓ).comp
      ((labelTranslation S cs.1).comp (eraseFactors cs.2)))).ker

variable (ℓ : P × Bool → K) (m : ℕ)

theorem lineSubgroup_le_ker (c : P) (s : Set (P × Bool)) :
    lineSubgroup S ℓ m ≤ ((reductionModPow m).comp
      ((lineRepresentation (letterCoefficient S K) ℓ).comp
        ((labelTranslation S c).comp (eraseFactors s)))).ker :=
  iInf_le _ (c, s)

theorem lineSubgroup_le_ker_one :
    lineSubgroup S ℓ m ≤
      ((reductionModPow m).comp (lineRepresentation (letterCoefficient S K) ℓ)).ker := by
  have h := lineSubgroup_le_ker S ℓ m 1 ∅
  rwa [labelTranslation_one_comp_eraseFactors_empty, MonoidHom.comp_id] at h

instance lineSubgroup_normal : (lineSubgroup S ℓ m).Normal := by
  unfold lineSubgroup
  exact ⟨fun n hn g => Subgroup.mem_iInf.2 fun cs =>
    (MonoidHom.normal_ker _).conj_mem _ (Subgroup.mem_iInf.1 hn cs) g⟩

theorem hasPowerIndex_lineSubgroup [Finite P] [Finite K] :
    HasPowerIndex S.p (lineSubgroup S ℓ m) := by
  classical
  have := Fintype.ofFinite P
  have : CharP K S.p := charP_of_injective_algebraMap (algebraMap S.F K).injective S.p
  unfold lineSubgroup
  refine hasPowerIndex_iInf _ fun cs => ?_
  exact hasPowerIndex_ker_reductionModPow S.p _
    (fun g => coefficientMatrix_lineRepresentation_zero (letterCoefficient S K) ℓ
      (((labelTranslation S cs.1).comp (eraseFactors cs.2)) g)) m

theorem labelTranslation_mem_lineSubgroup (c' : P) {g : Monoid.CoprodI fun _ : P × Bool =>
    Multiplicative S.F} (hg : g ∈ lineSubgroup S ℓ m) :
    labelTranslation S c' g ∈ lineSubgroup S ℓ m := by
  refine Subgroup.mem_iInf.2 fun ⟨c, s⟩ => ?_
  have h := lineSubgroup_le_ker S ℓ m (c * c')
    ((fun f : P × Bool => (c' * f.1, f.2)) ⁻¹' s) hg
  rw [MonoidHom.mem_ker] at h ⊢
  rw [← labelTranslation_comp S c c'] at h
  have e := DFunLike.congr_fun (eraseFactors_comp_labelTranslation S c' s) g
  simp only [MonoidHom.comp_apply] at h e ⊢
  rw [e]
  exact h

theorem crossEmbedding_comp (c : P) (s : Set (P × Bool)) (x y : P) (hx : (x, false) ∉ s)
    (hy : (y, true) ∉ s) :
    ((labelTranslation S c).comp (eraseFactors s)).comp (crossEmbedding S x y) =
      crossEmbedding S (c * x) (c * y) := by
  classical
  refine Monoid.Coprod.hom_ext (MonoidHom.ext fun t => ?_) (MonoidHom.ext fun t => ?_)
  · simp [crossEmbedding, eraseFactors, hx, labelTranslation_of]
  · simp [crossEmbedding, eraseFactors, hy, labelTranslation_of]

theorem comap_crossEmbedding_lineSubgroup (hℓ : Function.Injective ℓ) (hm : 2 ≤ m) (x y : P) :
    (lineSubgroup S ℓ m).comap (crossEmbedding S x y) = S.N m := by
  classical
  have hne : ∀ a b : P, ℓ (a, false) ≠ ℓ (b, true) := fun a b h => by
    simpa using hℓ h
  apply le_antisymm
  · intro g hg
    have h := lineSubgroup_le_ker_one S ℓ m (Subgroup.mem_comap.1 hg)
    rw [← ker_crossEmbedding S ℓ (hne x y) m]
    simp only [MonoidHom.mem_ker, MonoidHom.comp_apply] at h ⊢
    exact h
  · intro g hg
    refine Subgroup.mem_comap.2 (Subgroup.mem_iInf.2 fun ⟨c, s⟩ => ?_)
    by_cases hx : (x, false) ∈ s
    · have h := H_le_ker_of_u₁ S ((reductionModPow m).comp
        ((lineRepresentation (letterCoefficient S K) ℓ).comp
          (((labelTranslation S c).comp (eraseFactors s)).comp (crossEmbedding S x y))))
        (fun t => by simp [crossEmbedding, eraseFactors, hx, Setting.u₁])
        (Setting.N_le_H (S := S) hm hg)
      simp only [MonoidHom.mem_ker, MonoidHom.comp_apply] at h ⊢
      exact h
    by_cases hy : (y, true) ∈ s
    · have h := H_le_ker_of_u₂ S ((reductionModPow m).comp
        ((lineRepresentation (letterCoefficient S K) ℓ).comp
          (((labelTranslation S c).comp (eraseFactors s)).comp (crossEmbedding S x y))))
        (fun t => by simp [crossEmbedding, eraseFactors, hy, Setting.u₂])
        (Setting.N_le_H (S := S) hm hg)
      simp only [MonoidHom.mem_ker, MonoidHom.comp_apply] at h ⊢
      exact h
    have h : g ∈ ((reductionModPow m).comp ((lineRepresentation (letterCoefficient S K) ℓ).comp
        (crossEmbedding S (c * x) (c * y)))).ker := by
      rw [ker_crossEmbedding S ℓ (hne _ _) m]
      exact hg
    rw [← crossEmbedding_comp S c s x y hx hy] at h
    simp only [MonoidHom.mem_ker, MonoidHom.comp_apply] at h ⊢
    exact h

theorem prod_notMem_lineSubgroup (hℓ : Function.Injective ℓ)
    (w : Monoid.CoprodI.Word fun _ : P × Bool => Multiplicative S.F) (hw : w.toList ≠ [])
    (hm : w.toList.length < m) : w.prod ∉ lineSubgroup S ℓ m := fun h =>
  reductionModPow_lineRepresentation_ne_one (letterCoefficient_injective S K) w
    (hℓ.injOn) hw hm (lineSubgroup_le_ker_one S ℓ m h)

theorem prod_ne_crossEmbedding_mul (hℓ : Function.Injective ℓ) (x y : P)
    (w : Monoid.CoprodI.Word fun _ : P × Bool => Multiplicative S.F)
    (hm : w.toList.length < m) (f : P × Bool) (hf : ∃ z ∈ w.toList, z.1 = f)
    (hfx : f ≠ (x, false)) (hfy : f ≠ (y, true)) (a : S.G)
    {g : Monoid.CoprodI fun _ : P × Bool => Multiplicative S.F} (hg : g ∈ lineSubgroup S ℓ m) :
    w.prod ≠ crossEmbedding S x y a * g := by
  classical
  intro h
  have hκ : (eraseFactors {f}).comp (crossEmbedding S x y) = crossEmbedding S x y := by
    refine Monoid.Coprod.hom_ext (MonoidHom.ext fun t => ?_) (MonoidHom.ext fun t => ?_)
    · simp [crossEmbedding, eraseFactors, Ne.symm hfx]
    · simp [crossEmbedding, eraseFactors, Ne.symm hfy]
  have h1 := lineSubgroup_le_ker_one S ℓ m hg
  have h2 := lineSubgroup_le_ker S ℓ m 1 {f} hg
  rw [MonoidHom.mem_ker] at h1 h2
  have e : (labelTranslation S (1 : P)).comp (eraseFactors {f}) = eraseFactors {f} :=
    Monoid.CoprodI.ext_hom _ _ fun f' => MonoidHom.ext fun t => by
      by_cases hf' : f' = f
      · subst hf'
        simp [eraseFactors]
      · simp [eraseFactors, hf', labelTranslation_of]
  rw [e] at h2
  simp only [MonoidHom.comp_apply] at h1 h2
  apply reductionModPow_lineRepresentation_ne_eraseFactors (letterCoefficient_injective S K) w
    hℓ.injOn hm {f} (by obtain ⟨z, hz, rfl⟩ := hf; exact ⟨z, hz, Set.mem_singleton _⟩)
  have ha := DFunLike.congr_fun hκ a
  simp only [MonoidHom.comp_apply] at ha
  rw [h]
  simp only [map_mul, h1, h2, ha]

noncomputable def lineLabels (P : Type*) [Finite P] : P × Bool → AlgebraicClosure S.F :=
  fun i => Infinite.natEmbedding _ (Finite.equivFin (P × Bool) i)

theorem lineLabels_injective (P : Type*) [Finite P] : Function.Injective (lineLabels S P) :=
  (Infinite.natEmbedding _).injective.comp (Fin.val_injective.comp (Finite.equivFin _).injective)

noncomputable abbrev LineField (P : Type*) [Finite P] :
    IntermediateField S.F (AlgebraicClosure S.F) :=
  IntermediateField.adjoin S.F (Set.range (lineLabels S P))

instance lineField_finite (P : Type*) [Finite P] : Finite (LineField S P) := by
  have : FiniteDimensional S.F (LineField S P) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  exact Module.finite_of_finite S.F

noncomputable def lineLabel (P : Type*) [Finite P] : P × Bool → LineField S P :=
  fun i => ⟨lineLabels S P i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

theorem lineLabel_injective (P : Type*) [Finite P] : Function.Injective (lineLabel S P) :=
  fun _ _ h => lineLabels_injective S P (congrArg Subtype.val h)

end B0175
