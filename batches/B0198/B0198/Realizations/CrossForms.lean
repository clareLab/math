module

public import B0198.Realizations.SkewForms
public import B0198.Galois.PairForms

@[expose] public section

noncomputable section

namespace B0198.Twists

open B0198.Arithmetic NumberField

section General

variable {F : Type} [Field F] [NumberField F] {L : Type} [Field L] [Algebra F L]
  [IsAlgClosure F L] {n : ℕ} (ρ : Representation ℚ_[2] Gal(L/F) (Space n))

omit [IsAlgClosure F L] in
theorem localMap_inl (C : LocalConditions L ρ) :
    LocalMap ρ (prodSelf ρ) pairInl C (pairConditions ρ C) := by
  intro v ψ u w huw hu
  let w2 := cocycleMap _ _ pairSnd (continuous_space _) (pairSnd_localTwist ρ v ψ) w
  have h2 : w2 = 0 := Subtype.ext (funext fun d => by
    change pairSnd (w.1 d) = 0
    rw [huw, pairSnd_inl])
  refine (mem_pairConditions ρ w u w2 (fun d => by rw [huw, pairFst_inl]) fun _ => rfl).mpr
    ⟨hu, ?_⟩
  rw [h2, Submodule.Quotient.mk_zero]
  exact zero_mem _

omit [IsAlgClosure F L] in
theorem localMap_inr (C : LocalConditions L ρ) :
    LocalMap ρ (prodSelf ρ) pairInr C (pairConditions ρ C) := by
  intro v ψ u w huw hu
  let w1 := cocycleMap _ _ pairFst (continuous_space _) (pairFst_localTwist ρ v ψ) w
  have h1 : w1 = 0 := Subtype.ext (funext fun d => by
    change pairFst (w.1 d) = 0
    rw [huw, pairFst_inr])
  refine (mem_pairConditions ρ w w1 u (fun _ => rfl) fun d => by rw [huw, pairSnd_inr]).mpr
    ⟨?_, hu⟩
  rw [h1, Submodule.Quotient.mk_zero]
  exact zero_mem _

theorem selmerRank_le_pair (S : Finset (PrimeIdeal F)) (C : LocalConditions L ρ)
    (a : SquareClass F) [FiniteDimensional ℚ_[2] (selmer L (prodSelf ρ) S (pairConditions ρ C) a)] :
    FiniteDimensional ℚ_[2] (selmer L ρ S C a) ∧
      selmerRank L ρ S C a ≤ selmerRank L (prodSelf ρ) S (pairConditions ρ C) a :=
  selmerRank_le ρ (prodSelf ρ) pairInl (fun g x => (prodSelf_inl ρ g x).symm) S C _
    (localMap_inl ρ C) a pairFst (pairFst_prodSelf ρ) pairFst_inl

theorem isGenerating_pair (S : Finset (PrimeIdeal F)) (C : LocalConditions L ρ)
    (a : SquareClass F) (z1 z2 : cocycles (twist ρ (quadraticCharacter L a)))
    (h1 : Submodule.Quotient.mk z1 ∈ selmer L ρ S C a)
    (h2 : Submodule.Quotient.mk z2 ∈ selmer L ρ S C a)
    (H : ∀ f1 f2 : Module.End ℚ_[2] (Space n), (∀ g x, f1 (ρ g x) = ρ g (f1 x)) →
      (∀ g x, f2 (ρ g x) = ρ g (f2 x)) → ∀ x, (∀ g, f1 (z1.1 g) + f2 (z2.1 g) =
        twist ρ (quadraticCharacter L a) g x - x) → f1 = 0 ∧ f2 = 0) :
    IsGenerating L (prodSelf ρ) S (pairConditions ρ C) a := by
  have hl : ∀ g x, pairInl (ρ g x) = prodSelf ρ g (pairInl x) := fun g x =>
    (prodSelf_inl ρ g x).symm
  have hr : ∀ g x, pairInr (ρ g x) = prodSelf ρ g (pairInr x) := fun g x =>
    (prodSelf_inr ρ g x).symm
  let Z1 := cocycleMap _ _ pairInl (continuous_space _) (twist_intertwine hl
    (quadraticCharacter L a)) z1
  let Z2 := cocycleMap _ _ pairInr (continuous_space _) (twist_intertwine hr
    (quadraticCharacter L a)) z2
  refine ⟨Z1 + Z2, ?_, ?_⟩
  · rw [Submodule.Quotient.mk_add]
    exact add_mem (mem_selmer_of_map hl (localMap_inl ρ C) z1 Z1 (fun _ => rfl) h1)
      (mem_selmer_of_map hr (localMap_inr ρ C) z2 Z2 (fun _ => rfl) h2)
  · rintro e he - he0 ⟨x, hx⟩
    apply he0
    have hZ1 : ∀ g, pairFst ((Z1 + Z2).1 g) = z1.1 g := fun g => by
      simp [Z1, Z2, cocycleMap_apply]
    have hZ2 : ∀ g, pairSnd ((Z1 + Z2).1 g) = z2.1 g := fun g => by
      simp [Z1, Z2, cocycleMap_apply]
    have key : ∀ p : Space (n + n) →ₗ[ℚ_[2]] Space n, (∀ g x, p (prodSelf ρ g x) = ρ g (p x)) →
        p ∘ₗ e ∘ₗ pairInl = 0 ∧ p ∘ₗ e ∘ₗ pairInr = 0 := by
      intro p hp
      refine H _ _ (block_commute ρ he hp hl) (block_commute ρ he hp hr) (p x) fun g => ?_
      have := congrArg p (hx g)
      rw [block_apply e p, hZ1, hZ2, map_sub, twist_intertwine hp] at this
      exact this
    obtain ⟨k1, k2⟩ := key pairFst (pairFst_prodSelf ρ)
    obtain ⟨k3, k4⟩ := key pairSnd (pairSnd_prodSelf ρ)
    exact eq_zero_of_blocks k1 k2 k3 k4

end General

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
  (A : AbelianRealization F L)

theorem equivariantStable_localKummer (hA : Equivariance A) (hF : Faltings A)
    (hK : KummerDescent A) : EquivariantStable A.rep A.localKummer :=
  fun f hf v ψ u w huw hu => localKummer_endSpan A hA hK (mem_endSpan_of_commute A hF f hf) v ψ
    u w huw hu

theorem weil_ne_zero (hP : Polarisation A) (hd : A.dimension ≠ 0) : A.weil ≠ 0 := by
  intro h
  let i : Fin (2 * A.dimension) := ⟨0, by omega⟩
  have := hP.2.1 (Pi.single i 1) fun y => by rw [h, LinearMap.zero_apply, LinearMap.zero_apply]
  have h1 := congrFun this i
  simp at h1

theorem subsingleton_space (hd : A.dimension = 0) : Subsingleton (Space (2 * A.dimension)) := by
  have : IsEmpty (Fin (2 * A.dimension)) := ⟨fun i => by have := i.2; omega⟩
  infer_instance

theorem kummer_eq_zero_of_dimension (hd : A.dimension = 0) (a : SquareClass F) (P : A.Points a) :
    A.kummer a P = 0 := by
  have := subsingleton_space A hd
  obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _ (A.kummer a P)
  rw [← hu, show u = 0 from Subtype.ext (funext fun _ => Subsingleton.elim _ _),
    Submodule.Quotient.mk_zero]

theorem finrank_points_of_dimension (hK : KummerDescent A) (hd : A.dimension = 0)
    (a : SquareClass F) : Module.finrank ℚ (A.Points a) = 0 := by
  by_contra h
  have : Nontrivial (A.Points a) := not_subsingleton_iff_nontrivial.mp fun hs =>
    h Module.finrank_zero_of_subsingleton
  obtain ⟨P, hP⟩ := exists_ne (0 : A.Points a)
  have := hK.2.1 a 1 (fun _ => P) (linearIndependent_unique_iff.mpr hP)
  exact linearIndependent_unique_iff.mp this (kummer_eq_zero_of_dimension A hd a P)

theorem selmerCorank_of_dimension (hd : A.dimension = 0) (a : SquareClass F) :
    A.selmerCorank a = 0 := by
  have := subsingleton_space A hd
  have : Subsingleton (H1 (twist A.rep (quadraticCharacter L a))) := by
    refine ⟨fun c c' => ?_⟩
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨u', rfl⟩ := Submodule.Quotient.mk_surjective _ c'
    rw [show u = u' from Subtype.ext (funext fun _ => Subsingleton.elim _ _)]
  exact Module.finrank_zero_of_subsingleton

variable {𝒜 : RealizationClass}

theorem cross_hypotheses (hE : SemisimpleAbelianHypotheses 𝒜) (hA : A ∈ 𝒜 F L)
    (hd : A.dimension ≠ 0) :
    GeneratingHypotheses L (prodSelf A.rep) A.badPrimes (pairConditions A.rep A.localKummer)
      (crossForm A.weil) :=
  pair_hypotheses A.rep (hE.continuity F L A hA) (hE.neronOggShafarevich F L A hA).1
    (hE.faltings F L A hA).1 (hE.neronOggShafarevich F L A hA).2
    (noFrobeniusSigns_of_weilBound A (hE.weilBound F L A hA))
    (equivariantStable_localKummer A (hE.equivariance F L A hA) (hE.faltings F L A hA)
      (hE.kummerDescent F L A hA))
    (weil_ne_zero A (hE.polarisation F L A hA) hd) (weil_antisymm A (hE.polarisation F L A hA))
    (hE.polarisation F L A hA).2.2.1 (hE.kummerIsotropy F L A hA)

theorem isGenerating_of_points (hA : Equivariance A) (hF : Faltings A) (hK : KummerDescent A)
    [FiniteDimensional ℚ A.Endomorphisms] (a : SquareClass F) (P Q : A.Points a)
    (hPQ : LinearIndependent A.Endomorphisms ![P, Q]) :
    IsGenerating L (prodSelf A.rep) A.badPrimes (pairConditions A.rep A.localKummer) a := by
  obtain ⟨z1, hz1⟩ := Submodule.Quotient.mk_surjective _ (A.kummer a P)
  obtain ⟨z2, hz2⟩ := Submodule.Quotient.mk_surjective _ (A.kummer a Q)
  refine isGenerating_pair A.rep A.badPrimes A.localKummer a z1 z2 (hz1 ▸ hK.1 a P)
    (hz2 ▸ hK.1 a Q) fun f1 f2 hf1 hf2 x hx => ?_
  let w1 := cocycleMap _ _ f1 (continuous_space f1) (twist_intertwine hf1 _) z1
  let w2 := cocycleMap _ _ f2 (continuous_space f2) (twist_intertwine hf2 _) z2
  have h0 : (Submodule.Quotient.mk (w1 + w2) : H1 (twist A.rep (quadraticCharacter L a))) = 0 :=
    (mk_eq_zero_iff _ _).mpr ⟨x, hx⟩
  rw [Submodule.Quotient.mk_add] at h0
  have := endSpan_eq_zero A hA hK a ![P, Q] hPQ ![z1, z2] ![w1, w2]
    (by simp [Fin.forall_fin_two, hz1, hz2]) ![f1, f2]
    (by simp [Fin.forall_fin_two, mem_endSpan_of_commute A hF f1 hf1,
      mem_endSpan_of_commute A hF f2 hf2])
    (by simp [Fin.forall_fin_two, w1, w2, cocycleMap_apply]) (by simpa using h0)
  exact ⟨by simpa using this 0, by simpa using this 1⟩

theorem endSpan_eq_smul (hD : Module.finrank ℚ A.Endomorphisms = 1)
    {f : Module.End ℚ_[2] (Space (2 * A.dimension))} (hf : f ∈ endSpan A) :
    ∃ c : ℚ_[2], f = c • 1 := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨x, rfl⟩ := hf
    obtain ⟨q, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' (1 : A.Endomorphisms) one_ne_zero).mp hD x
    exact ⟨q, by rw [endAction_smul, map_one]⟩
  | zero => exact ⟨0, by simp⟩
  | add f f' _ _ h h' =>
    obtain ⟨c, rfl⟩ := h
    obtain ⟨c', rfl⟩ := h'
    exact ⟨c + c', by rw [add_smul]⟩
  | smul r f _ h =>
    obtain ⟨c, rfl⟩ := h
    exact ⟨r * c, by rw [smul_smul]⟩

theorem isGenerating_of_classes (hF : Faltings A) (hD : Module.finrank ℚ A.Endomorphisms = 1)
    (a : SquareClass F) (z1 z2 : cocycles (twist A.rep (quadraticCharacter L a)))
    (h1 : Submodule.Quotient.mk z1 ∈ selmer L A.rep A.badPrimes A.localKummer a)
    (h2 : Submodule.Quotient.mk z2 ∈ selmer L A.rep A.badPrimes A.localKummer a)
    (hz : LinearIndependent ℚ_[2] ![(Submodule.Quotient.mk z1 :
      H1 (twist A.rep (quadraticCharacter L a))), Submodule.Quotient.mk z2]) :
    IsGenerating L (prodSelf A.rep) A.badPrimes (pairConditions A.rep A.localKummer) a := by
  refine isGenerating_pair A.rep A.badPrimes A.localKummer a z1 z2 h1 h2
    fun f1 f2 hf1 hf2 x hx => ?_
  obtain ⟨c1, rfl⟩ := endSpan_eq_smul A hD (mem_endSpan_of_commute A hF f1 hf1)
  obtain ⟨c2, rfl⟩ := endSpan_eq_smul A hD (mem_endSpan_of_commute A hF f2 hf2)
  have h0 : (Submodule.Quotient.mk (c1 • z1 + c2 • z2) :
      H1 (twist A.rep (quadraticCharacter L a))) = 0 :=
    (mk_eq_zero_iff _ _).mpr ⟨x, fun g => by simpa using hx g⟩
  rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul] at h0
  obtain ⟨e1, e2⟩ := LinearIndependent.pair_iff.mp hz c1 c2 h0
  exact ⟨by rw [e1, zero_smul], by rw [e2, zero_smul]⟩

end B0198.Twists
