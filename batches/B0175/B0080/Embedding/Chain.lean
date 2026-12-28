module

public import B0080.Chains.Basic
public import B0080.Elementary.Basic
public import B0080.Elementary.FG
public import B0080.GroupRing.Nilpotent
public import B0080.Kazhdan.Complex
public import B0080.Kazhdan.FiniteIndex
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.Schreier

@[expose] public section

namespace B0080

noncomputable section

open Matrix GroupApproximation MonoidAlgebra

section GroupRing

variable (p : ℕ) [Fact p.Prime] (P : Type) [Group P]

def unitHom : P →* (MonoidAlgebra (ZMod p) P)ˣ :=
  (Units.map (MonoidAlgebra.of (ZMod p) P)).comp (toUnits : P ≃* Pˣ).toMonoidHom

theorem unitHom_val (g : P) : (unitHom p P g : MonoidAlgebra (ZMod p) P) = single g 1 :=
  rfl

def augmentationKernel : Subgroup (elementaryGroup (Fin 3) (MonoidAlgebra (ZMod p) P)) :=
  (elementaryGroupMap (augmentation (ZMod p) P)).ker

def matrixEntry (g : augmentationKernel p P) (a b : Fin 3) : MonoidAlgebra (ZMod p) P :=
  (((g : elementaryGroup (Fin 3) (MonoidAlgebra (ZMod p) P)) :
    GL (Fin 3) (MonoidAlgebra (ZMod p) P)) : Matrix (Fin 3) (Fin 3) _) a b

theorem ext_matrixEntry {g h : augmentationKernel p P}
    (H : ∀ a b, matrixEntry p P g a b = matrixEntry p P h a b) : g = h :=
  Subtype.ext (Subtype.ext (Units.ext (Matrix.ext H)))

theorem augmentation_matrixEntry (g : augmentationKernel p P) (a b : Fin 3) :
    augmentation (ZMod p) P (matrixEntry p P g a b) =
      (1 : Matrix (Fin 3) (Fin 3) (ZMod p)) a b := by
  have h := congrArg (fun x : elementaryGroup (Fin 3) (ZMod p) =>
    ((x : GL (Fin 3) (ZMod p)) : Matrix (Fin 3) (Fin 3) (ZMod p)) a b) (MonoidHom.mem_ker.mp g.2)
  simpa [matrixEntry, elementaryGroupMap_apply, elementaryMatrixUnitMap] using h

instance : (augmentationKernel p P).FiniteIndex := by
  unfold augmentationKernel
  infer_instance

instance [hP : Group.FG P] : Group.FG (augmentationKernel p P) := by
  have : Monoid.FG P := hP
  have : Group.FG (elementaryGroup (Fin 3) (MonoidAlgebra (ZMod p) P)) :=
    elementaryGroup_finitelyGenerated_finiteField (k := ZMod p) 3 (by norm_num)
  infer_instance

theorem hasKazhdanPropertyT_augmentationKernel [Group.FG P] :
    HasKazhdanPropertyT.{0, 0} (augmentationKernel p P) := by
  have : CharP (MonoidAlgebra (ZMod p) P) p := charP_monoidAlgebra p
  exact hasKazhdanPropertyT_of_finiteIndex (augmentationKernel p P)
    (primeCharFinitelyGeneratedRingElementary_hasKazhdanPropertyT p Fact.out
      (MonoidAlgebra (ZMod p) P) (isFinitelyGeneratedRing_zmod p P inferInstance) 3 le_rfl)

theorem diagonalUnitHom_apply {R : Type*} [Ring R] (u : Rˣ) (a b : Fin 3) :
    ((diagonalUnitHom R u : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) a b =
      if a = b then (if a = 0 then (u : R) else 1) else 0 := by
  rw [diagonalUnitHom_val, Matrix.diagonal_apply]
  by_cases h1 : a = b
  · subst h1
    by_cases h2 : a = 0
    · subst h2
      simp
    · simp [h2]
  · simp [h1]

variable {F : Type*} [Group F]

def diagonalUnitEmbedding (ι₀ : F →* P) (hcomm : ∀ f, ι₀ f ∈ commutator P) :
    F →* augmentationKernel p P :=
  (((diagonalUnitHom (MonoidAlgebra (ZMod p) P)).comp ((unitHom p P).comp ι₀)).codRestrict
    (elementaryGroup (Fin 3) (MonoidAlgebra (ZMod p) P))
    (fun f => diagonalUnitHom_mem_of_mem_commutator (unitHom p P) (ι₀ f) (hcomm f))).codRestrict
    (augmentationKernel p P) (fun f => by
      apply MonoidHom.mem_ker.mpr
      apply Subtype.ext
      apply Units.ext
      refine Matrix.ext fun a b => ?_
      simp only [elementaryGroupMap_apply, elementaryMatrixUnitMap, MonoidHom.codRestrict_apply,
        MonoidHom.comp_apply, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
        RingHom.mapMatrix_apply, Matrix.map_apply, diagonalUnitHom_apply, OneMemClass.coe_one,
        Units.val_one, Matrix.one_apply, unitHom_val]
      split_ifs <;> simp [augmentation_single])

theorem matrixEntry_diagonalUnitEmbedding (ι₀ : F →* P) (hcomm : ∀ f, ι₀ f ∈ commutator P)
    (f : F) (a b : Fin 3) :
    matrixEntry p P (diagonalUnitEmbedding p P ι₀ hcomm f) a b =
      if a = b then (if a = 0 then single (ι₀ f) 1 else 1) else 0 := by
  show ((diagonalUnitHom (MonoidAlgebra (ZMod p) P) (unitHom p P (ι₀ f)) : GL (Fin 3) _) :
    Matrix (Fin 3) (Fin 3) (MonoidAlgebra (ZMod p) P)) a b = _
  rw [diagonalUnitHom_apply, unitHom_val]

theorem diagonalUnitEmbedding_injective (ι₀ : F →* P) (hcomm : ∀ f, ι₀ f ∈ commutator P)
    (hι₀ : Function.Injective ι₀) : Function.Injective (diagonalUnitEmbedding p P ι₀ hcomm) := by
  intro f g h
  have h1 := congrArg (fun x => matrixEntry p P x 0 0) h
  simp only [matrixEntry_diagonalUnitEmbedding] at h1
  exact hι₀ ((single_left_inj one_ne_zero).mp h1)

def reductionHom (N : Subgroup P) [N.Normal] :
    augmentationKernel p P →* (Matrix (Fin 3) (Fin 3) (MonoidAlgebra (ZMod p) (P ⧸ N)))ˣ :=
  (Units.map (mapDomainRingHom (ZMod p) (QuotientGroup.mk' N)).mapMatrix.toMonoidHom).comp
    ((elementaryGroup (Fin 3) (MonoidAlgebra (ZMod p) P)).subtype.comp
      (augmentationKernel p P).subtype)

theorem reductionHom_matrixEntry (N : Subgroup P) [N.Normal] (g : augmentationKernel p P)
    (a b : Fin 3) :
    ((reductionHom p P N g : (Matrix (Fin 3) (Fin 3) (MonoidAlgebra (ZMod p) (P ⧸ N)))ˣ) :
      Matrix (Fin 3) (Fin 3) (MonoidAlgebra (ZMod p) (P ⧸ N))) a b =
      mapDomain (QuotientGroup.mk' N) (matrixEntry p P g a b) :=
  rfl

theorem mem_ker_reductionHom (N : Subgroup P) [N.Normal] (g : augmentationKernel p P) :
    g ∈ (reductionHom p P N).ker ↔ ∀ a b : Fin 3,
      mapDomain (QuotientGroup.mk' N) (matrixEntry p P g a b) =
        (1 : Matrix (Fin 3) (Fin 3) (MonoidAlgebra (ZMod p) (P ⧸ N))) a b := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h a b
    rw [← reductionHom_matrixEntry, h]
    rfl
  · intro h
    apply Units.ext
    exact Matrix.ext fun a b => by rw [reductionHom_matrixEntry, h]; rfl

theorem augmentation_mapDomain {Q : Type*} [Group Q] (f : P →* Q) (x : MonoidAlgebra (ZMod p) P) :
    augmentation (ZMod p) Q (mapDomain f x) = augmentation (ZMod p) P x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mapDomain_add, map_add, map_add, hx, hy]
  | single a r => rw [mapDomain_single, augmentation_single, augmentation_single]

theorem isPGroup_range_reductionHom (N : Subgroup P) [N.Normal] [N.FiniteIndex]
    (hN : ∃ e, N.index = p ^ e) : IsPGroup p (reductionHom p P N).range := by
  obtain ⟨e, he⟩ := hN
  have hQ : IsPGroup p (P ⧸ N) := IsPGroup.of_card (n := e) he
  rintro ⟨_, g, rfl⟩
  obtain ⟨k, hk⟩ := exists_pow_eq_one_of_augmentation hQ
    ((reductionHom p P N g : (Matrix (Fin 3) (Fin 3) (MonoidAlgebra (ZMod p) (P ⧸ N)))ˣ) :
      Matrix (Fin 3) (Fin 3) (MonoidAlgebra (ZMod p) (P ⧸ N))) (fun a b => by
        rw [reductionHom_matrixEntry, augmentation_mapDomain, augmentation_matrixEntry,
          Matrix.one_apply])
  refine ⟨k, Subtype.ext (Units.ext ?_)⟩
  simpa using hk

theorem index_ker_reductionHom (N : Subgroup P) [N.Normal] [N.FiniteIndex]
    (hN : ∃ e, N.index = p ^ e) : ∃ e, (reductionHom p P N).ker.index = p ^ e := by
  rw [Subgroup.index_ker]
  exact IsPGroup.iff_card.mp (isPGroup_range_reductionHom p P N hN)

theorem ker_reductionHom_mono {N N' : Subgroup P} [N.Normal] [N'.Normal] (h : N' ≤ N) :
    (reductionHom p P N').ker ≤ (reductionHom p P N).ker := by
  intro g hg
  rw [mem_ker_reductionHom] at hg ⊢
  intro a b
  have hcomp : (QuotientGroup.mk' N : P →* P ⧸ N) =
      (QuotientGroup.map N' N (MonoidHom.id P) h).comp (QuotientGroup.mk' N') :=
    MonoidHom.ext fun _ => rfl
  have e1 := congrArg (fun φ : MonoidAlgebra (ZMod p) P →+* MonoidAlgebra (ZMod p) (P ⧸ N) =>
    φ (matrixEntry p P g a b)) (congrArg (mapDomainRingHom (ZMod p)) hcomp)
  simp only [mapDomainRingHom_comp, RingHom.comp_apply, mapDomainRingHom_apply] at e1
  rw [e1, hg a b, Matrix.one_apply, Matrix.one_apply]
  split_ifs
  · exact mapDomain_one _
  · exact mapDomain_zero _

theorem single_eq_one_iff {Q : Type*} [Group Q] (q : Q) :
    single q (1 : ZMod p) = 1 ↔ q = 1 := by
  rw [MonoidAlgebra.one_def]
  exact single_left_inj one_ne_zero

theorem eq_of_mapDomain_eq {N : Subgroup P} [N.Normal] {s : Set P}
    (hs : Set.InjOn (fun g : P => (g : P ⧸ N)) s) {x y : MonoidAlgebra (ZMod p) P}
    (hx : ↑x.coeff.support ⊆ s) (hy : ↑y.coeff.support ⊆ s)
    (h : mapDomain (QuotientGroup.mk' N) x = mapDomain (QuotientGroup.mk' N) y) : x = y := by
  apply MonoidAlgebra.coeff_injective
  exact Finsupp.mapDomain_injOn s hs hx hy (congrArg MonoidAlgebra.coeff h)

theorem eq_single_of_mapDomain_eq_single {N : Subgroup P} [N.Normal] {s : Set P}
    (hs : Set.InjOn (fun g : P => (g : P ⧸ N)) s) {x : MonoidAlgebra (ZMod p) P}
    (hx : ↑x.coeff.support ⊆ s) {q : P ⧸ N}
    (h : mapDomain (QuotientGroup.mk' N) x = single q 1) :
    ∃ u ∈ s, x = single u 1 ∧ (u : P ⧸ N) = q := by
  have hc : Finsupp.mapDomain (QuotientGroup.mk' N) x.coeff = Finsupp.single q 1 :=
    congrArg MonoidAlgebra.coeff h
  have hval : ∀ v ∈ x.coeff.support, (v : P ⧸ N) = q ∧ x.coeff v = 1 := by
    intro v hv
    have e : Finsupp.mapDomain (QuotientGroup.mk' N) x.coeff (v : P ⧸ N) = x.coeff v :=
      Finsupp.mapDomain_apply' s x.coeff hx hs (hx hv)
    rw [hc] at e
    have hne : x.coeff v ≠ 0 := Finsupp.mem_support_iff.mp hv
    rw [← e] at hne
    have h2 := Finsupp.single_apply_ne_zero.mp hne
    refine ⟨h2.1, ?_⟩
    rw [← e, h2.1, Finsupp.single_eq_same]
  have hne : x.coeff ≠ 0 := by
    intro h0
    have h1 : Finsupp.single q (1 : ZMod p) = 0 := by rw [← hc, h0, Finsupp.mapDomain_zero]
    exact one_ne_zero (Finsupp.single_eq_zero.mp h1)
  obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.mpr hne
  refine ⟨u, hx hu, ?_, (hval u hu).1⟩
  apply MonoidAlgebra.coeff_injective
  rw [MonoidAlgebra.coeff_single, Finsupp.eq_single_iff]
  refine ⟨fun v hv => ?_, (hval u hu).2⟩
  rw [Finset.mem_singleton]
  exact hs (hx hv) (hx hu) ((hval v hv).1.trans (hval u hu).1.symm)

def kernelChain (L : ℕ → Subgroup P) (hL : ∀ j, (L j).Normal) (j : ℕ) :
    Subgroup (augmentationKernel p P) :=
  haveI := hL j
  (reductionHom p P (L j)).ker

theorem kernelChain_normal (L : ℕ → Subgroup P) (hL : ∀ j, (L j).Normal) (j : ℕ) :
    (kernelChain p P L hL j).Normal := by
  have := hL j
  unfold kernelChain
  infer_instance

theorem index_kernelChain {L : ℕ → Subgroup P} (hL : IsResidualChain L)
    (hidx : ∀ j, ∃ e, (L j).index = p ^ e) (j : ℕ) :
    ∃ e, (kernelChain p P L hL.1 j).index = p ^ e := by
  have := hL.1 j
  have := hL.2.1 j
  exact index_ker_reductionHom p P (L j) (hidx j)

theorem kernelChain_antitone {L : ℕ → Subgroup P} (hL : IsResidualChain L) :
    Antitone (kernelChain p P L hL.1) := by
  intro i j hij
  have := hL.1 i
  have := hL.1 j
  exact ker_reductionHom_mono p P (hL.2.2.1 hij)

theorem diagonalUnitEmbedding_mem_kernelChain (ι₀ : F →* P) (hcomm : ∀ f, ι₀ f ∈ commutator P)
    {L : ℕ → Subgroup P} (hL : ∀ j, (L j).Normal) (j : ℕ) (f : F) :
    diagonalUnitEmbedding p P ι₀ hcomm f ∈ kernelChain p P L hL j ↔ ι₀ f ∈ L j := by
  have := hL j
  show _ ∈ (reductionHom p P (L j)).ker ↔ _
  rw [mem_ker_reductionHom]
  constructor
  · intro h
    have h00 := h 0 0
    rw [matrixEntry_diagonalUnitEmbedding, ite_eq_left rfl, ite_eq_left rfl, mapDomain_single,
      Matrix.one_apply_eq, single_eq_one_iff p] at h00
    exact (QuotientGroup.eq_one_iff _).mp h00
  · intro h a b
    rw [matrixEntry_diagonalUnitEmbedding, Matrix.one_apply]
    split_ifs with h1 h2
    · rw [mapDomain_single, single_eq_one_iff p]
      exact (QuotientGroup.eq_one_iff _).mpr h
    · exact mapDomain_one _
    · exact mapDomain_zero _

theorem mem_range_of_forall_mem_sup (ι₀ : F →* P) (hcomm : ∀ f, ι₀ f ∈ commutator P)
    {L : ℕ → Subgroup P} (hL : IsResidualChain L) (hrange : ⨅ j, (ι₀.range ⊔ L j) = ι₀.range)
    (g : augmentationKernel p P)
    (hg : ∀ j, g ∈ (diagonalUnitEmbedding p P ι₀ hcomm).range ⊔ kernelChain p P L hL.1 j) :
    g ∈ (diagonalUnitEmbedding p P ι₀ hcomm).range := by
  classical
  let s : Set P := insert 1 (⋃ a, ⋃ b, ↑(matrixEntry p P g a b).coeff.support)
  have hsupp : ∀ a b, ↑(matrixEntry p P g a b).coeff.support ⊆ s := fun a b _ hx =>
    Set.mem_insert_of_mem _ (Set.mem_iUnion₂.mpr ⟨a, b, hx⟩)
  have hone : ({1} : Set P) ⊆ s := Set.singleton_subset_iff.mpr (Set.mem_insert 1 _)
  have hs : s.Finite :=
    (Set.finite_iUnion fun a => Set.finite_iUnion fun b => Finset.finite_toSet _).insert 1
  obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.mp (hL.eventually_injOn hs)
  have key : ∀ j, j₀ ≤ j → ∃ f : F,
      (∀ a b, ¬(a = b ∧ a = 0) → matrixEntry p P g a b = if a = b then 1 else 0) ∧
      ∃ u ∈ s, matrixEntry p P g 0 0 = single u 1 ∧ (ι₀ f)⁻¹ * u ∈ L j := by
    intro j hj
    have := hL.1 j
    have := kernelChain_normal p P L hL.1 j
    have h := hg j
    rw [← SetLike.mem_coe, Subgroup.mul_normal, Set.mem_mul] at h
    obtain ⟨_, ⟨f, rfl⟩, k, hk, hgk⟩ := h
    have hk' : reductionHom p P (L j) k = 1 := hk
    have hent : ∀ a b, mapDomain (QuotientGroup.mk' (L j)) (matrixEntry p P g a b) =
        mapDomain (QuotientGroup.mk' (L j))
          (if a = b then (if a = 0 then single (ι₀ f) 1 else 1) else 0) := by
      intro a b
      rw [← reductionHom_matrixEntry, ← matrixEntry_diagonalUnitEmbedding p P ι₀ hcomm f,
        ← reductionHom_matrixEntry, ← hgk, map_mul, hk', mul_one]
    have hinj : Set.InjOn (fun x : P => (x : P ⧸ L j)) s := hj₀ j hj
    refine ⟨f, fun a b hab => ?_, ?_⟩
    · have h1 := hent a b
      have e : (if a = b then (if a = 0 then single (ι₀ f) 1 else 1) else 0 :
          MonoidAlgebra (ZMod p) P) = if a = b then 1 else 0 := by
        split_ifs with h2 h3
        · exact absurd ⟨h2, h3⟩ hab
        · rfl
        · rfl
      rw [e] at h1
      refine eq_of_mapDomain_eq p P hinj (hsupp a b) ?_ h1
      split_ifs
      · intro x hx
        rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single] at hx
        exact hone (by simpa using Finsupp.support_single_subset hx)
      · simp
    · have h1 := hent 0 0
      rw [ite_eq_left rfl, ite_eq_left rfl, mapDomain_single] at h1
      obtain ⟨u, hu, hx, hq⟩ := eq_single_of_mapDomain_eq_single p P hinj (hsupp 0 0) h1
      exact ⟨u, hu, hx, QuotientGroup.eq.mp hq.symm⟩
  obtain ⟨-, hoff, u, -, hx, -⟩ := key j₀ le_rfl
  have hmem : ∀ j, j₀ ≤ j → u ∈ ι₀.range ⊔ L j := by
    intro j hj
    obtain ⟨f, -, u', -, hx', hu'⟩ := key j hj
    have huu : u = u' := (single_left_inj one_ne_zero).mp (hx.symm.trans hx')
    subst huu
    have h := Subgroup.mul_mem_sup (show ι₀ f ∈ ι₀.range from ⟨f, rfl⟩) hu'
    rwa [mul_inv_cancel_left] at h
  have hu : u ∈ ι₀.range := by
    rw [← hrange, Subgroup.mem_iInf]
    intro j
    rcases le_total j₀ j with h | h
    · exact hmem j h
    · exact sup_le_sup_left (hL.2.2.1 h) _ (hmem j₀ le_rfl)
  obtain ⟨f, rfl⟩ := hu
  refine ⟨f, ext_matrixEntry p P fun a b => ?_⟩
  rw [matrixEntry_diagonalUnitEmbedding]
  by_cases h : a = b ∧ a = 0
  · obtain ⟨rfl, rfl⟩ := h
    rw [ite_eq_left rfl, ite_eq_left rfl, hx]
  · rw [hoff a b h]
    split_ifs with h1 h2
    · exact absurd ⟨h1, h2⟩ h
    · rfl
    · rfl

theorem comap_kernelChain (ι₀ : F →* P) (hcomm : ∀ f, ι₀ f ∈ commutator P)
    {L : ℕ → Subgroup P} (hL : ∀ j, (L j).Normal) (j : ℕ) :
    (kernelChain p P L hL j).comap (diagonalUnitEmbedding p P ι₀ hcomm) = (L j).comap ι₀ := by
  ext f
  rw [Subgroup.mem_comap, diagonalUnitEmbedding_mem_kernelChain, Subgroup.mem_comap]

theorem iInf_kernelChain (ι₀ : F →* P) (hcomm : ∀ f, ι₀ f ∈ commutator P)
    (hι₀ : Function.Injective ι₀) {L : ℕ → Subgroup P} (hL : IsResidualChain L)
    (hrange : ⨅ j, (ι₀.range ⊔ L j) = ι₀.range) : ⨅ j, kernelChain p P L hL.1 j = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  rw [Subgroup.mem_iInf] at hg
  obtain ⟨f, rfl⟩ := mem_range_of_forall_mem_sup p P ι₀ hcomm hL hrange g
    (fun j => Subgroup.mem_sup_right (hg j))
  have hf : ι₀ f ∈ ⨅ j, L j := Subgroup.mem_iInf.mpr fun j =>
    (diagonalUnitEmbedding_mem_kernelChain p P ι₀ hcomm hL.1 j f).mp (hg j)
  rw [hL.2.2.2, Subgroup.mem_bot] at hf
  rw [hι₀ (hf.trans (map_one ι₀).symm), map_one]

end GroupRing

end

end B0080
