module

public import B0198.Moment.Means.DecompositionCharacters
public import B0198.Moment.Means.DecompositionColours
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedLocalCondition

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open NumberField B0198.Arithmetic B0198.Twists B0198.RamifiedCharacters
open scoped Pointwise

section Homomorphisms

variable {H : Type} [Group H] [TopologicalSpace H] {M : Type} [AddCommGroup M] [Finite M]

theorem finite_twoTorsionHoms
    (hQ : {χ : H → ZMod 2 | IsLocallyConstant χ ∧ ∀ g h, χ (g * h) = χ g + χ h}.Finite) :
    {f : H → M | IsLocallyConstant f ∧ (∀ g h, f (g * h) = f g + f h) ∧
      ∀ g, 2 • f g = 0}.Finite := by
  classical
  let T : AddSubgroup M := (nsmulAddMonoidHom 2 : M →+ M).ker
  have hT : ∀ x : M, x ∈ T ↔ 2 • x = 0 := fun x => AddMonoidHom.mem_ker
  let _ : Module (ZMod 2) T := AddCommGroup.zmodModule fun x => Subtype.ext ((hT x.1).mp x.2)
  let ext : (T →+ ZMod 2) → M → ZMod 2 := fun l x => if hx : x ∈ T then l ⟨x, hx⟩ else 0
  set S := {f : H → M | IsLocallyConstant f ∧ (∀ g h, f (g * h) = f g + f h) ∧
      ∀ g, 2 • f g = 0}
  set Q := {χ : H → ZMod 2 | IsLocallyConstant χ ∧ ∀ g h, χ (g * h) = χ g + χ h}
  have hmem : ∀ f ∈ S, ∀ l : T →+ ZMod 2, ext l ∘ f ∈ Q := by
    intro f hf l
    refine ⟨hf.1.comp _, fun g h => ?_⟩
    have hg := (hT _).mpr (hf.2.2 g)
    have hh := (hT _).mpr (hf.2.2 h)
    have hgh := (hT _).mpr (hf.2.2 (g * h))
    simp only [Function.comp_apply, ext, hg, hh, hgh, ↓reduceDIte]
    rw [← map_add]
    congr 1
    exact Subtype.ext (hf.2.1 g h)
  have : Finite Q := hQ.to_subtype
  have : Finite (T →+ ZMod 2) := Finite.of_injective _ DFunLike.coe_injective
  refine Set.finite_coe_iff.mp (Finite.of_injective
    (fun f : S => fun l : T →+ ZMod 2 => (⟨ext l ∘ f.1, hmem f.1 f.2 l⟩ : Q))
    fun f f' he => ?_)
  apply Subtype.ext
  funext g
  have hf := (hT _).mpr (f.2.2.2 g)
  have hf' := (hT _).mpr (f'.2.2.2 g)
  have e : (⟨f.1 g, hf⟩ : T) = ⟨f'.1 g, hf'⟩ := by
    refine eq_of_forall_character fun l => ?_
    have := congrArg (fun χ : Q => χ.1 g) (congrFun he l)
    simpa [ext, hf, hf'] using this
  exact congrArg Subtype.val e

theorem finite_twoPowerHoms
    (hQ : {χ : H → ZMod 2 | IsLocallyConstant χ ∧ ∀ g h, χ (g * h) = χ g + χ h}.Finite)
    (N : ℕ) :
    {f : H → M | IsLocallyConstant f ∧ (∀ g h, f (g * h) = f g + f h) ∧
      ∀ g, 2 ^ N • f g = 0}.Finite := by
  induction N with
  | zero =>
    refine (Set.finite_singleton 0).subset ?_
    rintro f ⟨-, -, hf⟩
    funext g
    simpa using hf g
  | succ N ih =>
    classical
    set S := {f : H → M | IsLocallyConstant f ∧ (∀ g h, f (g * h) = f g + f h) ∧
      ∀ g, 2 ^ (N + 1) • f g = 0}
    have hE := finite_twoTorsionHoms (M := M) hQ
    let rep : (H → M) → H → M := fun φ => if h : ∃ f ∈ S, 2 • f = φ then h.choose else 0
    have hrep : ∀ f ∈ S, rep (2 • f) ∈ S ∧ 2 • rep (2 • f) = 2 • f := by
      intro f hf
      have h : ∃ f' ∈ S, 2 • f' = 2 • f := ⟨f, hf, rfl⟩
      simp only [rep, h, ↓reduceDIte]
      exact h.choose_spec
    refine Set.Finite.of_finite_image (f := fun f => (2 • f, f - rep (2 • f)))
      ((ih.prod hE).subset ?_) ?_
    · rintro _ ⟨f, hf, rfl⟩
      obtain ⟨hr, hr2⟩ := hrep f hf
      refine ⟨⟨hf.1.comp _, fun g h => ?_, fun g => ?_⟩, ⟨?_, fun g h => ?_, fun g => ?_⟩⟩
      · simp only [Pi.smul_apply, hf.2.1 g h, smul_add]
      · simp only [Pi.smul_apply, smul_smul, ← pow_succ, hf.2.2 g]
      · exact hf.1.comp₂ hr.1 fun u v => u - v
      · simp only [Pi.sub_apply, hf.2.1 g h, hr.2.1 g h]
        abel
      · have e := congrFun hr2 g
        simp only [Pi.smul_apply] at e
        simp only [Pi.sub_apply, smul_sub, e, sub_self]
    · intro f _ f' _ he
      obtain ⟨h1, h2⟩ := Prod.mk.inj he
      rw [h1] at h2
      exact sub_left_inj.mp h2

end Homomorphisms

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]

theorem finite_decompositionCocycles (p : PrimeIdeal F) {M : Type} [AddCommGroup M] [Finite M]
    {N : ℕ} (hM : ∀ x : M, 2 ^ N • x = 0) (act : decomposition L (.inl p) → M →+ M)
    (hone : ∀ x, act 1 x = x)
    (hopen : ∀ x, IsOpen {g : decomposition L (.inl p) | act g x = x}) :
    {z : decomposition L (.inl p) → M | IsLocallyConstant z ∧
      ∀ g h, z (g * h) = z g + act g (z h)}.Finite := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have : Normal F L := IsAlgClosure.normal F L
  set P := primeAbove L p with hPdef
  obtain ⟨hPp, hPl⟩ := primeAbove_spec (L := L) p
  have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot P
  have hDg : ∀ g : Gal(L/F), g ∈ decomposition L (.inl p) ↔ g • P = P := fun g => Iff.rfl
  set Ker : Set (decomposition L (.inl p)) := {g | ∀ x, act g x = x} with hKer
  have hKopen : IsOpen Ker := by
    have e : Ker = ⋂ x, {g | act g x = x} := by
      ext g
      simp [Ker]
    rw [e]
    exact isOpen_iInter_of_finite hopen
  obtain ⟨U, hU, hUK⟩ := isOpen_induced_iff.mp hKopen
  have h1U : (1 : Gal(L/F)) ∈ U := by
    have : (1 : decomposition L (.inl p)) ∈ Subtype.val ⁻¹' U := by
      rw [hUK]
      exact hone
    exact this
  obtain ⟨E, hEfin, hEnorm, hEU⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal F L U).mp (hU.mem_nhds h1U)
  have := hEfin
  have := hEnorm
  have : IsGalois F E := {}
  have : NumberField E := NumberField.of_module_finite F E
  have : IsAlgClosure E L :=
    ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) E⟩
  set HE := MulAction.stabilizer Gal(L/E) P
  have hφmem : ∀ h : HE,
      ((E.fixingSubgroupEquiv.symm h.1 : E.fixingSubgroup) : Gal(L/F)) ∈
        decomposition L (.inl p) := by
    intro h
    rw [hDg]
    have e := smul_ideal_fixingSubgroupEquiv E (E.fixingSubgroupEquiv.symm h.1).2 P
    rw [Subtype.coe_eta, MulEquiv.apply_symm_apply] at e
    rw [← e]
    exact h.2
  let φ : HE → decomposition L (.inl p) := fun h => ⟨_, hφmem h⟩
  have hφfix : ∀ h, (φ h).1 ∈ E.fixingSubgroup := fun h => (E.fixingSubgroupEquiv.symm h.1).2
  have hφker : ∀ h, φ h ∈ Ker := fun h => by
    have h' : φ h ∈ Subtype.val ⁻¹' U := hEU (hφfix h)
    rwa [hUK] at h'
  have hφmul : ∀ h h', φ (h * h') = φ h * φ h' := fun h h' => by
    apply Subtype.ext
    change ((E.fixingSubgroupEquiv.symm (h.1 * h'.1) : E.fixingSubgroup) : Gal(L/F)) = _
    rw [map_mul]
    rfl
  have hφcont : Continuous φ :=
    (((continuous_restriction (F := F) (L := L) E).comp
      continuous_subtype_val).subtype_val).subtype_mk _
  set Hom := {f : HE → M | IsLocallyConstant f ∧ (∀ g h, f (g * h) = f g + f h) ∧
      ∀ g, 2 ^ N • f g = 0}
  have hHom : Hom.Finite :=
    finite_twoPowerHoms (finite_stabilizerCharacters (K := E) P hP0) N
  have : Finite Hom := hHom.to_subtype
  have : Finite Gal(E/F) := inferInstance
  let rep : Gal(E/F) → decomposition L (.inl p) := fun σ =>
    if h : ∃ g : decomposition L (.inl p), AlgEquiv.restrictNormalHom E g.1 = σ then h.choose else 1
  set Z := {z : decomposition L (.inl p) → M | IsLocallyConstant z ∧
    ∀ g h, z (g * h) = z g + act g (z h)}
  have hzφ : ∀ z ∈ Z, (fun h => z (φ h)) ∈ Hom := by
    intro z hz
    refine ⟨hz.1.comp_continuous hφcont, fun g h => ?_, fun g => hM _⟩
    simp only
    rw [hφmul, hz.2, hφker g]
  refine Set.finite_coe_iff.mp (Finite.of_injective
    (fun z : Z => ((⟨fun h => z.1 (φ h), hzφ z.1 z.2⟩ : Hom), fun σ => z.1 (rep σ)))
    fun z z' he => ?_)
  obtain ⟨h1, h2⟩ := Prod.mk.inj he
  apply Subtype.ext
  funext g
  set σ := AlgEquiv.restrictNormalHom E g.1
  have hex : ∃ g' : decomposition L (.inl p), AlgEquiv.restrictNormalHom E g'.1 = σ := ⟨g, rfl⟩
  set r := rep σ with hr
  have hr' : r = hex.choose := by
    rw [hr]
    simp only [rep, hex, ↓reduceDIte]
  have hrres : AlgEquiv.restrictNormalHom E r.1 = σ := hr' ▸ hex.choose_spec
  have hn : (r⁻¹ * g).1 ∈ E.fixingSubgroup := by
    rw [← IntermediateField.restrictNormalHom_ker, MonoidHom.mem_ker, Subgroup.coe_mul,
      Subgroup.coe_inv, map_mul, map_inv, hrres, inv_mul_cancel]
  have hnstab : E.fixingSubgroupEquiv ⟨(r⁻¹ * g).1, hn⟩ ∈ HE := by
    change _ • P = P
    rw [smul_ideal_fixingSubgroupEquiv]
    exact (r⁻¹ * g).2
  have hφn : φ ⟨_, hnstab⟩ = r⁻¹ * g := by
    apply Subtype.ext
    change ((E.fixingSubgroupEquiv.symm (E.fixingSubgroupEquiv ⟨(r⁻¹ * g).1, hn⟩) :
      E.fixingSubgroup) : Gal(L/F)) = _
    rw [MulEquiv.symm_apply_apply]
  have hzn : z.1 (r⁻¹ * g) = z'.1 (r⁻¹ * g) := by
    have := congrArg (fun f : Hom => f.1 ⟨_, hnstab⟩) h1
    simpa only [hφn] using this
  have hzr : z.1 r = z'.1 r := congrFun h2 σ
  have hg : g = r * (r⁻¹ * g) := by group
  rw [hg, z.2.2, z'.2.2, hzn, hzr]

end B0198.Moment.Means
