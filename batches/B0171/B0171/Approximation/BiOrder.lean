module

public import B0171.Magnus.Cone
public import B0171.MalcevNeumann.SemidirectProduct
public import B0171.MalcevNeumann.HughesFree
public import B0096.Construction.Collapse
public import Mathlib.SetTheory.Cardinal.Order

@[expose] public section

namespace B0171

open B0096

noncomputable section

section Pullback

variable {G H : Type*} [Group G] [Group H]

theorem IsPositiveCone.comap {P : Set H} (hP : IsPositiveCone P) (f : G →* H)
    (hf : Function.Injective f) : IsPositiveCone (f ⁻¹' P) where
  mul_mem a ha b hb := by
    show f (a * b) ∈ P
    rw [map_mul]
    exact hP.mul_mem _ ha _ hb
  one_notMem h := hP.one_notMem (by
    have h' : f 1 ∈ P := h
    rwa [map_one] at h')
  mem_or_inv_mem a ha := by
    have hfa : f a ≠ 1 := fun h => ha (hf (h.trans (map_one f).symm))
    rcases hP.mem_or_inv_mem _ hfa with h | h
    · exact Or.inl h
    · right
      show f a⁻¹ ∈ P
      rw [map_inv]
      exact h
  conj_mem a ha g := by
    show f (g * a * g⁻¹) ∈ P
    rw [map_mul, map_mul, map_inv]
    exact hP.conj_mem _ ha _

theorem exists_surjective_of_injective (f : G →* H) (hf : Function.Injective f)
    (hH : ∀ K : Subgroup H, K ≠ ⊥ → ∃ α : K →* Multiplicative ℤ, Function.Surjective α)
    (K : Subgroup G) (hK : K ≠ ⊥) : ∃ α : K →* Multiplicative ℤ, Function.Surjective α := by
  have hne : K.map f ≠ ⊥ := by
    intro h
    apply hK
    refine (Subgroup.eq_bot_iff_forall K).2 fun x hx => hf ?_
    have hx' : f x ∈ K.map f := Subgroup.mem_map_of_mem f hx
    rw [h, Subgroup.mem_bot] at hx'
    rw [hx', map_one]
  obtain ⟨α, hα⟩ := hH _ hne
  exact ⟨α.comp (K.equivMapOfInjective f hf).toMonoidHom,
    hα.comp (K.equivMapOfInjective f hf).surjective⟩

end Pullback

section FreeGroup

variable (ι : Type*)

theorem commutatorRelators_bot : commutatorRelators (⊥ : SimpleGraph ι) = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ ⟨_, _, h, _⟩ => (SimpleGraph.bot_adj _ _).1 h

def freeGroupEmbedding : FreeGroup ι →* RightAngledArtinGroup (⊥ : SimpleGraph ι) :=
  PresentedGroup.mk _

theorem freeGroupEmbedding_injective : Function.Injective (freeGroupEmbedding ι) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have h := PresentedGroup.mk_eq_one_iff.1 hx
  rw [commutatorRelators_bot] at h
  exact Subgroup.mem_bot.1
    (Subgroup.normalClosure_le_normal (N := ⊥) (Set.empty_subset _) h)

theorem exists_surjective_freeGroup (K : Subgroup (FreeGroup ι)) (hK : K ≠ ⊥) :
    ∃ α : K →* Multiplicative ℤ, Function.Surjective α := by
  classical
  exact exists_surjective_of_injective _ (freeGroupEmbedding_injective ι)
    (fun K' hK' => exists_surjective_int K' hK') K hK

variable [LinearOrder ι]

def freeGroupCone : Set (FreeGroup ι) :=
  freeGroupEmbedding ι ⁻¹' positiveCone (⊥ : SimpleGraph ι)

theorem isPositiveCone_freeGroupCone : IsPositiveCone (freeGroupCone ι) :=
  isPositiveCone_positiveCone.comap _ (freeGroupEmbedding_injective ι)

instance : LinearOrder (FreeGroup ι) :=
  (isPositiveCone_freeGroupCone ι).linearOrder

instance : MulLeftStrictMono (FreeGroup ι) :=
  (isPositiveCone_freeGroupCone ι).mulLeftStrictMono

instance : MulRightStrictMono (FreeGroup ι) :=
  (isPositiveCone_freeGroupCone ι).mulRightStrictMono

variable {ι} in
theorem mul_lt_mul_freeGroup (γ : FreeGroup ι) {a b : FreeGroup ι} (h : a < b) :
    γ * a < γ * b := by
  have h' : a⁻¹ * b ∈ freeGroupCone ι := h
  show (γ * a)⁻¹ * (γ * b) ∈ freeGroupCone ι
  simpa [mul_assoc] using h'

end FreeGroup

def WellOrdering (α : Type*) : Type _ := α

noncomputable instance (α : Type*) : LinearOrder (WellOrdering α) :=
  @IsWellOrder.linearOrder α WellOrderingRel WellOrderingRel.isWellOrder

def toWellOrdering {α : Type*} (a : α) : WellOrdering α := a

section Faces

variable {r : ℕ} {V : Type} [DecidableEq V] [MulAction (FreeGroup (Fin r)) V]
  {L : AbstractSimplicialComplex V} (hL : IsInvariant (FreeGroup (Fin r)) L)
  (hfree : ∀ (g : FreeGroup (Fin r)) (v : V), g • v = v → g = 1)

def faceKey (s : L.faces) : FreeGroup (Fin r) ×ₗ WellOrdering L.faces :=
  toLex (faceCoordinate hL s, toWellOrdering (faceRepresentative hL s))

theorem faceKey_injective : Function.Injective (faceKey hL) := by
  intro s t h
  have h' := Prod.ext_iff.1 (toLex.injective h)
  have h2 : faceRepresentative hL s = faceRepresentative hL t := h'.2
  rw [← faceSmul_faceCoordinate hL s, ← faceSmul_faceCoordinate hL t, h2]
  exact congrArg (fun γ => faceSmul hL γ (faceRepresentative hL t)) h'.1

abbrev faceOrder : LinearOrder L.faces :=
  LinearOrder.lift' (faceKey hL) (faceKey_injective hL)

include hfree in
theorem faceKey_faceSmul (γ : FreeGroup (Fin r)) (s : L.faces) :
    faceKey hL (faceSmul hL γ s) =
      toLex (γ * faceCoordinate hL s, toWellOrdering (faceRepresentative hL s)) := by
  rw [faceKey, faceCoordinate_faceSmul hL hfree, faceRepresentative_faceSmul]

include hfree in
theorem strictMono_faceSmul (γ : FreeGroup (Fin r)) :
    @StrictMono L.faces L.faces (faceOrder hL).toPreorder (faceOrder hL).toPreorder
      (faceSmul hL γ) := by
  intro s t h
  change faceKey hL s < faceKey hL t at h
  change faceKey hL (faceSmul hL γ s) < faceKey hL (faceSmul hL γ t)
  rw [faceKey_faceSmul hL hfree, faceKey_faceSmul hL hfree]
  unfold faceKey at h
  rw [Prod.Lex.toLex_lt_toLex] at h ⊢
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl (mul_lt_mul_freeGroup γ h)
  · exact Or.inr ⟨congrArg (γ * ·) h1, h2⟩

def artinCone : Set (RightAngledArtinGroup (subdivisionGraph L)) :=
  letI := faceOrder hL
  positiveCone (subdivisionGraph L)

theorem isPositiveCone_artinCone : IsPositiveCone (artinCone hL) := by
  let _ := faceOrder hL
  exact isPositiveCone_positiveCone

include hfree in
theorem artinAction_mem_artinCone (γ : FreeGroup (Fin r))
    {a : RightAngledArtinGroup (subdivisionGraph L)} (ha : a ∈ artinCone hL) :
    artinAction L hL γ a ∈ artinCone hL := by
  let _ := faceOrder hL
  exact ofIso_mem_positiveCone (subdivisionAut L hL γ) (strictMono_faceSmul hL hfree γ) ha

variable (Γ' : Subgroup (FreeGroup (Fin r)))

def subgroupCone : Set Γ' :=
  Γ'.subtype ⁻¹' freeGroupCone (Fin r)

theorem isPositiveCone_subgroupCone : IsPositiveCone (subgroupCone Γ') :=
  (isPositiveCone_freeGroupCone (Fin r)).comap _ Subtype.val_injective

def semidirectCone : Set (SemidirectGroup hL Γ') :=
  {g | g.right ∈ subgroupCone Γ' ∨ (g.right = 1 ∧ g.left ∈ artinCone hL)}

include hfree in
theorem isPositiveCone_semidirectCone : IsPositiveCone (semidirectCone hL Γ') :=
  isPositiveCone_semidirectProduct _ (isPositiveCone_artinCone hL) (isPositiveCone_subgroupCone Γ')
    fun h _ ha => artinAction_mem_artinCone hL hfree h ha

abbrev semidirectOrder : LinearOrder (SemidirectGroup hL Γ') :=
  (isPositiveCone_semidirectCone hL hfree Γ').linearOrder

include hfree in
theorem isTorsionFree_semidirectGroup : IsTorsionFree (SemidirectGroup hL Γ') := by
  let _ := semidirectOrder hL hfree Γ'
  have := (isPositiveCone_semidirectCone hL hfree Γ').mulLeftStrictMono
  have := (isPositiveCone_semidirectCone hL hfree Γ').mulRightStrictMono
  intro g n hn h
  by_contra hg
  exact pow_ne_one_of_biOrdered hg hn h

theorem locallyIndicable_semidirectGroup : LocallyIndicable (SemidirectGroup hL Γ') := by
  classical
  intro K _ hK
  refine exists_surjective_semidirectProduct _ (fun K' hK' => exists_surjective_int K' hK')
    (fun K' hK' => exists_surjective_of_injective Γ'.subtype Subtype.val_injective
      (exists_surjective_freeGroup (Fin r)) K' hK') K hK

include hfree in
theorem exists_isHughesFree (F : Type) [DivisionRing F] :
    ∃ (D : Type) (_ : DivisionRing D) (ι : MonoidAlgebra F (SemidirectGroup hL Γ') →+* D),
      IsHughesFree ι := by
  let _ := semidirectOrder hL hfree Γ'
  have := (isPositiveCone_semidirectCone hL hfree Γ').mulLeftStrictMono
  have := (isPositiveCone_semidirectCone hL hfree Γ').mulRightStrictMono
  exact ⟨MalcevNeumannSeries.embeddingField F (SemidirectGroup hL Γ'), inferInstance,
    MalcevNeumannSeries.malcevNeumannEmbedding F _, MalcevNeumannSeries.isHughesFree⟩

end Faces

end

end B0171
