module

public import B0192.Tree.Immersion
public import B0192.Tree.Transversal
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.Coset.Defs

@[expose] public section

namespace B0192

universe u

open MulAction SimpleGraph

namespace TreeAction

variable {H : Type u} [Group H] (T : TreeAction H)

theorem closure_stabilizers_eq_top {R : Finset T.V} (hR : T.IsRepresentativeTree R)
    (hE : T.EdgesCovered R) :
    Subgroup.closure (⋃ r ∈ R, (stabilizer H r : Set H)) = ⊤ := by
  set H₀ := Subgroup.closure (⋃ r ∈ R, (stabilizer H r : Set H))
  have hstab : ∀ r ∈ R, stabilizer H r ≤ H₀ := fun r hr s hs =>
    Subgroup.subset_closure (Set.mem_iUnion₂.2 ⟨r, hr, hs⟩)
  let M : Set T.V := {v | ∃ g ∈ H₀, ∃ r ∈ R, v = g • r}
  obtain ⟨⟨r₀, hr₀⟩⟩ := hR.2.nonempty
  have hall : ∀ v, v ∈ M := by
    intro v
    by_contra hv
    obtain ⟨q⟩ := T.isTree.connected.preconnected r₀ v
    obtain ⟨a, b, hab, ⟨g, hg, r, hr, rfl⟩, hb⟩ :=
      exists_adj_mem_not_mem M q ⟨1, H₀.one_mem, r₀, hr₀, (one_smul H r₀).symm⟩ hv
    have hadj : T.graph.Adj r (g⁻¹ • b) := by
      have := T.map_adj g⁻¹ hab
      rwa [inv_smul_smul] at this
    obtain ⟨s, hs, r', hr', -, e⟩ := hE r hr _ hadj
    exact hb ⟨g * s, H₀.mul_mem hg (hstab r hr hs), r', hr', by
      rw [mul_smul, ← e, smul_inv_smul]⟩
  refine eq_top_iff.2 fun h _ => ?_
  obtain ⟨g, hg, r, hr, e⟩ := hall (h • r₀)
  have hrr : r = r₀ := hR.1 r hr r₀ hr₀ (h⁻¹ * g) (by rw [mul_smul, ← e, inv_smul_smul])
  have hm : g⁻¹ * h ∈ stabilizer H r₀ := by
    rw [mem_stabilizer_iff, mul_smul, e, inv_smul_smul, hrr]
  have := H₀.mul_mem hg (hstab r₀ hr₀ hm)
  rwa [mul_inv_cancel_left] at this

variable (R : Finset T.V) (B : T.V → Subgroup H)

def developmentGraph : SimpleGraph (Σ r : (R : Set T.V), H ⧸ B r) where
  Adj z z' := T.graph.Adj z.1 z'.1 ∧
    ∃ g : H, z.2 = (g : H ⧸ B z.1) ∧ z'.2 = (g : H ⧸ B z'.1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.choose, h.2.choose_spec.2, h.2.choose_spec.1⟩⟩
  loopless := ⟨fun _ h => T.graph.loopless.irrefl _ h.1⟩

variable {B}

def developmentMap (hB : ∀ r ∈ R, B r ≤ stabilizer H r) (z : Σ r : (R : Set T.V), H ⧸ B r) :
    T.V :=
  Quotient.liftOn' z.2 (fun g => g • (z.1 : T.V)) fun a b hab => by
    rw [QuotientGroup.leftRel_apply] at hab
    have hm : a⁻¹ * b ∈ stabilizer H (z.1 : T.V) := hB _ z.1.2 hab
    rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at hm
    exact hm.symm

theorem developmentMap_mk (hB : ∀ r ∈ R, B r ≤ stabilizer H r) (r : (R : Set T.V)) (g : H) :
    T.developmentMap R hB ⟨r, (g : H ⧸ B r)⟩ = g • (r : T.V) :=
  rfl

def developmentHom (hB : ∀ r ∈ R, B r ≤ stabilizer H r) :
    T.developmentGraph R B →g T.graph where
  toFun := T.developmentMap R hB
  map_rel' := by
    intro z z' h
    obtain ⟨r, q⟩ := z
    obtain ⟨r', q'⟩ := z'
    obtain ⟨hadj, g, e, e'⟩ := h
    dsimp only at e e' hadj
    subst e e'
    exact T.map_adj g hadj

theorem developmentHom_isLocallyInjective (hR : T.IsRepresentativeTree R)
    (hB : ∀ r ∈ R, B r ≤ stabilizer H r)
    (hedge : ∀ r ∈ R, ∀ r' ∈ R, T.graph.Adj r r' → stabilizer H r ⊓ stabilizer H r' ≤ B r) :
    IsLocallyInjective (T.developmentHom R hB) := by
  intro z a b ha hb hf
  obtain ⟨r, q⟩ := z
  obtain ⟨r₁, q₁⟩ := a
  obtain ⟨r₂, q₂⟩ := b
  obtain ⟨hadj₁, g₁, e₁, e₁'⟩ := ha
  obtain ⟨hadj₂, g₂, e₂, e₂'⟩ := hb
  dsimp only at e₁ e₁' e₂ e₂' hadj₁ hadj₂
  subst e₁' e₂'
  have hq : ((g₁ : H) : H ⧸ B r) = g₂ := e₁.symm.trans e₂
  have hf' : g₁ • (r₁ : T.V) = g₂ • (r₂ : T.V) := hf
  have hr : r₁ = r₂ := by
    apply Subtype.ext
    refine hR.1 _ r₁.2 _ r₂.2 (g₂⁻¹ * g₁) ?_
    rw [mul_smul, hf', inv_smul_smul]
  subst hr
  have hmem : g₁⁻¹ * g₂ ∈ B r₁ := by
    refine hedge _ r₁.2 _ r.2 hadj₁.symm ⟨?_, hB _ r.2 (QuotientGroup.eq.1 hq)⟩
    show g₁⁻¹ * g₂ ∈ stabilizer H (r₁ : T.V)
    rw [mem_stabilizer_iff, mul_smul, ← hf', inv_smul_smul]
  exact congrArg (Sigma.mk r₁) (QuotientGroup.eq.2 hmem)

theorem developmentGraph_preconnected (hR : T.IsRepresentativeTree R)
    (hgen : Subgroup.closure (⋃ r ∈ R, (B r : Set H)) = ⊤) :
    (T.developmentGraph R B).Preconnected := by
  obtain ⟨r₀⟩ := hR.2.nonempty
  have step : ∀ (g : H) (r r' : (R : Set T.V)),
      (T.developmentGraph R B).Reachable ⟨r, (g : H ⧸ B r)⟩ ⟨r', (g : H ⧸ B r')⟩ := by
    intro g r r'
    let φ : T.graph.induce (R : Set T.V) →g T.developmentGraph R B :=
      ⟨fun x => ⟨x, (g : H ⧸ B x)⟩, fun h => ⟨h, g, rfl, rfl⟩⟩
    exact (hR.2.preconnected r r').map φ
  have key : ∀ g : H, ∀ r : (R : Set T.V),
      (T.developmentGraph R B).Reachable ⟨r₀, ((1 : H) : H ⧸ B r₀)⟩ ⟨r, (g : H ⧸ B r)⟩ := by
    intro g
    have hg : g ∈ Subgroup.closure (⋃ r ∈ R, (B r : Set H)) := by
      rw [hgen]
      exact Subgroup.mem_top g
    induction hg using Subgroup.closure_induction_right with
    | one => exact fun r => step 1 r₀ r
    | mul_right x _ y hy ih =>
      intro r
      obtain ⟨r₁, hr₁, hy₁⟩ := Set.mem_iUnion₂.1 hy
      have e : ((x * y : H) : H ⧸ B ((⟨r₁, hr₁⟩ : (R : Set T.V)) : T.V)) =
          (x : H ⧸ B ((⟨r₁, hr₁⟩ : (R : Set T.V)) : T.V)) := by
        rw [QuotientGroup.eq, mul_inv_rev, inv_mul_cancel_right, inv_mem_iff]
        exact hy₁
      have h1 := ih ⟨r₁, hr₁⟩
      have h2 := step (x * y) ⟨r₁, hr₁⟩ r
      rw [e] at h2
      exact h1.trans h2
    | mul_inv_cancel x _ y hy ih =>
      intro r
      obtain ⟨r₁, hr₁, hy₁⟩ := Set.mem_iUnion₂.1 hy
      have e : ((x * y⁻¹ : H) : H ⧸ B ((⟨r₁, hr₁⟩ : (R : Set T.V)) : T.V)) =
          (x : H ⧸ B ((⟨r₁, hr₁⟩ : (R : Set T.V)) : T.V)) := by
        rw [QuotientGroup.eq, mul_inv_rev, inv_inv, inv_mul_cancel_right]
        exact hy₁
      have h1 := ih ⟨r₁, hr₁⟩
      have h2 := step (x * y⁻¹) ⟨r₁, hr₁⟩ r
      rw [e] at h2
      exact h1.trans h2
  have hall : ∀ z, (T.developmentGraph R B).Reachable ⟨r₀, ((1 : H) : H ⧸ B r₀)⟩ z := by
    rintro ⟨r, q⟩
    induction q using QuotientGroup.induction_on with
    | H g => exact key g r
  exact fun z z' => (hall z).symm.trans (hall z')

theorem stabilizer_le_of_closure_eq_top (hR : T.IsRepresentativeTree R)
    (hB : ∀ r ∈ R, B r ≤ stabilizer H r)
    (hedge : ∀ r ∈ R, ∀ r' ∈ R, T.graph.Adj r r' → stabilizer H r ⊓ stabilizer H r' ≤ B r)
    (hgen : Subgroup.closure (⋃ r ∈ R, (B r : Set H)) = ⊤) :
    ∀ r ∈ R, stabilizer H r ≤ B r := by
  intro r hr g hg
  have hinj := injective_of_isLocallyInjective (T.developmentGraph_preconnected R hR hgen)
    T.isTree.isAcyclic _ (T.developmentHom_isLocallyInjective R hR hB hedge)
  have he : T.developmentHom R hB ⟨⟨r, hr⟩, (g : H ⧸ B r)⟩ =
      T.developmentHom R hB ⟨⟨r, hr⟩, ((1 : H) : H ⧸ B r)⟩ := by
    change g • r = (1 : H) • r
    rw [one_smul]
    exact hg
  have := hinj he
  rw [Sigma.mk.inj_iff] at this
  have hq := eq_of_heq this.2
  rw [QuotientGroup.eq, mul_one, inv_mem_iff] at hq
  exact hq

end TreeAction

end B0192
