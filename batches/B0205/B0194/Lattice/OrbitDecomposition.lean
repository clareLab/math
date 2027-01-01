module

public import B0194.Lattice.OrbitDimension

@[expose] public noncomputable section

namespace B0194

variable {G V ι A : Type*} [Group G] [MulAction G V] {J : A → Type*}
  (r : A → V) (e : (Σ a, J a) ≃ ι) (t : ∀ a, J a → G)
  (W : ∀ a, InvariantSubspace (J a) (MulAction.stabilizer G (r a)))

def orbitRestriction (a : A) (g : G) :
    L2 (ι × G) →L[ℂ] L2 (J a × MulAction.stabilizer G (r a)) :=
  (l2Restrict _ (orbitEmbedding_injective r e t a)).comp
    (rightTranslate g).toContinuousLinearEquiv.toContinuousLinearMap

def orbitSum : InvariantSubspace ι G :=
  ⟨⨅ a, ⨅ g : G, (W a).1.comap (orbitRestriction r e t a g).toLinearMap, by
    simp only [Submodule.coe_iInf]
    exact isClosed_iInter fun a => isClosed_iInter fun g =>
      (W a).2.1.preimage (orbitRestriction r e t a g).continuous, by
    intro k x hx
    simp only [Submodule.mem_iInf, Submodule.mem_comap] at hx ⊢
    intro a g
    change l2Restrict _ (orbitEmbedding_injective r e t a)
      (rightTranslate g (rightTranslate k x)) ∈ (W a).1
    rw [rightTranslate_rightTranslate]
    exact hx a (g * k)⟩

theorem mem_orbitSum (x : L2 (ι × G)) :
    x ∈ (orbitSum r e t W).1 ↔ ∀ a g, orbitRestriction r e t a g x ∈ (W a).1 := by
  simp only [orbitSum, Submodule.mem_iInf, Submodule.mem_comap]
  rfl

theorem orbitRestriction_one (a : A) (x : L2 (ι × G)) :
    orbitRestriction r e t a 1 x = l2Restrict _ (orbitEmbedding_injective r e t a) x := by
  change l2Restrict _ (orbitEmbedding_injective r e t a) (rightTranslate 1 x) = _
  rw [rightTranslate_one]

variable (label : ι → V) (hr : ∀ a b (g : G), g • r a = r b → a = b)
  (ht : ∀ a i, t a i • r a = label (e ⟨a, i⟩))

include ht in
theorem orbitEmbedding_smul (a : A) (p : J a × MulAction.stabilizer G (r a)) (g : G) :
    ((orbitEmbedding r e t a p).2 * g)⁻¹ • label (orbitEmbedding r e t a p).1 = g⁻¹ • r a := by
  change (t a p.1 * (p.2 : G) * g)⁻¹ • label (e ⟨a, p.1⟩) = g⁻¹ • r a
  rw [← ht, mul_inv_rev, mul_inv_rev, mul_smul, mul_smul, inv_smul_smul]
  exact congrArg (g⁻¹ • ·) (show (p.2 : G)⁻¹ • r a = r a from (p.2⁻¹).property)

include ht in
theorem l2Select_mem_orbitSum (v : V) (x : L2 (ι × G)) (hx : x ∈ (orbitSum r e t W).1) :
    l2Select {p : ι × G | p.2⁻¹ • label p.1 = v} x ∈ (orbitSum r e t W).1 := by
  rw [mem_orbitSum] at hx ⊢
  intro a g
  let S := {p : ι × G | p.2⁻¹ • label p.1 = v}
  have hm (p : J a × MulAction.stabilizer G (r a)) :
      ((orbitEmbedding r e t a p).1, (orbitEmbedding r e t a p).2 * g) ∈ S ↔ g⁻¹ • r a = v :=
    (congrArg (· = v) (orbitEmbedding_smul r e t label ht a p g)).to_iff
  by_cases h : g⁻¹ • r a = v
  · have he : orbitRestriction r e t a g (l2Select S x) = orbitRestriction r e t a g x := by
      refine lp.ext (funext fun p => ?_)
      exact (l2Select_apply _ _ _).trans (Set.indicator_of_mem ((hm p).mpr h) _)
    rw [he]
    exact hx a g
  · have he : orbitRestriction r e t a g (l2Select S x) = 0 := by
      refine lp.ext (funext fun p => ?_)
      exact (l2Select_apply _ _ _).trans (Set.indicator_of_notMem (mt (hm p).mp h) _)
    rw [he]
    exact (W a).1.zero_mem

include hr ht

theorem fibreSpace_orbitSum (a : A) :
    fibreSpace _ (orbitEmbedding_injective r e t a) (orbitSum r e t W).1 = (W a).1 := by
  ext x
  let E := l2Extend _ (orbitEmbedding_injective r e t a)
  change E x ∈ (orbitSum r e t W).1 ↔ x ∈ (W a).1
  rw [mem_orbitSum]
  constructor
  · intro hx
    have h := hx a 1
    rwa [orbitRestriction_one, show E = _ from rfl, l2Restrict_l2Extend] at h
  · intro hx b g
    by_cases h : g⁻¹ • r b = r a
    · have hba := hr b a _ h
      subst b
      have hg : g ∈ MulAction.stabilizer G (r a) := by
        change g • r a = r a
        exact (congrArg (g • ·) h.symm).trans (smul_inv_smul _ _)
      let k : MulAction.stabilizer G (r a) := ⟨g, hg⟩
      have he : orbitRestriction r e t a g (E x) = rightTranslate k x := by
        refine lp.ext (funext fun p => ?_)
        change (E x : ι × G → ℂ) (e ⟨a, p.1⟩, t a p.1 * (p.2 : G) * g) = _
        rw [mul_assoc]
        exact l2Extend_apply_self _ _ x (p.1, p.2 * k)
      rw [he]
      exact (W a).2.2 k x hx
    · have he : orbitRestriction r e t b g (E x) = 0 := by
        refine lp.ext (funext fun p => ?_)
        let q := orbitEmbedding r e t b p
        have hn : (q.1, q.2 * g) ∉ Set.range (orbitEmbedding r e t a) := by
          rw [range_orbitEmbedding r e t label hr ht]
          change (q.2 * g)⁻¹ • label q.1 ≠ r a
          exact fun he => h ((orbitEmbedding_smul r e t label ht b p g).symm.trans he)
        exact l2Extend_apply_of_not_mem _ (orbitEmbedding_injective r e t a) x
          (q.1, q.2 * g) fun z hz => hn ⟨z, hz⟩
      rw [he]
      exact (W b).1.zero_mem

variable [Fintype A] [∀ a, Fintype (J a)] [Fintype ι]

theorem dim_orbitSum :
    InvariantSubspace.dim (orbitSum r e t W) = ∑ a, InvariantSubspace.dim (W a) := by
  let X := orbitSum r e t W
  rw [InvariantSubspace.dim, vnDim_eq_sum_stabilizer r e t label hr ht X.1 X.2.2
    (l2Select_mem_orbitSum r e t W label ht) X.2.1]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [fibreSpace_orbitSum r e t W label hr ht]
  rfl

theorem orbitSum_eq (X : InvariantSubspace ι G)
    (hs : ∀ v, ∀ x ∈ X.1, l2Select {p : ι × G | p.2⁻¹ • label p.1 = v} x ∈ X.1)
    (he : ∀ a, fibreSpace _ (orbitEmbedding_injective r e t a) X.1 = (W a).1) :
    orbitSum r e t W = X := by
  symm
  apply InvariantSubspace.eq_of_le_of_dim_le
  · intro x hx
    rw [mem_orbitSum]
    intro a g
    rw [← he a]
    apply (mem_fibreSpace_iff _ _ _ _ _).mpr
    · exact ⟨_, X.2.2 g x hx, rfl⟩
    · rw [range_orbitEmbedding r e t label hr ht]
      exact hs _
  · rw [dim_orbitSum r e t W label hr ht, InvariantSubspace.dim,
      vnDim_eq_sum_stabilizer r e t label hr ht X.1 X.2.2 hs X.2.1]
    exact le_of_eq (Finset.sum_congr rfl fun a _ => by rw [he a]; rfl)

end B0194
