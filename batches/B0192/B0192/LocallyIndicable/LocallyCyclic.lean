module

public import B0192.LocallyIndicable.Combination

@[expose] public section

namespace B0192

universe u

open MulAction SimpleGraph TreeAction

theorem locallyCyclicCombination : LocallyCyclicCombination.{u} := by
  intro G _ T hv he H hne hfg
  classical
  let T₁ := T.restrict H
  obtain ⟨S, hS⟩ := Group.isMulFG_iff.1 (show IsMulFG H from hfg)
  obtain ⟨x₀⟩ := T.isTree.connected.nonempty
  let W := T₁.orbitHull x₀
  have hW : ∀ (h : H) x, x ∈ W → h • x ∈ W := fun h x hx => T₁.smul_mem_orbitHull x₀ h hx
  have hWc := T₁.orbitHull_connected x₀
  let T₂ := T₁.subtree W hW hWc
  obtain ⟨F, hFW, hFcov⟩ := T₁.exists_finset_orbitHull x₀ S hS
  have hfin : ∃ F₂ : Finset T₂.V, ∀ v, ∃ g : H, ∃ f ∈ F₂, v = g • f := by
    refine ⟨(F.subtype (· ∈ W) : Finset W), fun v => ?_⟩
    obtain ⟨g, f, hf, e⟩ := hFcov (T₁.ofSubtree v : T₁.V) (T₁.ofSubtree v).2
    refine ⟨g, T₁.toSubtree hW hWc ⟨f, hFW f hf⟩, Finset.mem_subtype.2 hf, ?_⟩
    exact T₁.subtree_ext e
  obtain ⟨R, hR, hcov⟩ := T₂.exists_representativeTree hfin
  by_cases hE : T₂.EdgesCovered R
  swap
  · exact T₂.exists_surjective_of_not_edgesCovered hR hcov hE
  have hgen₀ := T₂.closure_stabilizers_eq_top hR hE
  obtain ⟨L, hLsub, hLgen⟩ : ∃ L : Finset H,
      (L : Set H) ⊆ ⋃ r ∈ R, (stabilizer H r : Set H) ∧ Subgroup.closure (L : Set H) = ⊤ := by
    have hs : ∀ s ∈ S, ∃ A : Finset H, (A : Set H) ⊆ ⋃ r ∈ R, (stabilizer H r : Set H) ∧
        s ∈ Subgroup.closure (A : Set H) := by
      intro s _
      refine exists_finset_subset_of_mem_closure ?_
      rw [hgen₀]
      exact Subgroup.mem_top s
    choose! A hA hsA using hs
    refine ⟨S.biUnion A, ?_, ?_⟩
    · intro x hx
      rw [Finset.coe_biUnion] at hx
      obtain ⟨s, hs, hx⟩ := Set.mem_iUnion₂.1 hx
      exact hA s hs hx
    · rw [eq_top_iff, ← hS, Subgroup.closure_le]
      intro s hs
      refine Subgroup.closure_mono ?_ (hsA s hs)
      exact Finset.coe_subset.2 (Finset.subset_biUnion_of_mem A hs)
  let ι : T₂.V → Type u := fun r => {r' // r' ∈ R.filter (fun r' => T₂.graph.Adj r r')}
  let E : ∀ r, ι r → Subgroup H := fun r i => stabilizer H r ⊓ stabilizer H (i : T₂.V)
  let Fr : T₂.V → Finset H := fun r => L.filter (· ∈ stabilizer H r)
  let B : T₂.V → Subgroup H := fun r =>
    Subgroup.closure ((Fr r : Set H) ∪ ⋃ i, (E r i : Set H))
  have hB : ∀ r ∈ R, B r ≤ stabilizer H r := by
    intro r _
    refine (Subgroup.closure_le _).2 (Set.union_subset ?_ ?_)
    · intro x hx
      exact (Finset.mem_filter.1 hx).2
    · exact Set.iUnion_subset fun i x hx => hx.1
  have hedgeB : ∀ r ∈ R, ∀ r' ∈ R, T₂.graph.Adj r r' →
      stabilizer H r ⊓ stabilizer H r' ≤ B r := by
    intro r _ r' hr' hadj x hx
    exact Subgroup.subset_closure (Or.inr (Set.mem_iUnion.2
      ⟨⟨r', Finset.mem_filter.2 ⟨hr', hadj⟩⟩, hx⟩))
  have hgenB : Subgroup.closure (⋃ r ∈ R, (B r : Set H)) = ⊤ := by
    rw [eq_top_iff, ← hLgen, Subgroup.closure_le]
    intro l hl
    obtain ⟨r, hr, hlr⟩ := Set.mem_iUnion₂.1 (hLsub hl)
    exact Subgroup.subset_closure (Set.mem_iUnion₂.2 ⟨r, hr,
      Subgroup.subset_closure (Or.inl (Finset.mem_filter.2 ⟨hl, hlr⟩))⟩)
  have hstab := T₂.stabilizer_le_of_closure_eq_top R hR hB hedgeB hgenB
  let toV : T₂.V → T.V := fun r => (T₁.ofSubtree r : T₁.V)
  have hstabG : ∀ (r : T₂.V) (s : H), s ∈ stabilizer H r ↔
      (s : G) ∈ stabilizer G (toV r) := by
    intro r s
    rw [T₁.mem_stabilizer_subtree_iff]
    exact Iff.rfl
  have hLI : ∀ r : T₂.V, IsLocallyIndicable (stabilizer H r) := by
    intro r
    let v : T.V := (T₁.ofSubtree r : T₁.V)
    let f : stabilizer H r →* stabilizer G v :=
      (H.subtype.comp (stabilizer H r).subtype).codRestrict (stabilizer G v)
        fun s => (hstabG r s).1 s.2
    exact isLocallyIndicable_of_injective f
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :))) (hv v)
  have hcomm : ∀ a b : T₂.V, T₂.graph.Adj a b → ∀ x ∈ stabilizer H a ⊓ stabilizer H b,
      ∀ e ∈ stabilizer H a ⊓ stabilizer H b, e ≠ 1 →
        ∃ p : ℤ, p ≠ 0 ∧ ∃ q : ℤ, x ^ p = e ^ q := by
    intro a b hab x hx e he' he1
    let va : T.V := (T₁.ofSubtree a : T₁.V)
    let vb : T.V := (T₁.ofSubtree b : T₁.V)
    have hadj : T.graph.Adj va vb := hab
    have hxG : (x : G) ∈ stabilizer G va ⊓ stabilizer G vb :=
      ⟨(hstabG a x).1 hx.1, (hstabG b x).1 hx.2⟩
    have heG : (e : G) ∈ stabilizer G va ⊓ stabilizer G vb :=
      ⟨(hstabG a e).1 he'.1, (hstabG b e).1 he'.2⟩
    have he1' : (⟨e, heG⟩ : ↥(stabilizer G va ⊓ stabilizer G vb)) ≠ 1 := by
      intro h
      apply he1
      exact Subtype.ext (congrArg Subtype.val h :)
    obtain ⟨p, hp, q, hpq⟩ :=
      exists_zpow_eq_zpow_of_isLocallyCyclic (he va vb hadj) ⟨x, hxG⟩ ⟨e, heG⟩ he1'
    refine ⟨p, hp, q, Subtype.ext ?_⟩
    have := congrArg Subtype.val hpq
    simpa using this
  have hchar : ∀ r ∈ R, stabilizer H r ≠ ⊥ →
      ∃ φ : H → ℚ, IsAddOn (stabilizer H r) φ ∧ ∃ g ∈ stabilizer H r, φ g ≠ 0 := by
    intro r hr hne'
    refine exists_isAddOn_ne_zero (stabilizer H r) hne'
      (exists_isAddOn_of_isLocallyIndicable (stabilizer H r) (hLI r)) (Fr r) (E r) ?_ ?_
    · intro i x hx e he' he1
      have hadj : T₂.graph.Adj r i := (Finset.mem_filter.1 i.2).2
      exact hcomm r i hadj x hx e he' he1
    · exact le_antisymm (hB r hr) (hstab r hr)
  choose! cr hcr gr hgr hgr0 using hchar
  let N : Finset T₂.V := R.filter (fun r => stabilizer H r ≠ ⊥)
  have hNR : ∀ r ∈ N, r ∈ R := fun r hr => (Finset.mem_filter.1 hr).1
  have hNne : ∀ r ∈ N, stabilizer H r ≠ ⊥ := fun r hr => (Finset.mem_filter.1 hr).2
  have hNnonempty : N.Nonempty := by
    by_contra hN
    rw [Finset.not_nonempty_iff_eq_empty] at hN
    apply hne
    have hbot : Subgroup.closure (⋃ r ∈ R, (stabilizer H r : Set H)) = ⊥ := by
      rw [Subgroup.closure_eq_bot_iff]
      intro x hx
      obtain ⟨r, hr, hxr⟩ := Set.mem_iUnion₂.1 hx
      by_contra hx1
      have hrN : r ∈ N := Finset.mem_filter.2 ⟨hr, fun h => hx1 (by
        rw [h] at hxr
        exact hxr)⟩
      rw [hN] at hrN
      exact Finset.notMem_empty r hrN
    rw [hgen₀] at hbot
    refine (Subgroup.eq_bot_iff_forall H).2 fun g hg => ?_
    have : (⟨g, hg⟩ : H) ∈ (⊤ : Subgroup H) := Subgroup.mem_top _
    rw [hbot, Subgroup.mem_bot] at this
    exact congrArg Subtype.val this
  have : Nonempty N := hNnonempty.coe_sort
  let Γ : SimpleGraph N :=
    { Adj := fun a b =>
        T₂.graph.Adj a b ∧ stabilizer H (a : T₂.V) ⊓ stabilizer H (b : T₂.V) ≠ ⊥
      symm := ⟨fun a b h => ⟨h.1.symm, by rw [inf_comm]; exact h.2⟩⟩
      loopless := ⟨fun a h => T₂.graph.loopless.irrefl _ h.1⟩ }
  have hΓ : Γ.IsAcyclic :=
    IsAcyclic.comap ⟨fun a => (a : T₂.V), fun h => h.1⟩ (fun a b h => Subtype.ext h)
      T₂.isTree.isAcyclic
  let ε : T₂.V → T₂.V → H := fun a b =>
    if h : ∃ x ∈ stabilizer H a ⊓ stabilizer H b, x ≠ 1 then h.choose else 1
  have hε : ∀ a b, stabilizer H a ⊓ stabilizer H b ≠ ⊥ →
      ε a b ∈ stabilizer H a ⊓ stabilizer H b ∧ ε a b ≠ 1 := by
    intro a b hab
    have h : ∃ x ∈ stabilizer H a ⊓ stabilizer H b, x ≠ 1 := by
      by_contra h
      apply hab
      rw [Subgroup.eq_bot_iff_forall]
      intro x hx
      by_contra hx1
      exact h ⟨x, hx, hx1⟩
    simp only [ε, h, ↓reduceDIte]
    exact h.choose_spec
  let f : Γ.edgeSet → (N → ℚ) →ₗ[ℚ] ℚ := fun e =>
    cr ((Quot.out e.1 : N × N).1 : T₂.V) (ε (Quot.out e.1 : N × N).1 (Quot.out e.1 : N × N).2) •
      LinearMap.proj (R := ℚ) (φ := fun _ : N => ℚ) (Quot.out e.1 : N × N).1 -
    cr ((Quot.out e.1 : N × N).2 : T₂.V) (ε (Quot.out e.1 : N × N).1 (Quot.out e.1 : N × N).2) •
      LinearMap.proj (R := ℚ) (φ := fun _ : N => ℚ) (Quot.out e.1 : N × N).2
  obtain ⟨l, hl0, hl⟩ := exists_ne_zero_forall_eq_zero Γ hΓ f
  have hcompat : ∀ a b : N, T₂.graph.Adj a b →
      stabilizer H (a : T₂.V) ⊓ stabilizer H (b : T₂.V) ≠ ⊥ →
      ∀ u ∈ stabilizer H (a : T₂.V) ⊓ stabilizer H (b : T₂.V), l a * cr a u = l b * cr b u := by
    intro a b hab hne' u hu
    have he : s(a, b) ∈ Γ.edgeSet := (SimpleGraph.mem_edgeSet Γ).2 ⟨hab, hne'⟩
    have h0 := hl ⟨s(a, b), he⟩
    simp only [f, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul] at h0
    have hps : s((Quot.out (s(a, b) : Sym2 N) : N × N).1,
        (Quot.out (s(a, b) : Sym2 N) : N × N).2) = s(a, b) := Quot.out_eq _
    have hca := hcr a (hNR a a.2) (hNne a a.2)
    have hcb := hcr b (hNR b b.2) (hNne b b.2)
    generalize Quot.out (s(a, b) : Sym2 N) = p at h0 hps
    rcases Sym2.eq_iff.1 hps with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at h0
      obtain ⟨hεm, hε1⟩ := hε a b hne'
      obtain ⟨q₁, hq₁, q₂, hq⟩ := hcomm a b hab u hu (ε a b) hεm hε1
      rw [IsAddOn.eq_div_mul hca hu.1 hεm.1 hq₁ hq, IsAddOn.eq_div_mul hcb hu.2 hεm.2 hq₁ hq]
      linear_combination ((q₂ : ℚ) / q₁) * h0
    · rw [h1, h2] at h0
      obtain ⟨hεm, hε1⟩ := hε b a (by rwa [inf_comm])
      obtain ⟨q₁, hq₁, q₂, hq⟩ := hcomm a b hab u hu (ε b a) ⟨hεm.2, hεm.1⟩ hε1
      rw [IsAddOn.eq_div_mul hca hu.1 hεm.2 hq₁ hq, IsAddOn.eq_div_mul hcb hu.2 hεm.1 hq₁ hq]
      linear_combination (-((q₂ : ℚ) / q₁)) * h0
  let c : T₂.V → H → ℚ := fun r s => if h : r ∈ N then l ⟨r, h⟩ * cr r s else 0
  have hadd : ∀ r ∈ R, IsAddOn (stabilizer H r) (c r) := by
    intro r hr
    by_cases h : r ∈ N
    · have hc : c r = l ⟨r, h⟩ • cr r := by
        funext s
        simp [c, h]
      rw [hc]
      exact IsAddOn.smul (hcr r hr (hNne r h)) _
    · have hc : c r = 0 := by
        funext s
        simp [c, h]
      rw [hc]
      exact IsAddOn.zero
  have hedgeR : ∀ r ∈ R, ∀ r' ∈ R, T₂.graph.Adj r r' →
      ∀ s ∈ stabilizer H r ⊓ stabilizer H r', c r s = c r' s := by
    intro r hr r' hr' hadj s hs
    by_cases hbot : stabilizer H r ⊓ stabilizer H r' = ⊥
    · have hs1 : s = 1 := by
        rw [hbot] at hs
        exact hs
      rw [hs1, IsAddOn.map_one (hadd r hr), IsAddOn.map_one (hadd r' hr')]
    · have hrN : r ∈ N := Finset.mem_filter.2 ⟨hr, fun h => hbot (by rw [h]; exact bot_inf_eq _)⟩
      have hr'N : r' ∈ N :=
        Finset.mem_filter.2 ⟨hr', fun h => hbot (by rw [h]; exact inf_bot_eq _)⟩
      simp only [c, hrN, hr'N, ↓reduceDIte]
      exact hcompat ⟨r, hrN⟩ ⟨r', hr'N⟩ hadj hbot s hs
  obtain ⟨χ, hχ⟩ := T₂.exists_monoidHom_of_representatives hR hcov hE c hadd hedgeR
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hl0
  have haR := hNR a a.2
  have hane := hNne a a.2
  have hval : Multiplicative.toAdd (χ (gr a)) = l a * cr a (gr a) := by
    rw [hχ a haR (gr a) (hgr a haR hane)]
    simp [c, a.2]
  refine exists_surjective_of_isAddOn_top S hS (fun h => Multiplicative.toAdd (χ h)) ?_ (gr a) ?_
  · intro x _ y _
    simp only [map_mul, toAdd_mul]
  · show Multiplicative.toAdd (χ (gr a)) ≠ 0
    rw [hval]
    exact mul_ne_zero ha (hgr0 a haR hane)

end B0192
