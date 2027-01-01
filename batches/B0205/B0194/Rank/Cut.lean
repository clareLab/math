module

public import B0194.Rank.Incidence
public import B0194.Lattice.InvariantSubspace

@[expose] public noncomputable section

namespace B0194

open scoped InnerProductSpace

section RestrictedRankNullity

variable {ι κ G : Type*} [Group G] [Fintype ι] [Fintype κ]

theorem vnDim_map_add_vnDim_ker_inf (T : L2 (κ × G) →L[ℂ] L2 (ι × G))
    (hT : CommutesWithRightTranslations T) (D : Submodule ℂ (L2 (κ × G)))
    (hD : IsClosed (D : Set (L2 (κ × G)))) (hDi : IsRightInvariant D) :
    vnDim (D.map (T : L2 (κ × G) →ₗ[ℂ] L2 (ι × G))) + vnDim (T.ker ⊓ D) = vnDim D := by
  have : CompleteSpace D := hD.completeSpace_coe
  let S : L2 (κ × G) →L[ℂ] L2 (ι × G) := T.comp D.starProjection
  have hS : CommutesWithRightTranslations S := hT.comp (starProjection_commutes D hDi)
  have hrange : S.range = D.map (T : L2 (κ × G) →ₗ[ℂ] L2 (ι × G)) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨D.starProjection x, D.starProjection_apply_mem x, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, ?_⟩
      show T (D.starProjection x) = T x
      rw [Submodule.starProjection_eq_self_iff.2 hx]
  have hker : S.ker = Dᗮ ⊔ (T.ker ⊓ D) := by
    apply le_antisymm
    · intro x hx
      have h1 : x - D.starProjection x ∈ Dᗮ := D.sub_starProjection_mem_orthogonal x
      have h2 : D.starProjection x ∈ T.ker ⊓ D := ⟨hx, D.starProjection_apply_mem x⟩
      have h3 := Submodule.add_mem_sup h1 h2
      rwa [sub_add_cancel] at h3
    · rw [sup_le_iff]
      constructor
      · intro x hx
        show T (D.starProjection x) = 0
        rw [starProjection_eq_zero_of_mem_orthogonal D hx, map_zero]
      · intro x hx
        show T (D.starProjection x) = 0
        rw [Submodule.starProjection_eq_self_iff.2 hx.2]
        exact hx.1
  have h1 := vnDim_range_add_vnDim_ker S hS
  have h2 := vnDim_orthogonal D
  have h3 : vnDim (Dᗮ ⊔ (T.ker ⊓ D)) = vnDim Dᗮ + vnDim (T.ker ⊓ D) :=
    vnDim_sup (Submodule.orthogonal_le inf_le_right)
  rw [hrange, hker, h3] at h1
  linarith

theorem vnRank_le_card_sub_add (M : Matrix ι κ (MonoidAlgebra ℂ G)) (D : Submodule ℂ (L2 (κ × G)))
    (hD : IsClosed (D : Set (L2 (κ × G)))) (hDi : IsRightInvariant D) :
    vnRank M ≤ Fintype.card κ - vnDim D +
      vnDim (D.map (convolveCLM M : L2 (κ × G) →ₗ[ℂ] L2 (ι × G))) := by
  have h1 := vnDim_range_add_vnDim_ker (convolveCLM M) (convolveCLM_commutes M)
  have h2 := vnDim_map_add_vnDim_ker_inf (convolveCLM M) (convolveCLM_commutes M) D hD hDi
  have h3 := vnDim_mono (G := G) (inf_le_left : (convolveCLM M).ker ⊓ D ≤ (convolveCLM M).ker)
  rw [vnRank_eq_vnDim, opRange_eq_range]
  linarith

theorem vnRank_eq_card_sub_add (M : Matrix ι κ (MonoidAlgebra ℂ G)) (D : Submodule ℂ (L2 (κ × G)))
    (hD : IsClosed (D : Set (L2 (κ × G)))) (hDi : IsRightInvariant D)
    (hP : (convolveCLM M).ker ≤ D) :
    vnRank M = Fintype.card κ - vnDim D +
      vnDim (D.map (convolveCLM M : L2 (κ × G) →ₗ[ℂ] L2 (ι × G))) := by
  have h1 := vnDim_range_add_vnDim_ker (convolveCLM M) (convolveCLM_commutes M)
  have h2 := vnDim_map_add_vnDim_ker_inf (convolveCLM M) (convolveCLM_commutes M) D hD hDi
  rw [inf_eq_left.2 hP] at h2
  rw [vnRank_eq_vnDim, opRange_eq_range]
  linarith

end RestrictedRankNullity

section Fibres

variable {α β : Type*}

theorem hasSum_l2Select_fibre (π : α → β) (v : L2 α) :
    HasSum (fun b => l2Select (π ⁻¹' {b}) v) v := by
  classical
  have h1 := lp.hasSum_single (p := 2) (by simp) v
  have h2 := h1.tsum_fiberwise π
  have key : ∀ b, ∑' a : π ⁻¹' {b}, (lp.single 2 (a : α) ((v : α → ℂ) a) : L2 α) =
      l2Select (π ⁻¹' {b}) v := by
    intro b
    have h3 := lp.hasSum_single (p := 2) (by simp) (l2Select (π ⁻¹' {b}) v)
    have h4 : (fun a : α => (lp.single 2 a ((l2Select (π ⁻¹' {b}) v : α → ℂ) a) : L2 α)) =
        (π ⁻¹' {b}).indicator fun a => (lp.single 2 a ((v : α → ℂ) a) : L2 α) := by
      funext a
      rw [l2Select_apply]
      by_cases ha : a ∈ π ⁻¹' {b}
      · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha]
      · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem ha, lp.single_zero]
    rw [h4] at h3
    exact (hasSum_subtype_iff_indicator.2 h3).tsum_eq
  simpa only [key] using h2

end Fibres

section Cut

variable {G : Type*} [Group G] {T : TreeAction G} {ρ κ ε : Type*}

theorem mem_colCoords_of_mem_edgeCoords {loc : κ → T.V} {edge : ε → T.V × T.V} {S : Set T.V}
    {f : Sym2 T.V} {p p' : (κ ⊕ ε) × G} (hp : p ∈ edgeCoords T (κ := κ) edge f)
    (hp' : p' ∈ edgeCoords T (κ := κ) edge f) (hS : p ∈ colCoords T loc edge S) :
    p' ∈ colCoords T loc edge S := by
  obtain ⟨c, g⟩ := p
  obtain ⟨c', g'⟩ := p'
  rcases c with j | j
  · exact absurd hp id
  rcases c' with j' | j'
  · exact absurd hp' id
  have he : s(g⁻¹ • (edge j).1, g⁻¹ • (edge j).2) = s(g'⁻¹ • (edge j').1, g'⁻¹ • (edge j').2) :=
    hp.trans hp'.symm
  show g'⁻¹ • (edge j').1 ∈ S ∨ g'⁻¹ • (edge j').2 ∈ S
  have hS' : g⁻¹ • (edge j).1 ∈ S ∨ g⁻¹ • (edge j).2 ∈ S := hS
  rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rwa [← h1, ← h2]
  · rw [← h1, ← h2]
    exact hS'.symm

theorem edgeCoords_inter_colCoords (loc : κ → T.V) (edge : ε → T.V × T.V) (S : Set T.V)
    (f : Sym2 T.V) :
    edgeCoords T (κ := κ) edge f ∩ colCoords T loc edge S = edgeCoords T (κ := κ) edge f ∨
      edgeCoords T (κ := κ) edge f ∩ colCoords T (G := G) loc edge S = ∅ := by
  by_cases h : ∃ p ∈ edgeCoords T (κ := κ) edge f, p ∈ colCoords T (G := G) loc edge S
  · obtain ⟨p, hp, hpS⟩ := h
    exact Or.inl (Set.inter_eq_left.2 fun p' hp' => mem_colCoords_of_mem_edgeCoords hp hp' hpS)
  · exact Or.inr (Set.eq_empty_iff_forall_notMem.2 fun p hp => h ⟨p, hp.1, hp.2⟩)

theorem edgeCoords_inter_edgeCoords (edge : ε → T.V × T.V) {f f' : Sym2 T.V} (h : f ≠ f') :
    edgeCoords T (κ := κ) (G := G) edge f ∩ edgeCoords T (κ := κ) edge f' = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun p hp => ?_
  obtain ⟨c, g⟩ := p
  rcases c with j | j
  · exact hp.1
  · exact h (hp.1.symm.trans hp.2)

theorem edgeCoords_inter_localCoords (edge : ε → T.V × T.V) (f : Sym2 T.V) :
    edgeCoords T (κ := κ) (G := G) edge f ∩ localCoords = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun p hp => ?_
  obtain ⟨c, g⟩ := p
  rcases c with j | j
  · exact hp.1
  · exact Bool.false_ne_true hp.2

theorem l2Select_edgeCoords_rightTranslate (edge : ε → T.V × T.V) (f : Sym2 T.V) (h : G)
    (v : L2 ((κ ⊕ ε) × G)) :
    l2Select (edgeCoords T (κ := κ) edge f) (rightTranslate h v) =
      rightTranslate h (l2Select (edgeCoords T (κ := κ) edge (Sym2.map (h⁻¹ • ·) f)) v) := by
  refine lp.ext (funext fun p => ?_)
  obtain ⟨c, g⟩ := p
  rw [rightTranslate_apply, l2Select_apply, l2Select_apply]
  dsimp only
  have hiff : (c, g) ∈ edgeCoords T (κ := κ) edge f ↔
      (c, g * h) ∈ edgeCoords T (κ := κ) edge (Sym2.map (h⁻¹ • ·) f) := by
    rcases c with j | j
    · exact Iff.rfl
    · show s(g⁻¹ • (edge j).1, g⁻¹ • (edge j).2) = f ↔
        s((g * h)⁻¹ • (edge j).1, (g * h)⁻¹ • (edge j).2) = Sym2.map (h⁻¹ • ·) f
      have hmap : s((g * h)⁻¹ • (edge j).1, (g * h)⁻¹ • (edge j).2) =
          Sym2.map (h⁻¹ • ·) s(g⁻¹ • (edge j).1, g⁻¹ • (edge j).2) := by
        show _ = s(h⁻¹ • g⁻¹ • (edge j).1, h⁻¹ • g⁻¹ • (edge j).2)
        rw [mul_inv_rev, mul_smul, mul_smul]
      rw [hmap, (Sym2.map.injective (MulAction.injective h⁻¹)).eq_iff]
  by_cases hc : (c, g) ∈ edgeCoords T (κ := κ) edge f
  · rw [Set.indicator_of_mem hc, Set.indicator_of_mem (hiff.1 hc)]
    rfl
  · rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem (fun h' => hc (hiff.2 h'))]

variable (T) in
def edgeSpace (edge : ε → T.V × T.V) (P : Submodule ℂ (L2 ((κ ⊕ ε) × G))) (f : Sym2 T.V) :
    Submodule ℂ (L2 ((κ ⊕ ε) × G)) :=
  (P.map (l2Select (edgeCoords T (κ := κ) edge f) :
    L2 ((κ ⊕ ε) × G) →ₗ[ℂ] L2 ((κ ⊕ ε) × G))).topologicalClosure

variable (T) in
def cutDomain (edge : ε → T.V × T.V) (P : Submodule ℂ (L2 ((κ ⊕ ε) × G))) :
    Submodule ℂ (L2 ((κ ⊕ ε) × G)) :=
  ⨅ f : Sym2 T.V, (edgeSpace T edge P f).comap (l2Select (edgeCoords T (κ := κ) edge f) :
    L2 ((κ ⊕ ε) × G) →ₗ[ℂ] L2 ((κ ⊕ ε) × G))

theorem mem_cutDomain {edge : ε → T.V × T.V} {P : Submodule ℂ (L2 ((κ ⊕ ε) × G))}
    {z : L2 ((κ ⊕ ε) × G)} :
    z ∈ cutDomain T edge P ↔
      ∀ f : Sym2 T.V, l2Select (edgeCoords T (κ := κ) edge f) z ∈ edgeSpace T edge P f := by
  rw [cutDomain, Submodule.mem_iInf]
  rfl

theorem isClosed_cutDomain (edge : ε → T.V × T.V) (P : Submodule ℂ (L2 ((κ ⊕ ε) × G))) :
    IsClosed (cutDomain T edge P : Set (L2 ((κ ⊕ ε) × G))) := by
  rw [cutDomain, Submodule.coe_iInf]
  exact isClosed_iInter fun f => (Submodule.isClosed_topologicalClosure _).preimage
    (l2Select (edgeCoords T (κ := κ) edge f)).continuous

theorem le_cutDomain (edge : ε → T.V × T.V) (P : Submodule ℂ (L2 ((κ ⊕ ε) × G))) :
    P ≤ cutDomain T edge P :=
  fun x hx => mem_cutDomain.2 fun _ => Submodule.le_topologicalClosure _ ⟨x, hx, rfl⟩

theorem zero_mem_edgeSpace (edge : ε → T.V × T.V) (P : Submodule ℂ (L2 ((κ ⊕ ε) × G)))
    (f : Sym2 T.V) : (0 : L2 ((κ ⊕ ε) × G)) ∈ edgeSpace T edge P f :=
  Submodule.zero_mem _

theorem l2Select_mem_cutDomain_of_inter {edge : ε → T.V × T.V}
    {P : Submodule ℂ (L2 ((κ ⊕ ε) × G))} (C : Set ((κ ⊕ ε) × G)) {z : L2 ((κ ⊕ ε) × G)}
    (hz : z ∈ cutDomain T edge P)
    (hC : ∀ f : Sym2 T.V, edgeCoords T (κ := κ) edge f ∩ C = edgeCoords T (κ := κ) edge f ∨
      edgeCoords T (κ := κ) edge f ∩ C = ∅) :
    l2Select C z ∈ cutDomain T edge P := by
  refine mem_cutDomain.2 fun f => ?_
  rw [l2Select_l2Select]
  rcases hC f with h | h
  · rw [h]
    exact mem_cutDomain.1 hz f
  · rw [h, l2Select_eq_zero fun a ha => absurd ha id]
    exact zero_mem_edgeSpace edge P f

theorem l2Select_localCoords_mem_cutDomain {edge : ε → T.V × T.V}
    {P : Submodule ℂ (L2 ((κ ⊕ ε) × G))} (z : L2 ((κ ⊕ ε) × G)) :
    l2Select localCoords z ∈ cutDomain T edge P := by
  refine mem_cutDomain.2 fun f => ?_
  rw [l2Select_l2Select, edgeCoords_inter_localCoords, l2Select_eq_zero fun a ha => absurd ha id]
  exact zero_mem_edgeSpace edge P f

theorem l2Select_edgeCoords_mem_cutDomain {edge : ε → T.V × T.V}
    {P : Submodule ℂ (L2 ((κ ⊕ ε) × G))} {z : L2 ((κ ⊕ ε) × G)}
    (hz : z ∈ cutDomain T edge P) (f : Sym2 T.V) :
    l2Select (edgeCoords T (κ := κ) edge f) z ∈ cutDomain T edge P := by
  refine l2Select_mem_cutDomain_of_inter _ hz fun f' => ?_
  by_cases h : f' = f
  · exact Or.inl (by rw [h, Set.inter_self])
  · exact Or.inr (edgeCoords_inter_edgeCoords edge h)

theorem isRightInvariant_cutDomain (edge : ε → T.V × T.V) {P : Submodule ℂ (L2 ((κ ⊕ ε) × G))}
    (hP : IsRightInvariant P) : IsRightInvariant (cutDomain T edge P) := by
  intro h v hv
  refine mem_cutDomain.2 fun f => ?_
  rw [l2Select_edgeCoords_rightTranslate]
  have hv' := mem_cutDomain.1 hv (Sym2.map (h⁻¹ • ·) f)
  rw [edgeSpace, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hv' ⊢
  refine map_mem_closure (rightTranslate h).continuous hv' ?_
  rintro y ⟨x, hx, rfl⟩
  refine ⟨rightTranslate h x, hP h x hx, ?_⟩
  exact l2Select_edgeCoords_rightTranslate edge f h x

def coordinateGroup (edge : ε → T.V × T.V) (p : (κ ⊕ ε) × G) : Option (Sym2 T.V) :=
  Sum.elim (fun _ => none) (fun j => some s(p.2⁻¹ • (edge j).1, p.2⁻¹ • (edge j).2)) p.1

theorem coordinateGroup_preimage_none (edge : ε → T.V × T.V) :
    coordinateGroup (G := G) (κ := κ) edge ⁻¹' {none} = localCoords := by
  ext p
  obtain ⟨c, g⟩ := p
  rcases c with j | j
  · exact iff_of_true rfl rfl
  · exact iff_of_false (fun h => Option.some_ne_none _ (Set.mem_singleton_iff.1 h))
      Bool.false_ne_true

theorem coordinateGroup_preimage_some (edge : ε → T.V × T.V) (f : Sym2 T.V) :
    coordinateGroup (G := G) (κ := κ) edge ⁻¹' {some f} = edgeCoords T (κ := κ) edge f := by
  ext p
  obtain ⟨c, g⟩ := p
  rcases c with j | j
  · exact iff_of_false (fun h => Option.some_ne_none f (Set.mem_singleton_iff.1 h).symm) id
  · exact Option.some_inj

variable [Fintype ρ] [Fintype κ] [Fintype ε] {row : ρ → T.V} {loc : κ → T.V}
  {edge : ε → T.V × T.V} {M : Matrix ρ (κ ⊕ ε) (MonoidAlgebra ℂ G)}

theorem isRightInvariant_ker (M : Matrix ρ (κ ⊕ ε) (MonoidAlgebra ℂ G)) :
    IsRightInvariant (convolveCLM M).ker := by
  intro h x hx
  show convolveCLM M (rightTranslate h x) = 0
  rw [convolveCLM_commutes M h x]
  have hx' : convolveCLM M x = 0 := hx
  rw [hx', map_zero]

theorem l2Select_convolveCLM_mem_cutDomain (hM : IsIncidence T row loc edge M) {u w : T.V}
    (huw : T.graph.Adj u w) {x : L2 ((κ ⊕ ε) × G)} (hx : x ∈ (convolveCLM M).ker) :
    l2Select (rowCoords T row {w})
        (convolveCLM M (l2Select (edgeCoords T (κ := κ) edge s(u, w)) x)) ∈
      (cutDomain T edge (convolveCLM M).ker).map
        (convolveCLM M : L2 ((κ ⊕ ε) × G) →ₗ[ℂ] L2 (ρ × G)) := by
  have hx' : convolveCLM M x = 0 := hx
  have hid := convolveCLM_l2Select_treeSide hM huw x
  rw [hx', map_zero, zero_add] at hid
  refine ⟨l2Select (colCoords T loc edge (treeSide T.graph u w)) x, ?_, hid⟩
  exact l2Select_mem_cutDomain_of_inter _ (le_cutDomain edge _ hx)
    (edgeCoords_inter_colCoords loc edge _)

theorem l2Select_convolveCLM_mem_closure (hM : IsIncidence T row loc edge M) {u w : T.V}
    (huw : T.graph.Adj u w) {z : L2 ((κ ⊕ ε) × G)}
    (hz : z ∈ edgeSpace T edge (convolveCLM M).ker s(u, w)) :
    l2Select (rowCoords T row {w}) (convolveCLM M z) ∈
      ((cutDomain T edge (convolveCLM M).ker).map
        (convolveCLM M : L2 ((κ ⊕ ε) × G) →ₗ[ℂ] L2 (ρ × G))).topologicalClosure := by
  let Φ : L2 ((κ ⊕ ε) × G) →L[ℂ] L2 (ρ × G) :=
    (l2Select (rowCoords T row {w})).comp (convolveCLM M)
  rw [edgeSpace, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hz
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  show Φ z ∈ _
  refine map_mem_closure Φ.continuous hz ?_
  rintro y ⟨x, hx, rfl⟩
  exact l2Select_convolveCLM_mem_cutDomain hM huw hx

variable (T row edge M) in
def localOutput (D : Submodule ℂ (L2 ((κ ⊕ ε) × G))) : Submodule ℂ (L2 (ρ × G)) :=
  (((D.map (l2Select (localCoords (κ := κ) (ε := ε) (G := G)) :
      L2 ((κ ⊕ ε) × G) →ₗ[ℂ] L2 ((κ ⊕ ε) × G))).map
      (convolveCLM M : L2 ((κ ⊕ ε) × G) →ₗ[ℂ] L2 (ρ × G))) ⊔
    ⨆ u : T.V, ⨆ w : T.V, ⨆ (_ : T.graph.Adj u w),
      ((D.map (l2Select (edgeCoords T (κ := κ) edge s(u, w)) :
          L2 ((κ ⊕ ε) × G) →ₗ[ℂ] L2 ((κ ⊕ ε) × G))).map
        (convolveCLM M : L2 ((κ ⊕ ε) × G) →ₗ[ℂ] L2 (ρ × G))).map
          (l2Select (rowCoords T row {w}) : L2 (ρ × G) →ₗ[ℂ] L2 (ρ × G))).topologicalClosure

theorem convolveCLM_eq_add_of_edge (hM : IsIncidence T row loc edge M) {a b : T.V} (hab : a ≠ b)
    (y : L2 ((κ ⊕ ε) × G)) (hy : ∀ p, p ∉ edgeCoords T (κ := κ) edge s(a, b) → (y : _ → ℂ) p = 0) :
    convolveCLM M y = l2Select (rowCoords T row {a}) (convolveCLM M y) +
      l2Select (rowCoords T row {b}) (convolveCLM M y) := by
  refine lp.ext (funext fun p => ?_)
  obtain ⟨i, g⟩ := p
  rw [lp.coeFn_add, Pi.add_apply, l2Select_apply, l2Select_apply]
  by_cases ha : g⁻¹ • row i = a
  · rw [Set.indicator_of_mem (show (i, g) ∈ rowCoords T row {a} from ha),
      Set.indicator_of_notMem (show (i, g) ∉ rowCoords T row {b} from fun h' =>
        hab (ha.symm.trans h')), add_zero]
  by_cases hb : g⁻¹ • row i = b
  · rw [Set.indicator_of_notMem (show (i, g) ∉ rowCoords T row {a} from ha),
      Set.indicator_of_mem (show (i, g) ∈ rowCoords T row {b} from hb), zero_add]
  rw [Set.indicator_of_notMem (show (i, g) ∉ rowCoords T row {a} from ha),
    Set.indicator_of_notMem (show (i, g) ∉ rowCoords T row {b} from hb), add_zero,
    convolveCLM_apply]
  simp only [convolve, Finsupp.sum]
  refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun h hh => ?_
  rw [hy, mul_zero]
  intro hc
  rcases c with j | j
  · exact hc
  · have he : s((h⁻¹ * g)⁻¹ • (edge j).1, (h⁻¹ * g)⁻¹ • (edge j).2) = s(a, b) := hc
    rw [mul_inv_rev, inv_inv, mul_smul, mul_smul] at he
    rcases hM.2.2 i j h hh with h1 | h1
    · rw [h1] at he
      rcases Sym2.eq_iff.1 he with ⟨h2, -⟩ | ⟨h2, -⟩
      · exact ha h2
      · exact hb h2
    · rw [h1] at he
      rcases Sym2.eq_iff.1 he with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact hb h2
      · exact ha h2

theorem map_le_localOutput (hM : IsIncidence T row loc edge M)
    (D : Submodule ℂ (L2 ((κ ⊕ ε) × G))) :
    D.map (convolveCLM M : L2 ((κ ⊕ ε) × G) →ₗ[ℂ] L2 (ρ × G)) ≤ localOutput T row edge M D := by
  rintro _ ⟨z, hz, rfl⟩
  have hs := (convolveCLM M).hasSum (hasSum_l2Select_fibre (coordinateGroup (G := G) edge) z)
  refine hs.mem (Submodule.isClosed_topologicalClosure _) fun o => ?_
  refine Submodule.le_topologicalClosure _ ?_
  rcases o with _ | f
  · rw [coordinateGroup_preimage_none]
    exact Submodule.mem_sup_left ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  · rw [coordinateGroup_preimage_some]
    by_cases hf : ∃ p, p ∈ edgeCoords T (κ := κ) edge f
    · obtain ⟨⟨c, g⟩, hp⟩ := hf
      rcases c with j | j
      · exact absurd hp id
      have hfe : s(g⁻¹ • (edge j).1, g⁻¹ • (edge j).2) = f := hp
      have hadj : T.graph.Adj (g⁻¹ • (edge j).1) (g⁻¹ • (edge j).2) := T.adj_smul _ (hM.1 j)
      set a := g⁻¹ • (edge j).1
      set b := g⁻¹ • (edge j).2
      subst hfe
      have hy : ∀ p, p ∉ edgeCoords T (κ := κ) edge s(a, b) →
          (l2Select (edgeCoords T (κ := κ) edge s(a, b)) z : _ → ℂ) p = 0 := fun p hp => by
        rw [l2Select_apply, Set.indicator_of_notMem hp]
      rw [convolveCLM_eq_add_of_edge hM hadj.ne _ hy]
      refine Submodule.add_mem _ (Submodule.mem_sup_right ?_) (Submodule.mem_sup_right ?_)
      · refine Submodule.mem_iSup_of_mem b (Submodule.mem_iSup_of_mem a
          (Submodule.mem_iSup_of_mem hadj.symm ?_))
        rw [Sym2.eq_swap]
        exact ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      · exact Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem b
          (Submodule.mem_iSup_of_mem hadj ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩))
    · rw [l2Select_eq_zero fun a ha => absurd ⟨a, ha⟩ hf, map_zero]
      exact Submodule.zero_mem _

theorem localOutput_le_closure (hM : IsIncidence T row loc edge M) :
    localOutput T row edge M (cutDomain T edge (convolveCLM M).ker) ≤
      ((cutDomain T edge (convolveCLM M).ker).map
        (convolveCLM M : L2 ((κ ⊕ ε) × G) →ₗ[ℂ] L2 (ρ × G))).topologicalClosure := by
  refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
  refine sup_le ?_ (iSup_le fun u => iSup_le fun w => iSup_le fun huw => ?_)
  · rintro _ ⟨_, ⟨z, -, rfl⟩, rfl⟩
    exact Submodule.le_topologicalClosure _ ⟨_, l2Select_localCoords_mem_cutDomain z, rfl⟩
  · rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
    exact l2Select_convolveCLM_mem_closure hM huw (mem_cutDomain.1 hz s(u, w))

theorem closure_map_cutDomain (hM : IsIncidence T row loc edge M) :
    ((cutDomain T edge (convolveCLM M).ker).map
        (convolveCLM M : L2 ((κ ⊕ ε) × G) →ₗ[ℂ] L2 (ρ × G))).topologicalClosure =
      localOutput T row edge M (cutDomain T edge (convolveCLM M).ker) :=
  le_antisymm (Submodule.topologicalClosure_minimal _ (map_le_localOutput hM _)
    (Submodule.isClosed_topologicalClosure _)) (localOutput_le_closure hM)

theorem vnRank_le_cut (hM : IsIncidence T row loc edge M) (D : Submodule ℂ (L2 ((κ ⊕ ε) × G)))
    (hD : IsClosed (D : Set (L2 ((κ ⊕ ε) × G)))) (hDi : IsRightInvariant D) :
    vnRank M ≤ Fintype.card (κ ⊕ ε) - vnDim D + vnDim (localOutput T row edge M D) :=
  (vnRank_le_card_sub_add M D hD hDi).trans (by
    have := vnDim_mono (G := G) (map_le_localOutput hM D)
    linarith)

theorem vnRank_eq_cut (hM : IsIncidence T row loc edge M) :
    vnRank M = Fintype.card (κ ⊕ ε) - vnDim (cutDomain T edge (convolveCLM M).ker) +
      vnDim (localOutput T row edge M (cutDomain T edge (convolveCLM M).ker)) := by
  rw [vnRank_eq_card_sub_add M _ (isClosed_cutDomain edge _)
    (isRightInvariant_cutDomain edge (isRightInvariant_ker M)) (le_cutDomain edge _),
    ← closure_map_cutDomain hM, vnDim_closure]

end Cut

end B0194
