module

public import B0192.GraphRing.VertexRelators
public import B0192.Tree.EdgeTransporters

public section

namespace B0192.TreeAction

open MulAction SimpleGraph

universe u

variable {P G : Type u} [Group P] [Group G] {T : TreeAction P}

theorem relativeImage_of_character (p : P →* G)
    (χ : P →* Multiplicative ℤ) (ψ : G →* Multiplicative ℤ)
    (q : χ.ker →* ψ.ker) (he : ∀ x, (q x).val = p x.val)
    (h : (T.compHom χ.ker.subtype).RelativeImage q) : T.RelativeImage p := by
  intro H K _ _ a X hh hx
  let N := (ψ.comp a).ker
  let b := (a.comp N.subtype).codRestrict ψ.ker (fun n => n.2)
  apply hasHughesFree_of_character (ψ.comp a) X
  apply X.hasHughesFree_of_restrict N
  apply h N K b (X.restrict N) (isLocallyIndicable_of_injective N.subtype N.subtype_injective hh)
  intro x
  let v : T.V := x
  let M := ((stabilizer χ.ker x).map q).comap b
  have hm : M.map N.subtype ≤ ((stabilizer P v).map p).comap a := by
    rintro _ ⟨n, hn, rfl⟩
    obtain ⟨g, hg, hgn⟩ := show b n ∈ (stabilizer χ.ker x).map q from hn
    exact ⟨g.val, hg, (he g).symm.trans (congrArg Subtype.val hgn)⟩
  obtain ⟨j, hj⟩ := X.hasHughesFree_of_le hm (hx v)
  exact ⟨_, X.isHughesFree_restrictSub N M hj⟩

theorem relatorConclusion_of_character (hl : IsLocallyIndicable P)
    (ht : T.FreeOnEdges) {w : P} (hp : ∀ a : P, ∀ n : ℕ, 2 ≤ n → w ≠ a ^ n)
    {o : T.V} (p : T.graph.Walk o (w • o)) (hs : (p.append (T.smulWalk w p)).IsPath)
    {x y : T.V} (he : s(x, y) ∈ p.edges)
    (χ : P →* Multiplicative ℤ) (hχ : Function.Surjective χ) (hw : χ w = 1)
    (hd : ∃ a ∈ T.edgeTransporters p.edges, χ a ≠ 1)
    (ih : ∀ (A : Type u) [Group A] (U : TreeAction A), IsLocallyIndicable A →
      U.FreeOnEdges → ∀ r : A, (∀ a : A, ∀ n : ℕ, 2 ≤ n → r ≠ a ^ n) →
      ∀ (v : U.V) (t : U.graph.Walk v (r • v)), (t.append (U.smulWalk r t)).IsPath →
      (∃ x y, s(x, y) ∈ t.edges) →
      (U.edgeTransporters t.edges).ncard < (T.edgeTransporters p.edges).ncard →
      U.RelatorConclusion r) : T.RelatorConclusion w := by
  let e := ht.embedding (show T.graph.Adj x y from p.edges_subset_edgeSet he)
  have hm : e.edge 1 ∈ p.edges := by
    change s((1 : P) • x, (1 : P) • y) ∈ p.edges
    rwa [one_smul, one_smul]
  obtain ⟨ψ, s, r, q, _, hψ, h₁, hr, hq, hf, hk⟩ :=
    exists_cyclic_cover_presentation χ hχ hw
  obtain ⟨Y, hy⟩ := e.exists_heightCover χ p hs ⟨1, hm⟩ h₁ r hr
  choose t hpath hedges hfix homit using hy
  let U := T.compHom χ.ker.subtype
  let v (i : ℤ) := Y.vertex i (s ^ i • o)
  have ho : ∀ i j (a : χ.ker), a • v i = v j → i = j :=
    fun i j a => Y.vertex_orbit i j _ _ a
  have hn (i) (a : χ.ker) (n : ℕ) (h : 2 ≤ n) : r i ≠ a ^ n := by
    have hc : IsConj w (r i).val := isConj_iff.mpr ⟨s ^ i, (hr i).symm⟩
    intro heq
    exact nonpower_of_isConj hc hp a.val n h (congrArg Subtype.val heq)
  have hu := isLocallyIndicable_of_injective χ.ker.subtype χ.ker.subtype_injective hl
  have hb := ht.comp χ.ker.subtype χ.ker.subtype_injective
  have ha := Y.vertexKernel_trivial_on_edges hu hb r (fun i => s ^ i • o) hfix hn
    t hpath homit
  have hv (i) : (U.compHom (stabilizer χ.ker (v i)).subtype).RelatorConclusion
      ⟨r i, hfix i⟩ := by
    let B := stabilizer χ.ker (v i)
    let f := χ.ker.subtype.comp B.subtype
    have hi : Function.Injective f := χ.ker.subtype_injective.comp B.subtype_injective
    have hh := ht.transporters_lt p χ hd (s ^ i) f hi (fun a => a.val.2) _ (hedges i)
    obtain ⟨x, y, hxy, _⟩ := homit i (i + 1) (Or.inl rfl)
    exact ih B (U.compHom B.subtype)
      (isLocallyIndicable_of_injective B.subtype B.subtype_injective hu)
      (hb.comp B.subtype B.subtype_injective) ⟨r i, hfix i⟩
      (fun a n h heq => hn i a.val n h (congrArg Subtype.val heq))
      (s ^ i • o) (t i) (hpath i) ⟨x, y, hxy⟩ hh
  obtain ⟨hrel, a, b, hs', hb'⟩ := relators_of_vertices U Y.tree r v hfix ho ha q hq hk hv
  exact ⟨relativeImage_of_character _ χ ψ q hf hrel,
    exists_conjugate_basis_of_translates _ χ ψ hψ q hf
      (QuotientGroup.ker_mk' _) h₁ r hr a hs' b hb'⟩


end B0192.TreeAction
