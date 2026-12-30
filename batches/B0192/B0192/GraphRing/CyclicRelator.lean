module

public import B0192.GraphRing.RelativeTreeQuotient
public import B0192.GraphRing.VertexBasis
public import B0192.Tree.HeightInterval
public import B0192.Tree.TwoSyllables

@[expose] public section

namespace B0192.TreeAction

open SimpleGraph

universe u

variable {P : Type u} [Group P] {T : TreeAction P} {w : P} {o : T.V}

def RelatorConclusion (T : TreeAction P) (w : P) : Prop :=
  T.RelativeImage (QuotientGroup.mk' (Subgroup.normalClosure {w})) ∧ HasCohenLyndonBasis w

theorem zpowers_eq_top_of_detects [IsMulFG P] (hl : IsLocallyIndicable P)
    (ht : T.FreeOnEdges) (hp : ∀ b : P, ∀ n : ℕ, 2 ≤ n → w ≠ b ^ n)
    (p : T.graph.Walk o (w • o)) (hs : (p.append (T.smulWalk w p)).IsPath)
    {x y : T.V} (he : s(x, y) ∈ p.edges) (hd : DetectsCharacters {w}) :
    Subgroup.zpowers w = ⊤ := by
  let e := ht.embedding (show T.graph.Adj x y from p.edges_subset_edgeSet he)
  have hm : e.edge 1 ∈ p.edges := by
    change s((1 : P) • x, (1 : P) • y) ∈ p.edges
    rwa [one_smul, one_smul]
  obtain ⟨S, ⟨t, h⟩, hper⟩ := e.period_of_path p hs ⟨1, hm⟩
  obtain ⟨a, b, hab, _, hv⟩ := hper 1 t h
  have hh := (hv T.graph le_rfl (fun _ _ h => (deleteEdges_adj.mp h).1)).1
    (fun _ _ _ => e.adj _)
  rw [one_mul, inv_one, mul_one] at hh
  have hu (v) (hv : DetectsCharacters
      ((T.componentStabilizer a b v).subtype ⁻¹' Group.conjugatesOfSet ∅)) :
      ∀ g : P, (T.graph ⊓ T.edgeComplement a b).Reachable v (g • v) → g = 1 := by
    let B := T.componentStabilizer a b v
    let _ : IsMulFG B := componentStabilizer_fg (T := T) hab (ht _ _ hab) v
    have hz : DetectsCharacters (∅ : Set B) := by
      apply hv.mono
      intro z hz
      obtain ⟨_, hx, _⟩ := Group.mem_conjugatesOfSet_iff.mp hz
      exact hx.elim
    intro g hg
    have hg' := (T.mem_componentStabilizer a b v g).mpr (hg.symm.mono inf_le_right)
    exact congrArg Subtype.val (trivial_of_detects_empty
      (isLocallyIndicable_of_injective B.subtype B.subtype_injective hl) hz ⟨g, hg'⟩)
  have hc := detectsCharacters_of_paths (T := T) hab (ht _ _ hab) ∅
    (fun _ h => h.elim) w (by simpa using hd)
    (fun h => hp 1 2 le_rfl (by rw [h, one_pow])) le_rfl hh.1 hh.2 hu
  obtain ⟨_, _, _, hg⟩ := exists_generator_of_edge_orbit (T := T) le_rfl (fun g => T.map_adj g)
    (hu a (hc a)) (fun h => hp 1 2 le_rfl (by rw [h, one_pow])) hp hh.1
  apply hg _ _ (Subgroup.mem_zpowers w)
  intro g h
  have hr := (T.mem_componentStabilizer a b a g).mp h
  rw [hu a (hc a) g (hr.symm.mono (le_inf (T.edgeComplement_le a b) le_rfl))]
  exact Subgroup.one_mem _

theorem relatorConclusion_of_cyclic (T : TreeAction P) (hl : IsLocallyIndicable P)
    (hw : w ≠ 1) (hg : Subgroup.zpowers w = ⊤) : T.RelatorConclusion w := by
  let N := Subgroup.normalClosure {w}
  let D := P ⧸ N
  let q := QuotientGroup.mk' N
  have hn : ∀ x : P, x ∈ N := by
    intro x
    have hm : x ∈ Subgroup.zpowers w := hg.symm ▸ Subgroup.mem_top x
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hm
    exact N.zpow_mem (Subgroup.subset_normalClosure (Set.mem_singleton _)) n
  have hu (d : D) : d = 1 := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective d
    exact (QuotientGroup.eq_one_iff _).mpr (hn x)
  constructor
  · intro H K _ _ p X _ hx
    obtain ⟨v⟩ := T.isTree.connected.nonempty
    apply X.hasHughesFree_of_le _ (hx v)
    intro x _
    rw [Subgroup.mem_comap, hu (p x)]
    exact Subgroup.one_mem _
  let t := zpowersHom P w
  have ht : Function.Bijective t := by
    refine ⟨injective_zpowersHom_of_locallyIndicable hl hw, fun x => ?_⟩
    obtain ⟨n, he⟩ := Subgroup.mem_zpowers_iff.mp (show x ∈ Subgroup.zpowers w by
      rw [hg]; exact Subgroup.mem_top _)
    exact ⟨Multiplicative.ofAdd n, he⟩
  let u := t.codRestrict N (fun _ => hn _)
  have hb : Function.Bijective u := by
    refine ⟨fun _ _ h => ht.1 (congrArg Subtype.val h), fun x => ?_⟩
    obtain ⟨n, he⟩ := ht.2 x.val
    exact ⟨n, Subtype.ext he⟩
  let m := FreeGroup.lift fun _ : D => Multiplicative.ofAdd (1 : ℤ)
  let k := zpowersHom (FreeGroup D) (FreeGroup.of (1 : D))
  have hk : k.comp m = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro d
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, hu d]
    exact zpow_one (FreeGroup.of (1 : D))
  have hm : Function.Bijective m := by
    refine ⟨Function.LeftInverse.injective (g := k) (fun x => DFunLike.congr_fun hk x), ?_⟩
    intro z
    refine ⟨k z, ?_⟩
    change m (FreeGroup.of (1 : D) ^ z.toAdd) = z
    rw [map_zpow, FreeGroup.lift_apply_of, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  refine ⟨fun _ => 1, MulEquiv.ofBijective (u.comp m) (hb.comp hm), fun d => ?_, fun d => ?_⟩
  · exact (map_one q).trans (hu d).symm
  change t (m (FreeGroup.of d)) = 1 * w * (1 : P)⁻¹
  rw [FreeGroup.lift_apply_of, one_mul, inv_one, mul_one]
  exact zpow_one w

end B0192.TreeAction
