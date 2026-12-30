module

public import B0192.Topology.PathRestriction
public import B0192.Tree.GroupPushout

public section

namespace B0192.FundamentalInclusion

open Set LoopCoordinates

universe u v

variable {X : Type u} [TopologicalSpace X] {o : X} {A B : Set X}
  {G : Type v} [Group G]

theorem exists_paths (ha : o ∈ A) (hb : o ∈ B) (hc : A ∪ B = univ)
    (pa : IsPathConnected A) (pb : IsPathConnected B) (pc : IsPathConnected (A ∩ B)) :
    ∃ r : ∀ x : X, Path o x, StaysIn r A ∧ StaysIn r B ∧ r o = Path.refl o := by
  classical
  have hh (x : X) : ∃ p : Path o x, (x ∈ A → ∀ t, p t ∈ A) ∧ (x ∈ B → ∀ t, p t ∈ B) := by
    have hx : x ∈ A ∪ B := hc.symm ▸ mem_univ x
    by_cases h : x ∈ A
    · by_cases k : x ∈ B
      · obtain ⟨p, hp⟩ := pc.joinedIn o ⟨ha, hb⟩ x ⟨h, k⟩
        exact ⟨p, fun _ t => (hp t).1, fun _ t => (hp t).2⟩
      obtain ⟨p, hp⟩ := pa.joinedIn o ha x h
      exact ⟨p, fun _ => hp, fun he => (k he).elim⟩
    obtain ⟨p, hp⟩ := pb.joinedIn o hb x (hx.resolve_left h)
    exact ⟨p, fun he => (h he).elim, fun _ => hp⟩
  choose p hp hq using hh
  let r (x : X) : Path o x := if h : x = o then (Path.refl o).cast rfl h else p x
  refine ⟨r, fun x hx t => ?_, fun x hx t => ?_, by simp [r]⟩
  · by_cases h : x = o
    · subst x
      simpa [r] using ha
    simpa [r, h] using hp x hx t
  by_cases h : x = o
  · subst x
    simpa [r] using hb
  simpa [r, h] using hq x hx t

variable {r : ∀ x : X, Path o x}

theorem loop_induction (ha : o ∈ A) (hb : o ∈ B) (ua : IsOpen A) (ub : IsOpen B)
    (hc : A ∪ B = univ) (ra : StaysIn r A) (rb : StaysIn r B) (ho : r o = Path.refl o)
    (P : FundamentalGroup X o → Prop) (hl : ∀ a, P (ambient ha a))
    (hr : ∀ b, P (ambient hb b)) (hm : ∀ x y, P x → P y → P (x * y))
    (g : FundamentalGroup X o) : P g := by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective g.asHom
  let s : Paths o := fun x => .mk (r x)
  have he : s o = .refl o := by simp [s, ho]
  have hu (i : Bool) : IsOpen (if i then A else B) := by
    split
    · exact ua
    exact ub
  obtain ⟨t, h₀, ht, ⟨m, hm'⟩, hs⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun i => (hu i).preimage p.continuous)
      (fun z _ => by
        have hz : p z ∈ A ∪ B := hc.symm ▸ mem_univ _
        rcases hz with h | h
        · exact mem_iUnion.mpr ⟨true, h⟩
        exact mem_iUnion.mpr ⟨false, h⟩)
  have hh (n : ℕ) : P (coord s (.mk (p.subpath 0 (t n)))) := by
    induction n with
    | zero =>
      rw [h₀, Path.subpath_self, Path.Homotopic.Quotient.mk_refl]
      unfold coord
      rw [Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_symm]
      change P 1
      simpa only [map_one] using hl 1
    | succ n ih =>
      rw [← Path.Homotopic.mk_subpath_trans_mk_subpath p 0 (t n), coord_trans]
      refine hm _ _ ?_ ih
      obtain ⟨i, hi⟩ := hs n
      have hh (z) : p.subpath (t n) (t (n + 1)) z ∈ (if i then A else B) := by
        have hz : p.subpath (t n) (t (n + 1)) z ∈ range (p.subpath (t n) (t (n + 1))) :=
          ⟨z, rfl⟩
        rw [Path.range_subpath_of_le _ _ _ (ht (Nat.le_succ n))] at hz
        obtain ⟨a, h, ha'⟩ := hz
        rw [← ha']
        exact hi h
      cases i with
      | false =>
        exact (ambient_localCoord hb rb _ hh) ▸ hr (localCoord hb rb _ hh)
      | true =>
        exact (ambient_localCoord ha ra _ hh) ▸ hl (localCoord ha ra _ hh)
  have hn := hh m
  rw [hm' m le_rfl, Path.subpath_zero_one, coord_cast, coord_loop s he, hp] at hn
  exact hn

theorem exists_weight (ha : o ∈ A) (hb : o ∈ B) (ra : StaysIn r A) (rb : StaysIn r B)
    (f : FundamentalGroup A ⟨o, ha⟩ →* G) (g : FundamentalGroup B ⟨o, hb⟩ →* G)
    (he : ∀ c, f (inclusion (show o ∈ A ∩ B from ⟨ha, hb⟩) inter_subset_left c) =
      g (inclusion (show o ∈ A ∩ B from ⟨ha, hb⟩) inter_subset_right c)) :
    ∃ w : PathWeight X G, Represents w ha ra f ∧ Represents w hb rb g := by
  classical
  let w : PathWeight X G := ⟨fun p => if h : ∀ t, p t ∈ A then f (localCoord ha ra p h)
    else if k : ∀ t, p t ∈ B then g (localCoord hb rb p k) else 1⟩
  refine ⟨w, fun x y p hp => dite_eq_left hp, ?_⟩
  intro x y p hp
  by_cases h : ∀ t, p t ∈ A
  · have rc : StaysIn r (A ∩ B) := fun z hz t => ⟨ra z hz.1 t, rb z hz.2 t⟩
    have hc : o ∈ A ∩ B := ⟨ha, hb⟩
    have ht (t) : p t ∈ A ∩ B := ⟨h t, hp t⟩
    have hh := he (localCoord hc rc p ht)
    have hl := inclusion_localCoord hc rc ra inter_subset_left p ht
    have hr := inclusion_localCoord hc rc rb inter_subset_right p ht
    exact (dite_eq_left h).trans ((congrArg f hl).symm.trans (hh.trans (congrArg g hr)))
  simp only [w, dite_eq_right h, dite_eq_left hp]

theorem Represents.monodromy {ha : o ∈ A} {ra : StaysIn r A}
    {f : FundamentalGroup A ⟨o, ha⟩ →* G} {w : PathWeight X G}
    (h : Represents w ha ra f) (ho : r o = Path.refl o)
    (hc : IsCoveringMap w.projection) (a : FundamentalGroup A ⟨o, ha⟩) (g : G) :
    hc.monodromy (ambient ha a).asHom (w.point o g) = w.point o (f a * g) := by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective a.asHom
  have he := w.monodromy hc h.flat (p.map continuous_subtype_val) (fun t => (p t).2) g
  rw [h _ (fun t => (p t).2), localCoord_loop ha ra ho] at he
  change hc.monodromy (ambient ha (FundamentalGroup.fromPath a.asHom)).asHom _ =
    w.point o (f (FundamentalGroup.fromPath a.asHom) * g)
  rw [← hp]
  exact he

theorem vanKampen (hx : IsThreeManifold X) (ha : o ∈ A) (hb : o ∈ B)
    (ua : IsOpen A) (ub : IsOpen B) (hc : A ∪ B = univ)
    (pa : IsPathConnected A) (pb : IsPathConnected B) (pc : IsPathConnected (A ∩ B)) :
    IsGroupPushout (inclusion (show o ∈ A ∩ B from ⟨ha, hb⟩) inter_subset_left)
      (inclusion (show o ∈ A ∩ B from ⟨ha, hb⟩) inter_subset_right) (ambient ha) (ambient hb) := by
  obtain ⟨r, ra, rb, ho⟩ := exists_paths ha hb hc pa pb pc
  have hi := loop_induction ha hb ua ub hc ra rb ho
  refine ⟨fun c => (ambient_inclusion _ _ c).trans (ambient_inclusion _ _ c).symm, hi, ?_⟩
  intro H _ f g he
  obtain ⟨w, hf, hg⟩ := exists_weight ha hb ra rb f g he
  let _ := hx.locallyPathConnected
  have hw : IsCoveringMap w.projection := by
    apply w.isCoveringMap
    intro x
    have h : x ∈ A ∪ B := hc.symm ▸ mem_univ _
    rcases h with h | h
    · obtain ⟨V, hv, hy, hs, hV⟩ := hx.simplyConnected_neighborhood x A ua h
      let _ : SimplyConnectedSpace V := hV
      exact ⟨V, hv, hy, hf.exactOn hs ⟨x, hy⟩⟩
    obtain ⟨V, hv, hy, hs, hV⟩ := hx.simplyConnected_neighborhood x B ub h
    let _ : SimplyConnectedSpace V := hV
    exact ⟨V, hv, hy, hg.exactOn hs ⟨x, hy⟩⟩
  let _ := hw.fundamentalGroupMulAction o
  have ht (z : FundamentalGroup X o) :
      ∃ a : H, ∀ b, z • w.point o b = w.point o (a * b) := by
    refine hi (fun y => ∃ a : H, ∀ b, y • w.point o b = w.point o (a * b))
      (fun a => ⟨f a, hf.monodromy ho hw a⟩) (fun a => ⟨g a, hg.monodromy ho hw a⟩) ?_ z
    rintro x y ⟨a, ha'⟩ ⟨b, hb'⟩
    exact ⟨a * b, fun c => by rw [mul_smul, hb', ha', mul_assoc]⟩
  choose t h using ht
  have hinj : Function.Injective (w.point o) := fun _ _ e =>
    congrArg PathWeight.Bundle.value (congrArg Subtype.val e)
  have hm (x y) : t (x * y) = t x * t y := by
    apply hinj
    have hh := h (x * y) 1
    rw [mul_smul, h y, h x, mul_one, mul_one] at hh
    exact hh.symm
  refine ⟨MonoidHom.mk' t hm, fun a => hinj ?_, fun b => hinj ?_⟩
  · exact (show w.point o (t (ambient ha a)) = w.point o (f a) by
      simpa only [mul_one] using ((h (ambient ha a) 1).symm.trans (hf.monodromy ho hw a 1)))
  exact (show w.point o (t (ambient hb b)) = w.point o (g b) by
    simpa only [mul_one] using ((h (ambient hb b) 1).symm.trans (hg.monodromy ho hw b 1)))

end B0192.FundamentalInclusion
