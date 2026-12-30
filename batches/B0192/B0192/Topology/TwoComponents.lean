module

public import B0192.Topology.OpenCover

@[expose] public noncomputable section

namespace B0192.FundamentalInclusion

open Set LoopCoordinates

universe u

variable {X : Type u} [TopologicalSpace X] {o b x y : X} {U V : Set X}

def comparison (r s : ∀ a : X, Path o a) (a : X) :=
  transition (fun z => .mk (s z)) (fun z => .mk (r z)) a

theorem comparison_self (r : ∀ a : X, Path o a) (a : X) : comparison r r a = 1 := by
  unfold comparison transition
  rw [Path.Homotopic.Quotient.trans_symm]
  rfl

theorem comparison_trans (p q : Path o b) (l : Path b x) :
    FundamentalGroup.fromPath ((Path.Homotopic.Quotient.mk (q.trans l)).trans
      (Path.Homotopic.Quotient.mk (p.trans l)).symm) =
    FundamentalGroup.fromPath ((Path.Homotopic.Quotient.mk q).trans
      (Path.Homotopic.Quotient.mk p).symm) := by
  have he : (Path.Homotopic.Quotient.mk (p.trans l)).symm =
      (Path.Homotopic.Quotient.mk l).symm.trans (Path.Homotopic.Quotient.mk p).symm := by
    let a := Path.Homotopic.Quotient.mk (p.trans l)
    let c := (Path.Homotopic.Quotient.mk l).symm.trans (Path.Homotopic.Quotient.mk p).symm
    have hc : a.trans c = .refl o := by
      unfold a c
      rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc,
        ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk l),
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans,
        Path.Homotopic.Quotient.trans_symm]
    change a.symm = c
    calc
      _ = a.symm.trans (a.trans c) := by rw [hc, Path.Homotopic.Quotient.trans_refl]
      _ = c := by rw [← Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  rw [he, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk l),
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

theorem trans_mem (p : Path o b) (q : Path b x) (h : ∀ z, p z ∈ U) (k : ∀ z, q z ∈ U) :
    ∀ z, p.trans q z ∈ U := by
  intro z
  have hz : p.trans q z ∈ range (p.trans q) := ⟨z, rfl⟩
  rw [Path.trans_range] at hz
  rcases hz with ⟨a, ha⟩ | ⟨a, ha⟩
  · exact ha ▸ h a
  exact ha ▸ k a

theorem two_component_paths (ho : o ∈ U ∩ V) (hb : b ∈ U ∩ V)
    (hn : ¬ JoinedIn (U ∩ V) b o)
    (hc : ∀ a ∈ U ∩ V, JoinedIn (U ∩ V) o a ∨ JoinedIn (U ∩ V) b a)
    (huv : U ∪ V = univ) (hu : IsPathConnected U) (hv : IsPathConnected V) :
    ∃ r s : ∀ a : X, Path o a, StaysIn r U ∧ StaysIn s V ∧
      r o = Path.refl o ∧ s o = Path.refl o ∧
      ∀ a : X, (JoinedIn (U ∩ V) b a → comparison r s a = comparison r s b) ∧
        (¬ JoinedIn (U ∩ V) b a → comparison r s a = 1) := by
  classical
  obtain ⟨p, hp⟩ := hu.joinedIn o ho.1 b hb.1
  obtain ⟨q, hq⟩ := hv.joinedIn o ho.2 b hb.2
  let t := FundamentalGroup.fromPath ((Path.Homotopic.Quotient.mk q).trans
    (Path.Homotopic.Quotient.mk p).symm)
  have he (a : X) : ∃ r s : Path o a, (a ∈ U → ∀ z, r z ∈ U) ∧ (a ∈ V → ∀ z, s z ∈ V) ∧
      (∀ h : a = o, r = (Path.refl o).cast rfl h ∧ s = (Path.refl o).cast rfl h) ∧
      FundamentalGroup.fromPath ((Path.Homotopic.Quotient.mk s).trans
        (Path.Homotopic.Quotient.mk r).symm) = if JoinedIn (U ∩ V) b a then t else 1 := by
    by_cases h : a = o
    · subst a
      refine ⟨Path.refl o, Path.refl o, fun _ _ => ho.1, fun _ _ => ho.2,
        fun _ => ⟨rfl, rfl⟩, ?_⟩
      rw [ite_eq_right hn, Path.Homotopic.Quotient.trans_symm]
      rfl
    by_cases k : JoinedIn (U ∩ V) b a
    · obtain ⟨l, hl⟩ := k
      refine ⟨p.trans l, q.trans l, fun _ => trans_mem p l hp (fun z => (hl z).1),
        fun _ => trans_mem q l hq (fun z => (hl z).2), fun e => (h e).elim, ?_⟩
      rw [ite_eq_left (show JoinedIn (U ∩ V) b a from ⟨l, hl⟩)]
      exact comparison_trans p q l
    have h' : ∃ l : Path o a, (a ∈ U → ∀ z, l z ∈ U) ∧ (a ∈ V → ∀ z, l z ∈ V) := by
      by_cases ha : a ∈ U
      · by_cases ha' : a ∈ V
        · obtain ⟨l, hl⟩ := (hc a ⟨ha, ha'⟩).resolve_right k
          exact ⟨l, fun _ z => (hl z).1, fun _ z => (hl z).2⟩
        obtain ⟨l, hl⟩ := hu.joinedIn o ho.1 a ha
        exact ⟨l, fun _ => hl, fun e => (ha' e).elim⟩
      have ha' : a ∈ U ∪ V := huv.symm ▸ mem_univ a
      obtain ⟨l, hl⟩ := hv.joinedIn o ho.2 a (ha'.resolve_left ha)
      exact ⟨l, fun e => (ha e).elim, fun _ => hl⟩
    obtain ⟨l, hl, hl'⟩ := h'
    refine ⟨l, l, hl, hl', fun e => (h e).elim, ?_⟩
    rw [ite_eq_right k, Path.Homotopic.Quotient.trans_symm]
    rfl
  choose r s hr hs h₀ ht using he
  refine ⟨r, s, hr, hs, (h₀ o rfl).1, (h₀ o rfl).2, fun a => ?_⟩
  change ∀ z, comparison r s z = if JoinedIn (U ∩ V) b z then t else 1 at ht
  exact ⟨fun h => by rw [ht, ht, ite_eq_left h, ite_eq_left (JoinedIn.refl hb)],
    fun h => by rw [ht, ite_eq_right h]⟩

theorem coord_comparison (r s : ∀ a : X, Path o a) (p : Path x y) :
    coord (fun a => .mk (r a)) (.mk p) * comparison r s x =
      comparison r s y * coord (fun a => .mk (s a)) (.mk p) := by
  let a : Paths o := fun z => .mk (r z)
  let c : Paths o := fun z => .mk (s z)
  let l := Path.Homotopic.Quotient.mk p
  change FundamentalGroup.fromPath (((c x).trans (a x).symm).trans
    (((a x).trans l).trans (a y).symm)) =
    FundamentalGroup.fromPath ((((c x).trans l).trans (c y).symm).trans
      ((c y).trans (a y).symm))
  simp only [Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc (a x).symm (a x),
    ← Path.Homotopic.Quotient.trans_assoc (c y).symm (c y),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

end B0192.FundamentalInclusion
