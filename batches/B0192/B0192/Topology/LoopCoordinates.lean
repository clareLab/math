module

public import B0192.Topology.SubgroupCover
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section

namespace B0192

open Set unitInterval

universe u

variable {X : Type u} [TopologicalSpace X] {o : X}

namespace LoopCoordinates

abbrev Paths (o : X) := ∀ y : X, Path.Homotopic.Quotient o y

noncomputable def coord (r : Paths o) {x y : X} (p : Path.Homotopic.Quotient x y) :
    FundamentalGroup X o := FundamentalGroup.fromPath (((r x).trans p).trans (r y).symm)

theorem coord_trans (r : Paths o) {x y z : X} (p : Path.Homotopic.Quotient x y)
    (q : Path.Homotopic.Quotient y z) :
    coord r (p.trans q) = coord r q * coord r p := by
  unfold coord
  change _ = FundamentalGroup.fromPath
    ((((r x).trans p).trans (r y).symm).trans (((r y).trans q).trans (r z).symm))
  simp only [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc
    (r y).symm (r y), Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

theorem coord_cast (r : Paths o) {x y x' y' : X} (p : Path x y) (hx : x' = x) (hy : y' = y) :
    coord r (.mk (p.cast hx hy)) = coord r (.mk p) := by
  subst x' y'
  rfl

theorem coord_mem_of_cover {ι : Type*} (r : Paths o) (H : Subgroup (FundamentalGroup X o))
    (U : ι → Set X) (hu : ∀ i, IsOpen (U i))
    (h : ∀ i, ∀ {x y : X}, ∀ p : Path x y, (∀ t, p t ∈ U i) → coord r (.mk p) ∈ H)
    {x y : X} (p : Path x y) (hp : ∀ t, p t ∈ ⋃ i, U i) :
    coord r (.mk p) ∈ H := by
  obtain ⟨t, h₀, ht, ⟨m, hm⟩, hs⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun i => (hu i).preimage p.continuous)
      (fun s _ => by
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hp s)
        exact mem_iUnion.mpr ⟨i, hi⟩)
  have hh (n : ℕ) : coord r (.mk (p.subpath 0 (t n))) ∈ H := by
    induction n with
    | zero =>
      rw [h₀, Path.subpath_self, Path.Homotopic.Quotient.mk_refl]
      unfold coord
      rw [Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_symm]
      exact H.one_mem
    | succ n ih =>
      rw [← Path.Homotopic.mk_subpath_trans_mk_subpath p 0 (t n), coord_trans]
      obtain ⟨i, hi⟩ := hs n
      refine H.mul_mem (h i _ ?_) ih
      intro s
      have ha : p.subpath (t n) (t (n + 1)) s ∈ range (p.subpath (t n) (t (n + 1))) :=
        ⟨s, rfl⟩
      rw [Path.range_subpath_of_le _ _ _ (ht (Nat.le_succ n))] at ha
      obtain ⟨a, ha, he⟩ := ha
      rw [← he]
      exact hi ha
  have he := hh m
  rwa [hm m le_rfl, Path.subpath_zero_one, coord_cast] at he

def Compatible (r : Paths o) (U : Set X) : Prop :=
  ∀ {x y : X}, ∀ p : Path x y, (∀ t, p t ∈ U) → (r x).trans (.mk p) = r y

theorem exists_compatible [PathConnectedSpace X] (o : X) (U : Set X)
    [SimplyConnectedSpace U] (a : U) : ∃ r : Paths o, Compatible r U := by
  classical
  let q := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath o a.val)
  let s (x : U) := PathConnectedSpace.somePath a x
  let t (x : U) := Path.Homotopic.Quotient.mk ((s x).map continuous_subtype_val)
  let r : Paths o := fun x => if h : x ∈ U then q.trans (t ⟨x, h⟩)
    else .mk (PathConnectedSpace.somePath o x)
  refine ⟨r, ?_⟩
  intro x y p hp
  have hx : x ∈ U := p.source ▸ hp 0
  have hy : y ∈ U := p.target ▸ hp 1
  let b : U := ⟨x, hx⟩
  let c : U := ⟨y, hy⟩
  let l : Path b c := ⟨⟨fun z => ⟨p z, hp z⟩, p.continuous.subtype_mk _⟩,
    Subtype.ext p.source, Subtype.ext p.target⟩
  have hh := Subsingleton.elim (Path.Homotopic.Quotient.mk ((s b).trans l))
    (Path.Homotopic.Quotient.mk (s c))
  have hm := congrArg (fun z => Path.Homotopic.Quotient.map z
    (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))) hh
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
    Path.map_trans, Path.Homotopic.Quotient.mk_trans] at hm
  simp only [r, dite_eq_left hx, dite_eq_left hy, Path.Homotopic.Quotient.trans_assoc]
  exact congrArg (fun z => q.trans z) hm

noncomputable def transition (r s : Paths o) (x : X) : FundamentalGroup X o :=
  FundamentalGroup.fromPath ((r x).trans (s x).symm)

theorem transition_eq {r s : Paths o} {U V : Set X} (hr : Compatible r U)
    (hs : Compatible s V) {x y : X} (h : JoinedIn (U ∩ V) x y) :
    transition r s y = transition r s x := by
  obtain ⟨p, hp⟩ := h
  unfold transition
  have he : (Path.Homotopic.Quotient.mk p).trans (s y).symm = (s x).symm := by
    calc
      _ = ((s x).symm.trans (s x)).trans ((Path.Homotopic.Quotient.mk p).trans (s y).symm) :=
        by simp
      _ = _ := by
        rw [Path.Homotopic.Quotient.trans_assoc,
          ← Path.Homotopic.Quotient.trans_assoc (s x), hs p (fun t => (hp t).2),
          Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
  rw [← hr p (fun t => (hp t).1), Path.Homotopic.Quotient.trans_assoc, he]

theorem finite_transition [LocallyPathConnectedSpace X] {r s : Paths o} {U V K : Set X}
    (hu : IsOpen U) (hv : IsOpen V) (hr : Compatible r U) (hs : Compatible s V)
    (hk : IsCompact K) (h : K ⊆ U ∩ V) : (transition r s '' K).Finite := by
  let _ := isCompact_iff_compactSpace.mp hk
  let f (z : K) := transition r s z
  have hf : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro x
    exact ⟨Subtype.val ⁻¹' pathComponentIn (U ∩ V) x.val,
      ((hu.inter hv).pathComponentIn _).preimage continuous_subtype_val,
      mem_pathComponentIn_self (h x.2), fun y hy => transition_eq hr hs hy⟩
  rw [← Set.range_domRestrict]
  exact hf.range_finite

theorem coord_eq {s : Paths o} {U : Set X} (hs : Compatible s U) (r : Paths o)
    {x y : X} (p : Path x y) (hp : ∀ t, p t ∈ U) :
    coord r (.mk p) = transition s r y * transition r s x := by
  unfold coord transition
  change _ = FundamentalGroup.fromPath
    (((r x).trans (s x).symm).trans ((s y).trans (r y).symm))
  rw [← hs p hp]
  simp only [Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc (s x).symm (s x),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

end LoopCoordinates

end B0192
