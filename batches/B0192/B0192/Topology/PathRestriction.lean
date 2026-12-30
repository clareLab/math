module

public import B0192.Topology.LoopCoordinates
public import B0192.Topology.CompactHomotopy
public import B0192.Topology.LocalSystem

@[expose] public noncomputable section

namespace B0192.FundamentalInclusion

open Set LoopCoordinates

universe u v

variable {X : Type u} [TopologicalSpace X] {o x y : X} {A B : Set X}
  {G : Type v} [Group G]

def restrictPath (p : Path x y) (h : ∀ t, p t ∈ A) :
    Path (⟨x, p.source ▸ h 0⟩ : A) ⟨y, p.target ▸ h 1⟩ :=
  ⟨⟨fun t => ⟨p t, h t⟩, p.continuous.subtype_mk _⟩,
    Subtype.ext p.source, Subtype.ext p.target⟩

def StaysIn (r : ∀ x : X, Path o x) (A : Set X) : Prop :=
  ∀ x ∈ A, ∀ t, r x t ∈ A

variable {r : ∀ x : X, Path o x}

def localPaths (ha : o ∈ A) (hr : StaysIn r A) : Paths (⟨o, ha⟩ : A) :=
  fun x => .mk (restrictPath (r x.val) (hr x x.2))

def localCoord (ha : o ∈ A) (hr : StaysIn r A) (p : Path x y) (hp : ∀ t, p t ∈ A) :=
  coord (localPaths ha hr) (.mk (restrictPath p hp))

theorem coord_map {Y : Type*} [TopologicalSpace Y] (f : C(X, Y))
    (s : ∀ x : X, Path o x) (p : Path x y) :
    FundamentalGroup.map f o (coord (fun z => .mk (s z)) (.mk p)) =
      FundamentalGroup.fromPath
        (((Path.Homotopic.Quotient.mk ((s x).map f.continuous)).trans
          (.mk (p.map f.continuous))).trans
          (Path.Homotopic.Quotient.mk ((s y).map f.continuous)).symm) := by
  change FundamentalGroup.fromPath
    ((Path.Homotopic.Quotient.mk (((s x).trans p).trans (s y).symm)).map f) = _
  rw [← Path.Homotopic.Quotient.mk_map, Path.map_trans, Path.map_trans, ← Path.map_symm]
  rfl

theorem ambient_localCoord (ha : o ∈ A) (hr : StaysIn r A) (p : Path x y)
    (hp : ∀ t, p t ∈ A) :
    ambient ha (localCoord ha hr p hp) = coord (fun z => .mk (r z)) (.mk p) :=
  coord_map (o := (⟨o, ha⟩ : A)) (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X))
    (fun z => restrictPath (r z.val) (hr z z.2)) (restrictPath p hp)

theorem inclusion_localCoord (ha : o ∈ A) (hr : StaysIn r A) (hs : StaysIn r B)
    (h : A ⊆ B) (p : Path x y) (hp : ∀ t, p t ∈ A) :
    inclusion ha h (localCoord ha hr p hp) =
      localCoord (h ha) hs p (fun t => h (hp t)) :=
  coord_map (o := (⟨o, ha⟩ : A)) (⟨Set.inclusion h, continuous_inclusion h⟩ : C(A, B))
    (fun z => restrictPath (r z.val) (hr z z.2)) (restrictPath p hp)

theorem coord_loop (s : Paths o) (hs : s o = .refl o)
    (p : Path.Homotopic.Quotient o o) : coord s p = FundamentalGroup.fromPath p := by
  unfold coord
  rw [hs, Path.Homotopic.Quotient.refl_trans]
  change FundamentalGroup.fromPath (p.trans (.refl o)) = _
  rw [Path.Homotopic.Quotient.trans_refl]

theorem localCoord_loop (ha : o ∈ A) (hr : StaysIn r A) (ho : r o = Path.refl o)
    (p : Path (⟨o, ha⟩ : A) ⟨o, ha⟩) :
    localCoord ha hr (p.map continuous_subtype_val) (fun t => (p t).2) =
      FundamentalGroup.fromPath (.mk p) := by
  have he : localPaths ha hr ⟨o, ha⟩ = .refl _ := by
    have hh : restrictPath (r o) (hr o ha) = Path.refl (⟨o, ha⟩ : A) := by
      ext t
      change r o t = o
      rw [ho]
      rfl
    exact congrArg Path.Homotopic.Quotient.mk hh
  exact coord_loop _ he (.mk p)

def Represents (w : PathWeight X G) (ha : o ∈ A) (hr : StaysIn r A)
    (f : FundamentalGroup A ⟨o, ha⟩ →* G) : Prop :=
  ∀ ⦃x y : X⦄ (p : Path x y) (hp : ∀ t, p t ∈ A), w.weight p = f (localCoord ha hr p hp)

variable {w : PathWeight X G} {ha : o ∈ A} {hr : StaysIn r A}
  {f : FundamentalGroup A ⟨o, ha⟩ →* G}

theorem Represents.flat (h : Represents w ha hr f) : w.IsFlatOn A := by
  intro x y p hp a b c
  have hs (i j) (t) : p.subpath i j t ∈ A := hp _
  rw [h _ (hs b c), h _ (hs a b), h _ (hs a c), ← map_mul]
  let q := restrictPath p hp
  change f (coord (localPaths ha hr) (.mk (q.subpath b c)) *
    coord (localPaths ha hr) (.mk (q.subpath a b))) =
      f (coord (localPaths ha hr) (.mk (q.subpath a c)))
  rw [← coord_trans, Path.Homotopic.mk_subpath_trans_mk_subpath]

theorem Represents.exactOn (h : Represents w ha hr f) (s : B ⊆ A)
    [SimplyConnectedSpace B] (b : B) : ∃ g, w.IsExactOn B g := by
  let q (x : B) := PathConnectedSpace.somePath b x
  let l := localPaths ha hr
  let g (x : B) := f (coord l (.mk ((q x).map (continuous_inclusion s))))
  refine ⟨g, fun x y p hp => ?_⟩
  let t : Path x y := restrictPath p hp
  have hh := Subsingleton.elim (Path.Homotopic.Quotient.mk ((q x).trans t))
    (Path.Homotopic.Quotient.mk (q y))
  have hm := congrArg (fun z => Path.Homotopic.Quotient.map z
    (⟨Set.inclusion s, continuous_inclusion s⟩ : C(B, A))) hh
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
    Path.map_trans, Path.Homotopic.Quotient.mk_trans] at hm
  rw [h p (fun t => s (hp t))]
  change f (coord l (.mk (t.map (continuous_inclusion s)))) *
    f (coord l (.mk ((q x).map (continuous_inclusion s)))) =
      f (coord l (.mk ((q y).map (continuous_inclusion s))))
  rw [← map_mul, ← coord_trans, hm]

end B0192.FundamentalInclusion
