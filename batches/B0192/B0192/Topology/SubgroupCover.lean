module

public import B0192.Topology.Covering
public import B0192.Topology.TransportCover
public import Mathlib.GroupTheory.GroupAction.Quotient

public section

namespace B0192

open MulAction

universe u v

variable {X : Type u} [TopologicalSpace X] {B : Type v}

namespace PathTransport

theorem joined (D : PathTransport X B) {x y : X} (p : Path.Homotopic.Quotient x y) (b : B) :
    Joined (⟨x, b⟩ : D.TotalSpace) ⟨y, D.act p b⟩ := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  exact ⟨(D.exists_lift p b).choose⟩

theorem monodromy (D : PathTransport X B) (hp : IsCoveringMap D.projection)
    (x : X) (p : Path.Homotopic.Quotient x x) (b : B) :
    (hp.monodromy p ⟨⟨x, b⟩, rfl⟩).val = (⟨x, D.act p b⟩ : D.TotalSpace) := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  obtain ⟨γ, hγ⟩ := D.exists_lift p b
  exact (hp.monodromy_eq_apply_one (e := ⟨⟨x, b⟩, rfl⟩) (Γ := γ) hγ γ.source).trans γ.target

theorem exists_of_action [PathConnectedSpace X] (x : X)
    [MulAction (FundamentalGroup X x) B] :
    ∃ D : PathTransport X B, ∀ g : FundamentalGroup X x, ∀ b, D.act g.asHom b = g • b := by
  classical
  have hh (y : X) : ∃ p : Path.Homotopic.Quotient x y, ∀ h : y = x,
      p.cast rfl h.symm = .refl x := by
    by_cases h : y = x
    · subst y
      exact ⟨.refl x, fun _ => Path.Homotopic.Quotient.cast_rfl_rfl _⟩
    exact ⟨.mk (PathConnectedSpace.somePath x y), fun he => (h he).elim⟩
  choose r hr using hh
  have hx : r x = .refl x := (Path.Homotopic.Quotient.cast_rfl_rfl _).symm.trans (hr x rfl)
  let a {y z : X} (p : Path.Homotopic.Quotient y z) :=
    FundamentalGroup.fromPath (((r y).trans p).trans (r z).symm)
  have he (y) : a (.refl y) = 1 := by
    unfold a
    rw [Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_symm]
    rfl
  have hm {y z t : X} (p : Path.Homotopic.Quotient y z) (q : Path.Homotopic.Quotient z t) :
      a (p.trans q) = a q * a p := by
    change FundamentalGroup.fromPath _ = FundamentalGroup.fromPath
      ((((r y).trans p).trans (r z).symm).trans (((r z).trans q).trans (r t).symm))
    simp only [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc
      (r z).symm (r z), Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  refine ⟨⟨fun p b => a p • b, fun y b => by rw [he, one_smul],
    fun p q b => by rw [hm, mul_smul]⟩, ?_⟩
  intro g b
  change a g.asHom • b = g • b
  have hg : a g.asHom = g := by
    unfold a
    rw [hx, Path.Homotopic.Quotient.refl_trans]
    change FundamentalGroup.fromPath (g.asHom.trans (.refl x)) = g
    rw [Path.Homotopic.Quotient.trans_refl]
  rw [hg]

theorem pathConnected_of_transitive [PathConnectedSpace X] (D : PathTransport X B)
    (x : X) (b : B) (h : ∀ c, ∃ p : Path.Homotopic.Quotient x x, D.act p b = c) :
    PathConnectedSpace D.TotalSpace := by
  let e : D.TotalSpace := ⟨x, b⟩
  have he : ∀ z, Joined e z := by
    rintro ⟨y, c⟩
    let p := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x y)
    obtain ⟨q, hq⟩ := h (D.act p.symm c)
    have hh := D.joined (q.trans p) b
    rwa [D.trans, hq, D.symm_act] at hh
  exact ⟨⟨e⟩, fun y z => (he y).symm.trans (he z)⟩

end PathTransport

theorem exists_subgroup_cover [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (h : ∀ x : X, ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ SimplyConnectedSpace U)
    (x : X) (L : Subgroup (FundamentalGroup X x)) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (p : E → X) (e : E), IsCoveringMap p ∧
      p e = x ∧ PathConnectedSpace E ∧ Nonempty (FundamentalGroup E e ≃* L) := by
  let G := FundamentalGroup X x
  let B := G ⧸ L
  let b : B := ↑(1 : G)
  obtain ⟨D, hd⟩ := PathTransport.exists_of_action (B := B) x
  let e : D.TotalSpace := ⟨x, b⟩
  have hp := D.isCoveringMap h
  refine ⟨D.TotalSpace, inferInstance, D.projection, e, hp, rfl,
    D.pathConnected_of_transitive x b ?_, ?_⟩
  · intro c
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    refine ⟨g.asHom, (hd g b).trans ?_⟩
    exact congrArg (fun a : G => (↑a : B)) (mul_one g)
  let _ := hp.fundamentalGroupMulAction x
  have he : stabilizer G (⟨e, rfl⟩ : D.projection ⁻¹' {x}) = L := by
    refine Eq.trans ?_ (stabilizer_quotient L)
    ext g
    rw [mem_stabilizer_iff, mem_stabilizer_iff]
    have hm := D.monodromy hp x g.asHom b
    rw [hd] at hm
    constructor
    · intro hg
      exact congrArg PathTransport.TotalSpace.value
        (hm.symm.trans (congrArg Subtype.val hg))
    intro hg
    exact Subtype.ext (hm.trans (congrArg (PathTransport.TotalSpace.mk x) hg))
  obtain ⟨d⟩ := covering_group_equiv hp e
  exact ⟨d.trans (MulEquiv.subgroupCongr he)⟩

end B0192
