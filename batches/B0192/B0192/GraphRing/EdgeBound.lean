module

public import B0192.GraphRing.IncidenceBound
public import B0192.GraphRing.LocallyIndicable

@[expose] public section

namespace B0192.CrossedProduct

universe u

open MulAction Matrix

variable {K G : Type u} [DivisionRing K] [Group G] {T : TreeAction G}
  {X : CrossedProduct K G} {D B : DivRep (X.sub ⊤)}

theorem isCyclic_of_endpointStabilizer {x y : T.V}
    (hc : IsLocallyCyclic ↥(stabilizer G x ⊓ stabilizer G y))
    (H : Subgroup (⊤ : Subgroup G)) (hh : H ≤ endpointStabilizer T x y) (hf : H.FG) :
    IsCyclic H := by
  let L := stabilizer G x ⊓ stabilizer G y
  let f : H →* L := ((⊤ : Subgroup G).subtype.comp H.subtype).codRestrict L
    fun a => ⟨(hh a.2).1, (hh a.2).2⟩
  have hi : Function.Injective f := fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : L => (z : G)) h))
  have := hc f.range (IsMulFG.of_surjective f.rangeRestrict f.rangeRestrict_surjective)
  let e := MonoidHom.ofInjective hi
  obtain ⟨c, h⟩ := exists_zpow_surjective f.range
  refine ⟨e.symm c, fun a => ?_⟩
  obtain ⟨n, hn⟩ := h (e a)
  exact Subgroup.mem_zpowers_iff.mpr ⟨n, by rw [← map_zpow, show c ^ n = _ from hn,
    e.symm_apply_apply]⟩

variable {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))} {U : DivRep (X.treeRing T i)}
  {I : Type*} [Fintype I] [DecidableEq I] {ι : I → Type*}
  [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] {μ : Type*} [Fintype μ] [DecidableEq μ]
  {x : μ → T.V} {v w : I → T.V} {s : ∀ j, ι j → X.homogeneousUnits ⊤}
  {P Q : Matrix μ (Σ j, ι j) (X.subgroupRing ⊤)}

theorem columnRank_le_of_edgePartition (hi : ∀ v, X.IsHughesFree _ (i v)) (hu : U.IsUniversal)
    (hr : IsSylvesterDomain (X.treeRing T i)) (hd : X.IsHughesFree ⊤ (X.treeRep T i U))
    (B : DivRep (X.sub ⊤)) (hv : ∀ v : T.V, IsLewin (stabilizer G v))
    (ht : T.IsEdgeTransversal v w) (hadj : ∀ j, T.graph.Adj (v j) (w j))
    (hc : ∀ j, IsLocallyCyclic ↥(stabilizer G (v j) ⊓ stabilizer G (w j)))
    (hp : ∀ a j b, X.IsIncidenceEntry ⊤ (x a) ((X.degree ⊤ (s j b) : G) • v j) (P a ⟨j, b⟩))
    (hq : ∀ a j b, X.IsIncidenceEntry ⊤ (x a) ((X.degree ⊤ (s j b) : G) • w j) (Q a ⟨j, b⟩)) :
    columnRank ((P + Q).map (X.subgroupMap B ⊤)) ≤
      columnRank ((P + Q).map (X.subgroupMap (X.treeRep T i U) ⊤)) := by
  let M (A : Matrix μ (Σ j, ι j) (X.subgroupRing ⊤)) := Matrix.of fun a b =>
    (A a b).val * X.homogeneousValue (s b.1 b.2)
  have he (C : DivRep (X.sub ⊤)) :
      columnRank ((M P).map (X.totalMap C) + (M Q).map (X.totalMap C)) =
        columnRank ((P + Q).map (X.subgroupMap C ⊤)) := by
    refine Eq.trans ?_ (columnRank_map_add_scale (X.subgroupMap C ⊤) P Q
      (fun b => (X.unitHom C (s b.1 b.2) : C.D)) (fun _ => Units.ne_zero _))
    apply congrArg columnRank
    ext a b
    simp only [M, Matrix.add_apply, Matrix.map_apply, Matrix.of_apply, map_mul]
    rfl
  rw [← he B, ← he]
  apply columnRank_le_of_incidence (P := M P) (Q := M Q) (x := x) (v := v) (w := w)
    (E := fun j => endpointStabilizer T (v j) (w j)) hd B hv
    (fun a j b => (hp a j b).transport.mul (.unit _ rfl))
    (fun a j b => (hq a j b).transport.mul (.unit _ rfl))
    (fun _ => inf_le_left) (fun _ => inf_le_right)
    (fun j => isCyclic_of_endpointStabilizer (T := T) (hc j))
  exact hasIncidenceRankFormula_treeRing (fun v => (hi v).2.2.1) hu hr ht hp hq
    (fun j h => ((hadj j).ne h).elim)

end B0192.CrossedProduct
