module

public import B0192.GraphRing.TransportEntry
public import B0192.CrossedProduct.Lewin
public import B0192.Sylvester.PartitionBound

@[expose] public section

namespace B0192.CrossedProduct

universe u

open MulAction Matrix

variable {K G : Type u} [DivisionRing K] [Group G] {T : TreeAction G}
  {X : CrossedProduct K G} {D B : DivRep (X.sub ⊤)}

variable {μ κ : Type*} [Fintype μ] [Fintype κ]

def totalMap (X : CrossedProduct K G) (D : DivRep (X.sub ⊤)) : X.R →+* D.D :=
  D.map.comp X.topInclusion

theorem columnRank_le_of_isLewin (hd : X.IsHughesFree ⊤ D) (B : DivRep (X.sub ⊤))
    {L : Subgroup G} (hl : IsLewin L) (A : Matrix μ κ X.R) (ha : ∀ a b, A a b ∈ X.sub L) :
    columnRank (A.map (X.totalMap B)) ≤ columnRank (A.map (X.totalMap D)) := by
  obtain ⟨U, hu, hv⟩ := hl.2 K (X.restrict L)
  let e := RingEquiv.ofBijective (X.restrictTop L) (X.restrictTop_bijective L)
  let C : Matrix μ κ (X.sub L) := Matrix.of fun a b => ⟨_, ha a b⟩
  let l := Subring.inclusion (X.sub_mono (show L ≤ ⊤ from le_top))
  have hr := X.columnRank_of_isLinnell hd.1 (show L ≤ ⊤ from le_top)
    (X.isLinnell_of_isHughesFree (X.isHughesFree_of_restrict L hu))
    (X.isLinnell_of_isHughesFree hd) C
  let p := (Fintype.equivFin μ).symm
  let q := (Fintype.equivFin κ).symm
  have hh := (hv.comp_equiv e).2.2 (B.comp l) _ _ (C.submatrix p q)
  rw [rightRank_eq_columnRank, rightRank_eq_columnRank, ← submatrix_map, ← submatrix_map,
    columnRank_submatrix, columnRank_submatrix] at hh
  exact hh.trans_eq hr

theorem columnRank_le_of_transport (hd : X.IsHughesFree ⊤ D) (B : DivRep (X.sub ⊤))
    (hv : ∀ v : T.V, IsLewin (stabilizer G v)) {x : μ → T.V} {y : κ → T.V}
    (A : Matrix μ κ X.R) (ha : ∀ a b, IsTransportEntry T X (x a) (y b) (A a b)) :
    columnRank (A.map (X.totalMap B)) ≤ columnRank (A.map (X.totalMap D)) := by
  refine columnRank_le_of_partition (fun a => orbitRep G (x a)) (fun b => orbitRep G (y b))
    _ _ ?_ ?_
  · intro a b h
    rw [Matrix.map_apply, Matrix.map_apply, (ha a b).eq_zero h, map_zero, map_zero]
    exact ⟨rfl, rfl⟩
  intro v ι ν _ _ p q hp hq
  let s (a) := X.vertexLift T (x (p a))
  let t (b) := (X.vertexLift T (y (q b)))⁻¹
  let M := Matrix.of fun a b =>
    X.homogeneousValue (s a) * A (p a) (q b) * X.homogeneousValue (t b)
  have hm (a b) : M a b ∈ X.sub (stabilizer G v) := by
    have hs : X.totalDegree (s a) • x (p a) = v := (X.vertexLift_smul T _).trans (hp a)
    have ht : X.totalDegree (t b) • v = y (q b) := by
      unfold t
      rw [map_inv, inv_smul_eq_iff, X.vertexLift_smul, hq]
    exact (((IsTransportEntry.unit (s a) hs).mul (ha _ _)).mul
      (IsTransportEntry.unit (t b) ht)).mem_stabilizer
  have hh (C : DivRep (X.sub ⊤)) :
      columnRank (M.map (X.totalMap C)) =
        columnRank ((A.map (X.totalMap C)).submatrix p q) := by
    refine Eq.trans ?_ (columnRank_scale _ (fun a => (X.unitHom C (s a) : C.D))
      (fun b => (X.unitHom C (t b) : C.D)) (fun _ => Units.ne_zero _) (fun _ => Units.ne_zero _))
    apply congrArg columnRank
    ext a b
    simp only [M, Matrix.map_apply, Matrix.of_apply, map_mul]
    rfl
  rw [← hh, ← hh]
  exact columnRank_le_of_isLewin hd B (hv v) M hm

end B0192.CrossedProduct
