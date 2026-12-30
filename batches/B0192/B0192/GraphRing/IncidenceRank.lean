module

public import B0192.GraphRing.IncidenceFormula

public section

namespace B0192.CrossedProduct

universe u

open MulAction Matrix SkewLaurentSeries

variable {K G : Type u} [DivisionRing K] [Group G] {X : CrossedProduct K G}
  {T : TreeAction G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}
  {U : DivRep (X.treeRing T i)}
  {I : Type*} [Fintype I] [DecidableEq I] {ι : I → Type*}
  [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] {μ : Type*} [Fintype μ] [DecidableEq μ]
  {H : Subgroup (⊤ : Subgroup G)} {x : μ → T.V} {v w : I → T.V}
  {s : ∀ j, ι j → X.homogeneousUnits ⊤}
  {P Q : Matrix μ (Σ j, ι j) (X.subgroupRing H)}

omit [DecidableEq μ] in
theorem columnRank_map_add_scale {D R ν : Type*} [DivisionRing D] [Ring R]
    [Fintype ν] (f : R →+* D) (A B : Matrix μ ν R) (c : ν → D) (hc : ∀ b, c b ≠ 0) :
    columnRank (Matrix.of (fun a b => f (A a b) * c b) +
      Matrix.of (fun a b => f (B a b) * c b)) = columnRank ((A + B).map f) := by
  refine Eq.trans ?_ (columnRank_scale _ (fun _ => 1) c (fun _ => one_ne_zero) hc)
  apply congrArg columnRank
  ext a b
  simp only [Matrix.add_apply, Matrix.of_apply, Matrix.map_apply, map_add, one_mul, add_mul]

theorem exists_subgroupTwist_of_incidence (hG : IsLocallyIndicable G)
    (hi : ∀ v, X.IsHughesFree _ (i v)) (hu : U.IsUniversal)
    (hr : IsSylvesterDomain (X.treeRing T i)) (hn : H ≠ ⊥) (hf : H.FG)
    (ht : T.IsEdgeTransversal v w)
    (hp : ∀ a j b, X.IsIncidenceEntry H (x a) ((X.degree ⊤ (s j b) : G) • v j) (P a ⟨j, b⟩))
    (hq : ∀ a j b, X.IsIncidenceEntry H (x a) ((X.degree ⊤ (s j b) : G) • w j) (Q a ⟨j, b⟩))
    (h₀ : ∀ j, v j = w j → ∀ a b, Q a ⟨j, b⟩ = 0) :
    let D := X.treeRep T i U
    ∃ χ : H →* Multiplicative ℤ, (∃ y, χ y ≠ 1) ∧
      columnRank ((P + Q).map (X.subgroupTwist D χ)) ≤
        columnRank ((P + Q).map (X.subgroupMap D H)) := by
  intro D
  let c (b : Σ j, ι j) := (X.unitHom D (s b.1 b.2) : D.D)
  let Y (A : Matrix μ (Σ j, ι j) (X.subgroupRing H)) :=
    Matrix.of fun a b => X.subgroupMap D H (A a b) * c b
  let Y' (A : Matrix μ (Σ j, ι j) (X.subgroupRing H)) (χ : H →* Multiplicative ℤ) :=
    Matrix.of fun a b => X.subgroupTwist D χ (A a b) * C 1 (c b)
  let E (j : I) := endpointStabilizer T (v j) (w j)
  have he : HasIncidenceRankFormula (X.degree ⊤) (X.unitHom D) E (Y P + Y Q) (Y Q) := by
    have hP : Y P = (X.incidenceMatrix T i s P).map U.map := (incidenceMatrix_map U s P).symm
    have hQ : Y Q = (X.incidenceMatrix T i s Q).map U.map := (incidenceMatrix_map U s Q).symm
    rw [hP, hQ]
    exact hasIncidenceRankFormula_treeRing (fun v => (hi v).2.2.1) hu hr ht hp hq h₀
  have hl := isLocallyIndicable_of_injective (⊤ : Subgroup G).subtype
    (Subgroup.subtype_injective _) hG
  obtain ⟨χ, hχ, hle⟩ := exists_incidence_character (X.degree_negOne ⊤) (X.unitHom_negOne D)
    (X.degree_surjective ⊤) hl hn hf
    (fun a _ h β _ => X.isPowerIndependent_vertex U a (X.isLinnell_of_isHughesFree (hi a)) h β)
    (E := E) (v := v) (w := w) (fun _ => inf_le_left) (fun _ => inf_le_right)
    s x (Y P) (Y Q) (Y' P) (Y' Q)
    (fun α a j b => (hp a j b).twist D α (s j b))
    (fun α a j b => (hq a j b).twist D α (s j b)) he
  refine ⟨χ, hχ, ?_⟩
  have hc (b) : c b ≠ 0 := Units.ne_zero _
  have hc' (b) : C 1 (c b) ≠ 0 :=
    (map_ne_zero_iff _ (C (1 : RingAut D.D)).injective).mpr (hc b)
  exact (columnRank_map_add_scale (X.subgroupTwist D χ) P Q (fun b => C 1 (c b)) hc').symm.le.trans
    (hle.trans (columnRank_map_add_scale (X.subgroupMap D H) P Q c hc).le)

end B0192.CrossedProduct
