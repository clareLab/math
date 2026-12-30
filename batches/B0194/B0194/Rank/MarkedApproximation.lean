module

public import B0194.Rank.FieldRank
public import B0194.Rank.LocalTransfer
public import B0194.Rank.MarkedLimit

@[expose] public noncomputable section

namespace B0194

open Filter Topology

universe u

variable {F G I : Type*} [Group F] [Group G] {Q : I → Type*} [∀ i, Group (Q i)]
  {l : Filter I} {q : F →* G} {p : ∀ i, F →* Q i}

theorem toComplexHom_surjective (G : Type*) [Group G] :
    Function.Surjective (toComplexHom ⊤ G) := by
  intro x
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u + v, map_add _ _ _⟩
  | single g c =>
    refine ⟨MonoidAlgebra.single g ⟨c, Subfield.mem_top c⟩, ?_⟩
    rw [toComplexHom, MonoidAlgebra.mapRingHom_single]
    rfl

theorem maximal_vnRank (hm : IsMaximalRank (tauFun ⊤ G)) :
    IsMaximalRank (fun m n (A : Mat (MonoidAlgebra ℂ G) m n) => vnRank A) := by
  intro s hd m n A
  obtain ⟨B, rfl⟩ := SylvesterRank.lift_matrix _ (toComplexHom_surjective G) A
  exact hm (s.comap (toComplexHom ⊤ G)) (fun _ _ X => hd _ _ (X.map (toComplexHom ⊤ G))) m n B

theorem rangeRestrict_mapDomain (q : F →* G) (x : MonoidAlgebra ℂ F) :
    MonoidAlgebra.mapDomain ((↑) : q.range → G) (MonoidAlgebra.mapDomain q.rangeRestrict x) =
      MonoidAlgebra.mapDomain q x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [MonoidAlgebra.mapDomain_zero]
  | add x y hx hy => simp only [MonoidAlgebra.mapDomain_add, hx, hy]
  | single g c => simp only [MonoidAlgebra.mapDomain_single]; rfl

theorem vnRank_rangeRestrict (q : F →* G) {m n : ℕ} (A : Mat (MonoidAlgebra ℂ F) m n) :
    vnRank (A.map (MonoidAlgebra.mapDomain q.rangeRestrict)) =
      vnRank (A.map (MonoidAlgebra.mapDomain q)) := by
  rw [← vnRank_map_subtype q.range]
  exact congrArg vnRank (Matrix.ext fun i j => rangeRestrict_mapDomain q (A i j))

theorem MarkedConvergence.tendsto_of_maximal_range (h : MarkedConvergence q p l)
    (hm : IsMaximalRank (tauFun ⊤ q.range)) {m n : ℕ} (A : Mat (MonoidAlgebra ℂ F) m n) :
    Tendsto (fun i => vnRank (A.map (MonoidAlgebra.mapDomain (p i)))) l
      (𝓝 (vnRank (A.map (MonoidAlgebra.mapDomain q)))) := by
  have he : MarkedConvergence q.rangeRestrict p l := by
    intro g
    filter_upwards [h g] with i hi
    exact hi.trans ⟨fun hq => Subtype.ext hq, fun hq => congrArg Subtype.val hq⟩
  rw [← vnRank_rangeRestrict]
  exact he.tendsto_of_maximal q.rangeRestrict_surjective (maximal_vnRank hm) A

theorem markedApproximation_of_maximal_range {r : ℕ} (q : FreeGroup (Fin r) →* G)
    (hm : IsMaximalRank (tauFun ⊤ q.range)) : MarkedApproximation q := by
  intro N _ hN m n A
  have h : MarkedConvergence q (fun i => QuotientGroup.mk' (N i)) atTop := by
    intro g
    filter_upwards [hN g] with i hi
    exact (QuotientGroup.eq_one_iff g).trans hi
  exact h.tendsto_of_maximal_range hm A

theorem markedApproximation_of_amenable_range {r : ℕ} (q : FreeGroup (Fin r) →* G)
    (ha : IsAmenable q.range) : MarkedApproximation q :=
  markedApproximation_of_maximal_range q (maximalRank_of_amenable ⊤ ha)

theorem classLPlus_subgroupClosed : SubgroupClosed ClassLPlus.{u} := by
  intro G _ H hG P hiso h1 hsub hun htree hext
  exact hsub G H (hG P hiso h1 hsub hun htree hext)

theorem graphClassApproximation_iff :
    Statements.GraphClassApproximation.{u} ↔
      ∀ (G : Type u) [Group G], ClassLPlus G → ∀ k : Subfield ℂ, IsMaximalRank (tauFun k G) := by
  constructor
  · exact fun h G _ hG => (h G hG).1
  · intro hm G _ hG
    exact ⟨hm G hG, fun _ q => markedApproximation_of_maximal_range q
      (hm _ (classLPlus_subgroupClosed G q.range hG) ⊤)⟩

end B0194
