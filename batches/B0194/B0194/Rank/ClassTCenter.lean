module

public import B0194.Rank.CenterDenominator

@[expose] public noncomputable section

namespace B0194

universe u

theorem centerValuedAtiyah_isoClosed (k : Subfield ℂ) :
    IsoClosed.{u} (fun G _ => CenterValuedAtiyah k G) := by
  intro G H _ _ e h
  rw [centerValuedAtiyah_iff] at h ⊢
  intro m n A
  let B := A.map (MonoidAlgebra.mapDomain e.symm)
  have he (x : MonoidAlgebra k H) :
      MonoidAlgebra.mapDomain e.toMonoidHom (toComplex k (MonoidAlgebra.mapDomain e.symm x)) =
        toComplex k x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp [toComplex]
    | add x y hx hy =>
      simp only [toComplex, MonoidAlgebra.mapDomain_add, MonoidAlgebra.map_add] at hx hy ⊢
      rw [hx, hy]
    | single g c => simp [toComplex, MonoidAlgebra.map_single]
  have hm : A.map (toComplex k) =
      (B.map (toComplex k)).map (MonoidAlgebra.mapDomain e.toMonoidHom) :=
    Matrix.ext fun i j => (he (A i j)).symm
  rw [hm, centerRank_map (f := e.toMonoidHom) e.injective]
  exact induceCenter_mem _ (h m n B)

theorem centerValuedAtiyahClassT_iff_treeClosed :
    Statements.CenterValuedAtiyahClassT.{u} ↔
      ∀ k : Subfield ℂ, IsConjugationStable k → ∀ d : ℕ, TreeClosed.{u}
        (fun G _ => ClassT G ∧ (CommonMultiple G d → CenterValuedAtiyah k G)) := by
  constructor
  · intro h k hk d G _ T ht
    have hg := classT_treeClosed G T fun x => (ht x).1
    refine ⟨hg, fun hd => ?_⟩
    obtain ⟨e, he, _⟩ := hd.exists_lcm
    exact h G hg e he k hk
  intro ht G _ hg d hd k hk
  let P : GroupClass.{u} :=
    fun H _ => ClassT H ∧ (CommonMultiple H d → CenterValuedAtiyah k H)
  have hi : IsoClosed P := by
    intro H K _ _ e h
    exact ⟨classT_isoClosed H K e h.1, fun hK => centerValuedAtiyah_isoClosed k H K e
      (h.2 (hK.comap e.toMonoidHom e.injective))⟩
  have hf (H : Type u) [Group H] (h : Finite H) : P H := by
    let := Fintype.ofFinite H
    refine ⟨?_, fun _ => centerValuedAtiyah_finite hk⟩
    intro Q _ hQ _ _
    exact hQ H h
  have hu : UnionClosed P := by
    intro H _ S hs hc hp
    refine ⟨classT_unionClosed H S hs hc fun K hK => (hp K hK).1, fun hh => ?_⟩
    exact centerValuedAtiyah_unionClosed k H S hs hc fun K hK =>
      (hp K hK).2 (hh.comap K.subtype K.subtype_injective)
  exact (hg P hi hf hu (ht k hk d)).2 ⟨hd.1, hd.2.1⟩

end B0194
