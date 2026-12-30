module

public import B0192.Descent.Comparison
public import B0192.Sylvester.Independence
public import B0192.Sylvester.Invertibility

@[expose] public section

namespace B0192.CrossedProduct

universe u

open MulAction

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {T : TreeAction G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}
  {N : Subgroup G} [N.Normal] [N.FiniteIndex] {B : DivRep (X.sub N)}
  {S : Type*} [Ring S] [Nontrivial S] [IsStablyFiniteRing S]

theorem isLinnell_treeRep_of_specialization
    (hi : ∀ v, X.IsLinnell _ (i v)) (hR : IsSylvesterDomain (X.treeRing T i))
    {U : DivRep (X.treeRing T i)} (hU : U.IsUniversal) (hB : X.IsHughesFree N B)
    (hle : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) (X.sub N)),
      rightRank (A.map fun x => U.map (X.treeRingOf T i x)) ≤ rightRank (A.map B.map))
    (g : X.treeRing T i →+* S) (e : B.D →+* S)
    (he : ∀ x : X.sub N, e (B.map x) = g (X.treeRingOf T i x))
    (s : G ⧸ N → G) (hs : ∀ a, (s a : G ⧸ N) = a)
    [Fintype (G ⧸ N)]
    (hind : ∀ c : G ⧸ N → B.D,
      ∑ a, e (c a) * g (X.treeRingOf T i (X.unit (s a))) = 0 → ∀ a, c a = 0) :
    X.IsLinnell ⊤ (X.treeRep T i U) := by
  let D := X.treeRep T i U
  let F := X.coefficientField D N
  let C := X.coefficientRep D (show N ≤ ⊤ from le_top)
  let ι := (X.treeRingOf T i).comp (X.sub N).subtype
  have hc : ∀ n (A : Matrix (Fin n) (Fin n) (X.sub N)),
      rightRank (A.map C.map) ≤ rightRank (A.map B.map) := by
    intro n A
    have hh := hle n A
    change rightRank ((A.map C.map).map F.subtype) ≤ _ at hh
    erw [rightRank_eq_columnRank, columnRank_map, ← rightRank_eq_columnRank] at hh
    exact hh
  obtain ⟨φ, hφ, -⟩ := hU.exists_equiv_of_factorization hR hB.2.2.1
    (X.isEpic_coefficientRep D (show N ≤ ⊤ from le_top)) ι g e F.subtype he (fun _ => rfl) hc
  let j : B.D →+* U.D := F.subtype.comp φ.toRingHom
  have hj : ∀ a, j (B.map a) = U.map (ι a) := fun a => congrArg F.subtype (hφ a)
  let f : X.R →+* D.D := U.map.comp (X.treeRingOf T i)
  have hl : LinearIndependent F (fun a => f (X.unit (s a))) := by
    rw [Fintype.linearIndependent_iff]
    intro c h a
    have hz : ∑ k, j (φ.symm (c k)) * U.map (X.treeRingOf T i (X.unit (s k))) = 0 := by
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h
      change F.subtype (φ (φ.symm (c k))) * f (X.unit (s k)) = _
      exact congrArg (fun z : F => F.subtype z * f (X.unit (s k))) (φ.apply_symm_apply (c k))
    have hh := hind (fun k => φ.symm (c k)) (sum_eq_zero_of_universal hU hR hB.2.2.1
      ι g e j he hj _ (fun k => X.treeRingOf T i (X.unit (s k))) hz)
    exact φ.symm.injective ((hh a).trans (map_zero φ.symm).symm)
  have hf : ∀ x : X.sub N, f x ∈ F := fun x =>
    Subfield.subset_closure ⟨⟨x, X.mem_sub_top _⟩, x.2, rfl⟩
  have hinj : ∀ x : X.sub N, f x = 0 → x = 0 := by
    intro x hx
    apply hB.2.1
    apply j.injective
    rw [hj, map_zero, map_zero]
    exact hx
  have hr : ∀ x, ∃ a, x * (s a)⁻¹ ∈ N := by
    intro x
    have hh := QuotientGroup.eq_iff_div_mem.1 (hs ↑x).symm
    rw [div_eq_mul_inv] at hh
    exact ⟨↑x, hh⟩
  have hfi := X.injective_of_transversal f F hf hinj hr hl
  refine X.isLinnell_of_finiteIndex (N := N) le_top
    (fun _ _ h => Subtype.ext (hfi h))
    (X.isEpic_treeRep T i (fun v => (hi v).2.1) hU.2.1) ?_
    (X.isLinnell_of_isHughesFree hB) j ?_
  · exact X.independentCosets_of_transversal (r := fun a => ⟨s a, Subgroup.mem_top _⟩)
      (fun x => hr x) hl
  · intro a b hab
    exact (hj a).trans (congrArg f hab)

end B0192.CrossedProduct
