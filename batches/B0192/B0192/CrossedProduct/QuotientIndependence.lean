module

public import B0192.CrossedProduct.QuotientBasis
public import B0192.GraphRing.TransportRank
public import B0192.GraphRing.VertexTwist

@[expose] public section

namespace B0192.CrossedProduct

universe u

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {N : Subgroup G} [N.Normal] {B : DivRep (X.sub N)}
  {s : G ⧸ N → G} (hs : ∀ a, (s a : G ⧸ N) = a)
  {Y : CrossedProduct B.D (G ⧸ N)} (q : X.R →+* Y.R)
  (hq : ∀ x : X.sub N, q x.val = Y.coeff (B.map x))
  (hu : ∀ a, q (X.unit (s a)) = Y.unit a) (E : DivRep (Y.sub ⊤))

def quotientRep : DivRep (X.sub ⊤) :=
  ⟨E.D, (Y.totalMap E).comp (q.comp (X.sub ⊤).subtype)⟩

include hq hu in
theorem isEpic_quotientRep (hb : B.IsEpic) (he : E.IsEpic) :
    (X.quotientRep q E).IsEpic := by
  let F : Subfield E.D := Subfield.closure (Set.range (X.quotientRep q E).map)
  have hf (x : X.R) : Y.totalMap E (q x) ∈ F :=
    Subfield.subset_closure ⟨⟨x, X.mem_sub_top x⟩, rfl⟩
  have hc : Subfield.closure (Set.range B.map) ≤ F.comap ((Y.totalMap E).comp Y.coeff) := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨x, rfl⟩
    change Y.totalMap E (Y.coeff (B.map x)) ∈ F
    rw [← hq]
    exact hf _
  rw [hb] at hc
  refine eq_top_iff.mpr (he.symm.trans_le (Subfield.closure_le.mpr ?_))
  rintro _ ⟨x, rfl⟩
  change Y.totalMap E x.val ∈ F
  obtain ⟨f, hx⟩ := Y.bijective.2 x.val
  rw [← hx, map_finsuppSum]
  refine sum_mem fun a _ => ?_
  dsimp only
  rw [map_mul, ← hu]
  exact mul_mem (hc (Subfield.mem_top (f a))) (hf _)

include hs hq hu in
theorem independentCosets_quotientRep (he : Y.IsLinnell ⊤ E) (M : Subgroup (G ⧸ N)) :
    X.IndependentCosets (X.quotientRep q E) (M.comap (QuotientGroup.mk' N)) := by
  let P := M.comap (QuotientGroup.mk' N)
  let D := X.quotientRep q E
  let F := Y.coefficientField E M
  choose d hd heq using X.quotient_basis hs Y q hq hu
  have hc (b : B.D) : Y.totalMap E (Y.coeff b) ∈ F :=
    Subfield.subset_closure ⟨⟨_, Y.mem_sub_top _⟩, Y.coeff_mem_sub M b, rfl⟩
  have hf : X.coefficientField D P ≤ F := by
    refine Subfield.closure_le.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    change Y.totalMap E (q x.val) ∈ F
    have hm : q x.val ∈ Y.sub M := by
      obtain ⟨z, hz⟩ := X.sub_subset_termSet P hx
      rw [← hz, map_finsuppSum]
      refine sum_mem fun g _ => ?_
      dsimp only
      rw [map_mul, heq]
      have h : q (X.coeff (z g)) = Y.coeff (B.map (X.restrictCoeff N (z g))) :=
        hq (X.restrictCoeff N (z g))
      rw [h]
      exact mul_mem (Y.coeff_mem_sub M _) (mul_mem (Y.coeff_mem_sub M _)
        (Y.unit_mem_sub (show ((g : G) : G ⧸ N) ∈ M from g.2)))
    exact Subfield.subset_closure ⟨⟨_, Y.mem_sub_top _⟩, hm, rfl⟩
  intro n g hg
  let r (a : Fin n) : (⊤ : Subgroup (G ⧸ N)) := ⟨(g a : G), Subgroup.mem_top _⟩
  have hr (a b) (h : (r a : G ⧸ N) * (r b : G ⧸ N)⁻¹ ∈ M) : a = b := by
    apply hg
    change QuotientGroup.mk' N _ ∈ M
    rw [map_mul, map_inv]
    exact h
  rw [Fintype.linearIndependent_iff]
  intro c hz a
  let b (i : Fin n) : E.D := (c i).val
  let l := (Y.totalMap E).comp Y.coeff
  have h := Y.sum_eq_zero_of_independentCosets (i := E) (M := M) (he.2.2 _ le_top)
    Finset.univ r (fun i _ j _ => hr i j) (fun i => b i * l (d (g i)))
    (fun i _ => mul_mem (hf (c i).2) (hc _)) (by
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hz
      change b i * Y.totalMap E (Y.coeff (d (g i))) * Y.totalMap E (Y.unit (g i : G)) =
        b i * Y.totalMap E (q (X.unit (g i)))
      rw [heq, map_mul, mul_assoc]) a (Finset.mem_univ _)
  exact Subtype.ext ((mul_eq_zero.mp h).resolve_right
    ((map_ne_zero_iff l l.injective).mpr (hd _)))

end B0192.CrossedProduct
