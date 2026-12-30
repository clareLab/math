module

public import B0192.CrossedProduct.QuotientRepresentation

public section

namespace B0192.CrossedProduct

universe u

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {N : Subgroup G} [N.Normal] {B : DivRep (X.sub N)}
  {s : G ⧸ N → G} (hs : ∀ a, (s a : G ⧸ N) = a)

include hs

theorem exists_section_expansion (x : X.R) :
    ∃ z : G ⧸ N →₀ X.sub N, z.sum (fun a d => d.val * X.unit (s a)) = x := by
  let l : (G ⧸ N →₀ X.sub N) →+ X.R :=
    AddMonoidHom.mk' (fun z => z.sum fun a d => d.val * X.unit (s a))
      fun _ _ => Finsupp.sum_add_index' (fun _ => by simp)
        (fun _ _ _ => by rw [Subring.coe_add, add_mul])
  change x ∈ l.range
  obtain ⟨z, rfl⟩ := X.bijective.2 x
  refine sum_mem fun g _ => ?_
  obtain ⟨d, hd⟩ := X.exists_unit_mul_section hs g
  let c := X.restrictCoeff N (z g) * d
  refine ⟨Finsupp.single (g : G ⧸ N) c, ?_⟩
  change (Finsupp.single (g : G ⧸ N) c).sum (fun a b => b.val * X.unit (s a)) =
    X.coeff (z g) * X.unit g
  rw [Finsupp.sum_single_index (by simp), hd, ← mul_assoc]
  rfl

theorem injective_quotient_representation (hb : Function.Injective B.map)
    {Y : CrossedProduct B.D (G ⧸ N)} {q : X.R →+* Y.R}
    (hq : ∀ x : X.sub N, q x.val = Y.coeff (B.map x))
    (hu : ∀ a, q (X.unit (s a)) = Y.unit a) : Function.Injective q := by
  refine (injective_iff_map_eq_zero q).2 fun x hx => ?_
  obtain ⟨z, rfl⟩ := X.exists_section_expansion hs x
  let f := z.mapRange B.map (map_zero B.map)
  have he : Y.basisMap f = 0 := by
    unfold basisMap f
    rw [Finsupp.sum_mapRange_index (fun _ => by simp)]
    rw [map_finsuppSum] at hx
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) hx
    dsimp only
    rw [map_mul, hq, hu]
  have hz : f = 0 := Y.basisMap_bijective.1 (he.trans Finsupp.sum_zero_index.symm)
  refine Finset.sum_eq_zero fun a _ => ?_
  have h : B.map (z a) = 0 := DFunLike.congr_fun hz a
  dsimp only
  rw [(map_eq_zero_iff _ hb).mp h, ZeroMemClass.coe_zero, zero_mul]

theorem quotient_basis (Y : CrossedProduct B.D (G ⧸ N)) (q : X.R →+* Y.R)
    (hq : ∀ x : X.sub N, q x.val = Y.coeff (B.map x))
    (hu : ∀ a, q (X.unit (s a)) = Y.unit a) (g : G) :
    ∃ d : B.D, d ≠ 0 ∧ q (X.unit g) = Y.coeff d * Y.unit g := by
  obtain ⟨x, hx⟩ := X.exists_unit_mul_section hs g
  have he : q (X.unit g) = Y.coeff (B.map x) * Y.unit g := by
    rw [hx, map_mul, hq, hu]
  have := Y.nontrivial
  refine ⟨B.map x, fun hz => ?_, he⟩
  apply (Units.map q.toMonoidHom (X.unit g)).ne_zero
  change q (X.unit g) = 0
  rw [he, hz, map_zero, zero_mul]

end B0192.CrossedProduct
