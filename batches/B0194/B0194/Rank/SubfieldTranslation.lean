module

public import B0194.Rank.SubfieldDouble
public import B0194.Rank.TranslatedMatrix

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace Matrix MonoidAlgebra
open scoped Classical

universe u

variable {G : Type u} [Group G] {H K : Subgroup G} {k : Subfield ℂ}
  {ι κ μ ν α β : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
  [Fintype α] [Fintype β]

def AgreesOver (p : SylvesterRank (MonoidAlgebra k G)) (H : Subgroup G) : Prop :=
  ∀ m n (A : Mat (MonoidAlgebra k H) m n),
    p.rank (A.map (mapDomainRingHom k H.subtype)) = tau k A

def groupDiagonalOver (k : Subfield ℂ) (ι : Type*) (g : G) : Matrix ι ι (MonoidAlgebra k G) :=
  diagonal fun _ => single g 1

theorem conjugate_translation (i : K →* H) (g : G) (hg : ∀ t, (i t : G) * g = g * t.val)
    (A : Matrix ι κ (MonoidAlgebra k K)) :
    ((A.map (mapDomainRingHom k i)).map (mapDomainRingHom k H.subtype)) *
      groupDiagonalOver k κ g =
        groupDiagonalOver k ι g * A.map (mapDomainRingHom k K.subtype) := by
  refine Matrix.ext fun a b => ?_
  rw [groupDiagonalOver, groupDiagonalOver, mul_diagonal, diagonal_mul]
  change mapDomain H.subtype (mapDomain i (A a b)) * single g (1 : k) =
    single g (1 : k) * mapDomain K.subtype (A a b)
  induction A a b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [mapDomain_add, add_mul, mul_add, hx, hy]
  | single t x =>
    rw [mapDomain_single, mapDomain_single, mapDomain_single, single_mul_single,
      single_mul_single, mul_one, one_mul]
    exact congrArg (fun s => single s x) (hg t)

namespace AgreesOver

variable {p : SylvesterRank (MonoidAlgebra k G)} (h : AgreesOver p H)

include h

theorem mono (hk : K ≤ H) : AgreesOver p K := by
  intro m n A
  have he := tau_agrees_of_range H.subtype_injective h
    (show K ≤ H.subtype.range by rwa [Subgroup.range_subtype]) m n A
  rw [tau_map_subtype] at he
  exact he

theorem rankOf (A : Matrix ι κ (MonoidAlgebra k H)) :
    p.rankOf (A.map (mapDomainRingHom k H.subtype)) =
      (vnRankSylvester H).rankOf (A.map (toComplexHom k H)) := by
  unfold SylvesterRank.rankOf
  rw [Matrix.submatrix_map, Matrix.submatrix_map]
  exact h _ _ _

theorem ppLength (A : Matrix ι κ (MonoidAlgebra k H)) (B : Matrix ι μ (MonoidAlgebra k H)) :
    p.ppLength (A.map (mapDomainRingHom k H.subtype)) (B.map (mapDomainRingHom k H.subtype)) =
      dim (projectedKernel (A.map (toComplexHom k H)) (B.map (toComplexHom k H))) := by
  rw [dim_projectedKernel, SylvesterRank.ppLength, SylvesterRank.ppLength,
    ← fromCols_map, h.rankOf, h.rankOf, fromCols_map]

theorem relativeRank (A : Matrix ι κ (MonoidAlgebra k H)) (B : Matrix ι μ (MonoidAlgebra k H))
    (C : Matrix α ν (MonoidAlgebra k H)) (D : Matrix α β (MonoidAlgebra k H))
    (M : Matrix ν κ (MonoidAlgebra k H)) :
    let f := mapDomainRingHom k H.subtype
    let l := toComplexHom k H
    p.relativeRank (fromCols (A.map f) (B.map f)) (D.map f)
      (fromCols (C.map f * M.map f) 0) =
      (vnRankSylvester H).relativeRank (fromCols (A.map l) (B.map l)) (D.map l)
        (fromCols (C.map l * M.map l) 0) := by
  intro f l
  have he (X : Matrix ι κ (MonoidAlgebra k H)) (Y : Matrix ι μ (MonoidAlgebra k H))
      (Z : Matrix α β (MonoidAlgebra k H)) (T : Matrix α κ (MonoidAlgebra k H)) :=
    h.rankOf (fromBlocks Z (fromCols T (0 : Matrix α μ _)) 0 (fromCols X Y))
  have ha := he A B D (C * M)
  have hb := h.rankOf (fromCols A B)
  simp only [fromBlocks_map, fromCols_map, Matrix.map_zero _ (map_zero _), Matrix.map_mul] at ha hb
  unfold SylvesterRank.relativeRank f l
  rw [ha, hb, h.rankOf D]

theorem relativeRank_translated
    {i : K →* H} (hi : Function.Injective i) (g : G) (hg : ∀ t, (i t : G) * g = g * t.val)
    (A : Matrix ι κ (MonoidAlgebra k K)) (B : Matrix ι μ (MonoidAlgebra k K))
    (C : Matrix α ν (MonoidAlgebra k H)) (D : Matrix α β (MonoidAlgebra k H))
    (M : Matrix ν κ (MonoidAlgebra k H))
    {W : InvariantSubspace κ K} {Y : InvariantSubspace ν H}
    (hm : ∀ x ∈ (induced hi W).1, convolveCLM (M.map (toComplexHom k H)) x ∈ Y.1) :
    let f := mapDomainRingHom k H.subtype
    let l := mapDomainRingHom k K.subtype
    p.relativeRank (fromCols (A.map l) (B.map l)) (D.map f)
      (fromCols (C.map f * (M.map f * groupDiagonalOver k κ g)) 0) ≤
      dimDist dim (projectedKernel (A.map (toComplexHom k K)) (B.map (toComplexHom k K))) W +
      dimDist dim (projectedKernel (C.map (toComplexHom k H)) (D.map (toComplexHom k H))) Y := by
  intro f l
  let r := mapDomainRingHom k i
  let L := fromCols ((A.map r).map f) ((B.map r).map f)
  let N := fromCols (A.map l) (B.map l)
  let P := fromBlocks (groupDiagonalOver k κ g) 0 0 (groupDiagonalOver k μ g)
  have he : L * P = groupDiagonalOver k ι g * N := by
    unfold L P N
    rw [fromCols_mul_fromBlocks, Matrix.mul_fromCols, Matrix.mul_zero, Matrix.mul_zero,
      add_zero, zero_add]
    exact congrArg₂ fromCols (conjugate_translation i g hg A) (conjugate_translation i g hg B)
  have hx := p.relativeRank_mul_right L (D.map f)
    (fromCols (C.map f * M.map f) (0 : Matrix α μ _)) N P _ he
  unfold P at hx
  simp only [fromCols_mul_fromBlocks, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    Matrix.mul_assoc] at hx
  refine hx.trans ((h.relativeRank (A.map r) (B.map r) C D M).le.trans ?_)
  unfold r
  rw [relativeRank_projectedKernel, toComplexHom_mapDomain, toComplexHom_mapDomain,
    ← induced_projectedKernel hi, ← dimDist_induced hi (projectedKernel _ _) W]
  exact dimension_sub_inf_le _ _ hm _ _

end AgreesOver

end B0194
