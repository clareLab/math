module

public import B0192.Hughes.StabilizerTwist
public import B0192.Sylvester.Partition

public section

namespace B0192

open MulAction Matrix

variable {U G D V : Type*} [Group U] [Group G] [DivisionRing D] [MulAction G V]
  {deg : U →* G} {φ : U →* Dˣ} {J : Subgroup G} {ψ : J →* Multiplicative ℤ}
  {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem columnRank_eq_of_twistRelation {r : ι → V} {c : κ → V}
    {A : Matrix ι κ D} {B : Matrix ι κ (CentralLaurentSeries D)}
    (h : ∀ i j, TwistRelation deg φ ψ (r i) (c j) (A i j) (B i j))
    (hl : ∀ x : V, ∃ l, IsCharacterTwist deg φ ψ (J ⊓ stabilizer G x) l) :
    columnRank A = columnRank B := by
  classical
  let R (x y : V) := ∃ u, deg u ∈ J ∧ deg u • x = y
  refine columnRank_eq_of_partition R (fun x => ⟨1, by rw [map_one]; exact J.one_mem,
    by rw [map_one, one_smul]⟩) r c A B (fun x i j => (h i j).eq_zero_of_not_iff x) ?_
  intro x μ ν _ _ f g hf hg
  choose s hs hs' using hf
  choose t ht ht' using hg
  have hi (i : μ) : deg (s i)⁻¹ ∈ J := by rw [map_inv]; exact J.inv_mem (hs i)
  have hi' (i : μ) : deg (s i)⁻¹ • r (f i) = x := by rw [map_inv, ← hs' i, inv_smul_smul]
  obtain ⟨l, hl'⟩ := hl x
  choose b hb hb' using fun i j =>
    (h (f i) (g j)).exists_normalization hl' (hi i) (ht j) (hi' i) (ht' j)
  let W := Matrix.of b
  let F := unitClosure deg φ (J ⊓ stabilizer G x)
  have ha : columnRank (W.map F.subtype) = columnRank (A.submatrix f g) := by
    refine Eq.trans ?_ (columnRank_scale _ (fun i => (φ (s i)⁻¹ : D))
      (fun j => (φ (t j) : D)) (fun _ => Units.ne_zero _) (fun _ => Units.ne_zero _))
    exact congrArg columnRank (Matrix.ext hb)
  have hb'' : columnRank (W.map l) = columnRank (B.submatrix f g) := by
    refine Eq.trans ?_ (columnRank_scale _ (fun i => twistedUnit deg φ ψ (s i)⁻¹)
      (fun j => twistedUnit deg φ ψ (t j)) (fun i => twistedUnit_ne_zero (hi i))
      (fun j => twistedUnit_ne_zero (ht j)))
    exact congrArg columnRank (Matrix.ext hb')
  rw [← ha, ← hb'', columnRank_map, columnRank_map]

theorem columnRank_eq_of_stabilizer_twists {r : ι → V} {c : κ → V}
    {A : Matrix ι κ D} {B : Matrix ι κ (CentralLaurentSeries D)}
    (h : ∀ i j, TwistRelation deg φ ψ (r i) (c j) (A i j) (B i j))
    (hd : Function.Surjective deg)
    (hi : ∀ (x : V) (P : Subgroup G), P ≤ stabilizer G x →
      ∀ β : P →* Multiplicative ℤ, Function.Surjective β → IsPowerIndependent deg φ β) :
    columnRank A = columnRank B :=
  columnRank_eq_of_twistRelation h fun x =>
    exists_characterTwist hd inf_le_left (hi x _ inf_le_right) ψ

end B0192
