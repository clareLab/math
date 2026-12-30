module

public import B0194.Rank.ColumnDifference
public import B0194.Rank.CyclicExtension
public import B0194.Rank.CyclicSection

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra SylvesterRank
open scoped Classical

variable {G E U : Type*} [Group G] [DivisionRing E] [Ring U]
  (φ : MonoidAlgebra E G →+* U) (p : SylvesterRank U)
  {H : Subgroup G} (χ : H →* Multiplicative ℤ) {C : Type} [Group C] [Fintype C]
  (b : Multiplicative ℤ →* C) (T : Finset H) {m n : ℕ} (A : H → Mat E m n)

theorem mul_flatten_cyclicHom {α : Type*} (B : Matrix α (Fin m × C) U) (i : α)
    (j : Fin n) (y : C) :
    (B * flatten ((groupMatrix A T).map (cyclicHom φ χ b))) i (j, y) =
      ∑ g ∈ T, ∑ a : Fin m, B i (a, b (χ g) * y) * φ (single g.val (A g a j)) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [flatten, Matrix.map_apply, groupMatrix, map_sum, Matrix.sum_apply,
    cyclicHom_single, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_ite]

theorem cyclicPosition (N w : ℕ) (d : ℤ) (hd : d.natAbs ≤ w)
    (t : ℕ) (ht : t + 2 * w ≤ N) :
    (((cyclicIndex N).symm (cyclicExponent N (Multiplicative.ofAdd d) *
      cyclicExponent N (Multiplicative.ofAdd ((w : ℤ) + t)))).val : ℤ) = d + w + t := by
  let i : Fin (N + 1) := ⟨(d + w + t).toNat, by omega⟩
  have he : cyclicExponent N (Multiplicative.ofAdd d) *
      cyclicExponent N (Multiplicative.ofAdd ((w : ℤ) + t)) = cyclicIndex N i := by
    rw [← map_mul, ← ofAdd_add, cyclicIndex_eq,
      show (i.val : ℤ) = d + (w + t) by dsimp [i]; omega]
  rw [he, Equiv.symm_apply_apply]
  dsimp [i]
  omega

theorem rank_cyclicHom_lower (N w k : ℕ) (hw : ∀ g ∈ T, (χ g).toAdd.natAbs ≤ w)
    (hk : k + 2 * w ≤ N + 1) :
    k * p.rank ((subgroupSum T A).map φ) ≤
      p.rankOf (flatten ((groupMatrix A T).map (cyclicHom φ χ (cyclicExponent N)))) := by
  let Z := Multiplicative (ZMod (N + 1))
  let M := flatten ((groupMatrix A T).map (cyclicHom φ χ (cyclicExponent N)))
  let v (z : Z) : ℤ := ((cyclicIndex N).symm z).val
  let y (t : ℕ) := cyclicExponent N (Multiplicative.ofAdd ((w : ℤ) + t))
  let B : Matrix (Fin m × Z) (Fin m × Z) U :=
    fun i j => if i.1 = j.1 ∧ v j.2 ≤ v i.2 then 1 else 0
  let D : Matrix (Fin m) (Fin m × Z) U := fun i j => if i = j.1 then 1 else 0
  rw [← p.rankOf_fin]
  refine (p.rankOf_columnDifference M B D _ k (fun j t => (j, y t)) ?_ ?_).trans
    (p.rankOf_columns_le M _)
  · intro i j t _
    unfold M
    rw [mul_flatten_cyclicHom]
    simp [D, ite_mul, subgroupSum]
  · rintro ⟨i, z⟩ j t ht
    unfold M
    rw [mul_flatten_cyclicHom, mul_flatten_cyclicHom]
    simp only [flatten, Matrix.map_apply, groupMatrix, map_sum, Matrix.sum_apply,
      cyclicHom_single, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hv (s : ℕ) (hs : s < k) :
        v (cyclicExponent N (χ g) * y s) = (χ g).toAdd + w + s :=
      cyclicPosition N w _ (hw g hg) s (by omega)
    have hi : Function.Injective v := fun _ _ he =>
      (cyclicIndex N).symm.injective (Fin.ext (Int.ofNat_injective he))
    rw [← hi.eq_iff]
    simp only [B, hv _ (show t < k by omega), hv _ ht, ite_mul, zero_mul, one_mul]
    by_cases h : (χ g).toAdd + w + t = v z
    · simp [h, show ¬ (χ g).toAdd + w + ((t : ℤ) + 1) ≤ v z by omega]
    rcases lt_or_gt_of_ne h with h' | h'
    · simp [h, h'.le, show (χ g).toAdd + w + ((t : ℤ) + 1) ≤ v z by omega]
    · simp [h, h'.not_ge, show ¬ (χ g).toAdd + w + ((t : ℤ) + 1) ≤ v z by omega]

end B0194
