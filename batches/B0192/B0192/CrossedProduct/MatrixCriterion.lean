module

public import B0192.CrossedProduct.SubgroupTwist
public import B0192.Sylvester.BlockDiagonal

public section

namespace B0192.CrossedProduct

universe u

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {L : Subgroup G} (i : DivRep (X.sub L))

theorem isHughesFree_iff_subgroupTwist :
    X.IsHughesFree L i ↔ i.IsEpic ∧ ∀ H : Subgroup L, H.FG → H ≠ ⊥ →
      ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) (X.sub (H.map L.subtype))),
        ∃ α : H →* Multiplicative ℤ, (∃ x, α x ≠ 1) ∧
          rightRank (A.map (X.subgroupTwist i α)) ≤ rightRank (A.map (X.subgroupMap i H)) := by
  classical
  constructor
  · intro hi
    refine ⟨hi.2.2.1, fun H hf hn n A => ?_⟩
    obtain ⟨α, ha⟩ := hi.1 H hn hf
    obtain ⟨x, hx⟩ := ha (Multiplicative.ofAdd 1)
    exact ⟨α, ⟨x, by rw [hx]; exact fun h => one_ne_zero (ofAdd_eq_one.mp h)⟩,
      (X.rightRank_subgroupTwist_of_isHughesFree i α hi ha A).le⟩
  rintro ⟨he, h⟩
  refine (X.isHughesFree_iff_rankPreservingTwists i).mpr ⟨he, fun H hf hn => ?_⟩
  have hex (a : X.homogeneousUnits L) :
      ∃ x : X.sub (H.map L.subtype), X.degree L a ∈ H → x.val = X.homogeneousValue a := by
    by_cases ha : X.degree L a ∈ H
    · have hm : X.homogeneousValue a ∈ X.sub (H.map L.subtype) := by
        rw [X.homogeneousValue_eq]
        exact mul_mem (X.coeff_mem_sub _ _) (X.unit_mem_sub ⟨X.degree L a, ha, rfl⟩)
      exact ⟨⟨_, hm⟩, fun _ => rfl⟩
    exact ⟨0, fun h' => (ha h').elim⟩
  choose r hr using hex
  refine ⟨r, fun a ha => congrArg i.map (Subtype.ext (hr a ha)), fun s => ?_⟩
  obtain ⟨n, B, hb⟩ := exists_matrix_rank_sum.{u,u} s
  obtain ⟨α, ha, hle⟩ := h H hf hn n B
  refine ⟨α, X.subgroupTwist i α, ha,
    fun a h' => X.subgroupTwist_homogeneous i α a h' _ (hr a h'), fun a h' => ?_⟩
  rw [hb, hb] at hle
  by_contra hne
  exact hle.not_gt (Finset.sum_lt_sum
    (fun b _ => X.rightRank_le_subgroupTwist i α b.2)
    ⟨a, h', lt_of_le_of_ne (X.rightRank_le_subgroupTwist i α a.2) (Ne.symm hne)⟩)

end B0192.CrossedProduct
