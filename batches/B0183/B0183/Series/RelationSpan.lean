module

public import B0183.Series.ApproximateRelation

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183.Series.FiniteAction

open LinearMap Module

universe u w

variable {k : Type u} [Field k] {X : Type w} (P : FiniteAction k X)
  {a c l : ℕ} (A : Mat (Series k X) a c)
  (u : Fin l → Fin a → Series k X)

theorem derivative_add (x : X) (d e : Fin l → k) :
    derivative u x (d + e) = derivative u x d + derivative u x e := by
  funext i
  ext w
  simp [derivative, combination, coeff_rightQuotient, coeff_sum, coeff_mul_C, mul_add,
    Finset.sum_add_distrib]

theorem derivative_smul (x : X) (d : Fin l → k) (s : k) :
    derivative u x (s • d) = fun i => derivative u x d i * C s := by
  funext i
  ext w
  simp [derivative, combination, coeff_rightQuotient, coeff_sum, coeff_mul_C, Finset.sum_mul,
    mul_assoc, mul_comm s]

theorem range_derivative_le (x : X) (B : Set (Fin l → k))
    (d : Fin l → k) (hd : d ∈ Submodule.span k B) :
    range (columnAction P.action (derivative u x d)) ≤
      ⨆ j : B, range (columnAction P.action (derivative u x j.val)) := by
  let L := ⨆ j : B, range (columnAction P.action (derivative u x j.val))
  induction hd using Submodule.span_induction with
  | mem e he => exact le_iSup (fun j : B =>
      range (columnAction P.action (derivative u x j.val))) ⟨e, he⟩
  | zero =>
    have hz : derivative u x 0 = 0 := by
      simpa using (derivative_add u x 0 0).symm
    rw [hz]
    rintro _ ⟨v, rfl⟩
    rw [show columnAction P.action (0 : Fin a → Series k X) v = 0 by
      funext i
      simp [columnAction]]
    exact L.zero_mem
  | add y z _ _ hy hz =>
    rw [derivative_add]
    rintro _ ⟨v, rfl⟩
    have he : columnAction P.action (derivative u x y + derivative u x z) v =
        columnAction P.action (derivative u x y) v +
          columnAction P.action (derivative u x z) v := by
      funext i
      simp [columnAction]
    rw [he]
    exact L.add_mem (hy (mem_range_self _ v)) (hz (mem_range_self _ v))
  | smul s y _ hy =>
    rw [derivative_smul]
    rintro _ ⟨v, rfl⟩
    refine hy ⟨s • v, funext fun i => ?_⟩
    change P.action (derivative u x y i) (s • v) = P.action (derivative u x y i * C s) v
    rw [map_mul, mul_apply_eq_comp, P.scalar]

theorem augmentedRatio_span (ε : ℝ) (hε : 0 < ε) (hp : supRank A - ε < P.ratio A)
    (d : Fin l → k) (hd : d ∈ Submodule.span k (P.relations A u ε)) (x : X) :
    P.augmentedRatio A (derivative u x d) ≤ supRank A + l * (2 * ε) := by
  classical
  obtain ⟨B, hb, he, hi⟩ := exists_linearIndependent k (P.relations A u ε)
  have : Finite B := hi.finite
  let : Fintype B := Fintype.ofFinite B
  have hc : Fintype.card B ≤ l := by simpa using hi.fintype_card_le_finrank
  rw [← he] at hd
  let W := P.imageSpace A
  let L := fun i : B => range (columnAction P.action (derivative u x i.val))
  have hr : (P.rank A : ℝ) ≤ supRank A * P.dim :=
    (div_le_iff₀ P.dim_pos_real).mp (P.ratio_le_supRank A)
  have hl : (supRank A - ε) * P.dim < P.rank A := (lt_div_iff₀ P.dim_pos_real).mp hp
  have hu : ∀ i : B, (finrank k (W ⊔ L i : Submodule k _) : ℝ) ≤
      finrank k W + 2 * ε * P.dim := by
    intro i
    have h := (div_le_iff₀ P.dim_pos_real).mp ((hb i.property).2 x)
    change (P.augmentedRank A (derivative u x i.val) : ℝ) ≤ P.rank A + 2 * ε * P.dim
    linarith
  have h := finrank_sup_iSup_le W L (supRank A * P.dim) (2 * ε * P.dim) hr hu
  apply (div_le_iff₀ P.dim_pos_real).mpr
  rw [add_mul, mul_assoc (l : ℝ)]
  refine le_trans (Nat.cast_le.mpr (Submodule.finrank_mono
    (sup_le_sup_left (P.range_derivative_le u x B d hd) W))) (h.trans ?_)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
    (by have := P.dim_pos_real; positivity))

end B0183.Series.FiniteAction
