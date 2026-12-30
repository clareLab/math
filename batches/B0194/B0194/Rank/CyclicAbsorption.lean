module

public import B0194.Rank.CyclicExtension
public import B0194.Rank.CyclicSection
public import B0194.Rank.Twisting

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra SylvesterRank
open scoped Classical

variable {C D : Type} [Group C] [Group D]
  (b : Multiplicative ℤ →* C) (c : Multiplicative ℤ →* D)

omit [Group C] in
def cyclicPermutation {m l : ℕ} (e : Fin l ≃ Fin m × D) (u : C → D) :
    Fin l × C ≃ (Fin m × C) × D where
  toFun x := (((e x.1).1, x.2), (u x.2)⁻¹ * (e x.1).2)
  invFun x := (e.symm (x.1.1, u x.1.2 * x.2), x.1.2)
  left_inv x := by simp
  right_inv x := by simp

variable {G E U : Type*} [Group G] [DivisionRing E] [Ring U]
  (φ : MonoidAlgebra E G →+* U) (p : SylvesterRank U)
  {H : Subgroup G} (χ : H →* Multiplicative ℤ)

theorem cyclicInvariant_amplification [Fintype C] [Fintype D]
    (u : C → D) (hu : ∀ t x, u (b t * x) = c t * u x)
    (K : Subgroup H) (T : Finset K) (m n : ℕ) (A : K → Mat E m n)
    (l s : ℕ) (e : Fin l ≃ Fin m × D) (f : Fin s ≃ Fin n × D) :
    let r := (p.amplification C).comap (cyclicHom φ χ b)
    r.rank (cyclicExpansion (χ.comp K.subtype) c T A e f) =
      Fintype.card D * r.rank (subgroupSum T A) := by
  let ψ := cyclicHom φ χ b
  let B := flatten ((subgroupSum T A).map ψ)
  let h := Fintype.equivFin D
  let v := (cyclicPermutation e u).trans (Equiv.prodCongr (Equiv.refl _) h)
  let w := (cyclicPermutation f u).trans (Equiv.prodCongr (Equiv.refl _) h)
  have he : flatten ((cyclicExpansion (χ.comp K.subtype) c T A e f).map ψ) =
      (Matrix.blockDiagonal fun _ : Fin (Fintype.card D) => B).submatrix v w := by
    refine Matrix.ext fun ⟨i, x⟩ ⟨j, y⟩ => ?_
    change _ = if h ((u x)⁻¹ * (e i).2) = h ((u y)⁻¹ * (f j).2) then
      B ((e i).1, x) ((f j).1, y) else 0
    simp only [h.injective.eq_iff, B, flatten, Matrix.map_apply, cyclicExpansion, ψ,
      subgroupSum, map_sum, Matrix.sum_apply,
      cyclicHom_single]
    by_cases hz : (u x)⁻¹ * (e i).2 = (u y)⁻¹ * (f j).2
    · rw [ite_eq_left hz]
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases hg : b (χ g.val) * y = x
      · subst x
        rw [hu, mul_inv_rev, mul_assoc, mul_left_cancel_iff, inv_mul_eq_iff_eq_mul] at hz
        simp [MonoidHom.comp_apply, hz, cyclicHom_single]
      by_cases hc : c (χ g.val) * (f j).2 = (e i).2 <;>
        simp [hc, cyclicHom_single, hg]
    rw [ite_eq_right hz]
    refine Finset.sum_eq_zero fun g _ => ?_
    by_cases hg : b (χ g.val) * y = x
    · subst x
      rw [hu, mul_inv_rev, mul_assoc, mul_left_cancel_iff, inv_mul_eq_iff_eq_mul] at hz
      simp [MonoidHom.comp_apply, Ne.symm hz]
    by_cases hc : c (χ g.val) * (f j).2 = (e i).2 <;>
        simp [hc, cyclicHom_single, hg]
  change p.rankOf (flatten ((cyclicExpansion (χ.comp K.subtype) c T A e f).map ψ)) /
    Fintype.card C =
    Fintype.card D * (p.rankOf B / Fintype.card C)
  rw [he, p.rankOf_submatrix_equiv, p.rankOf_blockDiagonal, mul_div_assoc]

theorem exists_cyclic_factor [Fintype D] (N : ℕ) (hd : Fintype.card D ∣ N + 1) :
    ∃ u : Multiplicative (ZMod (N + 1)) → D,
      ∀ t x, u (cyclicExponent N t * x) = c t * u x := by
  have hs : Function.Surjective (cyclicExponent N) := by
    intro x
    obtain ⟨i, rfl⟩ := (cyclicIndex N).surjective x
    exact ⟨_, (cyclicIndex_eq N i).symm⟩
  have h (s t : Multiplicative ℤ) (he : cyclicExponent N s = cyclicExponent N t) :
      c s = c t := by
    have hh := (ZMod.intCast_eq_intCast_iff_dvd_sub s.toAdd t.toAdd (N + 1)).mp he
    have hd' : (Fintype.card D : ℤ) ∣ ((N + 1 : ℕ) : ℤ) := by exact_mod_cast hd
    obtain ⟨k, hk⟩ := dvd_trans hd' hh
    have hp : t / s =
        (Multiplicative.ofAdd (1 : ℤ) ^ Fintype.card D) ^ k := by
      apply Multiplicative.toAdd.injective
      simpa [mul_comm] using hk
    have ho := congrArg c hp
    rw [map_div, map_zpow, map_pow, pow_card_eq_one, one_zpow, div_eq_one] at ho
    exact ho.symm
  choose v hv using hs
  refine ⟨fun x => c (v x), fun t x => ?_⟩
  rw [← map_mul]
  exact h _ _ (by rw [hv, map_mul, hv])

end B0194
