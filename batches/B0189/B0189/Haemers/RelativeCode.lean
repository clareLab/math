module

public import B0189.Haemers.Rate
public import B0189.Haemers.ConstantPencil

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

variable {G H : Graph} {m k : ℕ}

theorem classicalCode_of_power_one
    (hc : ClassicalCohomomorphism (edgeless m) (strongProduct (strongPower G 1) H)) :
    ClassicalCohomomorphism (edgeless m) (strongProduct G H) := by
  rw [strongPower, strongPower] at hc
  obtain ⟨f, hf⟩ := hc
  let e : Fin (strongProduct (strongProduct (edgeless 1) G) H).n ≃
      Fin (strongProduct (edgeless 1) G).n × Fin H.n := (Fintype.equivFin _).symm
  let u : Fin (strongProduct (edgeless 1) G).n ≃ Fin 1 × Fin G.n :=
    (Fintype.equivFin (Fin 1 × Fin G.n)).symm
  let g : Fin G.n × Fin H.n ≃ Fin (strongProduct G H).n := Fintype.equivFin _
  let v := fun i => ((u (e (f i)).1).2, (e (f i)).2)
  refine ⟨fun i => g (v i), fun i j hij hr => hf i j hij ?_⟩
  change G.rel (g.symm (g (v i))).1 (g.symm (g (v j))).1 ∧
    H.rel (g.symm (g (v i))).2 (g.symm (g (v j))).2 at hr
  simp only [Equiv.symm_apply_apply] at hr
  exact ⟨⟨Subsingleton.elim (α := Fin 1) _ _, hr.1⟩, hr.2⟩

theorem relativeCode_of_resolution (hk : 0 < k)
    (hc : IdempotentCohomomorphism (edgeless m) (strongProduct (strongPower G k) H)) :
    (m : ℝ) ≤ relativeCapacity ClassicalCohomomorphism haemersBound G ^ k *
      fractionalHaemersBound ℂ H := by
  let b := relativeCapacity ClassicalCohomomorphism haemersBound G
  have hb : 0 ≤ b ^ k := by
    have hz : ClassicalCohomomorphism (edgeless 0) (strongProduct (strongPower G k) (edgeless 1)) :=
      ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    have hle := le_relativeCapacity_of_code hk (show 0 < (edgeless 1).n from one_pos) hz
    rw [Nat.cast_zero] at hle
    exact nonneg_of_mul_nonneg_left hle (one_pos.trans_le (one_le_haemersBound one_pos))
  refine le_mul_csInf (fractionalHaemersValues_nonempty ℂ H) hb ?_
  rintro _ ⟨t, ht, M, hM, rfl⟩
  obtain ⟨d, hd, he⟩ := fittingPencilDegeneration_of_code hc hM
  obtain ⟨C, hC, hu, hf, _⟩ := auxiliaryGraph_of_degeneration he 1
  simp only [Nat.cast_zero, zero_mul, zero_add, one_mul, pow_one] at hC hu hf
  by_cases hm : m = 0
  · rw [hm, Nat.cast_zero]
    exact mul_nonneg hb (by positivity)
  have hp : 0 < C.n := by rw [hC]; positivity
  have hl := le_relativeCapacity_of_code hk hp (classicalCode_of_power_one hf)
  have hw := hl.trans (mul_le_mul_of_nonneg_left hu hb)
  simp only [Nat.cast_mul] at hw
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < (t : ℝ))]
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < d by positivity)
  simpa only [mul_assoc] using hw

end B0189

end
