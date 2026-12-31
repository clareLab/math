module

public import B0198.RamifiedCharacters.Arithmetic.AdicEmbedding
public import B0198.RamifiedCharacters.Arithmetic.AdicMultiplicativeOrder
public import B0198.RamifiedCharacters.Arithmetic.LocalMultiplicativeOrder

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField
open scoped Pointwise

theorem completion_order_test : Statements.CompletionOrderTest := by
  intro F L _ _ _ _ _ p P odd prime lies m d hm card K D M _ _ _
  obtain ⟨fix, x, y, hx, hy, test⟩ :=
    local_multiplicative_order F L p P odd prime lies m d hm card
  obtain ⟨j, σ, base, cs, act⟩ := adic_embedding F L p P prime lies M
  refine ⟨x, y, j, σ, hx, hy, base, cs, act, ?_⟩
  intro k Q _ hk ρ cρ dx w hw ζ hz r
  let W (g h : D) := ζ ^ (w (ρ g) (ρ h)).val
  have cW : IsLocallyConstant (Function.uncurry W) :=
    ((cρ.comp_continuous (continuous_fst (Y := D))).prodMk
      (cρ.comp_continuous (continuous_snd (X := D)))).comp
        (fun a => ζ ^ (w a.1 a.2).val)
  have hz' : ζ ^ (2 ^ m : ℕ) = 1 :=
    Units.ext ((Units.val_pow_eq_pow_val _ _).trans hz.pow_eq_one)
  have hW (g h t : D) : W g h * W (g * h) t = (g.val • W h t) * W g (h * t) := by
    unfold W
    rw [smul_pow', fix ζ hz', ← pow_add, ← pow_add, root_exponents hz, Nat.cast_add,
      Nat.cast_add]
    simp only [ZMod.natCast_zmod_val, map_mul, hw]
  have ann := (test k hk ρ cρ dx w hw ζ hz (2 ^ m)).mpr (by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])
  exact (adic_multiplicative_order F L p P odd prime lies M j base σ cs act W cW hW
    ⟨m, ann⟩ r).trans (test k hk ρ cρ dx w hw ζ hz r)

end B0198.RamifiedCharacters
