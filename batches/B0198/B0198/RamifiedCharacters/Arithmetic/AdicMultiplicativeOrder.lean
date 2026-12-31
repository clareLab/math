module

public import B0198.RamifiedCharacters.Arithmetic.AdicLocalization
public import B0198.RamifiedCharacters.Arithmetic.CyclicRepresentative

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField
open scoped Pointwise

theorem fixed_sign {K M : Type} [Field K] [Field M] [Algebra K M]
    (H : Subgroup Gal(M/K)) (g : H) : g.val • (-1 : Mˣ) = -1 := by
  apply Units.ext
  change g.val (-1) = -1
  rw [map_neg, map_one]

theorem binary_of_sign_coboundary {K M : Type} [Field K] [Field M] [CharZero M]
    [Algebra K M] [IsAlgClosure K M] (z : Gal(M/K) → Gal(M/K) → Binary)
    (b : Gal(M/K) → Mˣ) (cb : IsLocallyConstant b)
    (hb : ∀ g h, (-1 : Mˣ) ^ (z g h).val = b g * (g • b h) / b (g * h)) :
    ∃ c : Gal(M/K) → Binary, IsLocallyConstant c ∧
      ∀ g h, z g h = c g + c h - c (g * h) := by
  let H : Subgroup Gal(M/K) := ⊤
  let i (g : Gal(M/K)) : H := ⟨g, Subgroup.mem_top g⟩
  have ci : Continuous i := continuous_id.subtype_mk _
  have hz : IsPrimitiveRoot (-1 : Mˣ).val 2 := IsPrimitiveRoot.neg_one 0 (by decide)
  obtain ⟨c, cc, hc⟩ := (cyclic_kummer_comparison H 2 (-1) hz (fixed_sign H)
    (fun g h => z g.val h.val)).mp
      ⟨_, cb.comp_continuous continuous_subtype_val, fun g h => hb g.val h.val⟩
  exact ⟨_, cc.comp_continuous ci, fun g h => hc (i g) (i h)⟩

theorem adic_multiplicative_order : Statements.AdicMultiplicativeOrder := by
  intro F L _ _ _ _ _ p P odd prime lies K D M _ _ _ j base ρ cρ act w cw hw ann r
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  let J := Units.map j.toMonoidHom
  have neg : J (-1) = -1 := by
    apply Units.ext
    change j (-1) = -1
    rw [map_neg, map_one]
  have equiv (g : Gal(M/K)) (x : Lˣ) : J ((ρ g).val • x) = g • J x :=
    Units.ext (act g x.val).symm
  let A (n : ℕ) := ∃ b : D → Lˣ, IsLocallyConstant b ∧
    ∀ g h : D, w g h ^ n = b g * (g.val • b h) / b (g * h)
  let B (n : ℕ) := ∃ c : Gal(M/K) → Mˣ, IsLocallyConstant c ∧
    ∀ g h, J (w (ρ g) (ρ h) ^ n) = c g * (g • c h) / c (g * h)
  have lower (n : ℕ) (sq : A (n * 2)) (loc : B n) : A n := by
    let W (g h : D) := w g h ^ n
    have cW : IsLocallyConstant (Function.uncurry W) := cw.comp (fun a => a ^ n)
    have hW (g h k : D) : W g h * W (g * h) k = (g.val • W h k) * W g (h * k) := by
      unfold W
      rw [← mul_pow, hw, mul_pow, smul_pow']
    obtain ⟨a, ca, ha⟩ := sq
    have hz : IsPrimitiveRoot (-1 : Lˣ).val 2 := IsPrimitiveRoot.neg_one 0 (by decide)
    obtain ⟨z, b, cz, cb, az, hb⟩ :=
      cyclic_representative D 2 (-1) hz (fixed_sign D) W cW hW
        ⟨a, ca, fun g h => by rw [← ha, pow_mul]⟩
    obtain ⟨c, cc, hc⟩ := loc
    let d (g : Gal(M/K)) := J (b (ρ g))
    have cd : IsLocallyConstant d := (cb.comp_continuous cρ).comp J
    have sign (g h : Gal(M/K)) :
        (-1 : Mˣ) ^ (z (ρ g) (ρ h)).val =
          (c g / d g) * (g • (c h / d h)) / (c (g * h) / d (g * h)) := by
      have e := congrArg J (hb (ρ g) (ρ h))
      unfold W at e
      rw [map_div, hc, map_pow, neg, map_div, map_mul, equiv, ← map_mul ρ] at e
      have hd : g • (c h / d h) = (g • c h) / (g • d h) := by
        simp only [AlgEquiv.smul_units_def, map_div]
      rw [hd, div_mul_div_comm, div_div_div_comm]
      unfold d
      rw [← e, div_div_cancel]
    have locz := binary_of_sign_coboundary (fun g h => z (ρ g) (ρ h))
      (fun g => c g / d g) (cc.div cd) sign
    have glob := (adic_localization F L p P odd prime lies M j base ρ cρ act z cz az).mp locz
    obtain ⟨u, cu, hu⟩ := (cyclic_kummer_comparison D 2 (-1) hz (fixed_sign D) z).mpr glob
    refine ⟨_, cb.mul cu, fun g h => ?_⟩
    change W g h = unitCoboundary (fun t => b t * u t) g h
    rw [unit_coboundary_mul, show unitCoboundary u g h = _ from (hu g h).symm]
    exact div_eq_iff_eq_mul.mp (hb g h)
  change B r ↔ A r
  constructor
  · intro loc
    obtain ⟨m, b, cb, hb⟩ := ann
    have lift (i n : ℕ) (a : A (n * 2 ^ i)) (l : B n) : A n := by
      induction i generalizing n with
      | zero => simpa only [pow_zero, mul_one] using a
      | succ i ih =>
        apply lower n _ l
        apply ih
        · rwa [pow_succ', ← mul_assoc] at a
        obtain ⟨c, cc, hc⟩ := l
        refine ⟨fun g => c g ^ 2, cc.comp (fun x => x ^ 2), fun g h => ?_⟩
        rw [pow_mul, map_pow, hc, div_pow, mul_pow, smul_pow']
    apply lift m r _ loc
    refine ⟨fun g => b g ^ r, cb.comp (fun x => x ^ r), fun g h => ?_⟩
    rw [Nat.mul_comm, pow_mul, hb, div_pow, mul_pow, smul_pow']
  rintro ⟨b, cb, hb⟩
  refine ⟨fun g => J (b (ρ g)), (cb.comp_continuous cρ).comp J, fun g h => ?_⟩
  rw [hb, map_div, map_mul, equiv, ← map_mul ρ]

end B0198.RamifiedCharacters
