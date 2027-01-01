module

public import B0198.Moment.Local.Conditions
public import B0198.RamifiedCharacters.Arithmetic.LocalGeneratorOrder
public import B0198.RamifiedCharacters.Algebra.LocalGeneratorFormula
public import B0198.RamifiedCharacters.Arithmetic.AdicMultiplicativeOrder
public import B0198.RamifiedCharacters.Arithmetic.DecompositionRoots
public import B0198.RamifiedCharacters.Arithmetic.AdicEmbedding

public section

namespace B0198.Moment.Local

open B0198.Arithmetic NumberField B0198.RamifiedCharacters

theorem endpoint_local_class : EndpointLocalClass := by
  intro F L _ _ _ _ _ p P odd prime lies d card D x y hx hmove hy k hk π hπ hπx hπy V _ hV
    q v b lam t u m l hpres hQ ζ hζ z trivial
  let K := p.adicCompletion F
  let M := AlgebraicClosure K
  obtain ⟨j, σ, hj, σc, act⟩ := adic_embedding F L p P prime lies M
  have hM := local_generator_order F L p P odd prime lies d card x y hx hmove hy M j σ hj σc
    act k hk π hπx hπy hV q v b lam t u m l hpres hQ ζ hζ
  have h4 : ζ ^ 4 = 1 :=
    Units.ext (by rw [Units.val_pow_eq_pow_val, hζ.pow_eq_one, Units.val_one])
  have add (a c : R) : ζ ^ (a + c).val = ζ ^ a.val * ζ ^ c.val := by
    rw [ZMod.val_add, ← pow_eq_pow_mod _ h4, pow_add]
  have fix (g : D) : g.val • ζ = ζ :=
    decomposition_roots odd prime lies (m := 3) (d := d) (by rw [card]; norm_num) ζ
      (by rw [show (2 ^ 3 : ℕ) = 4 * 2 by norm_num, pow_mul, h4, one_pow]) g
  have zc := (local_generator_formula k hV q v b lam t u m l hpres hQ).1
  let w : D → D → Lˣ := fun g h => ζ ^ (z (π g) (π h)).val
  have cw : IsLocallyConstant (Function.uncurry w) :=
    (hπ.comp_continuous continuous_fst).comp₂ (hπ.comp_continuous continuous_snd)
      fun a c => ζ ^ (z a c).val
  have hw : ∀ g h r : D, w g h * w (g * h) r = (g.val • w h r) * w g (h * r) := by
    intro g h r
    have e : g.val • w h r = w h r := by
      change g.val • ζ ^ (z (π h) (π r)).val = _
      rw [smul_pow', fix]
    rw [e]
    change ζ ^ (z (π g) (π h)).val * ζ ^ (z (π (g * h)) (π r)).val =
      ζ ^ (z (π h) (π r)).val * ζ ^ (z (π g) (π (h * r))).val
    rw [← add, ← add, map_mul, map_mul, zc]
  have ann : ∃ (n : ℕ) (c : D → Lˣ), IsLocallyConstant c ∧
      ∀ g h : D, (w g h) ^ (2 ^ n : ℕ) = c g * (g.val • c h) / c (g * h) := by
    refine ⟨2, fun _ => 1, IsLocallyConstant.const _, fun g h => ?_⟩
    rw [smul_one, mul_one, div_one]
    change (ζ ^ (z (π g) (π h)).val) ^ (2 ^ 2 : ℕ) = 1
    rw [← pow_mul, mul_comm, pow_mul, show (2 ^ 2 : ℕ) = 4 by norm_num, h4, one_pow]
  have tr := fun r => adic_multiplicative_order F L p P odd prime lies M j hj σ σc act w cw
    hw ann r
  exact ⟨(tr 2).mp hM.1, (tr 1).symm.trans hM.2⟩

end B0198.Moment.Local
