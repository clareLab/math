module

public import B0198.RamifiedCharacters.Arithmetic.AdicQuadraticCup
public import B0198.RamifiedCharacters.Arithmetic.DecompositionCohomology
import Mathlib.Tactic.Abel

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField WithZero
open scoped Pointwise

theorem adic_localization : Statements.AdicLocalization := by
  classical
  intro F L _ _ _ _ _ p P odd prime lies K D M _ _ _ j base ρ cρ act w cw hw
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨a, na, ns⟩ := nonsquare_residues {p} (by simpa)
  have h := ns p (Finset.mem_singleton_self _)
  obtain ⟨π, hp⟩ := p.valuation_exists_uniformizer F
  have np : π ≠ 0 := by
    intro e
    rw [e, map_zero] at hp
    exact exp_ne_zero hp.symm
  obtain ⟨u, r, cu, hu, hr, ur⟩ :=
    square_root_character L a.val (fun e => na (RingOfIntegers.ext e))
  obtain ⟨v, z, cv, hv, hz, vz⟩ := square_root_character L π np
  let U (g : D) := u g.val
  let V (g : D) := v g.val
  let t (g k : D) := V g * U k
  have cU : IsLocallyConstant U := cu.comp_continuous continuous_subtype_val
  have cV : IsLocallyConstant V := cv.comp_continuous continuous_subtype_val
  have ct : IsLocallyConstant (Function.uncurry t) :=
    ((cV.comp_continuous (continuous_fst (Y := D))).prodMk
      (cU.comp_continuous (continuous_snd (X := D)))).comp (fun q => q.1 * q.2)
  have ht (g k l : D) : t g k + t (g * k) l = t k l + t g (k * l) := by
    simp only [t, U, V, Subgroup.coe_mul, hu, hv, add_mul, mul_add]
    abel
  have nt : ¬ ∃ c : Gal(M/K) → Binary, IsLocallyConstant c ∧
      ∀ g k, t (ρ g) (ρ k) = c g + c k - c (g * k) := by
    have e := quadratic_norm_form K M _ _ (adic_nonsquare p a h)
      ((map_ne_zero (algebraMap F K)).mpr np) (j r) (j z)
      (by rw [← map_pow, hr, base]) (by rw [← map_pow, hz, base])
      (U ∘ ρ) (V ∘ ρ) (cU.comp_continuous cρ) (cV.comp_continuous cρ)
      (by intro g k; simp only [Function.comp_apply, U, map_mul, Subgroup.coe_mul, hu])
      (by intro g k; simp only [Function.comp_apply, V, map_mul, Subgroup.coe_mul, hv])
      (by intro g; rw [act, ur, map_mul, map_pow, map_neg, map_one]; rfl)
      (by intro g; rw [act, vz, map_mul, map_pow, map_neg, map_one]; rfl)
    intro hc
    obtain ⟨x, y, he⟩ := e.mp hc
    exact adic_norm_obstruction F p a π h hp x y he
  obtain ⟨_, _, f, l, _, _, _, _, _, _, _, _, _, _, rep⟩ :=
    decomposition_cohomology F L p P odd prime lies
  have ann : ∀ a : Binary, 2 • a = 0 := by decide
  obtain ⟨a₁, ⟨b, cb, eb⟩, _⟩ := (rep ann w cw hw).1
  obtain ⟨a₂, ⟨d, cd, ed⟩, _⟩ := (rep ann t ct ht).1
  constructor
  · rintro ⟨c, cc, ec⟩
    by_cases h₁ : a₁ = 0
    · exact ⟨b, cb, fun g k => by simpa only [h₁, ite_self, sub_zero] using eb g k⟩
    exfalso
    apply nt
    by_cases h₂ : a₂ = 0
    · refine ⟨_, cd.comp_continuous cρ, fun g k => ?_⟩
      simpa only [Function.comp_apply, h₂, ite_self, sub_zero, map_mul] using ed (ρ g) (ρ k)
    have same : a₂ = a₁ := (binary_eq _ _).mpr (iff_of_false h₂ h₁)
    refine ⟨_, (cd.comp_continuous cρ).sub (cb.comp_continuous cρ) |>.add cc, fun g k => ?_⟩
    have e := congrArg₂ (· - ·) (ed (ρ g) (ρ k)) (eb (ρ g) (ρ k))
    rw [same, sub_sub_sub_cancel_right, ec] at e
    simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply, map_mul]
    rw [sub_eq_iff_eq_add.mp e]
    abel
  rintro ⟨b, cb, eb⟩
  refine ⟨_, cb.comp_continuous cρ, fun g k => ?_⟩
  simp only [Function.comp_apply, map_mul, eb]

end B0198.RamifiedCharacters
