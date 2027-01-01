module

public import B0198.RamifiedCharacters.Algebra.TameInflation
public import B0198.RamifiedCharacters.Algebra.TameCup
import B0198.RamifiedCharacters.Algebra.AffineIsometries
import Mathlib.Topology.LocallyConstant.Basic

public section

namespace B0198.RamifiedCharacters

theorem crossed_inflation {G H M : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [ZeroDimensionalSpace G]
    [Group H] [TopologicalSpace H] [T2Space H] [AddCommGroup M] [Module Binary M]
    [DistribMulAction H M] (π : G →* H) (cp : Continuous π) (sp : Function.Surjective π)
    (odd : oddFiniteQuotients π.ker) (c : G → M) (cc : IsLocallyConstant c)
    (hc : ∀ g h, c (g * h) = c g + π g • c h) :
    ∃ f : H → M, IsLocallyConstant f ∧ (∀ g, f (π g) = c g) ∧
      ∀ g h, f (g * h) = f g + g • f h := by
  let _ : CompactSpace π.ker := isCompact_iff_compactSpace.mp
    ((isClosed_singleton (x := (1 : H))).preimage cp).isCompact
  have ann (m : M) : 2 • m = 0 := by rw [two_nsmul, binary_sum]
  have zero (u : π.ker) : c u = 0 := by
    refine odd_hom_zero odd (fun n o => (odd_bijective ann n o).1) (fun k => c k)
      (cc.comp_continuous continuous_subtype_val) ?_ u
    intro k t
    change c (↑k * ↑t) = c k + c t
    rw [hc, show π k = 1 from k.property, one_smul]
  obtain ⟨f, cf, e⟩ := locallyConstant_quotient cp sp c cc (by
    intro g h eq
    have mem : h⁻¹ * g ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, eq, inv_mul_cancel]
    have z : c (h⁻¹ * g) = 0 := zero ⟨_, mem⟩
    simpa only [mul_inv_cancel_left, z, smul_zero, add_zero] using hc h (h⁻¹ * g))
  refine ⟨f, cf, e, fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := sp x
  obtain ⟨b, rfl⟩ := sp y
  rw [← map_mul, e, e, e, hc]

theorem inflated_cup : Statements.InflatedCup := by
  intro G H M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ π cp sp odd τ φ n it ip fac rel
    tm tn B inv x y px py c d cc cd hc hd
  obtain ⟨f, cf, ef, hf⟩ := crossed_inflation π cp sp odd c cc hc
  obtain ⟨l, cl, el, hl⟩ := crossed_inflation π cp sp odd d cd hd
  let w := pairedCup B f l
  have cw : IsLocallyConstant (Function.uncurry w) := by
    have eq (g h : H) : g • l h = l (g * h) - l g := by rw [hl, add_sub_cancel_left]
    have ca := (cl.comp_continuous
      (show Continuous (fun p : H × H => p.1 * p.2) from continuous_mul)).comp₂
      (cl.comp_continuous continuous_fst) (· - ·)
    change IsLocallyConstant (fun p : H × H => B (f p.1) (p.1 • l p.2))
    simpa only [eq, Function.comp_def] using
      (cf.comp_continuous continuous_fst).comp₂ ca (fun a b => B a b)
  obtain ⟨hw, val⟩ := tame_cup φ τ n rel tm tn B inv f l hf hl
  have ann (r : Binary) : 2 • r = 0 := by rw [two_nsmul, binary_sum]
  let _ := trivialAction H Binary
  have test := (inflation_injective π cp sp odd
    (fun m o => (odd_bijective ann m o).1) w).trans
      (tame_vanishing ann τ φ n it ip fac rel w cw hw)
  have e : tameError φ τ (2 * n) w =
      B (c y) (d x) + B (c x) (d y) + n • B (c x) (d x) := by
    simpa only [zero_add, sub_zero, add_zero, ← px, ← py, ef, el] using val (fun _ => 0)
  rw [e] at test
  simpa only [w, pairedCup, ef, el, show ∀ (h : H) (r : Binary), h • r = r from
    fun _ _ => rfl] using test

end B0198.RamifiedCharacters
