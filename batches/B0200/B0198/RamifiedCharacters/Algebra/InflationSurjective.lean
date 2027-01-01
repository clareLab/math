module

public import B0198.RamifiedCharacters.Algebra.InflationInjective
public import B0198.RamifiedCharacters.Algebra.CocycleAverage
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.Abel

public section

namespace B0198.RamifiedCharacters

theorem inflation_surjective : Statements.InflationSurjective := by
  intro G H A _ _ _ _ _ _ _ _ _ _ _ _ π cp sp odd div act w cw hw
  obtain ⟨b, cb, hb⟩ := cocycle_average π cp odd div w cw hw
  let d := fun g h => w g h - (b g + π g • b h - b (g * h))
  have cd : IsLocallyConstant (Function.uncurry d) := by
    have ca : IsLocallyConstant (fun p : G × G => π p.1 • b p.2) := by
      apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro p
      have ha := ((act (b p.2)).comp_continuous (cp.comp continuous_fst)).eventually_eq p
      have hc := (cb.comp_continuous (continuous_snd (X := G))).eventually_eq p
      exact (ha.and hc).mono fun y hy => by
        rw [show b y.2 = b p.2 from hy.2]
        exact hy.1
    exact cw.comp₂ (((cb.comp_continuous continuous_fst).comp₂ ca (· + ·)).comp₂
      (cb.comp_continuous continuous_mul) (· - ·)) (· - ·)
  have hd (g h k : G) : d g h + d (g * h) k = π g • d h k + d g (h * k) := by
    dsimp only [d]
    rw [map_mul, mul_smul, smul_sub, smul_sub, smul_add, mul_assoc,
      sub_add_sub_comm, hw]
    abel
  have zero (g : G) (k : π.ker) : d g k = 0 := sub_eq_zero.mpr (hb _ _)
  have right (g h t : G) (e : π h = π t) : d g h = d g t := by
    let k : π.ker := ⟨t⁻¹ * h, by
      rw [MonoidHom.mem_ker, map_mul, map_inv, e, inv_mul_cancel]⟩
    have htk : t * k = h := mul_inv_cancel_left _ _
    simpa only [zero, add_zero, smul_zero, zero_add, htk] using (hd g t k).symm
  let _ : CompactSpace π.ker := isCompact_iff_compactSpace.mp
    ((isClosed_singleton (x := (1 : H))).preimage cp).isCompact
  have pk (k : π.ker) : π k = 1 := k.property
  have left (k : π.ker) (g : G) : d k g = 0 := by
    apply odd_hom_zero odd (fun n o => (div n o).1) (fun u => d u g) _ _ k
    · exact cd.comp_continuous (continuous_subtype_val.prodMk (continuous_const (y := g)))
    · intro u v
      have eq := hd u v g
      rw [zero, zero_add, pk, one_smul, right u (v * g) g (by rw [map_mul, pk, one_mul]),
        add_comm (d v g)] at eq
      exact eq
  have first (g h t : G) (e : π g = π h) : d g t = d h t := by
    let k : π.ker := ⟨h⁻¹ * g, by
      rw [MonoidHom.mem_ker, map_mul, map_inv, e, inv_mul_cancel]⟩
    have eq := hd h k t
    rw [zero, zero_add, left, smul_zero, zero_add, show h * k = g from mul_inv_cancel_left _ _,
      right h (k * t) t (by rw [map_mul, pk, one_mul])] at eq
    exact eq
  let p : G × G → H × H := fun u => (π u.1, π u.2)
  have sur : Function.Surjective p := by
    rintro ⟨x, y⟩
    obtain ⟨g, rfl⟩ := sp x
    obtain ⟨h, rfl⟩ := sp y
    exact ⟨(g, h), rfl⟩
  obtain ⟨f, cf, ef⟩ := locallyConstant_quotient (show Continuous p from
    (cp.comp continuous_fst).prodMk (cp.comp continuous_snd)) sur _ cd (by
      rintro ⟨g, h⟩ ⟨s, t⟩ e
      exact (first g s h (congrArg Prod.fst e)).trans (right s h t (congrArg Prod.snd e)))
  let z := Function.curry f
  have ez (g h : G) : z (π g) (π h) = d g h := ef (g, h)
  refine ⟨z, b, cf, cb, ?_, ?_⟩
  · intro x y t
    obtain ⟨g, rfl⟩ := sp x
    obtain ⟨h, rfl⟩ := sp y
    obtain ⟨k, rfl⟩ := sp t
    simp only [← map_mul, ez, hd]
  · intro g h
    rw [ez]
    exact sub_sub_cancel _ _

end B0198.RamifiedCharacters
