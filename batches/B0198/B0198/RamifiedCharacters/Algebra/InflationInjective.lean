module

public import B0198.RamifiedCharacters.Algebra.OddQuotients
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.Abel

public section

namespace B0198.RamifiedCharacters

theorem locallyConstant_quotient {X Y A : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] {p : X → Y} (cp : Continuous p)
    (sp : Function.Surjective p) (f : X → A) (cf : IsLocallyConstant f)
    (e : ∀ a b, p a = p b → f a = f b) :
    ∃ c : Y → A, IsLocallyConstant c ∧ ∀ x, c (p x) = f x := by
  obtain ⟨s, hs⟩ := sp.hasRightInverse
  have eq (x : X) : (f ∘ s) (p x) = f x := e _ _ (hs _)
  refine ⟨f ∘ s, fun U => ?_, eq⟩
  apply (cp.isClosedMap.isQuotientMap cp sp).isOpen_preimage.mp
  rw [← Set.preimage_comp, show (f ∘ s) ∘ p = f from funext eq]
  exact cf U

theorem inflation_injective : Statements.InflationInjective := by
  intro G H A _ _ _ _ _ _ _ _ _ _ _ _ π cp sp odd inj z
  constructor
  · rintro ⟨b, cb, hb⟩
    let _ : CompactSpace π.ker := isCompact_iff_compactSpace.mp
      ((isClosed_singleton (x := (1 : H))).preimage cp).isCompact
    have pk (k : π.ker) : π k = 1 := k.property
    have const (k : π.ker) : b k = z 1 1 := by
      let f : π.ker → A := fun u => b u - z 1 1
      have cf : IsLocallyConstant f :=
        (cb.comp_continuous continuous_subtype_val).comp (fun a => a - z 1 1)
      have add (u v : π.ker) : f (u * v) = f u + f v := by
        have h := hb u v
        rw [pk u, pk v, one_smul] at h
        change b (↑u * ↑v) - z 1 1 = b u - z 1 1 + (b v - z 1 1)
        rw [h]
        abel
      exact sub_eq_zero.mp (odd_hom_zero odd inj f cf add k)
    have inv (g : G) (k : π.ker) : b (g * k) = b g := by
      have a := hb g k
      have d := hb g 1
      rw [pk, const] at a
      rw [map_one, mul_one, show b 1 = z 1 1 from const 1] at d
      exact sub_right_inj.mp (a.symm.trans d)
    obtain ⟨c, cc, eq⟩ := locallyConstant_quotient cp sp b cb (by
      intro g h e
      have hk : h⁻¹ * g ∈ π.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, e, inv_mul_cancel]
      simpa only [mul_inv_cancel_left] using inv h ⟨_, hk⟩)
    refine ⟨c, cc, fun x y => ?_⟩
    obtain ⟨g, rfl⟩ := sp x
    obtain ⟨h, rfl⟩ := sp y
    rw [← map_mul, eq, eq, eq, hb]
  · rintro ⟨c, cc, hc⟩
    exact ⟨c ∘ π, cc.comp_continuous cp, fun g h => by
      simp only [Function.comp_apply, map_mul, hc]⟩

end B0198.RamifiedCharacters
