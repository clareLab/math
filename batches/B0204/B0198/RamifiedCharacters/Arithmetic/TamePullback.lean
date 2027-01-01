module

public import B0198.RamifiedCharacters.Algebra.QuadraticCupInflation
public import B0198.RamifiedCharacters.Algebra.PeriodicDiscrepancy
import Mathlib.Topology.LocallyConstant.Basic

public section

namespace B0198.RamifiedCharacters

theorem odd_image_trivial {K Q : Type} [Group K] [TopologicalSpace K] [CompactSpace K]
    [Group Q] (odd : oddFiniteQuotients K) (k : ℕ) (hk : ∀ z : Q, z ^ (2 ^ k : ℕ) = 1)
    (ρ : K →* Q) (cρ : IsLocallyConstant ρ) (g : K) : ρ g = 1 := by
  have : Finite ρ.range := cρ.range_finite.to_subtype
  have cr : IsLocallyConstant ρ.rangeRestrict := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp cρ t] with s e
    exact Subtype.ext e
  have card := odd ρ.range ρ.rangeRestrict cr ρ.rangeRestrict_surjective
  have dv := ρ.range.orderOf_dvd_natCard (show ρ g ∈ ρ.range from ⟨g, rfl⟩)
  have he := Nat.eq_one_of_dvd_coprimes (card.coprime_two_right.pow_right k) dv
    (orderOf_dvd_of_pow_eq_one (hk (ρ g)))
  exact orderOf_eq_one_iff.mp he

theorem tame_pullback {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [ZeroDimensionalSpace G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [ZeroDimensionalSpace H]
    (π : G →* H) (cp : Continuous π) (sp : Function.Surjective π)
    (odd : oddFiniteQuotients π.ker) (x y : G) (m d : ℕ) (hm : 0 < m)
    (it : infiniteTwoPart (π x)) (ip : infiniteTwoPart (π y))
    (fac : Function.Bijective (fun p : procyclicSubgroup (π x) × procyclicSubgroup (π y) =>
      (p.1 : H) * (p.2 : H))) (rel : π y * π x = π x ^ (2 ^ m * d + 1) * π y)
    (k : ℕ) {Q : Type} [Group Q] (hk : ∀ z : Q, z ^ (2 ^ k : ℕ) = 1)
    (ρ : G →* Q) (cρ : IsLocallyConstant ρ) (dx : (ρ x) ^ d = 1)
    (w : Q → Q → ZMod (2 ^ m))
    (hw : ∀ g h t, w g h + w (g * h) t = w h t + w g (h * t)) :
    (∃ b : G → ZMod (2 ^ m), IsLocallyConstant b ∧
      ∀ g h, w (ρ g) (ρ h) = b g + b h - b (g * h)) ↔ w (ρ y) (ρ x) - w (ρ x) (ρ y) = 0 := by
  have : CompactSpace π.ker := isCompact_iff_compactSpace.mp
    ((isClosed_singleton (x := (1 : H))).preimage cp).isCompact
  have sub (t : π.ker) : ρ t.val = 1 :=
    odd_image_trivial odd k hk (ρ.comp π.ker.subtype)
      (cρ.comp_continuous continuous_subtype_val) t
  obtain ⟨s, cs, hs⟩ := locallyConstant_quotient cp sp ρ cρ (by
    intro g h e
    have z : h⁻¹ * g ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, e, inv_mul_cancel]
    have r : ρ (h⁻¹ * g) = 1 := sub ⟨_, z⟩
    rw [map_mul, map_inv, inv_mul_eq_one] at r
    exact r.symm)
  have sm (g h : H) : s (g * h) = s g * s h := by
    obtain ⟨g, rfl⟩ := sp g
    obtain ⟨h, rfl⟩ := sp h
    rw [← map_mul, hs, hs, hs, map_mul]
  let z (g h : H) := w (s g) (s h)
  have cz : IsLocallyConstant (Function.uncurry z) :=
    (cs.comp_continuous continuous_fst).comp₂ (cs.comp_continuous continuous_snd) w
  have hz (g h t : H) : z g h + z (g * h) t = z h t + z g (h * t) := by
    simp only [z, sm, hw]
  have ann (a : ZMod (2 ^ m)) : (2 ^ m : ℕ) • a = 0 := by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have ep := periodic_discrepancy (π x) (π y) (2 ^ m) d ann z (by
    intro i g
    unfold z
    rw [← map_pow, ← map_pow, hs, hs, map_pow, map_pow, pow_succ (ρ x) (i + d),
      pow_add, dx, mul_one, pow_succ])
  have mul : 2 ^ m * d = 2 * (2 ^ (m - 1) * d) := by
    rw [← Nat.mul_assoc, ← pow_succ', Nat.sub_add_cancel hm]
  rw [mul] at rel
  obtain ⟨u, v, _, _, _, _, _, _, _, _, rep⟩ :=
    quadratic_cup_inflation π cp sp odd (π x) (π y) (2 ^ (m - 1) * d) it ip fac rel
  have test := (rep m ann 0 (smul_zero _)).2.2 z cz hz
  rw [← mul, ep] at test
  have kill (b : ZMod (2 ^ m)) : (2 ^ m * d) • b = 0 := by
    rw [Nat.mul_comm, mul_smul, ann, smul_zero]
  simpa only [z, hs, kill, add_zero, exists_const, ite_self, sub_zero] using test

end B0198.RamifiedCharacters
