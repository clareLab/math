module

public import B0192.GraphRing.IntegralCharacter
public import B0192.GraphRing.RelatorCharacter
public import B0192.Tree.TransversalRelators

public section

namespace B0192

universe u

variable {P : Type u} [Group P]

theorem exists_translated_relators (χ : P →* Multiplicative ℤ) {w s : P}
    (hw : χ w = 1) (hs : χ s = Multiplicative.ofAdd 1) :
    ∃ r : ℤ → χ.ker, (∀ i, (r i).val = s ^ i * w * (s ^ i)⁻¹) ∧
      ∀ g : P, ∃ i : ℤ, g * (s ^ i)⁻¹ ∈ χ.ker := by
  have hm (i : ℤ) : s ^ i * w * (s ^ i)⁻¹ ∈ χ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, hw, mul_one, map_inv, mul_inv_cancel]
  refine ⟨fun i => ⟨_, hm i⟩, fun _ => rfl, fun g => ⟨(χ g).toAdd, ?_⟩⟩
  rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hs, ← ofAdd_zsmul, smul_eq_mul,
    mul_one, ofAdd_toAdd, mul_inv_cancel]

theorem exists_cyclic_cover_presentation (χ : P →* Multiplicative ℤ)
    (hχ : Function.Surjective χ) {w : P} (hw : χ w = 1) :
    let N := Subgroup.normalClosure {w}
    let p := QuotientGroup.mk' N
    ∃ (ψ : P ⧸ N →* Multiplicative ℤ) (s : P) (r : ℤ → χ.ker) (q : χ.ker →* ψ.ker),
      Function.Surjective ψ ∧ (∀ x, ψ (p x) = χ x) ∧
      χ s = Multiplicative.ofAdd 1 ∧ (∀ i, (r i).val = s ^ i * w * (s ^ i)⁻¹) ∧
      Function.Surjective q ∧ (∀ x, (q x).val = p x.val) ∧
      q.ker = Subgroup.normalClosure (Set.range r) := by
  intro N p
  obtain ⟨ψ, hψ, he⟩ := exists_quotient_character χ hχ hw
  obtain ⟨s, hs⟩ := hχ (Multiplicative.ofAdd 1)
  obtain ⟨r, hr, ht⟩ := exists_translated_relators χ hw hs
  obtain ⟨q, hq, hf⟩ := exists_character_kernel_map p QuotientGroup.mk_surjective χ ψ he
  exact ⟨ψ, s, r, q, hψ, he, hs, hr, hq, hf,
    ker_restriction_transversal p _ _ q hf (QuotientGroup.ker_mk' N) (fun i => s ^ i) ht r hr⟩

theorem hereditarily_embeddable_of_translated_relators (χ : P →* Multiplicative ℤ)
    (hχ : Function.Surjective χ) {w : P} (hw : χ w = 1)
    (h : ∀ s : P, χ s = Multiplicative.ofAdd 1 → ∀ r : ℤ → χ.ker,
      (∀ i, (r i).val = s ^ i * w * (s ^ i)⁻¹) →
        IsHereditarilyHughesFreeEmbeddable
          (χ.ker ⧸ Subgroup.normalClosure (Set.range r))) :
    IsHereditarilyHughesFreeEmbeddable (P ⧸ Subgroup.normalClosure {w}) := by
  obtain ⟨ψ, s, r, q, _, _, hs, hr, hq, _, he⟩ :=
    exists_cyclic_cover_presentation χ hχ hw
  let e := (QuotientGroup.quotientMulEquivOfEq he.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective q hq)
  exact isHereditarilyHughesFreeEmbeddable_of_character ψ
    (isHereditarilyHughesFreeEmbeddable_of_mulEquiv e (h s hs r hr))

end B0192
