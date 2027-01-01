module

public import B0194.Rank.DivisionSubspace
public import B0194.Rank.AbelianFolner

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra
open scoped Classical

variable {G E D : Type*} [Group G] [DivisionRing E] [DivisionRing D]
  (φ : MonoidAlgebra E G →+* D) {H : Subgroup G} (χ : H →* Multiplicative ℤ) (t : H)

def kernelDivisionRing : Subfield D :=
  Subfield.closure
    (φ '' {x | ∀ g ∈ x.coeff.support, ∃ h : H, χ h = 1 ∧ (h : G) = g})

def characterPower (z : ℤ) : D := φ (single ((t : G) ^ z) 1)

theorem characterPower_independent (hf : IsHughesFree E G D φ) (hg : H.FG)
    (hs : Function.Surjective χ) (ht : χ t = Multiplicative.ofAdd 1)
    (S : Finset ℤ) (c : S → kernelDivisionRing φ χ)
    (hz : coefficientSum (kernelDivisionRing φ χ).subtype
      (fun z : S => characterPower φ t z) c = 0) : c = 0 := by
  let d : ℤ → kernelDivisionRing φ χ := fun z => if h : z ∈ S then c ⟨z, h⟩ else 0
  have hd (z : S) : d z.val = c z := dite_eq_left z.property
  have he : ∑ z ∈ S, (d z).val * φ (single ((t : G) ^ z) 1) = 0 := by
    refine Eq.trans ?_ hz
    unfold coefficientSum
    symm
    refine Finset.sum_bij (fun z _ => z.val) (fun z _ => z.property)
      (fun _ _ _ _ he => Subtype.ext he) (fun z hz => ⟨⟨z, hz⟩, Finset.mem_univ _, rfl⟩) ?_
    intro z _
    rw [hd]
    rfl
  have hh := hf.2.2 H hg χ hs t ht S (fun z => (d z).val) (fun z _ => (d z).property) he
  funext z
  apply Subtype.ext
  rw [← hd]
  exact hh z z.property

theorem characterPower_degree (ht : χ t = Multiplicative.ofAdd 1) (x : ℤ) :
    χ (t ^ x) = Multiplicative.ofAdd x := by
  rw [map_zpow, ht]
  exact Multiplicative.toAdd.injective (by simp [toAdd_zpow])

def characterCoefficient (ht : χ t = Multiplicative.ofAdd 1)
    (x : ℤ) (g : H) (a : E) : kernelDivisionRing φ χ := by
  let y := x + (χ g).toAdd
  let h := t ^ x * g * (t ^ y)⁻¹
  refine ⟨φ (single h.val a), Subfield.subset_closure ⟨_, ?_, rfl⟩⟩
  intro b hb
  refine ⟨h, ?_, ?_⟩
  · unfold h
    rw [map_mul, map_inv, map_mul, characterPower_degree χ t ht,
      characterPower_degree χ t ht, mul_inv_eq_one]
    rfl
  · by_contra hn
    exact Finsupp.mem_support_iff.mp hb (by simp [hn])

theorem characterCoefficient_mul (ht : χ t = Multiplicative.ofAdd 1)
    (x : ℤ) (g : H) (a : E) :
    (characterCoefficient φ χ t ht x g a).val * characterPower φ t (x + (χ g).toAdd) =
      characterPower φ t x * φ (single g.val a) := by
  let y := x + (χ g).toAdd
  change φ (single ((t : G) ^ x * g.val * ((t : G) ^ y)⁻¹) a) *
    φ (single ((t : G) ^ y) 1) = φ (single ((t : G) ^ x) 1) * _
  rw [← map_mul, ← map_mul, single_mul_single, single_mul_single, inv_mul_cancel_right,
    mul_one, one_mul]

theorem exists_character_window (T : Finset H) {δ : ℝ} (hd : 0 < δ) :
    ∃ S U : Finset ℤ, S.Nonempty ∧ (U.card : ℝ) ≤ (1 + δ) * S.card ∧
      ∀ g ∈ T, ∀ x ∈ S, x + (χ g).toAdd ∈ U := by
  obtain ⟨P, V, hp, _, hv, hm⟩ := abelian_folner (T.image χ) hd
  refine ⟨P.image Multiplicative.toAdd, V.image Multiplicative.toAdd, hp.image _, ?_, ?_⟩
  · rwa [Finset.card_image_of_injective _ Multiplicative.toAdd.injective,
      Finset.card_image_of_injective _ Multiplicative.toAdd.injective]
  · intro g hg x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    rw [add_comm]
    exact Finset.mem_image_of_mem Multiplicative.toAdd
      (hm (χ g) (Finset.mem_image_of_mem χ hg) a ha)

end B0194
