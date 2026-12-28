module

public import B0175.Entropy.MarkerGoodMicrostates

@[expose] public section

namespace B0175

open MeasureTheory

section HalfGood

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ] {M : Subgroup Γ}
  (ψ : M →* Multiplicative ℤ) {Λ : Type*} [Fintype Λ] {d : ℕ}
  {L : Λ → MarkerClass p → Subgroup Γ} {Y : ∀ i κ, AddSubgroup (L i κ → Fin d → ZMod p)}
  (hL : ∀ i κ, L i κ ≤ M) (hψ : ∀ i κ (m : M), (m : Γ) ∈ L i κ → ψ m = 1)
  (hYc : ∀ i κ, IsClosed (Y i κ : Set (L i κ → Fin d → ZMod p)))
  (hY : ∀ i κ, ∀ l₀ : L i κ, ∀ y ∈ Y i κ, (fun l => y (l₀ * l)) ∈ Y i κ)
  (N : Subgroup Γ) [N.Normal] [Fintype (Γ ⧸ N)] (j J : ℕ)
  (C : ∀ i κ, AddSubgroup (L i κ → Fin d → ZMod p))
  (hCinv : ∀ i κ, ∀ l₀ : L i κ, ∀ y ∈ C i κ, (fun l => y (l₀ * l)) ∈ C i κ)
  (hCper : ∀ i κ, ∀ y ∈ C i κ, ∀ m : L i κ, (m : Γ) ∈ N → ∀ l, y (m * l) = y l)
  {W : Finset Γ} (hpat : ∀ i (κ : classesBelow (p := p) J),
    (fun y : L i κ → Fin d → ZMod p => fun f : offsetSet (L i κ) W => y f) ''
        (C i κ : Set _) =
      (fun y : L i κ → Fin d → ZMod p => fun f : offsetSet (L i κ) W => y f) ''
        (Y i κ : Set _))

open Classical in
include hY hCinv hCper hpat in
omit [Fintype (Γ ⧸ N)] in
theorem card_filter_pattern_mul_card [Fintype (MarkerRandomness M N j L C J)]
    (_hψN : ∀ m : M, (m : Γ) ∈ N → psiResidue (p := p) ψ j m = 0)
    (hsepB : ∀ a ∈ windowBlocks M W, ∀ b ∈ windowBlocks M W, a ≠ b → a.out⁻¹ * b.out ∉ M ⊔ N)
    (hsepL : ∀ i (κ : classesBelow (p := p) J), ∀ a ∈ W.image (fun w : Γ => (w : Γ ⧸ L i κ)),
      ∀ b ∈ W.image (fun w : Γ => (w : Γ ⧸ L i κ)), a ≠ b → a.out⁻¹ * b.out ∉ L i κ ⊔ N)
    (v : Γ ⧸ N) (S : Finset (PatternData p M j Λ d J W)) (hS : S ⊆ patternImage M j J L Y W) :
    ((Finset.univ.filter fun e : MarkerRandomness M N j L C J =>
        microData M N j L C J (W := W) v e + microOffset ψ N j J v ∈ S).card : ℝ) *
          (patternImage M j J L Y W).card =
        Fintype.card (MarkerRandomness M N j L C J) * S.card := by
  classical
  have himg := image_microData_eq_patternImage (Y := Y) N j J C hCinv hCper hpat hsepB hsepL v
  have hoff : microOffset ψ N j J v ∈ Finset.univ.image (microData M N j L C J (W := W) v) := by
    rw [himg]
    exact microOffset_mem_patternImage ψ hY N j J v
  have h := card_filter_add_mem_mul_card_image (microData M N j L C J (W := W) v) hoff S
  rw [himg, Finset.inter_eq_left.mpr hS] at h
  exact h

open Classical in
include hL hY hCinv hCper hpat in
theorem card_filter_pattern_pair_mul_card [Fintype (MarkerRandomness M N j L C J)]
    (_hψN : ∀ m : M, (m : Γ) ∈ N → psiResidue (p := p) ψ j m = 0)
    (hsepB : ∀ a ∈ windowBlocks M W, ∀ b ∈ windowBlocks M W, a ≠ b → a.out⁻¹ * b.out ∉ M ⊔ N)
    (hsepL : ∀ i (κ : classesBelow (p := p) J), ∀ a ∈ W.image (fun w : Γ => (w : Γ ⧸ L i κ)),
      ∀ b ∈ W.image (fun w : Γ => (w : Γ ⧸ L i κ)), a ≠ b → a.out⁻¹ * b.out ∉ L i κ ⊔ N)
    {v v' : Γ ⧸ N} (hD : (v, v') ∉ overlapPairs M N W)
    (S₁ S₂ : Finset (PatternData p M j Λ d J W)) :
    ((Finset.univ.filter fun e : MarkerRandomness M N j L C J =>
        microData M N j L C J (W := W) v e + microOffset ψ N j J v ∈ S₁ ∧
          microData M N j L C J (W := W) v' e + microOffset ψ N j J v' ∈ S₂).card : ℝ) *
        Fintype.card (MarkerRandomness M N j L C J) =
      (Finset.univ.filter fun e : MarkerRandomness M N j L C J =>
          microData M N j L C J (W := W) v e + microOffset ψ N j J v ∈ S₁).card *
        (Finset.univ.filter fun e : MarkerRandomness M N j L C J =>
          microData M N j L C J (W := W) v' e + microOffset ψ N j J v' ∈ S₂).card := by
  classical
  have hD' : (v', v) ∉ overlapPairs M N W := fun h => hD (overlapPairs_swap N h)
  have himg := fun u => image_microData_eq_patternImage (Y := Y) N j J C hCinv hCper hpat
    hsepB hsepL (W := W) u
  have hoff : ∀ u, microOffset ψ N j J u ∈ Finset.univ.image (microData M N j L C J (W := W) u) :=
    fun u => by
      rw [himg u]
      exact microOffset_mem_patternImage ψ hY N j J u
  have himage : Finset.univ.image ((microData M N j L C J (W := W) v).prod
      (microData M N j L C J (W := W) v')) =
      Finset.univ.image (microData M N j L C J (W := W) v) ×ˢ
        Finset.univ.image (microData M N j L C J (W := W) v') := by
    apply Finset.coe_injective
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Finset.coe_product, himg v, himg v',
      range_microData_prod N j J hCinv hCper hpat v v' (pair_blocks_sep hsepB hD hD')
        fun i κ => pair_lines_sep (hL i κ) (hsepL i κ) hD hD']
  exact card_filter_pair_mul_card _ _ (hoff v) (hoff v') himage S₁ S₂

end HalfGood

end B0175
