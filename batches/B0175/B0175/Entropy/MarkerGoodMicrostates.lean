module

public import B0175.Entropy.MarkerBadEvent
public import B0175.Entropy.MarkerSeparation
public import B0175.Entropy.MarkerClassPoints

@[expose] public section

namespace B0175

open MeasureTheory

section Good

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ] [Countable Γ] {M : Subgroup Γ}
  (ψ : M →* Multiplicative ℤ) {Λ : Type*} [Fintype Λ] {d : ℕ}
  {L : Λ → MarkerClass p → Subgroup Γ} {Y : ∀ i κ, AddSubgroup (L i κ → Fin d → ZMod p)}
  (hL : ∀ i κ, L i κ ≤ M) (hψ : ∀ i κ (m : M), (m : Γ) ∈ L i κ → ψ m = 1)
  (hYc : ∀ i κ, IsClosed (Y i κ : Set (L i κ → Fin d → ZMod p)))
  (hY : ∀ i κ, ∀ l₀ : L i κ, ∀ y ∈ Y i κ, (fun l => y (l₀ * l)) ∈ Y i κ)
  (N : Subgroup Γ) [N.Normal] [Fintype (Γ ⧸ N)] [DecidableEq (Γ ⧸ N)] (j J : ℕ)
  (C : ∀ i κ, AddSubgroup (L i κ → Fin d → ZMod p))
  (hCinv : ∀ i κ, ∀ l₀ : L i κ, ∀ y ∈ C i κ, (fun l => y (l₀ * l)) ∈ C i κ)
  (hCper : ∀ i κ, ∀ y ∈ C i κ, ∀ m : L i κ, (m : Γ) ∈ N → ∀ l, y (m * l) = y l)
  {W : Finset Γ} (hpat : ∀ i (κ : classesBelow (p := p) J),
    (fun y : L i κ → Fin d → ZMod p => fun f : offsetSet (L i κ) W => y f) ''
        (C i κ : Set _) =
      (fun y : L i κ → Fin d → ZMod p => fun f : offsetSet (L i κ) W => y f) ''
        (Y i κ : Set _))

open Classical in
include hCinv hCper hpat in
omit [Countable Γ] [Fintype (Γ ⧸ N)] [DecidableEq (Γ ⧸ N)] in
theorem image_microData_eq_patternImage
    (hsepB : ∀ a ∈ windowBlocks M W, ∀ b ∈ windowBlocks M W, a ≠ b → a.out⁻¹ * b.out ∉ M ⊔ N)
    (hsepL : ∀ i (κ : classesBelow (p := p) J), ∀ a ∈ W.image (fun w : Γ => (w : Γ ⧸ L i κ)),
      ∀ b ∈ W.image (fun w : Γ => (w : Γ ⧸ L i κ)), a ≠ b → a.out⁻¹ * b.out ∉ L i κ ⊔ N)
    [Fintype (MarkerRandomness M N j L C J)] [DecidableEq (PatternData p M j Λ d J W)]
    (v : Γ ⧸ N) :
    Finset.univ.image (microData M N j L C J (W := W) v) = patternImage M j J L Y W := by
  classical
  apply Finset.coe_injective
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  refine range_microData N j J hCinv hCper hpat v (fun c c' m h => block_eq_of_smul_eq hsepB h)
    fun i κ w w' l hl => ?_
  have ht : ∀ w ∈ W, (w : Γ ⧸ L i κ) ∈ W.image (fun w : Γ => (w : Γ ⧸ L i κ)) :=
    fun w hw => Finset.mem_image_of_mem _ hw
  exact coset_eq_of_smul_eq ht (hsepL i κ) hl

include hY in
omit [Countable Γ] [N.Normal] [Fintype (Γ ⧸ N)] [DecidableEq (Γ ⧸ N)] in
theorem microOffset_mem_patternImage (v : Γ ⧸ N) :
    microOffset ψ N j J (W := W) (Λ := Λ) (d := d) v ∈ patternImage M j J L Y W := by
  refine (mem_patternImage_iff j J).mpr fun i κ => ?_
  rw [← image_coinduced_eq_cosetPatterns W (hY i κ)]
  exact ⟨0, fun g => zero_mem _, rfl⟩

omit [Countable Γ] [N.Normal] [Fintype (Γ ⧸ N)] [DecidableEq (Γ ⧸ N)] in
theorem overlapPairs_swap [Fintype (Γ ⧸ N)] {v v' : Γ ⧸ N}
    (h : (v, v') ∈ overlapPairs M N W) : (v', v) ∈ overlapPairs M N W := by
  classical
  unfold overlapPairs at h ⊢
  obtain ⟨-, w, hw, w', hw', m, hm⟩ := Finset.mem_filter.mp h
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, w', hw', w, hw, m⁻¹, ?_⟩
  rw [← hm, InvMemClass.coe_inv, inv_smul_smul]

end Good

end B0175
