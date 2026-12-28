module

public import B0175.Entropy.MarkerLines
public import B0175.Entropy.HaarLowerBound

@[expose] public section

namespace B0175

section Exact

variable {Γ : Type*} [Group Γ] (N : Subgroup Γ) {B : Type*} [AddCommGroup B]

def exactSubgroup (L : Subgroup Γ) (C : AddSubgroup (L → B)) : AddSubgroup (Γ ⧸ N → B) where
  carrier := exactMicrostates N (coinduced L (C : Set (L → B)))
  add_mem' {φ φ'} hφ hφ' := by
    rw [mem_exactMicrostates_coinduced_iff] at hφ hφ' ⊢
    exact fun v => add_mem (hφ v) (hφ' v)
  zero_mem' := (mem_exactMicrostates_coinduced_iff _ _ _ _).mpr fun _ => zero_mem C
  neg_mem' {φ} hφ := by
    rw [mem_exactMicrostates_coinduced_iff] at hφ ⊢
    exact fun v => neg_mem (hφ v)

end Exact

section Random

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ] {M : Subgroup Γ}
  (ψ : M →* Multiplicative ℤ) (N : Subgroup Γ) (j : ℕ) {Λ : Type*} {d : ℕ}
  (L : Λ → MarkerClass p → Subgroup Γ) (C : ∀ i κ, AddSubgroup (L i κ → Fin d → ZMod p))
  (J : ℕ)

variable (M) in
abbrev MarkerRandomness : Type _ :=
  (MulAction.orbitRel.Quotient M (Γ ⧸ N) → ZMod (p ^ (2 * j))) ×
    ((i : Λ) → (κ : classesBelow (p := p) J) → exactSubgroup N (L i κ) (C i κ))

noncomputable def markerMicrostate (e : MarkerRandomness M N j L C J) :
    Γ ⧸ N → Fin (p ^ 2) × (Λ → Fin d → ZMod p) :=
  fun u => (⟨markerDigit p (((linePhase ψ N j e.1 u).val : ℕ) : PadicInt p), markerDigit_lt _⟩,
    fun i => classValue (((linePhase ψ N j e.1 u).val : ℕ) : PadicInt p) fun κ =>
      if h : κ ∈ classesBelow (p := p) J then
        ((e.2 i ⟨κ, h⟩ : exactSubgroup N (L i κ) (C i κ)) : Γ ⧸ N → Fin d → ZMod p) u
      else 0)

variable (M) in
open Classical in
noncomputable def windowBlocks (W : Finset Γ) : Finset (Γ ⧸ M) :=
  W.image fun w : Γ => (w : Γ ⧸ M)

variable (p M Λ d) in
abbrev PatternData (W : Finset Γ) : Type _ :=
  (windowBlocks M W → ZMod (p ^ (2 * j))) × (W → Λ → classesBelow (p := p) J → Fin d → ZMod p)

theorem mem_windowBlocks {W : Finset Γ} (w : W) : ((w : Γ) : Γ ⧸ M) ∈ windowBlocks M W := by
  classical
  unfold windowBlocks
  exact Finset.mem_image_of_mem _ w.2

variable (M) in
def blockOf {W : Finset Γ} (w : W) : windowBlocks M W :=
  ⟨((w : Γ) : Γ ⧸ M), mem_windowBlocks w⟩

noncomputable def patternFunction {W : Finset Γ} (x : PatternData p M j Λ d J W) :
    W → Fin (p ^ 2) × (Λ → Fin d → ZMod p) :=
  fun w => (⟨markerDigit p (((x.1 (blockOf M w) + psiResidue ψ j (cosetOffset M w)).val : ℕ) :
      PadicInt p), markerDigit_lt _⟩,
    fun i => classValue (((x.1 (blockOf M w) + psiResidue ψ j (cosetOffset M w)).val : ℕ) :
      PadicInt p) fun κ => if h : κ ∈ classesBelow (p := p) J then x.2 w i ⟨κ, h⟩ else 0)

variable (M) in
noncomputable def microData {W : Finset Γ} (v : Γ ⧸ N) :
    MarkerRandomness M N j L C J →+ PatternData p M j Λ d J W :=
  AddMonoidHom.mk' (fun e => (fun c => e.1 (Quotient.mk _ ((c : Γ ⧸ M).out⁻¹ • v)),
      fun w i κ => ((e.2 i κ : exactSubgroup N (L i κ) (C i κ)) : Γ ⧸ N → Fin d → ZMod p)
        ((w : Γ)⁻¹ • v)))
    (fun _ _ => rfl)

noncomputable def microOffset {W : Finset Γ} (v : Γ ⧸ N) : PatternData p M j Λ d J W :=
  (fun c => psiResidue ψ j (orbitElement (L := M) ((c : Γ ⧸ M).out⁻¹ • v)), 0)

variable (M) in
theorem inv_smul_eq_cosetOffset (w : Γ) (u : Γ ⧸ N) :
    w⁻¹ • u = ((cosetOffset M w : M) : Γ)⁻¹ • (((w : Γ ⧸ M).out)⁻¹ • u) := by
  conv_lhs => rw [← out_mul_cosetOffset M w]
  rw [mul_inv_rev, mul_smul]

theorem markerMicrostate_inv_smul [N.Normal]
    (hψN : ∀ m : M, (m : Γ) ∈ N → psiResidue (p := p) ψ j m = 0)
    {W : Finset Γ} (e : MarkerRandomness M N j L C J) (v : Γ ⧸ N) (w : W) :
    markerMicrostate ψ N j L C J e ((w : Γ)⁻¹ • v) =
      patternFunction ψ j J (microData M N j L C J v e + microOffset ψ N j J v) w := by
  have hph : linePhase ψ N j e.1 ((w : Γ)⁻¹ • v) =
      (microData M N j L C J (W := W) v e + microOffset ψ N j J v).1 (blockOf M w) +
        psiResidue ψ j (cosetOffset M w) := by
    rw [inv_smul_eq_cosetOffset M N (w : Γ) v, linePhase_inv_smul hψN]
    rfl
  simp only [markerMicrostate, patternFunction, hph, microOffset, Prod.snd_add, Pi.add_apply,
    Pi.zero_apply, add_zero]
  rfl

end Random

end B0175
