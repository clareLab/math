module

public import B0175.Entropy.MarkerRestriction

@[expose] public section

namespace B0175

section ClassPoints

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ] {M : Subgroup Γ}
  (ψ : M →* Multiplicative ℤ) (N : Subgroup Γ) [N.Normal] [Fintype (Γ ⧸ N)]
  [DecidableEq (Γ ⧸ N)] (j : ℕ)

open Classical in
noncomputable def classPoints (ζ : MulAction.orbitRel.Quotient M (Γ ⧸ N) → ZMod (p ^ (2 * j)))
    (κ : MarkerClass p) : Finset (Γ ⧸ N) :=
  Finset.univ.filter fun u => InMarkerClass κ (((linePhase ψ N j ζ u).val : ℕ) : PadicInt p)

omit [N.Normal] [DecidableEq (Γ ⧸ N)] in
theorem mem_classPoints {ζ : MulAction.orbitRel.Quotient M (Γ ⧸ N) → ZMod (p ^ (2 * j))}
    {κ : MarkerClass p} {u : Γ ⧸ N} :
    u ∈ classPoints ψ N j ζ κ ↔ InMarkerClass κ (((linePhase ψ N j ζ u).val : ℕ) : PadicInt p) := by
  classical
  unfold classPoints
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

variable {ψ N j}

omit [DecidableEq (Γ ⧸ N)] in
theorem smul_mem_classPoints (hψN : ∀ m : M, (m : Γ) ∈ N → psiResidue (p := p) ψ j m = 0)
    {Lk : Subgroup Γ} (hLk : Lk ≤ M) (hψL : ∀ m : M, (m : Γ) ∈ Lk → ψ m = 1)
    {ζ : MulAction.orbitRel.Quotient M (Γ ⧸ N) → ZMod (p ^ (2 * j))} {κ : MarkerClass p}
    {u : Γ ⧸ N} (hu : u ∈ classPoints ψ N j ζ κ) (l : Lk) :
    (l : Γ) • u ∈ classPoints ψ N j ζ κ := by
  rw [mem_classPoints] at hu ⊢
  have hl : ((l : Γ)) • u = (((⟨(l : Γ), hLk l.2⟩ : M)⁻¹ : M) : Γ)⁻¹ • u := by
    simp
  have hψl : psiResidue (p := p) ψ j ((⟨(l : Γ), hLk l.2⟩ : M)⁻¹) = 0 := by
    simp [psiResidue, hψL ⟨(l : Γ), hLk l.2⟩ l.2]
  rw [hl, linePhase_inv_smul hψN, hψl, add_zero]
  exact hu

theorem card_classPoints_ge (hψN : ∀ m : M, (m : Γ) ∈ N → psiResidue (p := p) ψ j m = 0)
    {σ : M} (hσ : psiResidue (p := p) ψ j σ = 1)
    (ζ : MulAction.orbitRel.Quotient M (Γ ⧸ N) → ZMod (p ^ (2 * j))) (κ : MarkerClass p)
    (hκ : κ.1.1 < j) :
    Fintype.card (Γ ⧸ N) ≤ p ^ (2 * (κ.1.1 + 1)) * (classPoints ψ N j ζ κ).card := by
  classical
  set cls := Finset.univ.filter fun r : ZMod (p ^ (2 * j)) =>
    InMarkerClass κ ((r.val : ℕ) : PadicInt p)
  have hfib : (classPoints ψ N j ζ κ).card =
      ∑ r ∈ cls, (Finset.univ.filter fun u => linePhase ψ N j ζ u = r).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := linePhase ψ N j ζ) (t := cls) fun u hu =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_classPoints ψ N j).mp hu⟩]
    refine Finset.sum_congr rfl fun r hr => ?_
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_classPoints]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rw [h]
      exact (Finset.mem_filter.mp hr).2
  have heach : ∀ r, p ^ (2 * j) * (Finset.univ.filter fun u => linePhase ψ N j ζ u = r).card =
      Fintype.card (Γ ⧸ N) := fun r => card_linePhase_eq hψN hσ ζ r
  have hcls := le_card_markerClass j κ hκ
  have hpow : p ^ (2 * j) = p ^ (2 * (j - (κ.1.1 + 1))) * p ^ (2 * (κ.1.1 + 1)) := by
    rw [← pow_add]
    congr 1
    omega
  have h1 : p ^ (2 * j) * (classPoints ψ N j ζ κ).card = cls.card * Fintype.card (Γ ⧸ N) := by
    rw [hfib, Finset.mul_sum, Finset.sum_congr rfl fun r _ => heach r, Finset.sum_const,
      smul_eq_mul]
  have hpos : 0 < p ^ (2 * (j - (κ.1.1 + 1))) := pow_pos (Fact.out : p.Prime).pos _
  have h2 : p ^ (2 * (j - (κ.1.1 + 1))) * Fintype.card (Γ ⧸ N) ≤
      p ^ (2 * (j - (κ.1.1 + 1))) * (p ^ (2 * (κ.1.1 + 1)) * (classPoints ψ N j ζ κ).card) := by
    calc p ^ (2 * (j - (κ.1.1 + 1))) * Fintype.card (Γ ⧸ N)
        ≤ cls.card * Fintype.card (Γ ⧸ N) := Nat.mul_le_mul_right _ hcls
      _ = p ^ (2 * j) * (classPoints ψ N j ζ κ).card := h1.symm
      _ = _ := by rw [hpow, mul_assoc]
  exact Nat.le_of_mul_le_mul_left h2 hpos

end ClassPoints

end B0175
