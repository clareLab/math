module

public import B0175.Entropy.PatternDeviation
public import B0175.Entropy.MarkerMeasure
public import B0175.Entropy.MarkerWindows

@[expose] public section

namespace B0175

section Lines

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ] {M : Subgroup Γ}
  (ψ : M →* Multiplicative ℤ) (N : Subgroup Γ) (j : ℕ)

def psiResidue (m : M) : ZMod (p ^ (2 * j)) :=
  ((Multiplicative.toAdd (ψ m) : ℤ) : ZMod (p ^ (2 * j)))

omit [Fact p.Prime] in
theorem psiResidue_mul (m m' : M) :
    psiResidue (p := p) ψ j (m * m') = psiResidue ψ j m + psiResidue ψ j m' := by
  simp [psiResidue]

omit [Fact p.Prime] in
theorem psiResidue_inv (m : M) : psiResidue (p := p) ψ j m⁻¹ = -psiResidue ψ j m := by
  simp [psiResidue]

noncomputable def linePhase (ζ : MulAction.orbitRel.Quotient M (Γ ⧸ N) → ZMod (p ^ (2 * j)))
    (u : Γ ⧸ N) : ZMod (p ^ (2 * j)) :=
  ζ (Quotient.mk _ u) + psiResidue ψ j (orbitElement (L := M) u)

variable {ψ N j}

omit [Fact p.Prime] in
theorem linePhase_inv_smul [N.Normal]
    (hψN : ∀ m : M, (m : Γ) ∈ N → psiResidue (p := p) ψ j m = 0)
    (ζ : MulAction.orbitRel.Quotient M (Γ ⧸ N) → ZMod (p ^ (2 * j))) (m : M) (u : Γ ⧸ N) :
    linePhase ψ N j ζ ((m : Γ)⁻¹ • u) = linePhase ψ N j ζ u + psiResidue ψ j m := by
  have hO : (Quotient.mk (MulAction.orbitRel M (Γ ⧸ N)) ((m : Γ)⁻¹ • u)) =
      Quotient.mk (MulAction.orbitRel M (Γ ⧸ N)) u := by
    rw [← InvMemClass.coe_inv]
    exact orbitRel_mk_smul _ _
  unfold linePhase
  rw [hO, add_assoc]
  congr 1
  have h1 := orbitElement_smul (L := M) ((m : Γ)⁻¹ • u)
  have h2 := orbitElement_smul (L := M) u
  rw [hO] at h1
  have h3 : ((((orbitElement (L := M) u)⁻¹ * orbitElement (L := M) ((m : Γ)⁻¹ • u) * m⁻¹ :
      M) : Γ)) • u = u := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul]
    rw [h1, ← h2, inv_smul_smul]
  have h4 := hψN _ (mem_of_smul_eq_self h3)
  rw [psiResidue_mul, psiResidue_mul, psiResidue_inv, psiResidue_inv] at h4
  linear_combination h4

variable [Fintype (Γ ⧸ N)] [DecidableEq (Γ ⧸ N)]

theorem card_linePhase_eq [N.Normal] (hψN : ∀ m : M, (m : Γ) ∈ N → psiResidue (p := p) ψ j m = 0)
    {σ : M} (hσ : psiResidue (p := p) ψ j σ = 1)
    (ζ : MulAction.orbitRel.Quotient M (Γ ⧸ N) → ZMod (p ^ (2 * j))) (r : ZMod (p ^ (2 * j))) :
    p ^ (2 * j) * (Finset.univ.filter fun u => linePhase ψ N j ζ u = r).card =
      Fintype.card (Γ ⧸ N) := by
  classical
  have hle : ∀ r : ZMod (p ^ (2 * j)),
      p ^ (2 * j) * (Finset.univ.filter fun u => linePhase ψ N j ζ u = r).card ≤
        Fintype.card (Γ ⧸ N) := by
    intro r
    have h := card_filter_eq_le_of_shift (fun u => (σ : Γ)⁻¹ • u) (MulAction.injective _)
      Finset.univ ∅ (linePhase ψ N j ζ) (fun u _ => ⟨Finset.mem_univ _, Finset.mem_univ _,
        by rw [linePhase_inv_smul hψN, hσ]⟩) r
    simpa using h
  have hsum : ∑ r : ZMod (p ^ (2 * j)),
      p ^ (2 * j) * (Finset.univ.filter fun u => linePhase ψ N j ζ u = r).card =
        ∑ _r : ZMod (p ^ (2 * j)), Fintype.card (Γ ⧸ N) := by
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
    congr 1
    exact (Finset.card_eq_sum_card_fiberwise (f := linePhase ψ N j ζ) (s := Finset.univ)
      (t := Finset.univ) fun _ _ => Finset.mem_univ _).symm
  exact (Finset.sum_eq_sum_iff_of_le fun r _ => hle r).mp hsum r (Finset.mem_univ r)

end Lines

section Classes

variable {p : ℕ} [Fact p.Prime]

theorem phaseResidue_natCast (J n : ℕ) :
    phaseResidue p J (n : PadicInt p) = n % p ^ (2 * J) := by
  simp only [phaseResidue, map_natCast, ZMod.val_natCast]

open Classical in
theorem le_card_markerClass (j : ℕ) (κ : MarkerClass p) (hκ : κ.1.1 < j) :
    p ^ (2 * (j - (κ.1.1 + 1))) ≤ (Finset.univ.filter fun r : ZMod (p ^ (2 * j)) =>
      InMarkerClass κ ((r.val : ℕ) : PadicInt p)).card := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hl : κ.1.2 < p ^ 2 := κ.2.2
  have hP : 0 < p ^ (2 * (κ.1.1 + 1)) := pow_pos hp _
  have hpow : p ^ (2 * j) = p ^ (2 * (j - (κ.1.1 + 1))) * p ^ (2 * (κ.1.1 + 1)) := by
    rw [← pow_add]
    congr 1
    omega
  have hm1 : p ^ (2 * (κ.1.1 + 1)) = p ^ 2 * p ^ (2 * κ.1.1) := by
    rw [← pow_add]
    congr 1
    ring
  have h1 : κ.1.2 * p ^ (2 * κ.1.1) < p ^ (2 * (κ.1.1 + 1)) := by
    rw [hm1]
    exact Nat.mul_lt_mul_of_pos_right hl (pow_pos hp _)
  have hlt : ∀ q < p ^ (2 * (j - (κ.1.1 + 1))),
      q * p ^ (2 * (κ.1.1 + 1)) + κ.1.2 * p ^ (2 * κ.1.1) < p ^ (2 * j) := by
    intro q hq
    calc q * p ^ (2 * (κ.1.1 + 1)) + κ.1.2 * p ^ (2 * κ.1.1)
        < (q + 1) * p ^ (2 * (κ.1.1 + 1)) := by
          rw [add_mul, one_mul]
          omega
      _ ≤ p ^ (2 * (j - (κ.1.1 + 1))) * p ^ (2 * (κ.1.1 + 1)) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = p ^ (2 * j) := hpow.symm
  have hval : ∀ q < p ^ (2 * (j - (κ.1.1 + 1))),
      (((q * p ^ (2 * (κ.1.1 + 1)) + κ.1.2 * p ^ (2 * κ.1.1) : ℕ) :
        ZMod (p ^ (2 * j)))).val = q * p ^ (2 * (κ.1.1 + 1)) + κ.1.2 * p ^ (2 * κ.1.1) :=
    fun q hq => by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt q hq)]
  calc p ^ (2 * (j - (κ.1.1 + 1))) = (Finset.range (p ^ (2 * (j - (κ.1.1 + 1))))).card :=
        (Finset.card_range _).symm
    _ ≤ _ := by
      refine Finset.card_le_card_of_injOn
        (fun q => ((q * p ^ (2 * (κ.1.1 + 1)) + κ.1.2 * p ^ (2 * κ.1.1) : ℕ) :
          ZMod (p ^ (2 * j)))) (fun q hq => ?_) ?_
      · have hq' := Finset.mem_range.mp (Finset.mem_coe.mp hq)
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        unfold InMarkerClass
        rw [hval q hq', phaseResidue_natCast, add_comm, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt h1, ← pow_mul]
      · intro q hq q' hq' h
        have hq1 := Finset.mem_range.mp (Finset.mem_coe.mp hq)
        have hq2 := Finset.mem_range.mp (Finset.mem_coe.mp hq')
        have h2 := congrArg ZMod.val h
        simp only at h2
        rw [hval q hq1, hval q' hq2] at h2
        exact Nat.eq_of_mul_eq_mul_right hP (Nat.add_right_cancel h2)

end Classes

end B0175
