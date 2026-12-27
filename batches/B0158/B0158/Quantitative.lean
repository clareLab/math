module

public import B0158.Statements.Main
public import B0096.Construction.Limit

@[expose] public section

namespace B0158

noncomputable section

open Pointwise B0096 PrecubicalSet

variable {r : ℕ} {V : Type} [DecidableEq V] [MulAction (FreeGroup (Fin r)) V]
  {L : AbstractSimplicialComplex V}

local notation "𝒴" => salvettiComplex (subdivisionGraph L) (subdivisionGraph_adj_iff L)

section Orbits

variable (hL : IsInvariant (FreeGroup (Fin r)) L) (Γ' : Subgroup (FreeGroup (Fin r)))
  [hLf : Fact (IsInvariant (FreeGroup (Fin r)) L)]

def salvettiOrbitEquiv (n : ℕ) :
    MulAction.orbitRel.Quotient (SemidirectGroup hL Γ') ((𝒴).cube (n + 1)) ≃
      MulAction.orbitRel.Quotient Γ' (chainSet L n) := by
  refine Equiv.ofBijective (Quotient.map (fun y => (⟨y.1.2, y.2⟩ : chainSet L n))
    fun y y' h => ?_) ⟨?_, ?_⟩
  · obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
    exact MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2 ⟨g.right, rfl⟩)
  · intro o o' h
    induction o using Quotient.inductionOn with
    | h y =>
    induction o' using Quotient.inductionOn with
    | h y' =>
    obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact h))
    refine Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2
      ⟨⟨y.1.1 * (artinAction L hL γ y'.1.1)⁻¹, γ⟩, Subtype.ext (Prod.ext ?_ ?_)⟩))
    · change y.1.1 * (artinAction L hL γ y'.1.1)⁻¹ * artinAction L hL γ y'.1.1 = y.1.1
      rw [inv_mul_cancel_right]
    · exact congrArg Subtype.val hγ
  · intro c
    induction c using Quotient.inductionOn with
    | h σ =>
    exact ⟨Quotient.mk _ ⟨(1, σ.1), σ.2⟩, rfl⟩

def chainOrbitEquiv (n : ℕ) :
    MulAction.orbitRel.Quotient (FreeGroup (Fin r)) (chainSet L n) ≃
      Quotient (chainOrbitRel (FreeGroup (Fin r)) L n) := by
  refine Quotient.congr (Equiv.subtypeEquivRight fun _ => Iff.rfl) fun a b => ?_
  change (∃ g : FreeGroup (Fin r), g • b = a) ↔
    ∃ g : FreeGroup (Fin r), ∀ i, g • ((a.1 i : L.faces) : Finset V) = b.1 i
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g⁻¹, fun i => inv_smul_smul g ((b.1 i : L.faces) : Finset V)⟩
  · rintro ⟨g, hg⟩
    refine ⟨g⁻¹, Subtype.ext (funext fun i => Subtype.ext ?_)⟩
    change g⁻¹ • ((b.1 i : L.faces) : Finset V) = a.1 i
    rw [← hg i, inv_smul_smul]

theorem chain_free [hf : Fact (∀ (g : FreeGroup (Fin r)) (v : V), g • v = v → g = 1)] {n : ℕ}
    (γ : FreeGroup (Fin r)) (σ : chainSet L n) (h : γ • σ = σ) : γ = 1 := by
  have hl := congrArg (fun τ : chainSet L n => τ.1 0) h
  change faceSmul hLf.out γ (σ.1 0) = σ.1 0 at hl
  exact (faceSmul_injective hLf.out hf.out (σ.1 0)).eq_iff.1
    (hl.trans (faceSmul_one hLf.out _).symm)

theorem card_salvetti_orbits [Fact (∀ (g : FreeGroup (Fin r)) (v : V), g • v = v → g = 1)]
    [Γ'.Normal] (n : ℕ) :
    Nat.card (MulAction.orbitRel.Quotient (SemidirectGroup hL Γ') ((𝒴).cube (n + 1))) =
      Γ'.index * chainCount (FreeGroup (Fin r)) L n := by
  rw [Nat.card_congr (salvettiOrbitEquiv hL Γ' n),
    card_orbitRel_subgroup (X := chainSet L n) Γ' (fun γ σ h => chain_free γ σ h),
    chainCount, Nat.card_congr (chainOrbitEquiv n)]

theorem finite_chainOrbitRel [Fact (∀ (g : FreeGroup (Fin r)) (v : V), g • v = v → g = 1)]
    (horb : Finite (MulAction.orbitRel.Quotient (FreeGroup (Fin r)) V))
    (hloc : ∀ v : V, {s | s ∈ L.faces ∧ v ∈ s}.Finite) (n : ℕ) :
    Finite (Quotient (chainOrbitRel (FreeGroup (Fin r)) L n)) := by
  have := finite_salvetti_orbits hLf.out (⊤ : Subgroup (FreeGroup (Fin r))) horb hloc (n + 1)
  have h₁ : Finite (MulAction.orbitRel.Quotient (⊤ : Subgroup (FreeGroup (Fin r)))
      (chainSet L n)) := Finite.of_equiv _ (salvettiOrbitEquiv hLf.out ⊤ n)
  let f : MulAction.orbitRel.Quotient (⊤ : Subgroup (FreeGroup (Fin r))) (chainSet L n) →
      MulAction.orbitRel.Quotient (FreeGroup (Fin r)) (chainSet L n) :=
    Quotient.map (fun σ => σ) fun a b h => by
      obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
      exact MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2 ⟨γ.1, hγ⟩)
  have h₂ : Finite (MulAction.orbitRel.Quotient (FreeGroup (Fin r)) (chainSet L n)) := by
    refine Finite.of_surjective f fun o => ?_
    induction o using Quotient.inductionOn with
    | h σ => exact ⟨Quotient.mk _ σ, rfl⟩
  exact Finite.of_equiv _ (chainOrbitEquiv n)

theorem errorConstant_eq [Fact (∀ (g : FreeGroup (Fin r)) (v : V), g • v = v → g = 1)]
    [Γ'.Normal] (m : ℕ) :
    errorConstant (Γ' := Γ') hL m = ((Γ'.index * ((m + 2) * chainCount (FreeGroup (Fin r)) L
      (m + 1) + 2 * (m + 3) * chainCount (FreeGroup (Fin r)) L (m + 2) +
        (m + 4) * chainCount (FreeGroup (Fin r)) L (m + 3)) : ℕ) : ℝ) := by
  have h₂ : Nat.card (MulAction.orbitRel.Quotient (SemidirectGroup hL Γ') ((𝒴).cube (m + 2))) =
      Γ'.index * chainCount (FreeGroup (Fin r)) L (m + 1) := card_salvetti_orbits hL Γ' (m + 1)
  have h₃ : Nat.card (MulAction.orbitRel.Quotient (SemidirectGroup hL Γ') ((𝒴).cube (m + 3))) =
      Γ'.index * chainCount (FreeGroup (Fin r)) L (m + 2) := card_salvetti_orbits hL Γ' (m + 2)
  have h₄ : Nat.card (MulAction.orbitRel.Quotient (SemidirectGroup hL Γ') ((𝒴).cube (m + 4))) =
      Γ'.index * chainCount (FreeGroup (Fin r)) L (m + 3) := card_salvetti_orbits hL Γ' (m + 3)
  rw [errorConstant, h₂, h₃, h₄]
  congr 1
  ring

end Orbits

theorem quantitativeTransfer :
    ∀ (r : ℕ) (V : Type) [DecidableEq V] [MulAction (FreeGroup (Fin r)) V]
      (L : AbstractSimplicialComplex V) (hL : IsInvariant (FreeGroup (Fin r)) L),
      (∀ (g : FreeGroup (Fin r)) (v : V), g • v = v → g = 1) →
      Finite (MulAction.orbitRel.Quotient (FreeGroup (Fin r)) V) →
      (∀ v : V, {s | s ∈ L.faces ∧ v ∈ s}.Finite) →
      (∀ n, Finite (Quotient (chainOrbitRel (FreeGroup (Fin r)) L n))) ∧
      ∀ (Γ' : Subgroup (FreeGroup (Fin r))) [Γ'.Normal] [Γ'.FiniteIndex]
        (U : Subgroup (RightAngledArtinGroup (subdivisionGraph L) ⋊[(artinAction L hL).comp
          Γ'.subtype] Γ')) [U.Normal] [U.FiniteIndex] (N : ℕ),
        (∀ (s : L.faces) (m : ℕ), 0 < m → m < N →
          SemidirectProduct.inl (PresentedGroup.of s ^ m) ∉ U) →
        ∀ (k : Type) [Field k] (q : ℕ), 3 ≤ q →
          (N : ℝ) * |(groupBetti k U q : ℝ) / U.index -
            (quotientBetti k L ((U.comap SemidirectProduct.inr).map Γ'.subtype) (q - 1) : ℝ) /
              (U.comap SemidirectProduct.inr).index| ≤
            ((Γ'.index * ((q - 1) * chainCount (FreeGroup (Fin r)) L (q - 2) +
              2 * q * chainCount (FreeGroup (Fin r)) L (q - 1) +
              (q + 1) * chainCount (FreeGroup (Fin r)) L q) : ℕ) : ℝ) := by
  intro r V _ _ L hL hfree horb hloc
  have : Fact (∀ (g : FreeGroup (Fin r)) (v : V), g • v = v → g = 1) := ⟨hfree⟩
  have : Fact (IsInvariant (FreeGroup (Fin r)) L) := ⟨hL⟩
  refine ⟨finite_chainOrbitRel horb hloc, fun Γ' _ _ U _ _ N hN k _ q hq => ?_⟩
  obtain ⟨R₀, hR₀⟩ := exists_edgeLength_bound L hL hfree horb hloc
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 3 := ⟨q - 3, by omega⟩
  have h := abs_groupBetti_sub_le hL U k (R₀ + 1) hR₀ (Nat.le_succ R₀) horb hloc N hN m
  rw [errorConstant_eq] at h
  rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
  refine h.trans_eq ?_
  congr 1

end

end B0158
