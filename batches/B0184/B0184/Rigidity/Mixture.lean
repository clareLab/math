module

public import B0184.Rigidity.Block

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {Ω σ τ τ' η : Type} [Fintype Ω] {μ ν : Ω → ℝ} {p : ℝ}

theorem condMutualInfo_congr_right (hμ : ∀ ω, 0 ≤ μ ω) (S : Ω → σ) {T : Ω → τ} {T' : Ω → τ'}
    (H : Ω → η) (h : ∀ ω ω', 0 < μ ω → 0 < μ ω' → (T ω = T ω' ↔ T' ω = T' ω')) :
    condMutualInfo μ S T H = condMutualInfo μ S T' H := by
  unfold condMutualInfo
  rw [entropy_congr hμ (f := fun ω => (T ω, H ω)) (g := fun ω => (T' ω, H ω))
      fun ω ω' hω hω' => by simp only [Prod.mk.injEq, h ω ω' hω hω'],
    entropy_congr hμ (f := fun ω => (S ω, T ω, H ω)) (g := fun ω => (S ω, T' ω, H ω))
      fun ω ω' hω hω' => by simp only [Prod.mk.injEq, h ω ω' hω hω']]

theorem condMutualInfo_mixture_le (hp : p ∈ Set.Icc (0 : ℝ) 1) (hμ : IsLaw μ) (hν : IsLaw ν)
    (U : Ω → σ) (S : Ω → τ) (H : Ω → η)
    (hl : ∀ x, law μ (fun ω => (S ω, H ω)) x = law ν (fun ω => (S ω, H ω)) x) :
    condMutualInfo (fun ω => p * μ ω + (1 - p) * ν ω) U S H ≤
      p * condMutualInfo μ U S H + (1 - p) * condMutualInfo ν U S H := by
  have hρ := isLaw_binaryMix hp hμ hν
  have hπ : ∀ ω, 0 ≤ p * μ ω + (1 - p) * ν ω := fun ω =>
    add_nonneg (mul_nonneg hp.1 (hμ.1 ω)) (mul_nonneg (sub_nonneg.2 hp.2) (hν.1 ω))
  have k1 : ∀ {γ : Type} (f : Ω → γ), entropy (fun ω => p * μ ω + (1 - p) * ν ω) f =
      entropy (binaryMix p μ ν) (fun z => f z.2) := fun f =>
    entropy_eq_of_law_eq hπ hρ.1 _ _ fun a => by rw [law_add_smul, law_binaryMix]
  have k2 : ∀ {γ : Type} (g : Ω → γ), entropy (binaryMix p μ ν) (fun z => (z.1, g z.2)) =
      binEntropy p + p * entropy μ g + (1 - p) * entropy ν g := by
    intro γ g
    have h := entropy_binaryMix hp hμ hν (fun z => (z.1, g z.2)) (fun a b e => by simp at e)
    have t1 : entropy μ (fun z => (fun z : Bool × Ω => (z.1, g z.2)) (true, z)) =
        entropy μ g := entropy_congr hμ.1 fun _ _ _ _ => by simp
    have t2 : entropy ν (fun z => (fun z : Bool × Ω => (z.1, g z.2)) (false, z)) =
        entropy ν g := entropy_congr hν.1 fun _ _ _ _ => by simp
    rw [t1, t2] at h
    exact h
  have k3 : ∀ {γ : Type} (g : Ω → γ), (∀ x, law μ g x = law ν g x) →
      entropy ν g = entropy μ g ∧
        entropy (fun ω => p * μ ω + (1 - p) * ν ω) g = entropy μ g := by
    intro γ g hg
    refine ⟨entropy_eq_of_law_eq hν.1 hμ.1 _ _ fun x => (hg x).symm,
      entropy_eq_of_law_eq hπ hμ.1 _ _ fun x => ?_⟩
    rw [law_add_smul, hg]
    ring
  have lH : ∀ x, law μ H x = law ν H x := fun x => law_comp_eq hμ.1 hν.1 hl (fun y => y.2) x
  obtain ⟨e1, e3⟩ := k3 (fun ω => (S ω, H ω)) hl
  obtain ⟨e2, e4⟩ := k3 H lH
  have n1 := condMutualInfo_nonneg hρ (fun z => z.1) (fun z => S z.2) (fun z => (U z.2, H z.2))
  unfold condMutualInfo at n1 ⊢
  rw [k2 (fun ω => (U ω, H ω)), k2 (fun ω => (S ω, U ω, H ω)),
    ← k1 (fun ω => (S ω, U ω, H ω)), ← k1 (fun ω => (U ω, H ω))] at n1
  have q1 : ∀ m : Ω → ℝ, (∀ ω, 0 ≤ m ω) → entropy m (fun ω => (S ω, U ω, H ω)) =
      entropy m (fun ω => (U ω, S ω, H ω)) := fun m hm =>
    entropy_congr hm fun _ _ _ _ => by simp only [Prod.mk.injEq]; tauto
  rw [q1 _ hπ, q1 _ hμ.1, q1 _ hν.1] at n1
  rw [e1, e2, e3, e4]
  linarith

end B0184
