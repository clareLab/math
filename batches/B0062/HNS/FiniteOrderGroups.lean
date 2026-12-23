module

public import HNS.FiniteOrder

/-!
# The finite-order lemma, group form

A finite weighted family of finite groups `H ω` with marks `a ω`, `b ω`, `j ω`
(`a` and `b` commute, `j` commutes with `a`, `j ^ 2 = 1`), together with eight
almost measure-preserving partial injections that carry the marks by
isomorphisms as follows:

* `T1 m` (`m = 0, 1, 2`): `a ↦ a * b ^ (-(m+1))`, `b ↦ b`;
* `T2 m` (`m = 0, 1, 2`): `b ↦ b * a ^ (-(m+1))`, `a ↦ a`;
* `D`: `a ^ 2 ↦ a`, `b ↦ b ^ 2`;
* `X`: `a ↦ j * a`.

Then the points where `j ≠ 1` have total weight at most `162 ε`.
-/

@[expose] public section

namespace HNS

theorem k2_mulEquiv {G H : Type*} [Group G] [Group H] (ψ : G ≃* H) (g : G) :
    k2 (ψ g) = k2 g := by
  rw [k2, k2, MulEquiv.orderOf_eq]

variable {Ω : Type*} [Fintype Ω]

/-- **The finite-order lemma, group form.** -/
theorem mass_mark_ne_one_le {μ : Ω → ℝ} {ε : ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (H : Ω → Type*) [∀ ω, Group (H ω)] [∀ ω, Finite (H ω)]
    (a b j : ∀ ω, H ω)
    (hab : ∀ ω, Commute (a ω) (b ω)) (hja : ∀ ω, Commute (j ω) (a ω))
    (hj2 : ∀ ω, j ω ^ 2 = 1)
    (T1 : Fin 3 → NearMP μ ε)
    (ψ1 : ∀ m ω, (T1 m).dom ω → H ω ≃* H ((T1 m).φ ω))
    (h1a : ∀ m ω (hd : (T1 m).dom ω), ψ1 m ω hd (a ω) =
      a ((T1 m).φ ω) * b ((T1 m).φ ω) ^ (-((m : ℤ) + 1)))
    (h1b : ∀ m ω (hd : (T1 m).dom ω), ψ1 m ω hd (b ω) = b ((T1 m).φ ω))
    (T2 : Fin 3 → NearMP μ ε)
    (ψ2 : ∀ m ω, (T2 m).dom ω → H ω ≃* H ((T2 m).φ ω))
    (h2b : ∀ m ω (hd : (T2 m).dom ω), ψ2 m ω hd (b ω) =
      b ((T2 m).φ ω) * a ((T2 m).φ ω) ^ (-((m : ℤ) + 1)))
    (h2a : ∀ m ω (hd : (T2 m).dom ω), ψ2 m ω hd (a ω) = a ((T2 m).φ ω))
    (D : NearMP μ ε) (ψD : ∀ ω, D.dom ω → H ω ≃* H (D.φ ω))
    (hDa : ∀ ω (hd : D.dom ω), ψD ω hd (a ω ^ 2) = a (D.φ ω))
    (hDb : ∀ ω (hd : D.dom ω), ψD ω hd (b ω) = b (D.φ ω) ^ 2)
    (X : NearMP μ ε) (ψX : ∀ ω, X.dom ω → H ω ≃* H (X.φ ω))
    (hXa : ∀ ω (hd : X.dom ω), ψX ω hd (a ω) = j (X.φ ω) * a (X.φ ω)) :
    mass μ (fun ω ↦ j ω ≠ 1) ≤ 162 * ε := by
  have hshift : ∀ (m m' : Fin 3), m ≠ m' →
      (((m : ℤ) + 1) - ((m' : ℤ) + 1)).natAbs ≤ 3 ∧ ((m : ℤ) + 1) ≠ ((m' : ℤ) + 1) := by
    intro m m' hne
    have h1 : (m : ℕ) ≠ (m' : ℕ) := fun h ↦ hne (Fin.ext h)
    have h2 := m.isLt
    have h3 := m'.isLt
    omega
  refine mass_twist_le hμ (fun ω ↦ k2 (a ω)) (fun ω ↦ k2 (b ω)) (fun ω ↦ k2 (j ω * a ω))
    (fun m ω ↦ k2 (a ω * b ω ^ (-((m : ℤ) + 1))))
    (fun m ω ↦ k2 (b ω * a ω ^ (-((m : ℤ) + 1)))) (fun ω ↦ j ω ≠ 1)
    ?_ ?_ ?_ ?_ ?_ T1 ?_ T2 ?_ D ?_ X ?_
  · -- exclusivity against `m = 0`
    intro ω m h0
    have h0' : k2 (a ω * b ω ^ (-(0 : ℤ))) + 2 ≤ k2 (b ω) := by simpa using h0
    have hm := m.isLt
    exact k2_shear_exclusive (hab ω) (m := 0) (m' := (m : ℤ) + 1) (by omega) (by omega) h0'
  · intro ω m m' hne h
    obtain ⟨hd, hne'⟩ := hshift m m' hne
    exact k2_shear_exclusive (hab ω) hne' hd h
  · intro ω m h0
    have h0' : k2 (b ω * a ω ^ (-(0 : ℤ))) + 2 ≤ k2 (a ω) := by simpa using h0
    have hm := m.isLt
    exact k2_shear_exclusive (hab ω).symm (m := 0) (m' := (m : ℤ) + 1) (by omega) (by omega) h0'
  · intro ω m m' hne h
    obtain ⟨hd, hne'⟩ := hshift m m' hne
    exact k2_shear_exclusive (hab ω).symm hne' hd h
  · -- where `j ≠ 1`, `a` or `j a` has even order
    intro ω hj
    by_contra hcon
    push Not at hcon
    exact hj (eq_one_of_k2_eq_zero (hja ω) (hj2 ω) (by omega) (by omega))
  · intro m ω hd
    constructor
    · rw [← h1a m ω hd, k2_mulEquiv]
    · rw [← h1b m ω hd, k2_mulEquiv]
  · intro m ω hd
    constructor
    · rw [← h2b m ω hd, k2_mulEquiv]
    · rw [← h2a m ω hd, k2_mulEquiv]
  · intro ω hd
    constructor
    · rw [← hDa ω hd, k2_mulEquiv, k2_pow_two]
    · have h := congrArg k2 (hDb ω hd)
      rw [k2_mulEquiv, k2_pow_two] at h
      exact h
  · intro ω hd
    rw [← hXa ω hd, k2_mulEquiv]

end HNS
