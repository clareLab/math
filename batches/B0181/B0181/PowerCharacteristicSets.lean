module

public import B0181.Configuration.CommonExponent
public import B0178.Configuration.Empty
public import B0181.Flock.DualCharacteristicSet

@[expose] public section

open B0178

namespace B0181.GateSystem

variable {Λ A M R : Type} [Finite Λ] [Finite A] [Finite M] [Finite R]
  {S : GateSystem Λ A M} {r : R → Λ}

theorem exists_rankThree_power [Nonempty R]
    (hf : ∀ g, S.factor₁ g ≠ S.one ∧ S.factor₂ g ≠ S.one)
    (hr : ∀ s, r s ≠ S.one)
    {l s : Set ℕ} (hl : l.Finite) (hlp : l ⊆ primes) (hls : l ⊆ s)
    (hL : l ⊆ S.linearPrimes) (hA : s ⊆ S.monomialPrimes r)
    (hlin : ∀ (L : Type) [Field L] (w : Λ → ℤ) (c : Λ → L),
      S.SatisfiesHomogeneousEquations 1 w c → (∀ i, w (r i) = 0) → ringChar L ∈ l)
    (hfl : ∀ (p : ℕ), p.Prime → ∀ (L : Type) [Field L] [Finite L] [CharP L p]
      (σ : L ≃+* L) (w : Λ → ℤ) (c : Λ → L), S.SatisfiesHomogeneousEquations σ w c →
        (∀ i, w (r i) = 0) → p ∈ s) :
    ∃ (n : ℕ) (N : Matroid (Fin n)), N.E = Set.univ ∧ IsSimpleRankThree N ∧
      HasCharacteristicSets N l s s s := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · have he := Set.eq_empty_of_subset_empty hls
    subst l
    obtain ⟨N, hN, hr, hc, -⟩ := emptyInitialCharacteristicSet
    exact ⟨102, N, hN, hr, hc⟩
  have ha : S.IsAdmissible := by
    obtain ⟨hprime, F, _, _, _, n, c, hc, -⟩ := hA hp
    have : Fact p.Prime := ⟨hprime⟩
    exact hc.isAdmissible hf
  obtain ⟨h, hh, H⟩ := exists_common_exponent hl hL
  let G := S.powerSystem r h
  have hg : G.IsAdmissible := isAdmissible_powerSystem ha hr
  let e := Finite.equivFin (GatePoint (Λ ⊕ R × PowerIndex h) A (M ⊕ R × PowerRelation h))
  let N := (G.matroid hg).mapEquiv e
  have hE : N.E = Set.univ := by
    unfold N
    rw [Matroid.mapEquiv_ground_eq, matroid, matroidOfLines_ground, Set.image_univ,
      Equiv.range_eq_univ]
  obtain ⟨i⟩ := ‹Nonempty R›
  let d : GatePoint (Λ ⊕ R × PowerIndex h) A (M ⊕ R × PowerRelation h) :=
    .multiplication (.inr (i, .multiple)) 0
  have hd : ¬ GatePoint.IsLinePoint d := fun h => h
  have h₁ : linearCharacteristicSet N = l := by
    unfold N
    rw [linearCharacteristicSet_mapEquiv]
    apply Set.Subset.antisymm
    · intro q hq
      obtain ⟨L, _, w, c, rfl, hw⟩ := exists_equations_of_linear hq hd
      obtain ⟨hc, hz⟩ := hw.of_powerSystem hh
      exact hlin L _ _ hc hz
    · intro q hq
      obtain ⟨L, _, _, v, hq', hv, hv'⟩ := H q hq
      obtain ⟨c, hc⟩ := hv.exists_powerSystem hr (h := h) (fun s => hv' (r s))
      obtain ⟨u, hu⟩ := exists_rows_gateSystem hg hc
      exact ⟨L, inferInstance, 3, u, hq', hu⟩
  have h₂ : flockCharacteristicSet N ⊆ s := by
    intro q hq
    obtain ⟨L, _, _, _, σ, w, c, hc⟩ := exists_homogeneousEquations (hS := hg) e hq hd
    obtain ⟨hc', hz⟩ := hc.of_powerSystem hh
    exact hfl q hq.1 L σ _ _ hc' hz
  have h₀ : 0 ∉ algebraicCharacteristicSet N := by
    rw [zero_mem_algebraicCharacteristicSet_iff, h₁]
    exact fun h => Nat.not_prime_zero (hlp h)
  have h₃ : algebraicCharacteristicSet N ⊆ s := by
    intro q hq
    exact h₂ (algebraicCharacteristicSet_diff_zero_subset_flockCharacteristicSet N
      ⟨hq, fun h => h₀ ((Set.mem_singleton_iff.mp h) ▸ hq)⟩)
  have h₄ : algebraicCharacteristicSet N✶ ⊆ s := by
    intro q hq
    refine h₂ (algebraicCharacteristicSet_dual_diff_zero_subset_flock hE ⟨hq, fun h => ?_⟩)
    exact h₀ ((zero_mem_algebraicCharacteristicSet_dual_iff hE).mp
      ((Set.mem_singleton_iff.mp h) ▸ hq))
  have hs (q : ℕ) (hq : q ∈ s) : q ∈ algebraicCharacteristicSet N ∧
      q ∈ algebraicCharacteristicSet N✶ ∧ q ∈ flockCharacteristicSet N := by
    obtain ⟨hprime, L, _, _, _, m, c, hc, hn⟩ := hA hq
    have : Fact q.Prime := ⟨hprime⟩
    obtain ⟨m', v, hv⟩ := hc.exists_powerSystem hr hn h
    exact mem_characteristicSets_of_isGateValuation hg hv.isGateValuation e rfl
  exact ⟨_, N, hE, (isSimpleRankThree hg hd).mapEquiv e, h₁,
    h₃.antisymm (fun q hp => (hs q hp).1), h₄.antisymm (fun q hp => (hs q hp).2.1),
    h₂.antisymm (fun q hp => (hs q hp).2.2)⟩

end B0181.GateSystem
