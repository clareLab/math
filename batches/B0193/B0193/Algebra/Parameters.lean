module

public import B0193.Algebra.SupportDimension
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.Ideal.Quotient.Index
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.Topology.Algebra.Ring.Compact

public section

namespace B0193

open IsLocalRing
open scoped MvPowerSeries.WithPiTopology

theorem series_dimension (p d : ℕ) [Fact p.Prime] :
    ringKrullDim (Series p d) = (d : WithBot ENat) + 1 := by
  apply le_antisymm _ (series_dimension_lower p d)
  induction d with
  | zero =>
    rw [Nat.cast_zero, zero_add,
      ringKrullDim_eq_of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) (PadicInt p)).toRingEquiv]
    simpa using (Ring.krullDimLE_iff.mp
      (inferInstance : Ring.KrullDimLE 1 (PadicInt p)))
  | succ d ih =>
    obtain ⟨f, t, hf, _, hk, htj⟩ := exists_series_projection p d
    have he : Ideal.span {t} = RingHom.ker f := by
      ext r
      rw [Ideal.mem_span_singleton, RingHom.mem_ker, hk]
    rw [ringJacobson_eq_maximalIdeal] at htj
    have h := Ideal.height_le_ringKrullDim_quotient_add_one htj
    rw [maximalIdeal_height_eq_ringKrullDim, he,
      ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hf)] at h
    rw [Nat.cast_succ]
    exact h.trans (add_le_add_left ih 1)

variable {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

theorem exists_parameters (I : Ideal R) (k : ℕ)
    (hi : ∀ P : Ideal R, P.IsPrime → I ≤ P → 2 ≤ P.height) :
    ∃ f : Fin k → R, (∀ i, f i ∈ maximalIdeal R) ∧
      ∀ P : Ideal R, P.IsPrime → P ≠ maximalIdeal R → I ≤ P →
        (∀ i, f i ∈ P) → (k : ENat) + 2 ≤ P.height := by
  classical
  induction k with
  | zero =>
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun P hp _ hle _ => ?_⟩
    simpa using hi P hp hle
  | succ k ih =>
    obtain ⟨f, hf, hh⟩ := ih
    let J := I ⊔ Ideal.span (Set.range f)
    let S := {P | P ∈ J.minimalPrimes ∧ P ≠ maximalIdeal R}
    have hs : S.Finite := J.finite_minimalPrimes_of_isNoetherianRing.subset fun _ h => h.1
    have hn : ¬ (maximalIdeal R : Set R) ⊆ ⋃ P ∈ S, (P : Set R) := by
      apply (Ideal.subset_union_prime_finite hs (f := id) ⊥ ⊥
        (fun _ h _ _ => h.1.isPrime)).not.mpr
      rintro ⟨P, hp, hle⟩
      exact hp.2 (le_antisymm (le_maximalIdeal hp.1.isPrime.ne_top) hle)
    obtain ⟨x, hx, hnx⟩ := Set.not_subset.mp hn
    refine ⟨Fin.cons x f, ?_, ?_⟩
    · exact Fin.cases hx fun i => hf i
    intro P hp hne hle hmem
    have hxp : x ∈ P := hmem 0
    have hjp : J ≤ P := sup_le hle (Ideal.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact hmem i.succ))
    obtain ⟨Q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le hjp
    have hq' := hq.isPrime
    have hqm : Q ≠ maximalIdeal R := by
      intro he
      exact hne (le_antisymm (le_maximalIdeal hp.ne_top) (he ▸ hqp))
    have hlt : Q < P := lt_of_le_of_ne hqp fun e =>
      hnx (Set.mem_iUnion₂.mpr ⟨Q, ⟨hq, hqm⟩, e.symm ▸ hxp⟩)
    have hbound := hh Q hq' hqm (le_sup_left.trans hq.le)
      (fun i => hq.le (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_range_self i))))
    rw [Nat.cast_succ, add_right_comm]
    exact (add_le_add_left hbound 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hlt)

theorem finite_of_maximal_support [Finite (ResidueField R)]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (h : ∀ q ∈ Module.support R M, q.asIdeal = maximalIdeal R) : Finite M := by
  let I := Module.annihilator R M
  have hr : maximalIdeal R ≤ I.radical := by
    rw [Ideal.radical_eq_sInf]
    apply le_sInf
    intro P hp
    exact (h ⟨P, hp.2⟩ (Module.mem_support_iff_of_finite.mpr hp.1)).ge
  have hf : Finite (R ⧸ I) := finite_quotient_iff.mpr
    (Ideal.exists_pow_le_of_le_radical_of_fg hr (IsNoetherian.noetherian _))
  have hz : I • (⊤ : Submodule R M) = ⊥ := by
    rw [show I = (⊤ : Submodule R M).annihilator from Submodule.annihilator_top.symm,
      Submodule.annihilator_smul]
  have hq := Submodule.finite_quotient_smul I (Module.Finite.fg_top (R := R) (M := M))
  rw [hz] at hq
  exact Finite.of_equiv _ ((⊥ : Submodule R M).quotEquivOfEqBot rfl).toEquiv

theorem infinite_reduction : Statements.InfiniteReduction := by
  intro p d _ hd M _ _ _ h f hf N
  obtain ⟨q, hq, hh, hp⟩ := h
  refine ⟨fun hfin => ?_⟩
  have hn := pseudoNull_of_finite_quotient p d hd N f hf hfin
  have hr : q ∈ Module.support (Series p d) N := by
    unfold N
    rw [Module.support_quotient]
    exact ⟨hq, q.asIdeal.span_singleton_le_iff_mem.mpr hp⟩
  exact (by decide : ¬ (2 : ENat) ≤ 1) ((hn.2 q hr).trans hh)

theorem exists_finite_quotient : Statements.ExistsFiniteQuotient := by
  intro p d _ hd M _ _ h
  have := h.1
  let R := Series p d
  have : CompactSpace (Series p d) :=
    inferInstanceAs (CompactSpace ((Fin d →₀ ℕ) → PadicInt p))
  obtain ⟨f, hf, he⟩ := exists_parameters (Module.annihilator R M) (d - 1)
    (fun P hp hle => h.2 ⟨P, hp⟩ (Module.mem_support_iff_of_finite.mpr hle))
  refine ⟨f, hf, finite_of_maximal_support (R := Series p d) _ ?_⟩
  intro q hq
  rw [Module.support_quotient] at hq
  by_contra hn
  have hb := he q.asIdeal q.isPrime hn (Module.mem_support_iff_of_finite.mp hq.1)
    (fun i => (show Ideal.span (Set.range f) ≤ q.asIdeal from hq.2)
      (Ideal.subset_span (Set.mem_range_self i)))
  have ht : q.asIdeal < maximalIdeal R :=
    lt_of_le_of_ne (le_maximalIdeal q.isPrime.ne_top) hn
  have hm : (maximalIdeal R).height = (d : ENat) + 1 := by
    apply WithBot.coe_eq_coe.mp
    rw [maximalIdeal_height_eq_ringKrullDim, series_dimension]
    norm_cast
  have heq : ((d - 1 : ℕ) : ENat) + 2 = (d : ENat) + 1 := by
    exact_mod_cast (show d - 1 + 2 = d + 1 by omega)
  rw [heq, ← hm] at hb
  exact hn (q.asIdeal.eq_of_le_of_height_le ht.le hb)

end B0193
