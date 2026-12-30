module

public import B0193.Algebra.Parameters

public section

namespace B0193

open IsLocalRing Submodule

variable {R : Type} [CommRing R]

theorem exists_product_outside_prime (P : Ideal R) [hp : P.IsPrime]
    (S : Set (Ideal R)) (hs : S.Finite) (h : ∀ Q ∈ S, ¬ Q ≤ P) :
    ∃ x : R, x ∉ P ∧ ∀ Q ∈ S, x ∈ Q := by
  induction S, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, hp.one_notMem, by simp⟩
  | @insert Q S _ _ ih =>
    obtain ⟨x, hx, hm⟩ := ih (fun A ha => h A (Set.mem_insert_of_mem _ ha))
    obtain ⟨y, hy, hn⟩ := Set.not_subset.mp (show ¬ (Q : Set R) ⊆ P from
      h Q (Set.mem_insert _ _))
    refine ⟨x * y, fun he => (hp.mem_or_mem he).elim hx hn, ?_⟩
    intro A ha
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · exact A.mul_mem_left _ hy
    · exact A.mul_mem_right _ (hm A ha)

theorem torsion_reduction : Statements.TorsionReduction := by
  intro R M _ _ _ _ _ _ _ h
  let I := Module.annihilator R M
  obtain ⟨e, he⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
    (le_refl I.radical) (IsNoetherian.noetherian _)
  refine ⟨e, fun r => ?_⟩
  let V := LinearMap.ker (r ^ e • (LinearMap.id : M →ₗ[R] M))
  let W := V ⊔ Ideal.span {r} • (⊤ : Submodule R M)
  apply finite_of_maximal_support (R := R)
  intro q hq
  have mem (a : R) (ha : ∀ x : M, a • x ∈ W) : a ∈ q.asIdeal := by
    apply Module.annihilator_le_of_mem_support hq
    rw [Module.mem_annihilator]
    intro z
    obtain ⟨x, rfl⟩ := W.mkQ_surjective z
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero W).mpr (ha x)
  have hr := mem r (fun x => mem_sup_right
    (smul_mem_smul (Ideal.mem_span_singleton_self _) mem_top))
  have hi : I ≤ q.asIdeal := by
    intro a ha
    apply mem
    intro x
    rw [Module.mem_annihilator.mp ha x]
    exact W.zero_mem
  by_contra hn
  have hp := h q (Module.mem_support_iff_of_finite.mpr hi) hn
  let S := {P ∈ I.minimalPrimes | r ∉ P}
  have hs : S.Finite := I.finite_minimalPrimes_of_isNoetherianRing.subset fun _ ht => ht.1
  obtain ⟨y, hy, hm⟩ := exists_product_outside_prime q.asIdeal S hs
    (fun P ht hle => ht.2 (hp.2 ht.1.1 hle hr))
  have hy' : r * y ∈ I.radical := by
    rw [Ideal.radical_eq_sInf]
    apply Submodule.mem_sInf.mpr
    intro P hP
    have := hP.2
    obtain ⟨Q, hQ, hle⟩ := Ideal.exists_minimalPrimes_le hP.1
    by_cases hr' : r ∈ Q
    · exact hle (Q.mul_mem_right _ hr')
    · exact hle (Q.mul_mem_left _ (hm Q ⟨hQ, hr'⟩))
  have hz := he (Ideal.pow_mem_pow hy' e)
  apply hy
  apply q.isPrime.mem_of_pow_mem e
  apply mem
  intro x
  apply mem_sup_left
  change r ^ e • y ^ e • x = 0
  rw [← mul_smul, ← mul_pow]
  exact Module.mem_annihilator.mp hz x

end B0193
