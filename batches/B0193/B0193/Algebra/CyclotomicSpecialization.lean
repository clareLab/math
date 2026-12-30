module

public import B0193.Algebra.SuccessiveQuotients
import Mathlib.Topology.Algebra.Ring.Compact

public section

namespace B0193

open IsLocalRing
open scoped MvPowerSeries.WithPiTopology

theorem cyclotomic_specialization : Statements.CyclotomicSpecialization := by
  intro p d hp Y _ _ _ s i R M J H F
  have : CompactSpace (Series p (d + 2)) :=
    inferInstanceAs (CompactSpace ((Fin (d + 2) →₀ ℕ) → PadicInt p))
  have hs : (∃ a b n, F a b n) → Statements.PseudoNull R Y := by
    rintro ⟨a, b, n, h⟩
    let x := cyclotomicValue p n (H b)
    let f := fun l => generatorProduct p (s l) (a l) - 1
    have hx : x ∈ maximalIdeal R := by
      change ¬ IsUnit x
      rw [MvPowerSeries.isUnit_iff_constantCoeff]
      simpa [x, cyclotomicValue, H, generatorProduct] using
        (show ¬ IsUnit (p : PadicInt p) from PadicInt.p_nonunit)
    have hf (l : Fin d) : f l ∈ maximalIdeal R := by
      change ¬ IsUnit (f l)
      rw [MvPowerSeries.isUnit_iff_constantCoeff]
      simp [f, generatorProduct]
    apply pseudoNull_of_finite_quotient p (d + 2) (by omega) Y (Fin.cons x f)
    · exact Fin.cases hx fun l => hf l
    · change Finite (Y ⧸ (Ideal.span (Set.range (Fin.cons x f : Fin (d + 1) → R)) • M))
      rw [Fin.range_cons, Ideal.span_insert, sup_comm]
      exact h
  have ht : Statements.PseudoNull R Y →
      ∃ a b, Finite (Y ⧸ ((J a ⊔ Ideal.span {(p : R), H b - 1}) • M)) ∧
        ∃ n₀, ∀ n ≥ n₀, F a b n := by
    intro h
    let I := Module.annihilator R Y
    obtain ⟨a, ha⟩ := exists_generator_products p (d + 2) d I
      (fun P hP hle => h.2 ⟨P, hP⟩ (Module.mem_support_iff_of_finite.mpr hle)) le_rfl s
    have hb (P : Ideal R) (hP : P.IsPrime) (hle : I ⊔ J a ≤ P) :
        ((d + 2 : ℕ) : ENat) ≤ P.height := by
      push_cast
      exact ha P hP (le_sup_left.trans hle)
        (fun l => hle (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_range_self l))))
    obtain ⟨b, hv, n₀, hn⟩ := exists_cyclotomic_generator p (d + 2) (I ⊔ J a) hb i
    have hf (K : Ideal R)
        (hk : ∀ P : Ideal R, P.IsPrime → P ≠ maximalIdeal R → I ⊔ J a ≤ P → ¬ K ≤ P) :
        Finite (Y ⧸ ((J a ⊔ K) • M)) := by
      apply finite_of_maximal_support (R := Series p (d + 2))
      intro q hq
      rw [Module.support_quotient] at hq
      have hle : J a ⊔ K ≤ q.asIdeal := hq.2
      by_contra he
      exact hk q.asIdeal q.isPrime he
        (sup_le (Module.mem_support_iff_of_finite.mp hq.1) (le_sup_left.trans hle))
        (le_sup_right.trans hle)
    refine ⟨a, b, hf _ ?_, n₀, fun n hne => hf _ ?_⟩
    · intro P hP he hle hk
      exact hv P hP he hle (hk (Ideal.subset_span (by simp))) (hk (Ideal.subset_span (by simp [H])))
    · intro P hP he hle hk
      exact hn n hne P hP he hle (hk (Ideal.mem_span_singleton_self _))
  exact ⟨⟨fun h => by
    obtain ⟨a, b, _, n, hn⟩ := ht h
    exact ⟨a, b, n, hn n le_rfl⟩, hs⟩,
    ht, fun ⟨a, b, _, n, hn⟩ => hs ⟨a, b, n, hn n le_rfl⟩⟩

end B0193
