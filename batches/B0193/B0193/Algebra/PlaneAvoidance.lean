module

public import B0193.Algebra.SuccessiveQuotients
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Topology.Algebra.Ring.Compact

public section

namespace B0193

open Filter IsLocalRing
open scoped MvPowerSeries.WithPiTopology

theorem plane_avoidance : Statements.PlaneAvoidance := by
  intro p d hp Y _ _ h s i S hs hdim
  have := h.1
  let R := Series p (d + 2)
  have : CompactSpace (Series p (d + 2)) :=
    inferInstanceAs (CompactSpace ((Fin (d + 2) →₀ ℕ) → PadicInt p))
  let I := Module.annihilator R Y
  obtain ⟨a, hr, hd, ha⟩ := exists_independent_products p (d + 2) d I
    (fun P hP hle => h.2 ⟨P, hP⟩ (Module.mem_support_iff_of_finite.mpr hle))
    le_rfl s S hs hdim
  let U := Submodule.span (Padic p) (Set.range fun l => exponentVector p (s l) (a l))
  let J := Ideal.span (Set.range fun l => generatorProduct p (s l) (a l) - 1)
  have hb (P : Ideal R) (hP : P.IsPrime) (hle : I ⊔ J ≤ P) :
      ((d + 2 : ℕ) : ENat) ≤ P.height := by
    push_cast
    exact ha P hP (le_sup_left.trans hle)
      (fun l => hle (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_range_self l))))
  let T := {P : Ideal R | P.IsPrime ∧ P ≠ maximalIdeal R ∧ I ⊔ J ≤ P}
  have ht : T.Finite := finite_nonmaximal_primes p (d + 2) _ hb
  let B := {P ∈ T | (p : R) ∈ P}
  have hB : B.Finite := ht.subset fun _ hP => hP.1
  let L := {V ∈ S | Module.finrank (Padic p) V = 1}
  have hL : L.Finite := hs.subset fun _ hV => hV.1
  change Module.finrank (Padic p) U = d at hr
  obtain ⟨b, hv, hw, hwd⟩ := extend_avoiding p (d + 2) B hB i
    (fun P hP => by
      have := hP.1.1
      exact ⟨hP.1.1, Or.inr ⟨hP.2, nonmaximal_height _ _ P hP.1.2.1⟩⟩)
    L hL U (by omega) (fun V hV => ⟨hd V hV.1, by rw [hr, hV.2]; omega⟩)
  rw [hr, sup_comm] at hw
  have hf (K : Ideal R) (hk : ∀ P ∈ T, ¬ K ≤ P) :
      Finite (Y ⧸ ((J ⊔ K) • (⊤ : Submodule R Y))) := by
    apply finite_of_maximal_support (R := Series p (d + 2))
    intro q hq
    rw [Module.support_quotient] at hq
    have hle : J ⊔ K ≤ q.asIdeal := hq.2
    by_contra he
    exact hk q.asIdeal ⟨q.isPrime, he,
      sup_le (Module.mem_support_iff_of_finite.mp hq.1) (le_sup_left.trans hle)⟩
      (le_sup_right.trans hle)
  refine ⟨a, b, hr, hd, hw, ?_, hf _ ?_, ?_⟩
  · intro V hV hl
    rw [sup_comm]
    exact hwd V ⟨hV, hl⟩
  · intro P hP hk
    exact hv P ⟨hP, hk (Ideal.subset_span (by simp))⟩ (hk (Ideal.subset_span (by simp)))
  · have he : ∀ᶠ n in atTop, ∀ P ∈ T, cyclotomicValue p n (generatorProduct p i b) ∉ P := by
      rw [eventually_all_finite ht]
      intro P hP
      have := hP.1
      exact eventually_cyclotomic p P _ (fun h' => hv P ⟨hP, h'⟩)
    exact eventually_atTop.1 (he.mono fun n hn =>
      hf _ fun P hP hle => hn P hP (hle (Ideal.mem_span_singleton_self _)))

end B0193
