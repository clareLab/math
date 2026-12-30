module

public import B0193.Algebra.Avoidance
public import B0193.Algebra.SubspaceAvoidance
public import B0193.Algebra.CyclotomicOrders
import Mathlib.Order.Filter.AtTopBot.Finite

public section

namespace B0193

open Filter IsLocalRing

theorem exists_independent_products (p d k : ℕ) [Fact p.Prime] (I : Ideal (Series p d))
    (hi : ∀ P : Ideal (Series p d), P.IsPrime → I ≤ P → 2 ≤ P.height)
    (hk : k + 2 ≤ d) (s : Fin k → Fin d)
    (U : Set (Submodule (Padic p) (Fin d → Padic p))) (hu : U.Finite)
    (hl : ∀ V ∈ U, Module.finrank (Padic p) V ≤ 2) :
    ∃ a : Fin k → Fin d → ℕ,
      let A := Submodule.span (Padic p) (Set.range fun j => exponentVector p (s j) (a j))
      Module.finrank (Padic p) A = k ∧ (∀ V ∈ U, Disjoint A V) ∧
      ∀ P : Ideal (Series p d), P.IsPrime → I ≤ P →
      (∀ j, generatorProduct p (s j) (a j) - 1 ∈ P) → (k : ENat) + 2 ≤ P.height := by
  induction k with
  | zero =>
    exact ⟨0, by simp, by simp, fun P hp hle _ => by simpa using hi P hp hle⟩
  | succ k ih =>
    obtain ⟨a, hr, hd, ha⟩ := ih (by omega) (Fin.tail s)
    let A := Submodule.span (Padic p) (Set.range fun j => exponentVector p (Fin.tail s j) (a j))
    change Module.finrank (Padic p) A = k at hr
    let f := fun j => generatorProduct p (s j.succ) (a j) - 1
    let J := I ⊔ Ideal.span (Set.range f)
    let S := {P | P ∈ J.minimalPrimes ∧ P.height < d}
    have hs : S.Finite := J.finite_minimalPrimes_of_isNoetherianRing.subset fun _ h => h.1
    obtain ⟨b, hb, hr', hd'⟩ := extend_avoiding p d S hs (s 0)
      (fun _ h => ⟨h.1.isPrime, Or.inl h.2⟩) U hu A (by omega)
      (fun V hV => ⟨hd V hV, by have := hl V hV; omega⟩)
    rw [hr] at hr'
    refine ⟨Fin.cons b a, ?_⟩
    dsimp only
    rw [Fin.range_fin_succ, Submodule.span_insert]
    refine ⟨hr', hd', ?_⟩
    intro P hp hle hm
    by_cases h : (d : ENat) ≤ P.height
    · exact le_trans (by exact_mod_cast hk) h
    have hj : J ≤ P := sup_le hle (Ideal.span_le.mpr (by
      rintro _ ⟨j, rfl⟩
      exact hm j.succ))
    obtain ⟨Q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le hj
    have hq' := hq.isPrime
    have hqs : Q ∈ S := ⟨hq, (Ideal.height_mono hqp).trans_lt (not_le.mp h)⟩
    have hlt : Q < P := lt_of_le_of_ne hqp fun e => hb Q hqs (e.symm ▸ hm 0)
    have hbound := ha Q hq' (le_sup_left.trans hq.le)
      (fun j => hq.le (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_range_self j))))
    rw [Nat.cast_succ, add_right_comm]
    exact (add_le_add_left hbound 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hlt)

theorem exists_generator_products (p d k : ℕ) [Fact p.Prime] (I : Ideal (Series p d))
    (hi : ∀ P : Ideal (Series p d), P.IsPrime → I ≤ P → 2 ≤ P.height)
    (hk : k + 2 ≤ d) (s : Fin k → Fin d) :
    ∃ a : Fin k → Fin d → ℕ, ∀ P : Ideal (Series p d), P.IsPrime → I ≤ P →
      (∀ j, generatorProduct p (s j) (a j) - 1 ∈ P) → (k : ENat) + 2 ≤ P.height := by
  obtain ⟨a, _, _, h⟩ := exists_independent_products p d k I hi hk s ∅ Set.finite_empty (by simp)
  exact ⟨a, h⟩

theorem nonmaximal_height (p d : ℕ) [Fact p.Prime] (P : Ideal (Series p d)) [P.IsPrime]
    (h : P ≠ maximalIdeal _) : P.height < (d : ENat) + 1 := by
  have hm : (maximalIdeal (Series p d)).height = (d : ENat) + 1 := by
    apply WithBot.coe_eq_coe.mp
    rw [maximalIdeal_height_eq_ringKrullDim, series_dimension]
    norm_cast
  rw [← hm]
  exact Ideal.height_strict_mono_of_isPrime_of_isPrime
    (lt_of_le_of_ne (le_maximalIdeal Ideal.IsPrime.ne_top') h)

theorem finite_nonmaximal_primes (p d : ℕ) [Fact p.Prime] (I : Ideal (Series p d))
    (h : ∀ P : Ideal (Series p d), P.IsPrime → I ≤ P → (d : ENat) ≤ P.height) :
    {P : Ideal (Series p d) | P.IsPrime ∧ P ≠ maximalIdeal _ ∧ I ≤ P}.Finite := by
  apply I.finite_minimalPrimes_of_isNoetherianRing.subset
  rintro P ⟨hp, hn, hle⟩
  refine ⟨⟨hp, hle⟩, ?_⟩
  intro Q hQ he
  have hqp : Q.IsPrime := hQ.1
  by_contra hl
  have hlt : Q < P := lt_of_le_not_ge he hl
  exact (nonmaximal_height p d P hn).not_ge ((add_le_add_left (h Q hqp hQ.2) 1).trans
    (Ideal.height_add_one_le_of_lt_of_isPrime hlt))

theorem exists_cyclotomic_generator (p d : ℕ) [Fact p.Prime] (I : Ideal (Series p d))
    (h : ∀ P : Ideal (Series p d), P.IsPrime → I ≤ P → (d : ENat) ≤ P.height)
    (i : Fin d) :
    ∃ b : Fin d → ℕ,
      (∀ P : Ideal (Series p d), P.IsPrime → P ≠ maximalIdeal _ → I ≤ P →
        (p : Series p d) ∈ P → generatorProduct p i b - 1 ∉ P) ∧
      ∃ n₀, ∀ n ≥ n₀, ∀ P : Ideal (Series p d), P.IsPrime → P ≠ maximalIdeal _ →
        I ≤ P → cyclotomicValue p n (generatorProduct p i b) ∉ P := by
  let S := {P : Ideal (Series p d) | P.IsPrime ∧ P ≠ maximalIdeal _ ∧ I ≤ P}
  have hs : S.Finite := finite_nonmaximal_primes p d I h
  let W := {P ∈ S | (p : Series p d) ∈ P}
  have hw : W.Finite := hs.subset fun _ hP => hP.1
  obtain ⟨b, hb⟩ := exists_generator_avoiding p d W hw i fun P hP => by
    have hp := hP.1.1
    exact ⟨hp, Or.inr ⟨hP.2, nonmaximal_height p d P hP.1.2.1⟩⟩
  refine ⟨b, fun P hp hn hl hm => hb P ⟨⟨hp, hn, hl⟩, hm⟩, ?_⟩
  have he : ∀ᶠ n in atTop, ∀ P ∈ S, cyclotomicValue p n (generatorProduct p i b) ∉ P := by
    rw [eventually_all_finite hs]
    intro P hP
    have := hP.1
    exact eventually_cyclotomic p P _ (fun h' => hb P ⟨hP, h'⟩)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 he
  exact ⟨n₀, fun n hn P hp he hl => hn₀ n hn P ⟨hp, he, hl⟩⟩

end B0193
