module

public import B0177.Realization.Remainder
public import B0177.Rank.Reduction
public import Mathlib.RingTheory.SimpleRing.Basic

@[expose] public noncomputable section

namespace B0177

open PPFormula Filter Topology

universe u

theorem isRegular_of_rankOf_sq_eq (R : Type u) [Ring R] (r : SylvesterRank R)
    (h : ∀ p : ℕ, p.Prime → r.rankOf ((p : R) ^ 2) = r.rankOf (p : R)) : r.IsRegular := by
  choose s hs hfull using r.remainder_eq
  by_cases hw : ∀ k, 0 < r.remainderWeight k
  · let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
    let f : R →+* (ℕ → R) := RingHom.pi fun _ => RingHom.id R
    let v := (ultraRank 𝒰 s).comap f
    have hv {m n} (A : RM R m n) : Tendsto (fun i => (s i).rank A) 𝒰 (𝓝 (v.rank A)) :=
      tendsto_piRankValue 𝒰 s (A.map f)
    have hreg : v.IsRegular := by
      apply v.isRegular_of_prime_one
      intro p hp
      refine tendsto_nhds_unique (hv (Matrix.of fun _ _ => (p : R) : RM R 1 1))
        (tendsto_const_nhds.congr' ?_)
      obtain ⟨i, _, hi⟩ := Nat.exists_lt_card_nth_eq (p := Nat.Prime) hp
      refine Ultrafilter.of_le (atTop : Filter ℕ) (Filter.mem_atTop_sets.2 ⟨i + 1, ?_⟩)
      intro k hk
      refine (hfull k (hw k) p ?_ (h p hp)).symm
      rw [← hi]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hk)
    choose t ht he using fun k => r.exists_regular_sum h k v (fun _ => hreg)
    obtain ⟨w, hw'⟩ := exists_tendsto_of_mem_Icc 𝒰 (g := r.remainderWeight)
      fun k => ⟨r.remainderWeight_nonneg k, r.remainderWeight_le_one k⟩
    refine SylvesterRank.isRegular_of_tendsto t ht 𝒰 fun A => ?_
    have ht' := (tendsto_const_nhds (x := r.rank A) |>.sub (hw'.mul (hv A))).add
      (hw'.mul (tendsto_const_nhds (x := v.rank A)))
    rw [sub_add_cancel] at ht'
    exact ht'.congr fun k => by rw [he, hs]
  · push Not at hw
    obtain ⟨k, hk⟩ := hw
    have h0 := le_antisymm hk (r.remainderWeight_nonneg k)
    obtain ⟨t, ht, he⟩ := r.exists_regular_sum h k r (fun hp => (hp.not_ge hk).elim)
    refine SylvesterRank.IsRegular.of_inducedBy r (f := RingHom.id R) ht fun A => ?_
    rw [he, hs, h0, zero_mul, zero_mul, sub_zero, add_zero]
    rfl

theorem regularRankCriterion : Criteria.RegularRankCriterion.{u} :=
  fun R _ r => ⟨fun h p _ => h.rankOf_natCast_sq p, isRegular_of_rankOf_sq_eq R r⟩

theorem regularRankBelow : Criteria.RegularRankBelow.{u} :=
  regularRankBelow_of_forall_isRegular isRegular_of_rankOf_sq_eq

theorem regularProjectiveStateExtension : Criteria.RegularProjectiveStateExtension.{u} :=
  regularProjectiveStateExtension_of_forall_isRegular isRegular_of_rankOf_sq_eq

theorem rankConditionIffRegularTarget : Criteria.RankConditionIffRegularTarget.{u} := by
  intro R _
  constructor
  · intro h
    obtain ⟨r⟩ := exists_sylvesterRank_of_rankCondition (R := R)
    obtain ⟨s, hs, _⟩ := regularRankBelow R r
    obtain ⟨U, _, t, f, hU, ht, _⟩ := hs.faithful
    exact ⟨U, inferInstance, t, hU, ht, ⟨f⟩⟩
  · rintro ⟨U, _, t, _, _, ⟨f⟩⟩
    exact (t.comap f).rankCondition

theorem simpleRingRegularEmbedding : Criteria.SimpleRingRegularEmbedding.{u} := by
  intro R _ _ h
  obtain ⟨U, _, t, hU, ht, ⟨f⟩⟩ := (rankConditionIffRegularTarget R).mp h
  have := t.nontrivial
  exact ⟨U, inferInstance, t, f, hU, ht, f.injective⟩

end B0177
