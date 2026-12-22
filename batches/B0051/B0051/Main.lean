module

public import B0017.MissingPair
public import B0051.Retraction
public import B0051.RankRepresentations
public import B0051.SixLineModels
public import B0051.Statements.Main

@[expose] public section

namespace B0051
open B0017.Statements B0017.Z4Cube
open Finset

variable {I J E : Type} [AddCommGroup E] {q : ℕ}

theorem mixed_pull_over {h : Finset I → ℝ} (mix : Statements.IsMixedRepresentableOver q h)
    (e : J ↪ I) : Statements.IsMixedRepresentableOver q (fun s => h (s.map e)) := by
  rcases mix with lin | ⟨f, g, a, b, rfl⟩
  · exact Or.inl (linear_pull lin e)
  exact Or.inr ⟨_, _, linear_pull a e,
    b.imp (fun h => linear_pull h e) (fun h => linear_pull h e), rfl⟩

variable [Fact q.Prime] [Finite E] (hq : q ≠ 2) (exp : ∀ t : E, t + t = 0)

include hq exp in
theorem rank_split {H : Label → AddSubgroup (W × E)} (al : PlaneImages H) (full : PairImages H)
    (two : 2 ≤ (univ.filter fun a => dependentLines H a = false).card) :
    Statements.IsMixedRepresentableOver q (logIndex 2 H) := by
  rcases binary_or_retraction exp al with bin | ⟨ρ, sec, inPlane⟩
  · exact Or.inl bin
  have exp' (x : ↥ρ.ker) : 2 • x = 0 := by
    rw [two_smul]
    exact Subtype.ext (kernel_twice exp x.val)
  have kerSplit := kernel_profile_split exp al ρ sec inPlane
  have projSplit : logIndex 2 H = fun s => (fanoRank (dependentLines H) s : ℝ) +
      logIndex 2 (kerRestrict H) s := by
    apply logIndex_add_of_card 3 _ _ _ (fanoRank_le _) (by simp [fanoRank])
    intro s
    rw [kerRestrict_card, projImage_rank al full]
  have split : logIndex 2 H = logIndex 2 (fun i => (kerRestrict H i).comap ρ.ker.subtype) +
      fun s => (rankSum (dependentLines H) s : ℝ) := by
    rw [projSplit, kerSplit]
    funext s
    simp only [Pi.add_apply, rankSum, Nat.cast_add]
    ring
  exact Or.inr ⟨_, _, of_exponent _ exp', rankSum_representable hq _ two, split⟩

include hq exp in
theorem mixed_of_planeImages {H : Label → AddSubgroup (W × E)} (al : PlaneImages H) :
    Statements.IsMixedRepresentableOver q (logIndex 2 H) := by
  by_cases full : PairImages H
  · have bin := of_exponent (p := 2) (kerRestrict H)
      (by intro x; rw [two_smul]; exact kerRestrict_exponent exp x)
    have field (p : ℕ) [Fact p.Prime] (v : Label → Triple (ZMod p))
        (ok : Model (dependentLines H) v) :
        ∃ g, IsRepresentable p g ∧ logIndex 2 H = logIndex 2 (kerRestrict H) + g := by
      have e := logIndex_split al full ok
      rw [Nat.card_eq_fintype_card, ZMod.card] at e
      exact ⟨_, of_exponent _ fun x => by
        rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul], e⟩
    by_cases two : 2 ≤ (univ.filter fun a => dependentLines H a = false).card
    · exact rank_split hq exp al full two
    by_cases all : ∀ a, dependentLines H a = true
    · have eq : dependentLines H = bitsOf 127 := by
        funext a
        rw [all a]
        revert a
        decide
      obtain ⟨g, hg, e⟩ := field 2 fullColumns (by rw [eq]; exact full_model)
      exact Or.inr ⟨_, _, bin, Or.inl hg, e⟩
    push Not at all
    obtain ⟨a, ha⟩ := all
    have one := card_le_one.mp
      (show (univ.filter fun a => dependentLines H a = false).card ≤ 1 by omega)
    have eq : dependentLines H = fun b => decide (b ≠ a) := by
      funext b
      by_cases hb : b = a
      · subst hb
        simpa using ha
      · simp only [hb, ne_eq, not_false_eq_true, decide_true]
        by_contra hne
        exact hb (one b (by simpa using hne) a (by simpa using ha))
    obtain ⟨g, hg, e⟩ := field q (fun i => castTriple q (sixLineVectors a i))
      (by rw [eq]; exact six_line_model hq a)
    exact Or.inr ⟨_, _, bin, Or.inr hg, e⟩
  obtain ⟨U, matchAll⟩ := exists_binary_of_not_pairImages exp al full
  exact Or.inl (binary_of_counts exp U matchAll)

include hq exp in
theorem at_most_seven_over [Fintype I] (small : Fintype.card I ≤ 7)
    (H : I → AddSubgroup (W × E)) : Statements.IsMixedRepresentableOver q (logIndex 2 H) := by
  by_cases hcov : CoversAllPlanes H
  · obtain ⟨e, he⟩ := hcov.label small
    have ok : PlaneImages (H ∘ e.symm) := by
      intro i
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using he (e.symm i)
    have h := mixed_pull_over (mixed_of_planeImages hq exp ok) e.toEmbedding
    have eq : (fun s => logIndex 2 (H ∘ e.symm) (s.map e.toEmbedding)) = logIndex 2 H := by
      funext s
      simp only [logIndex, inf_map, Function.comp_def, Equiv.coe_toEmbedding,
        Equiv.symm_apply_apply]
    exact eq ▸ h
  exact Or.inl (isRepresentable_of_linearization (linearizable_of_not_covers exp hcov))

theorem odd_prime_seven_subgroups : Statements.OddPrimeSevenSubgroups := by
  intro q prime odd E _ _ exp n small H
  have : Fact q.Prime := ⟨prime⟩
  have hq : q ≠ 2 := by
    rintro rfl
    exact (Nat.not_odd_iff_even.mpr even_two) odd
  exact at_most_seven_over hq exp (by rw [Fintype.card_fin]; exact small) H

end B0051
