module

public import B0198.RamifiedCharacters.Algebra.SignChanges

public section

namespace B0198.RamifiedCharacters

variable {I V : Type} [AddCommGroup V]

theorem alternating_congr {f g : Finset I → V} {s : Finset I}
    (h : ∀ t ⊆ s, f t = g t) : alternatingSum f s = alternatingSum g s := by
  apply Finset.sum_congr rfl
  intro t ht
  rw [h t (Finset.mem_powerset.mp ht)]

theorem alternating_sub (f g : Finset I → V) (s : Finset I) :
    alternatingSum (fun t => f t - g t) s = alternatingSum f s - alternatingSum g s := by
  simp only [alternatingSum, smul_sub, Finset.sum_sub_distrib]

theorem alternating_involution (c : Finset I → V) (s : Finset I) :
    alternatingSum (alternatingSum c) s = c s := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp [alternatingSum]
  | @insert i s hi ih =>
    let f := fun t => c (insert i t)
    have h : alternatingSum (fun t => alternatingSum c (insert i t)) s =
        alternatingSum (fun t => alternatingSum c t - alternatingSum f t) s := by
      apply alternating_congr
      intro t ht
      exact alternating_insert c (fun hit => hi (ht hit))
    rw [alternating_insert _ hi, h, alternating_sub, ih, ih, sub_sub_cancel]

theorem sign_interpolation : Statements.SignInterpolation := by
  classical
  intro I V _ s r j c p hj
  constructor
  · intro h
    have hex (t : Finset I) : ∃ v : V,
        (t ⊆ s → alternatingSum c t = (2 ^ (r + t.card) : ℕ) • v) ∧
        (j ≤ r + t.card → v = p t) := by
      by_cases ht : t ⊆ s
      · obtain ⟨v, hv⟩ := h t ht
        by_cases he : j ≤ r + t.card
        · obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le he
          refine ⟨p t, fun _ => ?_, fun _ => rfl⟩
          rw [hv, ha, pow_add, mul_smul, mul_smul, hj, hj]
        · exact ⟨v, fun _ => hv, fun e => (he e).elim⟩
      · exact ⟨p t, fun e => (ht e).elim, fun _ => rfl⟩
    choose d hd using hex
    refine ⟨d, ?_, fun t => (hd t).2⟩
    intro t ht
    calc
      signEvaluation r d t = alternatingSum (alternatingSum c) t :=
        alternating_congr fun u hu => ((hd u).1 (hu.trans ht)).symm
      _ = c t := alternating_involution c t
  · rintro ⟨d, hd, _⟩ t ht
    refine ⟨d t, ?_⟩
    calc
      alternatingSum c t = alternatingSum (signEvaluation r d) t :=
        alternating_congr fun u hu => (hd u (hu.trans ht)).symm
      _ = _ := alternating_involution (fun u => (2 ^ (r + u.card) : ℕ) • d u) t

end B0198.RamifiedCharacters
