module

public import B0198.RamifiedCharacters.Algebra.SignChanges

public section

namespace B0198.RamifiedCharacters

variable {I V : Type} [DecidableEq I] [AddCommGroup V]

theorem last_eq {s : Finset I} {x y : Finset I → V}
    (h : alternatingSum x s = alternatingSum y s) (he : ∀ t, t ⊂ s → x t = y t) :
    x s = y s := by
  have hs : s ∈ s.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl _)
  let w (t : Finset I) := (-1 : ℤ) ^ t.card
  have hr : (∑ t ∈ s.powerset.erase s, w t • x t) =
      ∑ t ∈ s.powerset.erase s, w t • y t := by
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨hne, ht'⟩ := Finset.mem_erase.mp ht
    rw [he t (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp ht', hne⟩)]
  change (∑ t ∈ s.powerset, w t • x t) = ∑ t ∈ s.powerset, w t • y t at h
  rw [← Finset.sum_erase_add _ (fun t => w t • x t) hs,
    ← Finset.sum_erase_add _ (fun t => w t • y t) hs, hr] at h
  have e := congrArg (fun v : V => w s • v) (add_left_cancel h)
  simpa only [w, ← mul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul] using e

theorem crossed_equation : Statements.CrossedEquation := by
  intro G I V _ _ _ s ρ l c hk hd hz hc g h
  have ha : DivisibleDifferences (fun t => c t h) s := by
    intro t ht
    by_cases he : t = s
    · subst t
      exact ⟨0, by rw [hz, smul_zero]⟩
    · exact hd h t (Finset.ssubset_iff_subset_ne.mpr ⟨ht, he⟩)
  obtain ⟨v, hv⟩ := sign_changes s _ ha (l g) s (Finset.Subset.refl _)
  rw [hk] at hv
  refine last_eq (s := s) (x := fun t => c t (g * h))
    (y := fun t => c t g + ρ g (twist (l g) (fun u => c u h) t)) ?_
    (fun t ht => hc t ht g h)
  have e : ∀ f k : Finset I → V, alternatingSum (fun t => f t + ρ g (k t)) s =
      alternatingSum f s + ρ g (alternatingSum k s) := by
    intro f k
    simp [alternatingSum, smul_add, map_zsmul, Finset.sum_add_distrib]
  rw [e (fun t => c t g) (twist (l g) (fun u => c u h)), hz, hz, hv, map_zero, add_zero]

theorem constant_face : Statements.ConstantFace := by
  intro I V _ _ s i c v hs hi hk hd hz hc
  obtain ⟨w, hw⟩ := hd
  rw [alternating_insert c hi, hw, hk, zero_sub, neg_eq_zero] at hz
  refine last_eq (s := s) (x := fun t => c (insert i t)) (y := fun _ => v) ?_ hc
  rw [hz]
  obtain ⟨a, ha⟩ := hs
  have h := alternating_insert (fun _ : Finset I => v) (Finset.notMem_erase a s)
  rw [Finset.insert_erase ha, sub_self] at h
  exact h.symm

end B0198.RamifiedCharacters
