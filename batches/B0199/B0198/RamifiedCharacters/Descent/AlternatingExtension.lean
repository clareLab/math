module

public import B0198.RamifiedCharacters.Algebra.CrossedEquation

public section

namespace B0198.RamifiedCharacters

variable {I G V : Type} [DecidableEq I] [AddCommGroup V]

theorem alternating_zero_of_coordinate {j : ℕ} {s : Finset I}
    {c : Finset I → G → V} {U : Set G} (hc : coordinateValues j s c U)
    (hs : 1 < s.card) (g : G) (hg : g ∈ U) :
    alternatingSum (fun u => c u g) s = 0 := by
  obtain ⟨a, ha, he⟩ := hc g hg
  have hn : ¬s ⊆ a := fun h => (not_le.mpr hs) ((Finset.card_le_card h).trans ha)
  obtain ⟨i, hi, hia⟩ := Finset.not_subset.mp hn
  have eq := alternating_insert (fun u => c u g) (Finset.notMem_erase i s)
  rw [Finset.insert_erase hi] at eq
  rw [eq, sub_eq_zero]
  refine Finset.sum_congr rfl fun u h => ?_
  have sub := (Finset.mem_powerset.mp h).trans (Finset.erase_subset _ _)
  have hp := (he u sub (insert i u) (Finset.insert_subset hi sub)).1
  dsimp only
  rw [hp (fun k hk => by
    have hki : k ≠ i := fun e => hia (e ▸ hk)
    simp [hki])]

theorem alternating_extension [TopologicalSpace G] [TopologicalSpace V]
    [IsTopologicalAddGroup V] {j : ℕ} {s : Finset I} {c : Finset I → G → V} {U : Set G}
    (hc : coordinateValues j s c U) (hs : 1 < s.card)
    (ht : ∀ t, t ⊂ s → Continuous (c t)) :
    ∃ d : Finset I → G → V, (∀ t, t ⊂ s → d t = c t) ∧ Continuous (d s) ∧
      (∀ g ∈ U, d s g = c s g) ∧ ∀ g, alternatingSum (fun u => d u g) s = 0 := by
  let w := fun t : Finset I => (-1 : ℤ) ^ t.card
  let A := fun g => ∑ t ∈ s.powerset.erase s, w t • c t g
  let d := fun t => if t = s then (fun g => w s • (-A g)) else c t
  have sub (t) (h : t ∈ s.powerset.erase s) : t ⊂ s := by
    obtain ⟨hn, hu⟩ := Finset.mem_erase.mp h
    exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hu, hn⟩
  have old (t) (h : t ⊂ s) : d t = c t := by
    simp [d, (Finset.ssubset_iff_subset_ne.mp h).2]
  have top : d s = fun g => w s • (-A g) := by simp [d]
  have hz (g : G) : alternatingSum (fun u => d u g) s = 0 := by
    have mem : s ∈ s.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl _)
    change (∑ t ∈ s.powerset, w t • d t g) = 0
    rw [← Finset.sum_erase_add _ (fun t => w t • d t g) mem]
    have eq : (∑ t ∈ s.powerset.erase s, w t • d t g) = A g := by
      refine Finset.sum_congr rfl fun t h => ?_
      rw [old t (sub t h)]
    rw [eq, top]
    simp only [w, ← mul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul,
      add_neg_cancel]
  refine ⟨d, old, ?_, ?_, hz⟩
  · have hA : Continuous A := by
      apply continuous_finsetSum
      intro t h
      exact (ht t (sub t h)).zsmul _
    rw [top]
    exact hA.neg.zsmul _
  · intro g hg
    exact last_eq (s := s) (x := fun u => d u g) (y := fun u => c u g)
      ((hz g).trans (alternating_zero_of_coordinate hc hs g hg).symm)
      (fun t h => congrFun (old t h) g)

theorem twist_congr (l : List I) (x y : Finset I → V) (s : Finset I) (h : x s = y s) :
    twist l x s = twist l y s := by
  induction l with
  | nil => exact h
  | cons i l ih => simp only [twist, ih]

end B0198.RamifiedCharacters
