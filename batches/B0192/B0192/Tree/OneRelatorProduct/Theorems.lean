module

public import B0192.GraphRing.DistinctPrefixes
public import B0192.Tree.OneRelatorProduct

public section

namespace B0192

universe u

theorem oneRelatorProductIndicability : OneRelatorProductIndicability.{u} := by
  intro A B _ _ w ha hb hl hr hp
  obtain ⟨⟨hi, hj⟩, hg⟩ := oneRelatorProduct_locallyIndicable ha hb
    (w := w) ⟨hl, hr⟩ (by rintro ⟨z, n, hn, he⟩; exact hp z n hn he)
  exact ⟨hi, hj, hg⟩

theorem syllablePrefixes_eq {A B G : Type u} [Group A] [Group B] [Group G]
    (l : A →* G) (r : B →* G) (g : G) (L : List (A × B)) :
    syllablePrefixes l r g L = (alternatingEdges l r g L).map Prod.fst := by
  induction L generalizing g with
  | nil => rfl
  | cons x L ih =>
    simp only [syllablePrefixes, ih, alternatingEdges, List.map_cons]

theorem oneRelatorProductPrefixes : OneRelatorProductPrefixes.{u} := by
  intro A B G _ _ _ p L hp hg hk hx
  rw [syllablePrefixes_eq]
  exact distinct_prefixes_of_factor_injections
    (fun _ _ _ _ _ ha hb hm hn => (oneRelatorProduct_locallyIndicable ha hb hm hn).1)
    isAmalgam_coprod p hp hg L hk hx



end B0192
