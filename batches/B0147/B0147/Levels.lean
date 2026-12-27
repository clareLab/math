module

public import B0147.Windows

@[expose] public section

namespace B0147

open B0009 B0009.Statements B0009.Resolution B0009.Pebbling B0009.Pebbling.XorPebbling
  B0009.Pebbling.Repeated B0009.Pebbling.Repeated.Downloads B0089 Finset

variable {p : Shape} {k s j l c : Nat}
  {T : B0089.Statements.Refutation (problem p.graph k) k s Semantic}

theorem exists_level (T : B0089.Statements.Refutation (problem p.graph k) k s Semantic)
    (j : Nat) : ∃ t, t ≤ T.last ∧ (j * p.r ≤ progress T t ∨ t = T.last) :=
  ⟨T.last, le_rfl, Or.inr rfl⟩

noncomputable def levelTime (T : B0089.Statements.Refutation (problem p.graph k) k s Semantic)
    (j : Nat) : Nat :=
  Nat.find (exists_level T j)

noncomputable def levelRows (T : B0089.Statements.Refutation (problem p.graph k) k s Semantic)
    (j : Nat) : Nat :=
  (boundaryRows p k (T.config (levelTime T j))).card

noncomputable def levelAbsent
    (T : B0089.Statements.Refutation (problem p.graph k) k s Semantic) (j : Nat) :
    Finset Nat :=
  absentChains p k (T.config (levelTime T j))

theorem levelTime_le_last (j : Nat) : levelTime T j ≤ T.last :=
  (Nat.find_spec (exists_level T j)).1

theorem le_progress_levelTime (hj : j ≤ p.h) : j * p.r ≤ progress T (levelTime T j) := by
  unfold levelTime
  rcases (Nat.find_spec (exists_level T j)).2 with h | h
  · exact h
  rw [h, progress_last]
  exact Nat.mul_le_mul_right _ hj

theorem progress_levelTime_le (hk : 0 < k) (j : Nat) :
    progress T (levelTime T j) ≤ j * p.r := by
  have spec : levelTime T j ≤ T.last := levelTime_le_last j
  have least : ∀ m < levelTime T j,
      ¬(m ≤ T.last ∧ (j * p.r ≤ progress T m ∨ m = T.last)) :=
    fun m hm => Nat.find_min (exists_level T j) hm
  by_cases h₀ : levelTime T j = 0
  · rw [h₀, progress_zero T hk]
    exact Nat.zero_le _
  obtain ⟨m, hm⟩ : ∃ m, levelTime T j = m + 1 := ⟨levelTime T j - 1, by omega⟩
  rw [hm] at spec least ⊢
  have below : progress T m < j * p.r := by
    by_contra hc
    exact least m (Nat.lt_succ_self m) ⟨by omega, Or.inl (by omega)⟩
  have step := progress_le T (Nat.le_add_right m 1) spec
  obtain ⟨d₁, d₂⟩ := T.downloads_step (i := m) (by omega)
  omega

theorem levelTime_mono (jl : j ≤ l) (hl : l ≤ p.h) : levelTime T j ≤ levelTime T l :=
  Nat.find_min' (exists_level T j) ⟨levelTime_le_last l, Or.inl
    ((Nat.mul_le_mul_right _ jl).trans (le_progress_levelTime hl))⟩

theorem chain_subset_window (hk : 0 < k) (jl : j < l) (hl : l ≤ p.h) (hc : c < p.r)
    (sep : levelRows T j + levelRows T l < l - j)
    (cj : c ∈ levelAbsent T j) (cl : c ∈ levelAbsent T l) :
    rectangle 0 {c} p.b ⊆ window T (levelTime T j) (levelTime T l) := by
  intro w hw
  obtain ⟨x, hx, z, hz, rfl⟩ := mem_rectangle.mp hw
  obtain rfl := mem_singleton.mp hx
  by_contra miss
  have mono := levelTime_mono (T := T) jl.le hl
  have seg := window_downloadSet (T := T) mono (levelTime_le_last l)
  have key := progress_le_rows seg le_rfl mono le_rfl hc hz miss
    (mem_sdiff.mp cj).2 (mem_sdiff.mp cl).2
  have up := progress_levelTime_le (T := T) hk j
  have lo := le_progress_levelTime (T := T) hl
  have un := card_union_le (boundaryRows p k (T.config (levelTime T j)))
    (boundaryRows p k (T.config (levelTime T l)))
  generalize (boundaryRows p k (T.config (levelTime T j)) ∪
    boundaryRows p k (T.config (levelTime T l))).card = U at key un
  have chain : l * p.r ≤ (j + U) * p.r := by
    rw [Nat.add_mul, Nat.mul_comm U p.r]
    omega
  have := Nat.le_of_mul_le_mul_right chain p.cols
  unfold levelRows at sep
  omega

end B0147
