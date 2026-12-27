module

public import B0147.Rows
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

namespace B0147

open B0009 B0009.Statements B0009.Resolution B0009.Pebbling B0009.Pebbling.XorPebbling
  B0009.Pebbling.Repeated B0009.Pebbling.Repeated.Downloads B0089 Finset

variable {p : Shape} {k s t u v : Nat}
  {T : B0089.Statements.Refutation (problem p.graph k) k s Semantic} {X : Finset Nat}

theorem exists_stepSet (T : B0089.Statements.Refutation (problem p.graph k) k s Semantic)
    {t : Nat} (ht : t < T.last) :
    ∃ Y : Finset Nat, Y ⊆ p.vertices ∧ Y.card ≤ T.downloads (t+1) - T.downloads t ∧
      Preserves p k (T.config t) (T.config (t+1)) Y := by
  obtain ⟨d, l, move, eq, _⟩ := T.step t ht
  obtain ⟨Y, sub, cost, step⟩ := Reach.one move
  exact ⟨Y, sub, by omega, step⟩

noncomputable def stepSet (T : B0089.Statements.Refutation (problem p.graph k) k s Semantic)
    (t : Nat) : Finset Nat :=
  if h : t < T.last then Classical.choose (exists_stepSet T h) else ∅

noncomputable def window (T : B0089.Statements.Refutation (problem p.graph k) k s Semantic)
    (u v : Nat) : Finset Nat :=
  (Ico u v).biUnion (stepSet T)

theorem stepSet_spec (ht : t < T.last) :
    stepSet T t ⊆ p.vertices ∧ (stepSet T t).card ≤ T.downloads (t+1) - T.downloads t ∧
      Preserves p k (T.config t) (T.config (t+1)) (stepSet T t) := by
  simp only [stepSet, ht, ↓reduceDIte]
  exact Classical.choose_spec (exists_stepSet T ht)

theorem stepSet_subset (t : Nat) : stepSet T t ⊆ p.vertices := by
  by_cases ht : t < T.last
  · exact (stepSet_spec ht).1
  simp only [stepSet, ht, ↓reduceDIte]
  exact empty_subset _

theorem sum_stepSet_le (uv : u ≤ v) (hv : v ≤ T.last) :
    ∑ t ∈ Ico u v, (stepSet T t).card ≤ T.downloads v - T.downloads u := by
  induction v, uv using Nat.le_induction with
  | base => simp
  | succ v uv ih =>
    rw [sum_Ico_succ_top uv]
    have h₁ := ih (by omega)
    have h₂ := (stepSet_spec (T := T) (t := v) (by omega)).2.1
    have m₁ := T.mono uv (by omega : v ≤ T.last)
    have m₂ := T.mono (Nat.le_add_right v 1) hv
    omega

theorem window_downloadSet (uv : u ≤ v) (hv : v ≤ T.last) :
    DownloadSet T u v (window T u v) where
  ordered := uv
  le_last := hv
  subset := biUnion_subset.mpr fun t _ => stepSet_subset t
  card_le := card_biUnion_le.trans (sum_stepSet_le uv hv)
  preserves := fun i ui iv y hy no ok =>
    (stepSet_spec (by omega)).2.2 y hy no
      (fun w hw => ok w (mem_biUnion.mpr ⟨i, mem_Ico.mpr ⟨ui, iv⟩, hw⟩))

theorem card_le_sum_inter {A : Finset Nat} (h : A ⊆ window T u v) :
    A.card ≤ ∑ t ∈ Ico u v, (stepSet T t ∩ A).card := by
  refine (card_le_card ?_).trans card_biUnion_le
  intro x hx
  obtain ⟨t, ht, hs⟩ := mem_biUnion.mp (h hx)
  exact mem_biUnion.mpr ⟨t, ht, mem_inter.mpr ⟨hs, hx⟩⟩

theorem realized_empty (hk : 0 < k) (y : Assignment) : realized p k ∅ y := by
  have free := xor_free (k := k) (B := bits k) (J := names p)
    (fun _ _ => by simp [XorBlocks.bits, XorBlocks.row_card])
  have proj : projection ∅ (xorSubst (bits k)) (names p) = ∅ :=
    empty_projection hk (Nat.succ_pos k) (XorBlocks.apart k _)
      (fun _ _ => (XorBlocks.row_card ..).le) free
  exact (projection_spec y).mpr (by simp [proj])

theorem not_realized_last (y : Assignment) : ¬realized p k (T.config T.last) y := by
  rintro ⟨_, ok, _⟩
  obtain ⟨_, mem, _⟩ := ok _ T.refuted
  contradiction

theorem pathVertices_subset (hk : 0 < k) (seg : DownloadSet T 0 T.last X) :
    pathVertices p ⊆ X := by
  intro w hw
  obtain ⟨j, hj, i, hi, rfl⟩ := mem_rectangle.mp hw
  by_contra miss
  apply not_realized_last (T := T) (prefixAssignment j i)
  have start : realized p k (T.config 0) (prefixAssignment j i) := by
    rw [T.config_zero]
    exact realized_empty hk _
  exact seg.preserves_of_le le_rfl (Nat.zero_le _) le_rfl _ start
    (prefixAssignment_target (mem_range.mp hj) hi)
    (fun v hv => prefixAssignment_satisfies hi (seg.subset hv)
      (fun e => miss (by rw [e] at hv; exact hv)))

end B0147
