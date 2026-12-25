module

public import B0073.Statements.Main
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.StdBasis

@[expose] public section

namespace B0073

namespace Network

variable (N : Network) {K : Type*} [Field K]

theorem le_of_achievesRate (hleaf : N.HasLeafTerminals) (hcap : ∀ e, N.cap e = 1) (i : N.S)
    {k n : ℕ} (h : N.AchievesRate K k n) : k ≤ n := by
  classical
  obtain ⟨C, ⟨-, hdec⟩, hload⟩ := h
  obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp (hleaf.2.2.2 i).2
  let T : Finset (N.S × Fin k → K) :=
    ((C.filter fun t => decide (t.edge = e₀)).map (·.codingVector)).toFinset
  have hsub : N.knowledge Prod.fst C (N.snk i) ≤ Submodule.span K (T : Set (N.S × Fin k → K)) := by
    apply Submodule.span_le.mpr
    rintro x (⟨j, hj, rfl⟩ | ⟨t, ht, hrt, rfl⟩)
    · exact absurd hj (hleaf.2.2.1 j.1 i)
    · apply Submodule.subset_span
      have hmem : t.edge ∈ Finset.univ.filter
          fun e => (N.ends e).1 = N.snk i ∨ (N.ends e).2 = N.snk i := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        unfold receiver at hrt
        split_ifs at hrt
        · exact Or.inr hrt
        · exact Or.inl hrt
      rw [he₀, Finset.mem_singleton] at hmem
      simp only [T, Finset.mem_coe, List.mem_toFinset, List.mem_map, List.mem_filter,
        decide_eq_true_eq]
      exact ⟨t, ⟨ht, hmem⟩, rfl⟩
  have hT : T.card ≤ n := by
    calc T.card ≤ ((C.filter fun t => decide (t.edge = e₀)).map (·.codingVector)).length :=
          List.toFinset_card_le _
      _ = N.load C e₀ := by simp [load, List.countP_eq_length_filter]
      _ ≤ n := by simpa [hcap] using hload e₀
  have hmem : ∀ a, (Pi.single (i, a) 1 : N.S × Fin k → K) ∈
      Submodule.span K (T : Set (N.S × Fin k → K)) := fun a => hsub (hdec (i, a))
  have hli : LinearIndependent K fun a : Fin k => (Pi.single (i, a) 1 : N.S × Fin k → K) := by
    have := (Pi.basisFun K (N.S × Fin k)).linearIndependent.comp (fun a : Fin k => (i, a))
      fun a b hab => (Prod.ext_iff.mp hab).2
    convert this using 1
    funext a
    simp [Pi.basisFun_apply]
  have hli' : LinearIndependent K fun a : Fin k =>
      (⟨_, hmem a⟩ : Submodule.span K (T : Set (N.S × Fin k → K))) :=
    LinearIndependent.of_comp (Submodule.subtype _) hli
  have h1 := hli'.fintype_card_le_finrank
  have h2 := finrank_span_finset_le_card (R := K) T
  rw [Fintype.card_fin] at h1
  exact h1.trans (h2.trans hT)

theorem linearCodingCapacity_le_one (hleaf : N.HasLeafTerminals) (hcap : ∀ e, N.cap e = 1)
    (i : N.S) : N.linearCodingCapacity K ≤ 1 := by
  unfold linearCodingCapacity
  refine iSup₂_le fun k n => iSup₂_le fun hn h => ?_
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul]
  exact_mod_cast N.le_of_achievesRate hleaf hcap i h

theorem linearCodingCapacity_eq_one (hleaf : N.HasLeafTerminals) (hcap : ∀ e, N.cap e = 1)
    (i : N.S) {n : ℕ} (hn : 0 < n) (h : N.AchievesRate K n n) : N.linearCodingCapacity K = 1 := by
  refine le_antisymm (N.linearCodingCapacity_le_one hleaf hcap i) ?_
  unfold linearCodingCapacity
  refine le_iSup₂_of_le n n (le_iSup₂_of_le hn h ?_)
  rw [ENNReal.div_self (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n)]

end Network

end B0073
