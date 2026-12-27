module

public import B0143.BravermanHe.Check

@[expose] public section

namespace B0143.BravermanHe

open B0073 B0073.BravermanHe

theorem relationCheck_block0 : (List.range' 0 14).all relationCheck = true := by decide +kernel
theorem relationCheck_block1 : (List.range' 14 14).all relationCheck = true := by decide +kernel
theorem relationCheck_block2 : (List.range' 28 14).all relationCheck = true := by decide +kernel
theorem relationCheck_block3 : (List.range' 42 14).all relationCheck = true := by decide +kernel
theorem relationCheck_block4 : (List.range' 56 14).all relationCheck = true := by decide +kernel
theorem relationCheck_block5 : (List.range' 70 14).all relationCheck = true := by decide +kernel
theorem relationCheck_block6 : (List.range' 84 14).all relationCheck = true := by decide +kernel
theorem relationCheck_block7 : (List.range' 98 14).all relationCheck = true := by decide +kernel
theorem relationCheck_block8 : (List.range' 112 14).all relationCheck = true := by decide +kernel
theorem relationCheck_block9 : (List.range' 126 14).all relationCheck = true := by decide +kernel
theorem relationCheck_block10 : (List.range' 140 14).all relationCheck = true := by
  decide +kernel
theorem relationCheck_block11 : (List.range' 154 14).all relationCheck = true := by
  decide +kernel
theorem relationCheck_block12 : (List.range' 168 14).all relationCheck = true := by
  decide +kernel

theorem relationCheck_all (v : ℕ) (hv : v < 182) : relationCheck v = true := by
  have hall : ∀ k < 13, (List.range' (14 * k) 14).all relationCheck = true := by
    intro k hk
    interval_cases k
    exacts [relationCheck_block0, relationCheck_block1, relationCheck_block2,
      relationCheck_block3, relationCheck_block4, relationCheck_block5, relationCheck_block6,
      relationCheck_block7, relationCheck_block8, relationCheck_block9, relationCheck_block10,
      relationCheck_block11, relationCheck_block12]
  have h := hall (v / 14) (by omega)
  rw [List.all_eq_true] at h
  exact h v (List.mem_range'_1.2 ⟨by omega, by omega⟩)

theorem orthogonalityCheck_range : (List.range 182).all orthogonalityCheck = true := by
  decide +kernel

theorem unitCheck_range : (List.range 166).all unitCheck = true := by
  decide +kernel

theorem localEdgeCheck_range : (List.range 182).all localEdgeCheck = true := by
  decide +kernel

theorem incidenceCheck_range : (List.range 910).all incidenceCheck = true := by
  decide +kernel

theorem all_range_apply {f : ℕ → Bool} {m : ℕ} (h : (List.range m).all f = true) {x : ℕ}
    (hx : x < m) : f x = true :=
  List.all_eq_true.1 h x (List.mem_range.2 hx)

theorem length_sessionIncidences : sessionIncidences.length = 166 := by
  decide +kernel

theorem nodup_sessionIncidences : sessionIncidences.Nodup := by
  decide +kernel

theorem lt_of_mem_sessionIncidences : ∀ q ∈ sessionIncidences, q < 910 := by
  decide +kernel

theorem card_certificate_sessions : Fintype.card certificateNetwork.S = 166 := by
  decide +kernel

theorem card_certificate_edges : Fintype.card certificateNetwork.E = 744 := by
  decide +kernel

end B0143.BravermanHe
