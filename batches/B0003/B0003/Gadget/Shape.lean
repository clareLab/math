import B0003.Gadget.Lift

namespace B0003

open Statements

theorem exact3_append {N : ℕ} {G G' : CNF} (h : Exact3 N G) (h' : Exact3 N G') :
    Exact3 N (G ++ G') := fun c hc => (List.mem_append.1 hc).elim (h c) (h' c)

theorem exact3_flatMap {α : Type} {N : ℕ} {l : List α} {f : α → CNF}
    (h : ∀ a ∈ l, Exact3 N (f a)) : Exact3 N (l.flatMap f) := fun c hc => by
  obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc; exact h a ha c hc

theorem exact3_majC {N z u v w : ℕ} {bu bv bw : Bool}
    (h : u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ u ≠ z ∧ v ≠ z ∧ w ≠ z ∧ u < N ∧ v < N ∧ w < N ∧ z < N) :
    Exact3 N (majC z (u, bu) (v, bv) (w, bw)) := by
  simp [Exact3, majC, neg, or_imp, forall_and]; omega

theorem exact3_xorC {N a b t : ℕ} (h : a ≠ b ∧ a ≠ t ∧ b ≠ t ∧ a < N ∧ b < N ∧ t < N) :
    Exact3 N (xorC a b t) := by
  simp [Exact3, xorC, or_imp, forall_and]; omega

theorem exact3_eqC {N u v w : ℕ} (h : u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ u < N ∧ v < N ∧ w < N) :
    Exact3 N (eqC u v w) := by
  simp [Exact3, eqC, or_imp, forall_and]; omega

theorem exact3_sideC (n : ℕ) (F : CNF) (s : Fin n → Bool) (o t N : ℕ) (hn : 1 ≤ n)
    (hF : Exact3 n F) (ht : o + side n F.length ≤ t) (htN : t < N) :
    Exact3 N (sideC n F s o t) := by
  have hs := side_def (n := n) F.length
  refine exact3_append (exact3_append (exact3_flatMap fun j hj => ?_)
    (exact3_flatMap fun i hi => ?_)) (exact3_flatMap fun i hi => ?_) <;> rw [List.mem_range] at *
  · obtain ⟨⟨v₀, b₀⟩, ⟨v₁, b₁⟩, ⟨v₂, b₂⟩, hc, h01, h02, h12, h0, h1, h2⟩ :=
      exact3_mem hF (getD_mem [] hj)
    simp only at h01 h02 h12 h0 h1 h2
    rw [hc]
    refine exact3_append (exact3_majC (by omega)) ?_
    simp [Exact3, or_imp, forall_and]; omega
  · simp only [termC]; split <;> exact exact3_eqC (by omega)
  · simp only [stepC, accIdx]
    split_ifs <;> exact exact3_append (exact3_append (exact3_majC (by omega))
      (exact3_majC (by omega))) (exact3_majC (by omega))

theorem exact3_gadget {n : ℕ} (F : CNF) (p q : Fin n → Bool) (hn : 1 ≤ n) (hF : Exact3 n F) :
    Exact3 (gadgetSize n F.length) (gadget n F p q) := by
  have hs := side_def (n := n) F.length
  have hg : gadgetSize n F.length = 2 * side n F.length + 1 := rfl
  have hacc := accIdx_lt (n := n) (m := F.length) (i := n - 1) (by omega)
  have hoff := accIdx_offset (n := n) (side n F.length) F.length (n - 1)
  refine exact3_append (exact3_append (exact3_append (exact3_append (exact3_append
    (exact3_sideC n F q 0 _ _ hn hF (by omega) (by omega))
    (exact3_sideC n F p _ _ _ hn hF (by omega) (by omega))) (exact3_xorC (by omega)))
    (exact3_flatMap fun i hi => exact3_xorC (by simp at hi; omega))) (exact3_eqC (by omega)))
    (exact3_eqC (by omega))

theorem sum_map_const {α : Type} {l : List α} {f : α → ℕ} {c : ℕ} (h : ∀ a ∈ l, f a = c) :
    (l.map f).sum = l.length * c := by
  rw [List.map_congr_left h]; simp

theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (c : ℕ)
    (h : ∀ a ∈ l, (f a).length = c) : (l.flatMap f).length = l.length * c := by
  rw [List.length_flatMap]; exact sum_map_const h

theorem gadget_length {n : ℕ} (F : CNF) (p q : Fin n → Bool) (hn : 1 ≤ n) (hF : Exact3 n F) :
    (gadget n F p q).length = 48 * n + 16 * F.length - 24 := by
  have hside (s : Fin n → Bool) (o t : ℕ) :
      (sideC n F s o t).length = F.length * 8 + n * 4 + (n - 1) * 18 := by
    simp only [sideC, List.length_append]
    rw [length_flatMap_const _ _ 8 fun j hj => ?_, length_flatMap_const _ _ 4 fun _ _ => rfl,
      length_flatMap_const _ _ 18 fun _ _ => rfl]
    · simp
    · obtain ⟨l₀, l₁, l₂, hc, -⟩ := exact3_mem hF (getD_mem [] (List.mem_range.1 hj))
      rw [hc]; rfl
  simp only [gadget, List.length_append, hside]
  rw [length_flatMap_const _ _ 4 fun _ _ => rfl]
  simp only [List.length_range, xorC, eqC, List.length_cons, List.length_nil]
  omega

end B0003
