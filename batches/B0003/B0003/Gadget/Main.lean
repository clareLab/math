import B0003.Gadget.Shape

namespace B0003

open Statements

variable {n : ℕ} (F : CNF) (p q x : Fin n → Bool)

theorem liftN_left {k : ℕ} (h : k < side n F.length) :
    liftN n F p q x k = (sideVal n F q x k ^^ dot p x) := by simp [liftN, h]

theorem liftN_right {k : ℕ} (h : k < side n F.length) :
    liftN n F p q x (side n F.length + k) = (sideVal n F p x k ^^ dot q x) := by
  simp only [liftN]; split_ifs <;> first | omega | simp

theorem liftN_link : liftN n F p q x (2 * side n F.length) = (dot p x ^^ dot q x) := by
  simp only [liftN]; split_ifs <;> first | omega | rfl

theorem ext_lift : ext (lift n F p q x) = liftN n F p q x := by
  funext k
  have hg : gadgetSize n F.length = 2 * side n F.length + 1 := rfl
  by_cases h : k < gadgetSize n F.length
  · rw [ext_of_lt _ h]; rfl
  · rw [ext, dif_neg h]; simp only [liftN]; split_ifs <;> first | omega | rfl

theorem gadget_sound (hn : 1 ≤ n) (hF : Exact3 n F) (hx : holds (ext x) F = true) :
    holds (liftN n F p q x) (gadget n F p q) = true := by
  have hs := side_def (n := n) F.length
  have hacc := accIdx_lt (n := n) (m := F.length) (i := n - 1) (by omega)
  have l0 : liftN n F p q x 0 = dot p x := by
    rw [liftN_left F p q x (by omega), sideVal_zero, Bool.false_xor]
  have lL : liftN n F p q x (side n F.length) = dot q x := by
    simpa [sideVal_zero] using liftN_right F p q x (k := 0) (by omega)
  have lacc : liftN n F p q x (accIdx 0 n F.length (n - 1)) = (dot q x ^^ dot p x) := by
    rw [liftN_left F p q x hacc, sideVal_acc F q x (by omega), show n - 1 + 1 = n by omega]; rfl
  have racc :
      liftN n F p q x (accIdx (side n F.length) n F.length (n - 1)) = (dot p x ^^ dot q x) := by
    rw [accIdx_offset, liftN_right F p q x hacc, sideVal_acc F p x (by omega),
      show n - 1 + 1 = n by omega]; rfl
  simp only [gadget, holds_append, holds_flatMap, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, holds_xorC, holds_eqC, beq_iff_eq, and_assoc]
  refine ⟨side_sound n F q x 0 _ (dot p x) _ hF hx fun k hk => by
      rw [Nat.zero_add, liftN_left F p q x hk],
    side_sound n F p x _ _ (dot q x) _ hF hx fun k hk => liftN_right F p q x hk,
    by rw [liftN_link, l0, lL], fun i hi => ?_, by rw [lacc, liftN_link, Bool.xor_comm],
    by rw [racc, liftN_link]⟩
  rw [liftN_link, liftN_left F p q x (by omega), Nat.add_assoc, liftN_right F p q x (by omega),
    sideVal_input F q x hi, sideVal_input F p x hi]
  cases ext x i <;> cases dot p x <;> cases dot q x <;> rfl

theorem gadget_complete (hn : 1 ≤ n) (hF : Exact3 n F) (a : ℕ → Bool)
    (hxa : ∀ i : Fin n, x i = (a (1 + i.val) ^^ a 0)) (h : holds a (gadget n F p q) = true) :
    holds (ext x) F = true ∧ ∀ k < gadgetSize n F.length, a k = liftN n F p q x k := by
  have hs := side_def (n := n) F.length
  have hg : gadgetSize n F.length = 2 * side n F.length + 1 := rfl
  simp only [gadget, holds_append, holds_flatMap, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, holds_xorC, holds_eqC, beq_iff_eq, and_assoc] at h
  obtain ⟨hl, hr, ht0, hti, heL, heR⟩ := h
  obtain ⟨hFx, hlv⟩ := side_complete n F q 0 _ a hF x (by simpa using hxa) hl
  obtain ⟨-, hrv⟩ := side_complete n F p (side n F.length) _ a hF x (fun i => by
    have e := hti i.val i.isLt
    rw [hxa i]; rw [ht0] at e; revert e
    cases a 0 <;> cases a (side n F.length) <;> cases a (1 + i.val) <;>
      cases a (side n F.length + 1 + i.val) <;> decide) hr
  have hacc := accIdx_lt (n := n) (m := F.length) (i := n - 1) (by omega)
  have aL : a (side n F.length) = dot q x := by
    have e1 := hlv _ hacc
    rw [Nat.zero_add, sideVal_acc F q x (by omega), show n - 1 + 1 = n by omega, heL, ht0,
      show pre q x n = dot q x from rfl] at e1
    revert e1; cases a 0 <;> cases a (side n F.length) <;> cases dot q x <;> decide
  have a0 : a 0 = dot p x := by
    have e1 := hrv _ hacc
    rw [← accIdx_offset, sideVal_acc F p x (by omega), show n - 1 + 1 = n by omega, heR, ht0,
      show pre p x n = dot p x from rfl] at e1
    revert e1; cases a 0 <;> cases a (side n F.length) <;> cases dot p x <;> decide
  refine ⟨hFx, fun k hk => ?_⟩
  by_cases h1 : k < side n F.length
  · rw [liftN_left F p q x h1, ← a0]; simpa using hlv k h1
  by_cases h2 : k < 2 * side n F.length
  · obtain ⟨j, rfl⟩ : ∃ j, k = side n F.length + j := ⟨k - side n F.length, by omega⟩
    rw [hrv j (by omega), aL, liftN_right F p q x (by omega)]
  · obtain rfl : k = 2 * side n F.length := by omega
    rw [ht0, a0, aL, liftN_link]

theorem crossGadget : CrossGadget := by
  intro n F p q hn hF
  have hs := side_def (n := n) F.length
  have hg : gadgetSize n F.length = 2 * side n F.length + 1 := rfl
  refine ⟨by omega, by omega, exact3_gadget F p q hn hF, gadget_length F p q hn hF,
    fun x hx => ?_, fun z hz => ?_, fun x i => ?_, fun x j hj => ?_, fun x j h1 h2 => ?_,
    fun x j hj => ?_⟩
  · show holds (ext (lift n F p q x)) (gadget n F p q) = true
    rw [ext_lift]; exact gadget_sound F p q x hn hF hx
  · obtain ⟨h1, h2⟩ := gadget_complete F p q (fun i => ext z (1 + i.val) ^^ ext z 0) hn hF (ext z)
      (fun i => rfl) hz
    exact ⟨_, h1, funext fun j => by rw [← ext_val z j]; exact h2 j j.isLt⟩
  · rw [ext_lift, liftN_left F p q x (by omega), liftN_left F p q x (k := 0) (by omega),
      sideVal_input F q x i.isLt, sideVal_zero, ext_val]
    cases x i <;> cases dot p x <;> rfl
  · simp only [lift]
    rcases hj with hj | hj
    · rw [liftN_left F p q x hj, liftN_left F _ q x hj, dot_zero_left]
      cases sideVal n F q x j.val <;> cases dot p x <;> rfl
    · rw [hj, liftN_link, liftN_link, dot_zero_left]
      cases dot p x <;> cases dot q x <;> rfl
  · simp only [lift]
    obtain ⟨k, hk⟩ : ∃ k, j.val = side n F.length + k := ⟨j.val - side n F.length, by omega⟩
    rw [hk, liftN_right F p q x (by omega), liftN_right F p _ x (by omega), dot_zero_left]
    cases sideVal n F p x k <;> cases dot q x <;> rfl
  · simp only [lift, hj, liftN_link]

end B0003
