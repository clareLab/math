import B0003.Padding.Clip
import B0003.HalfRadius

namespace B0003

open Statements

theorem holds_congr {a a' : ℕ → Bool} {G : CNF} (h : ∀ c ∈ G, ∀ l ∈ c, a l.1 = a' l.1) :
    holds a G = holds a' G := by
  apply Bool.eq_iff_iff.mpr
  simp only [holds, List.all_eq_true, List.any_eq_true, litVal]
  constructor
  · intro H c hc
    obtain ⟨l, hl, hv⟩ := H c hc
    exact ⟨l, hl, by rw [← h c hc l hl]; exact hv⟩
  · intro H c hc
    obtain ⟨l, hl, hv⟩ := H c hc
    exact ⟨l, hl, by rw [h c hc l hl]; exact hv⟩

theorem exact3_mono {N N' : ℕ} {G : CNF} (h : Exact3 N G) (hle : N ≤ N') : Exact3 N' G := by
  intro c hc
  obtain ⟨h1, h2, h3⟩ := h c hc
  exact ⟨h1, h2, fun l hl => lt_of_lt_of_le (h3 l hl) hle⟩

theorem ext_liftPad {n : ℕ} (F : CNF) (p q x : Fin n → Bool) (M k : ℕ) (hk : k < M) :
    ext (liftPad n F p q x M) k =
      liftN n F p q x (if k < gadgetSize n F.length then k else 2 * side n F.length) := by
  rw [ext_of_lt _ hk]
  rfl

theorem paddedGadget : PaddedGadget := by
  intro n F p q M hn hF hM
  have hs := side_def (n := n) F.length
  have hg : gadgetSize n F.length = 2 * side n F.length + 1 := rfl
  obtain ⟨-, -, hex, -, hsound, hcomp, hproj, -⟩ := crossGadget n F p q hn hF
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply exact3_append (exact3_mono hex hM)
    apply exact3_flatMap
    intro u hu
    rw [List.mem_range] at hu
    exact exact3_eqC (by omega)
  · intro x hx
    show holds (ext (liftPad n F p q x M)) (padded n F p q M) = true
    simp only [padded, holds_append, Bool.and_eq_true]
    constructor
    · rw [holds_congr (a' := ext (lift n F p q x))]
      · exact hsound x hx
      · intro c hc l hl
        have hlN := (hex c hc).2.2 l hl
        rw [ext_liftPad F p q x M l.1 (by omega), ext_lift, if_pos hlN]
    · rw [holds_flatMap, List.all_eq_true]
      intro u hu
      rw [List.mem_range] at hu
      rw [holds_eqC, beq_iff_eq, ext_liftPad F p q x M (2 * side n F.length) (by omega),
        ext_liftPad F p q x M (gadgetSize n F.length + u) (by omega),
        if_pos (show 2 * side n F.length < gadgetSize n F.length by omega),
        if_neg (show ¬(gadgetSize n F.length + u < gadgetSize n F.length) by omega)]
  · intro z hz
    have hz' : holds (ext z) (padded n F p q M) = true := hz
    simp only [padded, holds_append, Bool.and_eq_true, holds_flatMap, List.all_eq_true,
      List.mem_range, holds_eqC, beq_iff_eq] at hz'
    obtain ⟨hzg, hzc⟩ := hz'
    let z' : Fin (gadgetSize n F.length) → Bool := fun j => z ⟨j.val, lt_of_lt_of_le j.isLt hM⟩
    have hext' : ∀ k < gadgetSize n F.length, ext z' k = ext z k := by
      intro k hk
      rw [ext_of_lt _ hk, ext_of_lt _ (lt_of_lt_of_le hk hM)]
    have hz'g : Solution (gadgetSize n F.length) (gadget n F p q) z' := by
      show holds (ext z') (gadget n F p q) = true
      rw [holds_congr (a' := ext z)]
      · exact hzg
      · intro c hc l hl
        exact hext' l.1 ((hex c hc).2.2 l hl)
    obtain ⟨x, hx, hzx⟩ := hcomp z' hz'g
    refine ⟨x, hx, ?_⟩
    funext j
    by_cases hj : j.val < gadgetSize n F.length
    · have e1 := congrFun hzx ⟨j.val, hj⟩
      show z j =
        liftN n F p q x (if j.val < gadgetSize n F.length then j.val else 2 * side n F.length)
      rw [if_pos hj]
      exact e1
    · have hu := hzc (j.val - gadgetSize n F.length) (by omega)
      rw [show gadgetSize n F.length + (j.val - gadgetSize n F.length) = j.val by omega] at hu
      have e1 := congrFun hzx ⟨2 * side n F.length, by omega⟩
      show z j =
        liftN n F p q x (if j.val < gadgetSize n F.length then j.val else 2 * side n F.length)
      rw [if_neg hj, ← ext_val z j, ← hu, ext_of_lt z (i := 2 * side n F.length) (by omega)]
      exact e1
  · intro x y hxy
    funext i
    have hi := i.isLt
    rw [← hproj x i, ← hproj y i, ext_lift, ext_lift]
    have h1 := congrFun hxy ⟨1 + i.val, by omega⟩
    have h0 := congrFun hxy ⟨0, by omega⟩
    simp only [liftPad, if_pos (show 1 + i.val < gadgetSize n F.length by omega),
      if_pos (show 0 < gadgetSize n F.length by omega)] at h1 h0
    rw [h1, h0]

theorem paddedDecoderThm : PaddedDecoder := by
  intro n F M hF hM hNM
  have hs := side_def (n := n) F.length
  have hg : gadgetSize n F.length = 2 * side n F.length + 1 := rfl
  have hD : 1 ≤ 2 * gadgetSize n F.length - 1 := by omega
  have hdec : paddedDecoder n F M = decodeWith n M (2 * gadgetSize n F.length - 1) (side n F.length)
      F (fun p q => padded n F p q M) (clipCompress (gadgetSize n F.length) M) := rfl
  refine ⟨fun O => ?_, fun O => ?_, fun O y hy => ?_, fun O x hx hlog => ?_⟩
  · rw [hdec]
    have h := (decodeWith_spec n M _ (side n F.length) F (fun p q => padded n F p q M)
      (clipCompress (gadgetSize n F.length) M) hD O).1
    calc _ ≤ n * (256 * (2 * gadgetSize n F.length - 1) ^ 4) := h
      _ = 256 * n * (2 * gadgetSize n F.length - 1) ^ 4 := by ring
  · rw [hdec]
    exact (decodeWith_spec n M _ (side n F.length) F (fun p q => padded n F p q M)
      (clipCompress (gadgetSize n F.length) M) hD O).2.1
  · rw [hdec] at hy
    exact (decodeWith_spec n M _ (side n F.length) F (fun p q => padded n F p q M)
      (clipCompress (gadgetSize n F.length) M) hD O).2.2.1 y hy
  · by_cases hn : n = 0
    · subst hn
      have hx0 : x = fun _ => false := funext (fun i => i.elim0)
      subst hx0
      have hs0 : holds (ext (fun _ : Fin 0 => false)) F = true := hx.1
      simp [paddedDecoder, decodeWith, rounds, run_bind, Prog.run, hs0]
    · have hn1 : 1 ≤ n := by omega
      rw [hdec] at hlog ⊢
      apply (decodeWith_spec n M _ (side n F.length) F (fun p q => padded n F p q M)
        (clipCompress (gadgetSize n F.length) M) hD O).2.2.2 x HalfRadiusAnswer
        (fun p q j => liftN n F p q x
          (if j.val < gadgetSize n F.length - 1 then j.val else gadgetSize n F.length - 1)) hx
      · intro p q j hj
        show liftN n F p q x _ = (dot p x ^^ liftN n F (fun _ => false) q x _)
        by_cases hjl : j.val < gadgetSize n F.length - 1
        · rw [if_pos hjl]
          have hjL : j.val < side n F.length := by omega
          rw [liftN_left F p q x hjL, liftN_left F _ q x hjL, dot_zero_left]
          cases sideVal n F q x j.val <;> cases dot p x <;> rfl
        · rw [if_neg hjl, show gadgetSize n F.length - 1 = 2 * side n F.length by omega,
            liftN_link, liftN_link, dot_zero_left]
          cases dot p x <;> cases dot q x <;> rfl
      · intro p q j hj
        show liftN n F p q x _ = (dot q x ^^ liftN n F p (fun _ => false) x _)
        have hjl : j.val < gadgetSize n F.length - 1 := by omega
        rw [if_pos hjl]
        obtain ⟨k, hk⟩ : ∃ k, j.val = side n F.length + k := ⟨j.val - side n F.length, by omega⟩
        rw [hk, liftN_right F p q x (k := k) (by omega), liftN_right F p _ x (k := k) (by omega),
          dot_zero_left]
        cases sideVal n F p x k <;> cases dot q x <;> rfl
      · intro p q y hy
        obtain ⟨hex, hsound, hcomp, -⟩ := paddedGadget n F p q M hn1 hF hNM
        have huniq : UniqueSolution M (padded n F p q M) (liftPad n F p q x M) := by
          refine ⟨hsound x hx.1, fun z hz => ?_⟩
          obtain ⟨x', hx', rfl⟩ := hcomp z hz
          rw [hx.2 x' hx']
        have hdist := hy _ hex hM huniq
        have hsur := clipSurplus (gadgetSize n F.length) M y (liftPad n F p q x M)
          (by omega) hM hNM (fun u hu => by
            rw [ext_liftPad F p q x M (gadgetSize n F.length + u) (by omega),
              ext_liftPad F p q x M (gadgetSize n F.length - 1) (by omega),
              if_neg (show ¬(gadgetSize n F.length + u < gadgetSize n F.length) by omega),
              if_pos (show gadgetSize n F.length - 1 < gadgetSize n F.length by omega),
              show gadgetSize n F.length - 1 = 2 * side n F.length by omega]) hdist
        have heq : ∀ j : Fin (2 * gadgetSize n F.length - 1),
            ext (liftPad n F p q x M)
              (if j.val < gadgetSize n F.length - 1 then j.val else gadgetSize n F.length - 1) =
            liftN n F p q x
              (if j.val < gadgetSize n F.length - 1 then j.val else gadgetSize n F.length - 1) := by
          intro j
          rw [ext_liftPad F p q x M
            (if j.val < gadgetSize n F.length - 1 then j.val else gadgetSize n F.length - 1)
            (by split_ifs <;> omega)]
          congr 1
          split_ifs <;> omega
        simp only [heq] at hsur
        exact hsur
      · exact hlog

end B0003
