import B0001.Reductions.ConcatMove

namespace B0001.Concat

open B0001.Univ

def la_s1 (k : ℕ) : ℕ := if k = 0 then 0 else 4 + 2 * k

def la_s2 (k : ℕ) : ℕ := if k = 1 then 1 else 5 + 2 * k

theorem la_s1_inj : Function.Injective la_s1 := by
  intro a b h
  unfold la_s1 at h
  split_ifs at h <;> omega

theorem la_s2_inj : Function.Injective la_s2 := by
  intro a b h
  unfold la_s2 at h
  split_ifs at h <;> omega

theorem la_s1_ne {i : ℕ} (h0 : i ≠ 0) (h : i < 6 ∨ i % 2 = 1) : ∀ k, la_s1 k ≠ i := by
  intro k
  unfold la_s1
  split_ifs <;> omega

theorem la_hsMv_length (d J v₀ : ℕ) : (la_hsMv d J v₀).length = 2 := rfl

def la_seqParts (P₁ P₂ : Prog) (T : ℕ) : List Prog :=
  [la_bpart 5 0 1 T la_s1 P₁, la_move 5 1 2 6 (la_tN T) (la_hsMv 2 3 0),
    la_move 5 2 3 2 (la_tN T) (la_hsMv 5 3 0), la_bpart 5 3 4 T la_s2 P₂, [Instr.halt]]

def la_seqM (P₁ P₂ : Prog) : ℕ := P₁.length + P₂.length + 5

def la_seqQ (P₁ P₂ : Prog) (T : ℕ) : Prog := la_interleave 5 (la_seqM P₁ P₂) (la_seqParts P₁ P₂ T)

theorem la_seq_part0 (P₁ P₂ : Prog) (T : ℕ) :
    ∀ m < (P₁ ++ [Instr.halt]).length, (la_seqQ P₁ P₂ T).getD (5 * m + 0) .halt =
      la_relI 5 0 1 T (P₁ ++ [Instr.halt]).length la_s1 ((P₁ ++ [Instr.halt]).getD m .halt) := by
  intro m hm
  have hl : (la_bpart 5 0 1 T la_s1 P₁).length = (P₁ ++ [Instr.halt]).length := by
    simp [la_bpart]
  exact (la_part (B := 5) (M := la_seqM P₁ P₂) (parts := la_seqParts P₁ P₂ T) (j := 0)
    (s := la_bpart 5 0 1 T la_s1 P₁) (by norm_num) rfl (by rw [hl]; simp [la_seqM]; omega) m
    (by rw [hl]; exact hm)).trans (la_bpart_getD _ _ _ _ _ _ hm)

theorem la_seq_part1 (P₁ P₂ : Prog) (T : ℕ) :
    ∀ m < 5, (la_seqQ P₁ P₂ T).getD (5 * m + 1) .halt =
      la_gat 5 1 2 6 (la_tN T) (la_hsMv 2 3 0) m := by
  intro m hm
  have hl : (la_move 5 1 2 6 (la_tN T) (la_hsMv 2 3 0)).length = 5 := by rfl
  exact (la_part (B := 5) (M := la_seqM P₁ P₂) (parts := la_seqParts P₁ P₂ T) (j := 1)
    (s := la_move 5 1 2 6 (la_tN T) (la_hsMv 2 3 0)) (by norm_num) rfl
    (by rw [hl]; unfold la_seqM; omega) m (by rw [hl]; exact hm)).trans
    (la_move_getD _ _ _ _ _ _ (by rw [la_hsMv_length]; exact hm))

theorem la_seq_part2 (P₁ P₂ : Prog) (T : ℕ) :
    ∀ m < 5, (la_seqQ P₁ P₂ T).getD (5 * m + 2) .halt =
      la_gat 5 2 3 2 (la_tN T) (la_hsMv 5 3 0) m := by
  intro m hm
  have hl : (la_move 5 2 3 2 (la_tN T) (la_hsMv 5 3 0)).length = 5 := by rfl
  exact (la_part (B := 5) (M := la_seqM P₁ P₂) (parts := la_seqParts P₁ P₂ T) (j := 2)
    (s := la_move 5 2 3 2 (la_tN T) (la_hsMv 5 3 0)) (by norm_num) rfl
    (by rw [hl]; unfold la_seqM; omega) m (by rw [hl]; exact hm)).trans
    (la_move_getD _ _ _ _ _ _ (by rw [la_hsMv_length]; exact hm))

theorem la_seq_part3 (P₁ P₂ : Prog) (T : ℕ) :
    ∀ m < (P₂ ++ [Instr.halt]).length, (la_seqQ P₁ P₂ T).getD (5 * m + 3) .halt =
      la_relI 5 3 4 T (P₂ ++ [Instr.halt]).length la_s2 ((P₂ ++ [Instr.halt]).getD m .halt) := by
  intro m hm
  have hl : (la_bpart 5 3 4 T la_s2 P₂).length = (P₂ ++ [Instr.halt]).length := by
    simp [la_bpart]
  exact (la_part (B := 5) (M := la_seqM P₁ P₂) (parts := la_seqParts P₁ P₂ T) (j := 3)
    (s := la_bpart 5 3 4 T la_s2 P₂) (by norm_num) rfl (by rw [hl]; simp [la_seqM]; omega) m
    (by rw [hl]; exact hm)).trans (la_bpart_getD _ _ _ _ _ _ hm)

theorem la_seq_part4 (P₁ P₂ : Prog) (T : ℕ) : (la_seqQ P₁ P₂ T).getD 4 .halt = .halt := by
  have h := la_interleave_getD 5 (la_seqM P₁ P₂) (la_seqParts P₁ P₂ T) (j := 4) (m := 0)
    (by norm_num) (by unfold la_seqM; omega)
  exact h

theorem la_seq_run {P₁ P₂ : Prog} {T : ℕ} (hT : 2 ≤ T) (h1 : la_PushLt T P₁)
    (h2 : la_PushLt T P₂) {e : List ℕ} (he : ∀ a ∈ e, a < T) {f₁ f₂ : ℕ} {o₂ : List ℕ}
    (hf₁ : (runFor P₁ e f₁).pc = none)
    (hf₂ : HaltsWithin P₂ (((runFor P₁ e f₁).stk 1).map la_norm) f₂ o₂) :
    HaltsWithin (la_seqQ P₁ P₂ T) e (f₁ + 6 * ((runFor P₁ e f₁).stk 1).length + f₂ + 3) o₂ := by
  have hS0 : ∀ k, (init e).stk (la_s1 k) = (init e).stk k := by
    intro k
    by_cases hk : k = 0
    · aesop
    · simp only [init, la_s1, if_neg hk]
      rw [if_neg (by omega)]
  obtain ⟨t₁, ht₁, hA1, hA2, hA3, hA4⟩ := la_block la_s1_inj (by simp) (la_seq_part0 P₁ P₂ T)
    (la_pushLt_app h1) he (f := f₁) (by rw [la_runFor_app]; exact hf₁) hS0
  rw [la_runFor_app] at hA2 hA4
  obtain ⟨C₁, hC₁⟩ : ∃ C, (step (la_seqQ P₁ P₂ T))^[t₁] ⟨some 0, (init e).stk⟩ = C := ⟨_, rfl⟩
  rw [hC₁] at hA1 hA2 hA3
  have hC₁6 : C₁.stk 6 = (runFor P₁ e f₁).stk 1 := hA2 1
  obtain ⟨S₂, hB1, hB2, hB3⟩ := la_mv (la_seq_part1 P₁ P₂ T) (by norm_num) (by norm_num)
    (by norm_num) hC₁6 (hA4 1)
  have hS₂2 : S₂ 2 = (((runFor P₁ e f₁).stk 1).map fun a => 0 + la_norm a).reverse := by
    rw [hB2, hA3 2 (la_s1_ne (by norm_num) (by norm_num))]
    simp [init]
  have hl₂ : ∀ a ∈ (((runFor P₁ e f₁).stk 1).map fun a => 0 + la_norm a).reverse, a < T := by
    intro a ha
    simp only [List.mem_reverse, List.mem_map] at ha
    obtain ⟨b, -, rfl⟩ := ha
    have := la_norm_lt b
    omega
  obtain ⟨S₃, hD1, hD2, hD3⟩ := la_mv (la_seq_part2 P₁ P₂ T) (by norm_num) (by norm_num)
    (by norm_num) hS₂2 hl₂
  have hS₃5 : S₃ 5 = ((runFor P₁ e f₁).stk 1).map la_norm := by
    rw [hD2, hB3 5 (by norm_num) (by norm_num) (by norm_num),
      hA3 5 (la_s1_ne (by norm_num) (by norm_num))]
    simp [init, List.map_reverse, Function.comp_def, la_norm_norm]
  have hS3 : ∀ k, S₃ (la_s2 k) = (init (((runFor P₁ e f₁).stk 1).map la_norm)).stk k := by
    intro k
    by_cases hk0 : k = 0
    · rw [hk0]
      exact hS₃5
    · by_cases hk1 : k = 1
      · rw [hk1]
        show S₃ 1 = []
        rw [hD3 1 (by norm_num) (by norm_num) (by norm_num),
          hB3 1 (by norm_num) (by norm_num) (by norm_num),
          hA3 1 (la_s1_ne (by norm_num) (by norm_num))]
        rfl
      · have e1 : la_s2 k = 5 + 2 * k := by simp [la_s2, hk1]
        rw [e1, hD3 _ (by omega) (by omega) (by omega), hB3 _ (by omega) (by omega) (by omega),
          hA3 _ (la_s1_ne (by omega) (by omega))]
        simp only [init]
        rw [if_neg (by omega), if_neg hk0]
  have he₂ : ∀ a ∈ ((runFor P₁ e f₁).stk 1).map la_norm, a < T := by
    intro a ha
    simp only [List.mem_map] at ha
    obtain ⟨b, -, rfl⟩ := ha
    have := la_norm_lt b
    omega
  obtain ⟨t₂, ht₂, hE1, hE2, -, -⟩ := la_block la_s2_inj (by simp) (la_seq_part3 P₁ P₂ T)
    (la_pushLt_app h2) he₂ (f := f₂) (by rw [la_runFor_app]; exact hf₂.1) hS3
  rw [la_runFor_app] at hE2
  obtain ⟨C₄, hC₄⟩ : ∃ C, (step (la_seqQ P₁ P₂ T))^[t₂] ⟨some 3, S₃⟩ = C := ⟨_, rfl⟩
  rw [hC₄] at hE1 hE2
  have hout : C₄.stk 1 = o₂ := (hE2 1).trans hf₂.2
  have r0 : (step (la_seqQ P₁ P₂ T))^[t₁] (init e) = ⟨some 1, C₁.stk⟩ :=
    (show (step (la_seqQ P₁ P₂ T))^[t₁] ⟨some 0, (init e).stk⟩ = C₁ from hC₁).trans
      (la_cfg_eta hA1)
  have e4 : (step (la_seqQ P₁ P₂ T))^[1] ⟨some 4, C₄.stk⟩ = ⟨none, C₄.stk⟩ :=
    la_step_halt (la_seq_part4 P₁ P₂ T)
  have r4 := iterate_trans (iterate_trans (iterate_trans (iterate_trans r0 hB1) hD1)
    (hC₄.trans (la_cfg_eta hE1))) e4
  obtain ⟨N, hN, hr⟩ : ∃ N, N ≤ f₁ + 6 * ((runFor P₁ e f₁).stk 1).length + f₂ + 3 ∧
      (step (la_seqQ P₁ P₂ T))^[N] (init e) = ⟨none, C₄.stk⟩ :=
    ⟨_, by simp only [List.length_reverse, List.length_map]; omega, r4⟩
  have hh : (runFor (la_seqQ P₁ P₂ T) e N).pc = none := by
    show ((step (la_seqQ P₁ P₂ T))^[N] (init e)).pc = none
    rw [hr]
  have hfin : runFor (la_seqQ P₁ P₂ T) e (f₁ + 6 * ((runFor P₁ e f₁).stk 1).length + f₂ + 3) =
      ⟨none, C₄.stk⟩ := by
    rw [runFor_halted _ e hh _ hN]
    exact hr
  exact ⟨congrArg Cfg.pc hfin, (congrArg (fun c => c.stk 1) hfin).trans hout⟩

end B0001.Concat
