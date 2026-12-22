import B0001.Reductions.ConcatSeq

namespace B0001.Concat

open B0001.Univ

theorem la_sum_map_le {α : Type} (l : List α) (f g : α → ℕ) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      grind

theorem la_sum_le_mul {α : Type} (l : List α) (g : α → ℕ) (U : ℕ) (h : ∀ a ∈ l, g a ≤ U) :
    (l.map g).sum ≤ l.length * U := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      grind

theorem la_len_le_sum_succ (l : List ℕ) : l.length ≤ (l.map (· + 1)).sum := by simp

theorem la_sum_affine {α : Type} (l : List α) (f : α → ℕ) (W C : ℕ) :
    (l.map fun a => (f a + 6) * W + C).sum = (l.map f).sum * W + l.length * (6 * W + C) := by
  induction l with
  | nil => simp
  | cons a l ih =>
      grind

theorem la_toWord_append (P₁ P₂ : Prog) : toWord (P₁ ++ P₂) = toWord P₁ ++ toWord P₂ := by
  simp [toWord, List.flatMap_append]

theorem la_toWord_cons (i : Instr) (P : Prog) : toWord (i :: P) = wInstr i ++ toWord P := by rfl

theorem la_toWord_map_len {α : Type} (l : List α) (g : α → Instr) :
    (toWord (l.map g)).length = (l.map fun a => (wInstr (g a)).length).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.map_cons, la_toWord_cons, List.length_append, ih, List.map_cons, List.sum_cons]

theorem la_size_chunk (B m : ℕ) (parts : List Prog) :
    (toWord ((List.range B).map fun j => (parts.getD j []).getD m .halt)).length =
      ∑ j ∈ Finset.range B, (wInstr ((parts.getD j []).getD m .halt)).length := by
  induction B with
  | zero => rfl
  | succ B ih =>
      rw [List.range_succ, List.map_append, la_toWord_append, List.length_append, ih,
        Finset.sum_range_succ]
      simp [toWord]

theorem la_interleave_size_eq (B M : ℕ) (parts : List Prog) :
    (toWord (la_interleave B M parts)).length =
      ∑ m ∈ Finset.range M, ∑ j ∈ Finset.range B,
        (wInstr ((parts.getD j []).getD m .halt)).length := by
  induction M with
  | zero => rfl
  | succ M ih =>
      rw [la_interleave_succ, la_toWord_append, List.length_append, ih, la_size_chunk,
        Finset.sum_range_succ]

theorem la_getD_size (s : Prog) (M : ℕ) :
    ∑ m ∈ Finset.range M, (wInstr (s.getD m .halt)).length ≤ (toWord s).length + M := by
  induction s generalizing M with
  | nil =>
      aesop
  | cons i s ih =>
      cases M with
      | zero => simp
      | succ M =>
          rw [Finset.sum_range_succ']
          simp only [List.getD_cons_succ, List.getD_cons_zero]
          have := ih M
          rw [la_toWord_cons, List.length_append]
          omega

theorem la_interleave_size (B M : ℕ) (parts : List Prog) :
    (toWord (la_interleave B M parts)).length ≤
      ∑ j ∈ Finset.range B, (toWord (parts.getD j [])).length + B * M := by
  rw [la_interleave_size_eq, Finset.sum_comm]
  calc ∑ j ∈ Finset.range B, ∑ m ∈ Finset.range M,
        (wInstr ((parts.getD j []).getD m .halt)).length
      ≤ ∑ j ∈ Finset.range B, ((toWord (parts.getD j [])).length + M) :=
        Finset.sum_le_sum fun j _ => la_getD_size _ M
    _ = ∑ j ∈ Finset.range B, (toWord (parts.getD j [])).length + B * M := by
        rw [Finset.sum_add_distrib]
        simp

def la_iw : Instr → ℕ
  | .halt => 1
  | .jump m => 1 + m
  | .push k s m => 1 + k + s + m
  | .pop k e tbl => 1 + k + e + (tbl.map (· + 1)).sum

theorem la_iw_pos (i : Instr) : 1 ≤ la_iw i := by
  cases i <;> simp only [la_iw] <;> omega

theorem la_rNum_le : ∀ r : List Bool, (rNum r).1 + (rNum r).2.length ≤ r.length
  | [] => by simp [rNum]
  | false :: r => by simp [rNum]
  | true :: r => by
      have := la_rNum_le r
      simp only [rNum, List.length_cons]
      omega

theorem la_rList_le (r : List Bool) :
    ((rList r).1.map (· + 1)).sum + (rList r).2.length ≤ r.length := by
  induction r using rList.induct with
  | case1 => simp [rList]
  | case2 r => simp [rList]
  | case3 r ih =>
      rw [rList]
      have h := la_rNum_le r
      grind

theorem la_rInstr_le (r : List Bool) (h : r ≠ []) :
    la_iw (rInstr r).1 + (rInstr r).2.length ≤ r.length := by
  have h0 := rNum_lt r h
  have h1 := la_rNum_le r
  have h2 := la_rNum_le (rNum r).2
  have h3 := la_rNum_le (rNum (rNum r).2).2
  have h4 := la_rNum_le (rNum (rNum (rNum r).2).2).2
  have h5 := la_rList_le (rNum (rNum (rNum r).2).2).2
  unfold rInstr
  split <;> simp only [la_iw] <;> omega

theorem la_ofWord_iw_le : ∀ (n : ℕ) (c : List Bool), c.length ≤ n →
    ((ofWord c).map la_iw).sum ≤ c.length
  | 0, c, hc => by
      rw [List.eq_nil_of_length_eq_zero (by omega : c.length = 0)]
      simp [ofWord]
  | n + 1, c, hc => by
      rcases c with _ | ⟨b, r⟩
      · simp [ofWord]
      · rw [ofWord_ne _ (List.cons_ne_nil b r)]
        have h1 := la_rInstr_le (b :: r) (List.cons_ne_nil b r)
        have hlt := rInstr_lt (b :: r) (List.cons_ne_nil b r)
        have h2 := la_ofWord_iw_le n (rInstr (b :: r)).2
          (by simp only [List.length_cons] at hc hlt; omega)
        grind

theorem la_ofWord_iw (c : List Bool) : ((ofWord c).map la_iw).sum ≤ c.length :=
  la_ofWord_iw_le c.length c le_rfl

theorem la_len_le_iw (P : Prog) : P.length ≤ (P.map la_iw).sum := by
  induction P with
  | nil => simp
  | cons i P ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have := la_iw_pos i
      omega

theorem la_ofWord_len (c : List Bool) : (ofWord c).length ≤ c.length :=
  (la_len_le_iw _).trans (la_ofWord_iw c)

theorem la_iw_le_sum : ∀ {P : Prog} {i : Instr}, i ∈ P → la_iw i ≤ (P.map la_iw).sum
  | [], _, h => absurd h List.not_mem_nil
  | j :: P, i, h => by
      rcases List.mem_cons.1 h with rfl | h
      · simp
      · have := la_iw_le_sum h
        grind

theorem la_pushLt_ofWord (c : List Bool) {T : ℕ} (hT : c.length < T) :
    la_PushLt T (ofWord c) := by
  intro m k a n h
  have hm : m < (ofWord c).length := by grind
  have hmem : (ofWord c).getD m .halt ∈ ofWord c := by grind
  rw [h] at hmem
  have h1 := la_iw_le_sum hmem
  have h2 := la_ofWord_iw c
  simp only [la_iw] at h1
  omega

theorem la_wNum_len (n : ℕ) : (wNum n).length = n + 1 := by
  simp [wNum]

theorem la_wList_len (ns : List ℕ) : (wList ns).length = (ns.map (· + 2)).sum + 1 := by
  induction ns with
  | nil => simp [wList]
  | cons n ns ih =>
      simp only [wList, List.flatMap_cons, List.length_append, List.length_cons, la_wNum_len,
        List.map_cons, List.sum_cons, List.length_nil] at ih ⊢
      omega

theorem la_relI_size {B j X T len A U : ℕ} {σ : ℕ → ℕ} (hX : X ≤ U)
    (hrl : ∀ m, la_rl B j X len m ≤ U) (h0 : la_rl B j X len 0 ≤ B)
    (hσ : ∀ k, σ k ≤ A * (k + 1)) (ι : Instr) :
    (wInstr (la_relI B j X T len σ ι)).length ≤ (la_iw ι + 6) * (A + U + 2) + T * (B + 2) := by
  cases ι with
  | halt =>
      simp only [la_relI, wInstr, List.length_append, la_wNum_len, la_iw]
      nlinarith
  | jump m =>
      simp only [la_relI, wInstr, List.length_append, la_wNum_len, la_iw]
      grind
  | push k s m =>
      simp only [la_relI, wInstr, List.length_append, la_wNum_len, la_iw]
      grind
  | pop k e tbl =>
      have hw := la_wList_len (la_pad (tbl.map (la_rl B j X len)) T (la_rl B j X len 0))
      have hpad : ((la_pad (tbl.map (la_rl B j X len)) T (la_rl B j X len 0)).map (· + 2)).sum =
          (tbl.map fun n => la_rl B j X len n + 2).sum +
            (T - tbl.length) * (la_rl B j X len 0 + 2) := by
        simp [la_pad, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
          List.map_map, Function.comp_def]
      have hs1 : (tbl.map fun n => la_rl B j X len n + 2).sum ≤ tbl.length * (U + 2) :=
        la_sum_le_mul tbl _ (U + 2) fun n _ => by have := hrl n; omega
      have hs2 : tbl.length ≤ (tbl.map (· + 1)).sum := la_len_le_sum_succ tbl
      have hs3 : (T - tbl.length) * (la_rl B j X len 0 + 2) ≤ T * (B + 2) :=
        Nat.mul_le_mul (Nat.sub_le _ _) (by omega)
      have hs4 : tbl.length * (U + 2) ≤ (tbl.map (· + 1)).sum * (A + U + 2) :=
        Nat.mul_le_mul hs2 (by omega)
      have he := hrl e
      have hk := hσ k
      simp only [la_relI, wInstr, List.length_append, la_wNum_len, la_iw]
      grind

theorem la_bpart_size {B j X T A : ℕ} {σ : ℕ → ℕ} (hj : j < B) (hσ : ∀ k, σ k ≤ A * (k + 1))
    (c : List Bool) :
    (toWord (la_bpart B j X T σ (ofWord c))).length ≤
      (c.length + 1) * (7 * (A + (B * (c.length + 1) + X) + 2) + T * (B + 2)) := by
  have hPc := la_ofWord_len c
  have hiw := la_ofWord_iw c
  have hlen : (ofWord c ++ [Instr.halt]).length = (ofWord c).length + 1 := by simp
  have hU : ∀ m, la_rl B j X (ofWord c ++ [Instr.halt]).length m ≤ B * (c.length + 1) + X := by
    intro m
    unfold la_rl
    split_ifs with h
    · have h1 : m ≤ c.length := by omega
      have h2 := Nat.mul_le_mul_left B h1
      grind
    · omega
  have h0 : la_rl B j X (ofWord c ++ [Instr.halt]).length 0 ≤ B := by
    unfold la_rl
    grind
  unfold la_bpart
  rw [la_toWord_map_len]
  have hsum : ((ofWord c ++ [Instr.halt]).map la_iw).sum ≤ c.length + 1 := by
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, la_iw]
    omega
  calc ((ofWord c ++ [Instr.halt]).map fun ι =>
        (wInstr (la_relI B j X T (ofWord c ++ [Instr.halt]).length σ ι)).length).sum
      ≤ ((ofWord c ++ [Instr.halt]).map fun ι =>
        (la_iw ι + 6) * (A + (B * (c.length + 1) + X) + 2) + T * (B + 2)).sum :=
        la_sum_map_le _ _ _ fun ι _ => la_relI_size (by omega) hU h0 hσ ι
    _ = ((ofWord c ++ [Instr.halt]).map la_iw).sum * (A + (B * (c.length + 1) + X) + 2) +
          (ofWord c ++ [Instr.halt]).length *
            (6 * (A + (B * (c.length + 1) + X) + 2) + T * (B + 2)) := la_sum_affine _ _ _ _
    _ ≤ (c.length + 1) * (A + (B * (c.length + 1) + X) + 2) +
          (c.length + 1) * (6 * (A + (B * (c.length + 1) + X) + 2) + T * (B + 2)) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hsum) (Nat.mul_le_mul_right _ (by omega))
    _ = (c.length + 1) * (7 * (A + (B * (c.length + 1) + X) + 2) + T * (B + 2)) := by ring

def la_nums : Instr → List ℕ
  | .halt => []
  | .jump m => [m]
  | .push k s m => [k, s, m]
  | .pop k e tbl => k :: e :: tbl

theorem la_wInstr_le (ι : Instr) (Z : ℕ) (h : ∀ n ∈ la_nums ι, n ≤ Z) :
    (wInstr ι).length ≤ (tblOf ι).length * (Z + 2) + 4 * (Z + 2) := by
  cases ι with
  | halt =>
      simp only [wInstr, la_wNum_len, tblOf, List.length_nil]
      omega
  | jump m =>
      have := h m (by simp [la_nums])
      simp only [wInstr, List.length_append, la_wNum_len, tblOf, List.length_nil]
      omega
  | push k s m =>
      have h1 := h k (by simp [la_nums])
      have h2 := h s (by simp [la_nums])
      have h3 := h m (by simp [la_nums])
      simp only [wInstr, List.length_append, la_wNum_len, tblOf, List.length_nil]
      omega
  | pop k e tbl =>
      have h1 := h k (by simp [la_nums])
      have h2 := h e (by simp [la_nums])
      have h3 : (tbl.map (· + 2)).sum ≤ tbl.length * (Z + 2) :=
        la_sum_le_mul tbl _ (Z + 2) fun n hn => by
          have := h n (by simp [la_nums, hn])
          omega
      simp only [wInstr, List.length_append, la_wNum_len, la_wList_len, tblOf]
      omega

theorem la_move_size (B j X src : ℕ) (tbl : List ℕ) (hs : List ((ℕ × ℕ) × (ℕ × ℕ))) (Z : ℕ)
    (h1 : src ≤ Z) (h2 : X ≤ Z) (h3 : B * (2 * hs.length + 1) + j ≤ Z)
    (h4 : ∀ i < hs.length, (la_hd hs i).1.1 ≤ Z ∧ (la_hd hs i).1.2 ≤ Z ∧
      (la_hd hs i).2.1 ≤ Z ∧ (la_hd hs i).2.2 ≤ Z)
    (h5 : ∀ i ∈ tbl, i < hs.length) :
    (toWord (la_move B j X src tbl hs)).length ≤
      (2 * hs.length + 1) * ((tbl.length + 4) * (Z + 2)) := by
  unfold la_move
  rw [la_toWord_map_len]
  have hj : j ≤ Z := by omega
  have hb : ∀ m ∈ List.range (2 * hs.length + 1),
      (wInstr (la_gat B j X src tbl hs m)).length ≤ (tbl.length + 4) * (Z + 2) := by
    intro m hm
    rw [List.mem_range] at hm
    have key : (∀ n ∈ la_nums (la_gat B j X src tbl hs m), n ≤ Z) ∧
        (tblOf (la_gat B j X src tbl hs m)).length ≤ tbl.length := by
      rcases m with _ | m
      · refine ⟨fun n hn => ?_, by simp [la_gat, tblOf]⟩
        simp only [la_gat, la_nums, List.mem_cons, List.mem_map] at hn
        rcases hn with rfl | rfl | ⟨i, hi, rfl⟩
        · exact h1
        · exact h2
        · have hi' := h5 i hi
          have : B * (2 * i + 1) ≤ B * (2 * hs.length + 1) := Nat.mul_le_mul_left _ (by omega)
          omega
      · have hq : m / 2 < hs.length := by omega
        obtain ⟨g1, g2, g3, g4⟩ := h4 _ hq
        have hl : B * (m + 2) ≤ B * (2 * hs.length + 1) := Nat.mul_le_mul_left _ (by omega)
        refine ⟨fun n hn => ?_, ?_⟩
        · simp only [la_gat] at hn
          split_ifs at hn
          · simp only [la_nums, List.mem_cons, List.not_mem_nil, or_false] at hn
            omega
          · simp only [la_nums, List.mem_cons, List.not_mem_nil, or_false] at hn
            omega
        · simp only [la_gat]
          split_ifs <;> simp [tblOf]
    calc (wInstr (la_gat B j X src tbl hs m)).length
        ≤ (tblOf (la_gat B j X src tbl hs m)).length * (Z + 2) + 4 * (Z + 2) :=
          la_wInstr_le _ Z key.1
      _ ≤ tbl.length * (Z + 2) + 4 * (Z + 2) :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ key.2) _
      _ = (tbl.length + 4) * (Z + 2) := by ring
  calc ((List.range (2 * hs.length + 1)).map fun m =>
        (wInstr (la_gat B j X src tbl hs m)).length).sum
      ≤ (List.range (2 * hs.length + 1)).length * ((tbl.length + 4) * (Z + 2)) :=
        la_sum_le_mul _ _ _ hb
    _ = (2 * hs.length + 1) * ((tbl.length + 4) * (Z + 2)) := by rw [List.length_range]

end B0001.Concat
