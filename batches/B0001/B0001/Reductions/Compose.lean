import B0001.Reductions.ConcatKt

namespace B0001.Concat

open B0001.Univ
open B0001.Statements.LevinReduction (Runs1 Runs2)

def la2_sf1 (k : ℕ) : ℕ := if k = 0 then 6 else if k = 1 then 7 else 13 + 3 * k

def la2_sg2 (k : ℕ) : ℕ := if k = 0 then 9 else if k = 1 then 10 else 14 + 3 * k

def la2_sg1 (k : ℕ) : ℕ := if k = 0 then 12 else if k = 1 then 1 else 15 + 3 * k

theorem la2_sf1_inj : Function.Injective la2_sf1 := by
  intro a b h; unfold la2_sf1 at h; split_ifs at h <;> omega

theorem la2_sg2_inj : Function.Injective la2_sg2 := by
  intro a b h; unfold la2_sg2 at h; split_ifs at h <;> omega

theorem la2_sg1_inj : Function.Injective la2_sg1 := by
  intro a b h; unfold la2_sg1 at h; split_ifs at h <;> omega

theorem la2_sf1_le (k : ℕ) : la2_sf1 k ≤ 15 * (k + 1) := by
  unfold la2_sf1; split_ifs <;> omega

theorem la2_sg2_le (k : ℕ) : la2_sg2 k ≤ 15 * (k + 1) := by
  unfold la2_sg2; split_ifs <;> omega

theorem la2_sg1_le (k : ℕ) : la2_sg1 k ≤ 15 * (k + 1) := by
  unfold la2_sg1; split_ifs <;> omega

def la2_T (cf₁ cg₂ cg₁ : List Bool) : ℕ := cf₁.length + cg₂.length + cg₁.length + 4

def la2_M (cf₁ cg₂ cg₁ : List Bool) : ℕ := cf₁.length + cg₂.length + cg₁.length + 10

def la2_parts (cf₁ cg₂ cg₁ : List Bool) : List Prog :=
  [ la_move 12 0 1 0 [0, 1, 2, 3] (la_hsS 2 3 4 5),
    la_move 12 1 2 2 (la_tN (la2_T cf₁ cg₂ cg₁)) (la_hsMv 6 5 0),
    la_bpart 12 2 3 (la2_T cf₁ cg₂ cg₁) la2_sf1 (ofWord cf₁),
    la_move 12 3 4 7 (la_tN (la2_T cf₁ cg₂ cg₁)) (la_hsMv 8 5 0),
    la_move 12 4 5 4 (la_tN (la2_T cf₁ cg₂ cg₁)) (la_hsMv 9 5 2),
    la_move 12 5 6 8 (la_tN (la2_T cf₁ cg₂ cg₁)) (la_hsMv 9 5 0),
    la_bpart 12 6 7 (la2_T cf₁ cg₂ cg₁) la2_sg2 (ofWord cg₂),
    la_move 12 7 8 10 (la_tN (la2_T cf₁ cg₂ cg₁)) (la_hsMv 11 5 0),
    la_move 12 8 9 11 (la_tN (la2_T cf₁ cg₂ cg₁)) (la_hsMv 12 5 2),
    la_move 12 9 10 3 (la_tN (la2_T cf₁ cg₂ cg₁)) (la_hsMv 12 5 0),
    la_bpart 12 10 11 (la2_T cf₁ cg₂ cg₁) la2_sg1 (ofWord cg₁),
    [Instr.halt] ]

def la2_bwdQ (cf₁ cg₂ cg₁ : List Bool) : Prog :=
  la_interleave 12 (la2_M cf₁ cg₂ cg₁) (la2_parts cf₁ cg₂ cg₁)

theorem la2_move_read (cf₁ cg₂ cg₁ : List Bool) {j X src : ℕ} {tbl : List ℕ}
    {hs : List ((ℕ × ℕ) × (ℕ × ℕ))} (hj : j < 12)
    (hcon : (la2_parts cf₁ cg₂ cg₁).getD j [] = la_move 12 j X src tbl hs)
    (hM : 2 * hs.length + 1 ≤ la2_M cf₁ cg₂ cg₁) :
    ∀ m < 2 * hs.length + 1,
      (la2_bwdQ cf₁ cg₂ cg₁).getD (12 * m + j) .halt = la_gat 12 j X src tbl hs m := by
  intro m hm
  have hl : (la_move 12 j X src tbl hs).length = 2 * hs.length + 1 := la_move_length _ _ _ _ _ _
  exact (la_part (B := 12) (M := la2_M cf₁ cg₂ cg₁) (parts := la2_parts cf₁ cg₂ cg₁) (j := j)
    (s := la_move 12 j X src tbl hs) hj hcon (by rw [hl]; exact hM) m
    (by rw [hl]; exact hm)).trans (la_move_getD _ _ _ _ _ _ hm)

theorem la2_block_read (cf₁ cg₂ cg₁ : List Bool) {j X : ℕ} {σ : ℕ → ℕ} {P : List Bool} (hj : j < 12)
    (hcon : (la2_parts cf₁ cg₂ cg₁).getD j [] =
      la_bpart 12 j X (la2_T cf₁ cg₂ cg₁) σ (ofWord P))
    (hM : (ofWord P).length + 1 ≤ la2_M cf₁ cg₂ cg₁) :
    ∀ m < (ofWord P ++ [Instr.halt]).length,
      (la2_bwdQ cf₁ cg₂ cg₁).getD (12 * m + j) .halt =
        la_relI 12 j X (la2_T cf₁ cg₂ cg₁) (ofWord P ++ [Instr.halt]).length σ
          ((ofWord P ++ [Instr.halt]).getD m .halt) := by
  intro m hm
  have hl : (la_bpart 12 j X (la2_T cf₁ cg₂ cg₁) σ (ofWord P)).length =
      (ofWord P ++ [Instr.halt]).length := by rw [la_bpart_length]; simp
  exact (la_part (B := 12) (M := la2_M cf₁ cg₂ cg₁) (parts := la2_parts cf₁ cg₂ cg₁) (j := j)
    (s := la_bpart 12 j X (la2_T cf₁ cg₂ cg₁) σ (ofWord P)) hj hcon
    (by rw [hl]; simpa using hM) m (by rw [hl]; exact hm)).trans (la_bpart_getD _ _ _ _ _ _ hm)

theorem la2_bwd_size (cf₁ cg₂ cg₁ : List Bool) :
    (toWord (la2_bwdQ cf₁ cg₂ cg₁)).length ≤
      65536 * (cf₁.length + cg₂.length + cg₁.length + 1) ^ 2 := by
  obtain ⟨S, hS⟩ : ∃ S, S = cf₁.length + cg₂.length + cg₁.length := ⟨_, rfl⟩
  have hT : la2_T cf₁ cg₂ cg₁ = S + 4 := by rw [hS]; rfl
  have hM : la2_M cf₁ cg₂ cg₁ = S + 10 := by rw [hS]; rfl
  have hlen4 : (la_hsS 2 3 4 5).length = 4 := rfl
  have htbl4 : ([0, 1, 2, 3] : List ℕ).length = 4 := rfl
  show (toWord (la_interleave 12 (la2_M cf₁ cg₂ cg₁) (la2_parts cf₁ cg₂ cg₁))).length ≤ _
  have hL := la_interleave_size 12 (la2_M cf₁ cg₂ cg₁) (la2_parts cf₁ cg₂ cg₁)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hL
  rw [show (la2_parts cf₁ cg₂ cg₁).getD 0 [] = la_move 12 0 1 0 [0,1,2,3] (la_hsS 2 3 4 5) from rfl,
    show (la2_parts cf₁ cg₂ cg₁).getD 1 [] =
      la_move 12 1 2 2 (la_tN (la2_T cf₁ cg₂ cg₁)) (la_hsMv 6 5 0) from rfl,
    show (la2_parts cf₁ cg₂ cg₁).getD 2 [] =
      la_bpart 12 2 3 (la2_T cf₁ cg₂ cg₁) la2_sf1 (ofWord cf₁) from rfl,
    show (la2_parts cf₁ cg₂ cg₁).getD 3 [] =
      la_move 12 3 4 7 (la_tN (la2_T cf₁ cg₂ cg₁)) (la_hsMv 8 5 0) from rfl,
    show (la2_parts cf₁ cg₂ cg₁).getD 4 [] =
      la_move 12 4 5 4 (la_tN (la2_T cf₁ cg₂ cg₁)) (la_hsMv 9 5 2) from rfl,
    show (la2_parts cf₁ cg₂ cg₁).getD 5 [] =
      la_move 12 5 6 8 (la_tN (la2_T cf₁ cg₂ cg₁)) (la_hsMv 9 5 0) from rfl,
    show (la2_parts cf₁ cg₂ cg₁).getD 6 [] =
      la_bpart 12 6 7 (la2_T cf₁ cg₂ cg₁) la2_sg2 (ofWord cg₂) from rfl,
    show (la2_parts cf₁ cg₂ cg₁).getD 7 [] =
      la_move 12 7 8 10 (la_tN (la2_T cf₁ cg₂ cg₁)) (la_hsMv 11 5 0) from rfl,
    show (la2_parts cf₁ cg₂ cg₁).getD 8 [] =
      la_move 12 8 9 11 (la_tN (la2_T cf₁ cg₂ cg₁)) (la_hsMv 12 5 2) from rfl,
    show (la2_parts cf₁ cg₂ cg₁).getD 9 [] =
      la_move 12 9 10 3 (la_tN (la2_T cf₁ cg₂ cg₁)) (la_hsMv 12 5 0) from rfl,
    show (la2_parts cf₁ cg₂ cg₁).getD 10 [] =
      la_bpart 12 10 11 (la2_T cf₁ cg₂ cg₁) la2_sg1 (ofWord cg₁) from rfl,
    show (la2_parts cf₁ cg₂ cg₁).getD 11 [] = [Instr.halt] from rfl] at hL
  refine le_trans hL ?_
  have b0 := la_move_size 12 0 1 0 [0,1,2,3] (la_hsS 2 3 4 5) 108 (by norm_num) (by norm_num)
    (by decide) (by intro i hi; rw [hlen4] at hi; interval_cases i <;> decide) (by decide)
  rw [hlen4, htbl4] at b0
  norm_num at b0
  have mv : ∀ (j X src d v₀ : ℕ), src ≤ 72 → X ≤ 72 → 12 * 5 + j ≤ 72 → d ≤ 72 → v₀ + 1 ≤ 72 →
      (toWord (la_move 12 j X src (la_tN (la2_T cf₁ cg₂ cg₁)) (la_hsMv d 5 v₀))).length ≤
        5 * ((S + 8) * 74) := by
    intro j X src d v₀ h1 h2 h3 h4 h6
    have hmv := la_mv_size (B := 12) (j := j) (X := X) (src := src) (d := d) (J := 5) (v₀ := v₀)
      (T := la2_T cf₁ cg₂ cg₁) (Z := 72) h1 h2 h3 h4 (by norm_num) h6
    exact hmv.trans (le_of_eq (by rw [hT]))
  have b1 := mv 1 2 2 6 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b3 := mv 3 4 7 8 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b4 := mv 4 5 4 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b5 := mv 5 6 8 9 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b7 := mv 7 8 10 11 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b8 := mv 8 9 11 12 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b9 := mv 9 10 3 12 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have blk : ∀ (j X : ℕ) (σ : ℕ → ℕ) (c : List Bool), j < 12 → X ≤ 11 →
      (∀ k, σ k ≤ 15 * (k + 1)) → c.length ≤ S →
      (toWord (la_bpart 12 j X (la2_T cf₁ cg₂ cg₁) σ (ofWord c))).length ≤
        (S + 1) * (98 * S + 336) := by
    intro j X σ c hj hX hσ hc
    have hbs := la_bpart_size (B := 12) (j := j) (X := X) (T := la2_T cf₁ cg₂ cg₁) (A := 15) hj hσ c
    refine hbs.trans ?_
    rw [hT]
    exact Nat.mul_le_mul (by omega) (by omega)
  have c2 := blk 2 3 la2_sf1 cf₁ (by norm_num) (by norm_num) la2_sf1_le (by omega)
  have c6 := blk 6 7 la2_sg2 cg₂ (by norm_num) (by norm_num) la2_sg2_le (by omega)
  have c10 := blk 10 11 la2_sg1 cg₁ (by norm_num) (by norm_num) la2_sg1_le (by omega)
  have b11 : (toWord [Instr.halt]).length = 1 := rfl
  rw [hM]
  have hsq : (cf₁.length + cg₂.length + cg₁.length + 1) ^ 2 = (S + 1) * (S + 1) := by grind
  grind

noncomputable def la2_qbound (q : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 40 * (Polynomial.X + q + q.comp (q + Polynomial.X) +
    q.comp (Polynomial.X + q.comp (q + Polynomial.X))) + Polynomial.C 16

theorem la2_sf1_ge1 (k : ℕ) (hk : 1 ≤ k) : 7 ≤ la2_sf1 k := by
  unfold la2_sf1; split_ifs <;> omega

theorem la2_sg2_ge1 (k : ℕ) (hk : 1 ≤ k) : 10 ≤ la2_sg2 k := by
  unfold la2_sg2; split_ifs <;> omega

theorem la2_sg1_ge2 (k : ℕ) (hk : 2 ≤ k) : 21 ≤ la2_sg1 k := by
  unfold la2_sg1; split_ifs <;> omega

theorem la2_mv_fwd (v₀ : ℕ) (x : List Bool) :
    (x.map bitCode).map (fun a => v₀ + la_norm a) = x.map (fun bb => v₀ + bitCode bb) := by aesop

theorem la2_mv_rev (v₀ : ℕ) (x : List Bool) :
    ((x.map bitCode).reverse).map (fun a => v₀ + la_norm a) =
      (x.map (fun bb => v₀ + bitCode bb)).reverse := by aesop

theorem la2_pair_lt {T : ℕ} (hT : 4 ≤ T) (x y : List Bool) : ∀ a ∈ pairCode x y, a < T := by
  intro a ha
  rw [pairCode, List.mem_append] at ha
  rcases ha with h | h
  · rw [List.mem_map] at h; obtain ⟨bb, -, rfl⟩ := h; cases bb <;> simp [bitCode] <;> omega
  · rw [List.mem_map] at h; obtain ⟨bb, -, rfl⟩ := h; cases bb <;> simp [bitCode] <;> omega

theorem la2_bwd_run {cf₁ cg₂ cg₁ : List Bool} {q : Polynomial ℕ} {f₁ : List Bool → List Bool}
    {g₂ g₁ : List Bool × List Bool → List Bool} (hf₁ : Runs1 cf₁ q f₁) (hg₂ : Runs2 cg₂ q g₂)
    (hg₁ : Runs2 cg₁ q g₁) (a b : List Bool) :
    HaltsWithin (la2_bwdQ cf₁ cg₂ cg₁) (pairCode a b)
      ((la2_qbound q).eval (a.length + b.length)) ((g₁ (a, g₂ (f₁ a, b))).map bitCode) := by
  have huf : HaltsWithin (ofWord cf₁) (a.map bitCode) (q.eval a.length) ((f₁ a).map bitCode) :=
    (haltsWithin_iff cf₁ _ _ _).1 (hf₁ a)
  have hug2 : HaltsWithin (ofWord cg₂) (pairCode (f₁ a) b)
      (q.eval ((f₁ a).length + b.length)) ((g₂ (f₁ a, b)).map bitCode) :=
    (haltsWithin_iff cg₂ _ _ _).1 (hg₂ (f₁ a) b)
  have hug1 : HaltsWithin (ofWord cg₁) (pairCode a (g₂ (f₁ a, b)))
      (q.eval (a.length + (g₂ (f₁ a, b)).length)) ((g₁ (a, g₂ (f₁ a, b))).map bitCode) :=
    (haltsWithin_iff cg₁ _ _ _).1 (hg₁ a (g₂ (f₁ a, b)))
  have hT2 : 2 ≤ la2_T cf₁ cg₂ cg₁ := by unfold la2_T; omega
  have hinitE : ∀ (e : List ℕ) (i : ℕ), i ≠ 0 → (init e).stk i = [] := by
    intro e i hi; show (if i = 0 then e else []) = []; exact if_neg hi
  obtain ⟨S1, hsp, hspA, hspB, hspW, hspU⟩ := la_split
    (la2_move_read cf₁ cg₂ cg₁ (show (0:ℕ) < 12 by norm_num) rfl
      (show (9:ℕ) ≤ la2_M cf₁ cg₂ cg₁ by unfold la2_M; omega))
    (show (2:ℕ) ≠ 0 by norm_num) (show (3:ℕ) ≠ 0 by norm_num) (show (4:ℕ) ≠ 0 by norm_num)
    (show (5:ℕ) ≠ 0 by norm_num) (show (2:ℕ) ≠ 3 by norm_num) (show (2:ℕ) ≠ 4 by norm_num)
    (show (2:ℕ) ≠ 5 by norm_num) (show (3:ℕ) ≠ 4 by norm_num) (show (3:ℕ) ≠ 5 by norm_num)
    (show (4:ℕ) ≠ 5 by norm_num) (x := a) (w := b) (S := (init (pairCode a b)).stk) rfl
  obtain ⟨S2, hmv1, hmv1d, hmv1U⟩ := la_mv
    (la2_move_read cf₁ cg₂ cg₁ (show (1:ℕ) < 12 by norm_num) rfl
      (show (5:ℕ) ≤ la2_M cf₁ cg₂ cg₁ by unfold la2_M; omega))
    (show (6:ℕ) ≠ 2 by norm_num) (show (5:ℕ) ≠ 2 by norm_num) (show (6:ℕ) ≠ 5 by norm_num)
    (show S1 2 = (a.map bitCode).reverse by rw [hspA, hinitE (pairCode a b) 2 (by norm_num)]; simp)
    (by intro x hx; rw [List.mem_reverse] at hx; exact la_sbits_lt a hT2 x hx)
  have hS1_6 : S1 6 = [] := by simp_all
  have hS2_6 : S2 6 = a.map bitCode := by aesop
  have hS2_cf1 : ∀ k, S2 (la2_sf1 k) = (init (a.map bitCode)).stk k := by
    intro k
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; rw [show la2_sf1 0 = 6 from rfl, hS2_6]; rfl
    · have hge := la2_sf1_ge1 k hk
      rw [hmv1U (la2_sf1 k) (by omega) (by omega) (by omega),
        hspU (la2_sf1 k) (by omega) (by omega) (by omega) (by omega) (by omega),
        hinitE (pairCode a b) (la2_sf1 k) (by omega), hinitE (a.map bitCode) k (by omega)]
  obtain ⟨t1, ht1, h2pc, h2stk, h2U, -⟩ := la_block (Q := la2_bwdQ cf₁ cg₂ cg₁)
    la2_sf1_inj (show 0 < (ofWord cf₁ ++ [Instr.halt]).length by simp)
    (la2_block_read cf₁ cg₂ cg₁ (show (2:ℕ) < 12 by norm_num) rfl
      (show (ofWord cf₁).length + 1 ≤ la2_M cf₁ cg₂ cg₁ by
        have := la_ofWord_len cf₁; unfold la2_M; omega))
    (la_pushLt_app (la_pushLt_ofWord cf₁
      (show cf₁.length < la2_T cf₁ cg₂ cg₁ by unfold la2_T; omega)))
    (la_sbits_lt a hT2) (f := q.eval a.length) (by rw [la_runFor_app]; exact huf.1) hS2_cf1
  set S3 := ((step (la2_bwdQ cf₁ cg₂ cg₁))^[t1] ⟨some 2, S2⟩).stk with hS3def
  have hS3_7 : S3 7 = (f₁ a).map bitCode := by
    have h := h2stk 1; rw [show la2_sf1 1 = 7 from rfl, la_runFor_app] at h; exact h.trans huf.2
  have hS3_8 : S3 8 = [] := by
    rw [h2U 8 (fun k => by unfold la2_sf1; split_ifs <;> omega),
      hmv1U 8 (by norm_num) (by norm_num) (by norm_num),
      hspU 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      hinitE (pairCode a b) 8 (by norm_num)]
  have hS3_4 : S3 4 = (b.map bitCode).reverse := by
    rw [h2U 4 (fun k => by unfold la2_sf1; split_ifs <;> omega),
      hmv1U 4 (by norm_num) (by norm_num) (by norm_num), hspW,
      hinitE (pairCode a b) 4 (by norm_num)]; simp
  obtain ⟨S4, hmv2, hmv2d, hmv2U⟩ := la_mv
    (la2_move_read cf₁ cg₂ cg₁ (show (3:ℕ) < 12 by norm_num) rfl
      (show (5:ℕ) ≤ la2_M cf₁ cg₂ cg₁ by unfold la2_M; omega))
    (show (8:ℕ) ≠ 7 by norm_num) (show (5:ℕ) ≠ 7 by norm_num) (show (8:ℕ) ≠ 5 by norm_num)
    hS3_7 (fun x hx => la_sbits_lt (f₁ a) hT2 x hx)
  have hS4_8 : S4 8 = ((f₁ a).map bitCode).reverse := by
    rw [hmv2d, la2_mv_fwd 0 (f₁ a), hS3_8]; simp
  have hS4_4 : S4 4 = (b.map bitCode).reverse := by simp_all
  obtain ⟨S5, hmv3, hmv3d, hmv3U⟩ := la_mv
    (la2_move_read cf₁ cg₂ cg₁ (show (4:ℕ) < 12 by norm_num) rfl
      (show (5:ℕ) ≤ la2_M cf₁ cg₂ cg₁ by unfold la2_M; omega))
    (show (9:ℕ) ≠ 4 by norm_num) (show (5:ℕ) ≠ 4 by norm_num) (show (9:ℕ) ≠ 5 by norm_num)
    hS4_4 (by intro x hx; rw [List.mem_reverse] at hx; exact la_sbits_lt b hT2 x hx)
  have hS5_9 : S5 9 = b.map (fun bb => 2 + bitCode bb) := by
    have hS4_9 : S4 9 = [] := by
      rw [hmv2U 9 (by norm_num) (by norm_num) (by norm_num),
        h2U 9 (fun k => by unfold la2_sf1; split_ifs <;> omega),
        hmv1U 9 (by norm_num) (by norm_num) (by norm_num),
        hspU 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        hinitE (pairCode a b) 9 (by norm_num)]
    rw [hmv3d, la2_mv_rev 2 b, List.reverse_reverse, hS4_9]; simp
  have hS5_8 : S5 8 = ((f₁ a).map bitCode).reverse := by simp_all
  obtain ⟨S6, hmv4, hmv4d, hmv4U⟩ := la_mv
    (la2_move_read cf₁ cg₂ cg₁ (show (5:ℕ) < 12 by norm_num) rfl
      (show (5:ℕ) ≤ la2_M cf₁ cg₂ cg₁ by unfold la2_M; omega))
    (show (9:ℕ) ≠ 8 by norm_num) (show (5:ℕ) ≠ 8 by norm_num) (show (9:ℕ) ≠ 5 by norm_num)
    hS5_8 (by intro x hx; rw [List.mem_reverse] at hx; exact la_sbits_lt (f₁ a) hT2 x hx)
  have hS6_9 : S6 9 = pairCode (f₁ a) b := by
    rw [hmv4d, la2_mv_rev 0 (f₁ a), List.reverse_reverse, hS5_9]
    show (f₁ a).map (fun bb => 0 + bitCode bb) ++ b.map (fun bb => 2 + bitCode bb) =
      pairCode (f₁ a) b
    simp [pairCode]
  have hS6_cg2 : ∀ k, S6 (la2_sg2 k) = (init (pairCode (f₁ a) b)).stk k := by
    intro k
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; rw [show la2_sg2 0 = 9 from rfl, hS6_9]; rfl
    · have hge := la2_sg2_ge1 k hk
      rw [hmv4U (la2_sg2 k) (by omega) (by omega) (by omega),
        hmv3U (la2_sg2 k) (by omega) (by omega) (by omega),
        hmv2U (la2_sg2 k) (by omega) (by omega) (by omega),
        h2U (la2_sg2 k) (fun k' => by unfold la2_sf1 la2_sg2; split_ifs <;> omega),
        hmv1U (la2_sg2 k) (by omega) (by omega) (by omega),
        hspU (la2_sg2 k) (by omega) (by omega) (by omega) (by omega) (by omega),
        hinitE (pairCode a b) (la2_sg2 k) (by omega), hinitE (pairCode (f₁ a) b) k (by omega)]
  obtain ⟨t2, ht2, h6pc, h6stk, h6U, -⟩ := la_block (Q := la2_bwdQ cf₁ cg₂ cg₁)
    la2_sg2_inj (show 0 < (ofWord cg₂ ++ [Instr.halt]).length by simp)
    (la2_block_read cf₁ cg₂ cg₁ (show (6:ℕ) < 12 by norm_num) rfl
      (show (ofWord cg₂).length + 1 ≤ la2_M cf₁ cg₂ cg₁ by
        have := la_ofWord_len cg₂; unfold la2_M; omega))
    (la_pushLt_app (la_pushLt_ofWord cg₂
      (show cg₂.length < la2_T cf₁ cg₂ cg₁ by unfold la2_T; omega)))
    (la2_pair_lt (by unfold la2_T; omega) (f₁ a) b) (f := q.eval ((f₁ a).length + b.length))
    (by rw [la_runFor_app]; exact hug2.1) hS6_cg2
  set S7 := ((step (la2_bwdQ cf₁ cg₂ cg₁))^[t2] ⟨some 6, S6⟩).stk with hS7def
  have hS7_10 : S7 10 = (g₂ (f₁ a, b)).map bitCode := by
    have h := h6stk 1; rw [show la2_sg2 1 = 10 from rfl, la_runFor_app] at h; exact h.trans hug2.2
  obtain ⟨S8, hmv5, hmv5d, hmv5U⟩ := la_mv
    (la2_move_read cf₁ cg₂ cg₁ (show (7:ℕ) < 12 by norm_num) rfl
      (show (5:ℕ) ≤ la2_M cf₁ cg₂ cg₁ by unfold la2_M; omega))
    (show (11:ℕ) ≠ 10 by norm_num) (show (5:ℕ) ≠ 10 by norm_num) (show (11:ℕ) ≠ 5 by norm_num)
    hS7_10 (fun x hx => la_sbits_lt (g₂ (f₁ a, b)) hT2 x hx)
  have hS8_11 : S8 11 = ((g₂ (f₁ a, b)).map bitCode).reverse := by
    have hS7_11 : S7 11 = [] := by
      rw [h6U 11 (fun k => by unfold la2_sg2; split_ifs <;> omega),
        hmv4U 11 (by norm_num) (by norm_num) (by norm_num),
        hmv3U 11 (by norm_num) (by norm_num) (by norm_num),
        hmv2U 11 (by norm_num) (by norm_num) (by norm_num),
        h2U 11 (fun k => by unfold la2_sf1; split_ifs <;> omega),
        hmv1U 11 (by norm_num) (by norm_num) (by norm_num),
        hspU 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        hinitE (pairCode a b) 11 (by norm_num)]
    rw [hmv5d, la2_mv_fwd 0 (g₂ (f₁ a, b)), hS7_11]; simp
  obtain ⟨S9, hmv6, hmv6d, hmv6U⟩ := la_mv
    (la2_move_read cf₁ cg₂ cg₁ (show (8:ℕ) < 12 by norm_num) rfl
      (show (5:ℕ) ≤ la2_M cf₁ cg₂ cg₁ by unfold la2_M; omega))
    (show (12:ℕ) ≠ 11 by norm_num) (show (5:ℕ) ≠ 11 by norm_num) (show (12:ℕ) ≠ 5 by norm_num)
    hS8_11 (by intro x hx; rw [List.mem_reverse] at hx; exact la_sbits_lt (g₂ (f₁ a, b)) hT2 x hx)
  have hS9_12 : S9 12 = (g₂ (f₁ a, b)).map (fun bb => 2 + bitCode bb) := by
    have hS8_12 : S8 12 = [] := by
      rw [hmv5U 12 (by norm_num) (by norm_num) (by norm_num),
        h6U 12 (fun k => by unfold la2_sg2; split_ifs <;> omega),
        hmv4U 12 (by norm_num) (by norm_num) (by norm_num),
        hmv3U 12 (by norm_num) (by norm_num) (by norm_num),
        hmv2U 12 (by norm_num) (by norm_num) (by norm_num),
        h2U 12 (fun k => by unfold la2_sf1; split_ifs <;> omega),
        hmv1U 12 (by norm_num) (by norm_num) (by norm_num),
        hspU 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        hinitE (pairCode a b) 12 (by norm_num)]
    rw [hmv6d, la2_mv_rev 2 (g₂ (f₁ a, b)), List.reverse_reverse, hS8_12]; simp
  have hS9_3 : S9 3 = (a.map bitCode).reverse := by
    rw [hmv6U 3 (by norm_num) (by norm_num) (by norm_num),
      hmv5U 3 (by norm_num) (by norm_num) (by norm_num),
      h6U 3 (fun k => by unfold la2_sg2; split_ifs <;> omega),
      hmv4U 3 (by norm_num) (by norm_num) (by norm_num),
      hmv3U 3 (by norm_num) (by norm_num) (by norm_num),
      hmv2U 3 (by norm_num) (by norm_num) (by norm_num),
      h2U 3 (fun k => by unfold la2_sf1; split_ifs <;> omega),
      hmv1U 3 (by norm_num) (by norm_num) (by norm_num), hspB,
      hinitE (pairCode a b) 3 (by norm_num)]
    simp
  obtain ⟨S10, hmv7, hmv7d, hmv7U⟩ := la_mv
    (la2_move_read cf₁ cg₂ cg₁ (show (9:ℕ) < 12 by norm_num) rfl
      (show (5:ℕ) ≤ la2_M cf₁ cg₂ cg₁ by unfold la2_M; omega))
    (show (12:ℕ) ≠ 3 by norm_num) (show (5:ℕ) ≠ 3 by norm_num) (show (12:ℕ) ≠ 5 by norm_num)
    hS9_3 (by intro x hx; rw [List.mem_reverse] at hx; exact la_sbits_lt a hT2 x hx)
  have hS10_12 : S10 12 = pairCode a (g₂ (f₁ a, b)) := by
    rw [hmv7d, la2_mv_rev 0 a, List.reverse_reverse, hS9_12]
    show a.map (fun bb => 0 + bitCode bb) ++ (g₂ (f₁ a, b)).map (fun bb => 2 + bitCode bb) =
      pairCode a (g₂ (f₁ a, b))
    simp [pairCode]
  have hS10_cg1 : ∀ k, S10 (la2_sg1 k) = (init (pairCode a (g₂ (f₁ a, b)))).stk k := by
    intro k
    rcases k with _ | _ | k
    · rw [show la2_sg1 0 = 12 from rfl, hS10_12]; rfl
    · rw [show la2_sg1 1 = 1 from rfl,
        hmv7U 1 (by norm_num) (by norm_num) (by norm_num),
        hmv6U 1 (by norm_num) (by norm_num) (by norm_num),
        hmv5U 1 (by norm_num) (by norm_num) (by norm_num),
        h6U 1 (fun k' => by unfold la2_sg2; split_ifs <;> omega),
        hmv4U 1 (by norm_num) (by norm_num) (by norm_num),
        hmv3U 1 (by norm_num) (by norm_num) (by norm_num),
        hmv2U 1 (by norm_num) (by norm_num) (by norm_num),
        h2U 1 (fun k' => by unfold la2_sf1; split_ifs <;> omega),
        hmv1U 1 (by norm_num) (by norm_num) (by norm_num),
        hspU 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        hinitE (pairCode a b) 1 (by norm_num), hinitE (pairCode a (g₂ (f₁ a, b))) 1 (by norm_num)]
    · have hge := la2_sg1_ge2 (k + 2) (by omega)
      rw [hmv7U (la2_sg1 (k + 2)) (by omega) (by omega) (by omega),
        hmv6U (la2_sg1 (k + 2)) (by omega) (by omega) (by omega),
        hmv5U (la2_sg1 (k + 2)) (by omega) (by omega) (by omega),
        h6U (la2_sg1 (k + 2)) (fun k' => by unfold la2_sg2 la2_sg1; split_ifs <;> omega),
        hmv4U (la2_sg1 (k + 2)) (by omega) (by omega) (by omega),
        hmv3U (la2_sg1 (k + 2)) (by omega) (by omega) (by omega),
        hmv2U (la2_sg1 (k + 2)) (by omega) (by omega) (by omega),
        h2U (la2_sg1 (k + 2)) (fun k' => by unfold la2_sf1 la2_sg1; split_ifs <;> omega),
        hmv1U (la2_sg1 (k + 2)) (by omega) (by omega) (by omega),
        hspU (la2_sg1 (k + 2)) (by omega) (by omega) (by omega) (by omega) (by omega),
        hinitE (pairCode a b) (la2_sg1 (k + 2)) (by omega),
        hinitE (pairCode a (g₂ (f₁ a, b))) (k + 2) (by omega)]
  obtain ⟨t3, ht3, h11pc, h11stk, -, -⟩ := la_block (Q := la2_bwdQ cf₁ cg₂ cg₁)
    la2_sg1_inj (show 0 < (ofWord cg₁ ++ [Instr.halt]).length by simp)
    (la2_block_read cf₁ cg₂ cg₁ (show (10:ℕ) < 12 by norm_num) rfl
      (show (ofWord cg₁).length + 1 ≤ la2_M cf₁ cg₂ cg₁ by
        have := la_ofWord_len cg₁; unfold la2_M; omega))
    (la_pushLt_app (la_pushLt_ofWord cg₁
      (show cg₁.length < la2_T cf₁ cg₂ cg₁ by unfold la2_T; omega)))
    (la2_pair_lt (by unfold la2_T; omega) a (g₂ (f₁ a, b)))
    (f := q.eval (a.length + (g₂ (f₁ a, b)).length)) (by rw [la_runFor_app]; exact hug1.1) hS10_cg1
  set S11 := ((step (la2_bwdQ cf₁ cg₂ cg₁))^[t3] ⟨some 10, S10⟩).stk with hS11def
  have hS11_1 : S11 1 = (g₁ (a, g₂ (f₁ a, b))).map bitCode := by
    have h := h11stk 1; rw [show la2_sg1 1 = 1 from rfl, la_runFor_app] at h; exact h.trans hug1.2
  have hR11 : (la2_bwdQ cf₁ cg₂ cg₁).getD 11 .halt = .halt :=
    la_interleave_getD 12 (la2_M cf₁ cg₂ cg₁) (la2_parts cf₁ cg₂ cg₁) (show (11:ℕ) < 12 by norm_num)
      (show 0 < la2_M cf₁ cg₂ cg₁ by unfold la2_M; omega)
  have e_halt : (step (la2_bwdQ cf₁ cg₂ cg₁))^[1] ⟨some 11, S11⟩ = ⟨none, S11⟩ := by
    rw [Function.iterate_one]; exact la_step_halt hR11
  have chain := iterate_trans (iterate_trans (iterate_trans (iterate_trans (iterate_trans
    (iterate_trans (iterate_trans (iterate_trans (iterate_trans (iterate_trans (iterate_trans
    hsp hmv1) (la_cfg_eta h2pc)) hmv2) hmv3) hmv4) (la_cfg_eta h6pc)) hmv5) hmv6) hmv7)
    (la_cfg_eta h11pc)) e_halt
  have Lfa : (f₁ a).length ≤ q.eval a.length := B0001.Reductions.lr_runs1_len hf₁ a
  have Lc : (g₂ (f₁ a, b)).length ≤ q.eval ((f₁ a).length + b.length) := by
    have h := B0001.Reductions.lr_out_len (hg₂ (f₁ a) b); rwa [List.length_map] at h
  have m1 : q.eval a.length ≤ q.eval (a.length + b.length) :=
    B0001.TMComp.eval_mono_nat q (by omega)
  have m2 : q.eval ((f₁ a).length + b.length) ≤
      q.eval (q.eval (a.length + b.length) + (a.length + b.length)) :=
    B0001.TMComp.eval_mono_nat q (by omega)
  have m3 : q.eval (a.length + (g₂ (f₁ a, b)).length) ≤
      q.eval ((a.length + b.length) +
        q.eval (q.eval (a.length + b.length) + (a.length + b.length))) :=
    B0001.TMComp.eval_mono_nat q (by omega)
  have hqb : (la2_qbound q).eval (a.length + b.length) =
      40 * ((a.length + b.length) + q.eval (a.length + b.length) +
        q.eval (q.eval (a.length + b.length) + (a.length + b.length)) +
        q.eval ((a.length + b.length) +
          q.eval (q.eval (a.length + b.length) + (a.length + b.length)))) + 16 := by
    simp only [la2_qbound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_comp]
  obtain ⟨N, hNle, hrun⟩ : ∃ N, N ≤ (la2_qbound q).eval (a.length + b.length) ∧
      (step (la2_bwdQ cf₁ cg₂ cg₁))^[N] (init (pairCode a b)) = ⟨none, S11⟩ := by
    refine ⟨_, ?_, chain⟩
    grind
  have hh : (runFor (la2_bwdQ cf₁ cg₂ cg₁) (pairCode a b) N).pc = none := by
    show ((step (la2_bwdQ cf₁ cg₂ cg₁))^[N] (init (pairCode a b))).pc = none
    rw [hrun]
  have hfin : runFor (la2_bwdQ cf₁ cg₂ cg₁) (pairCode a b)
      ((la2_qbound q).eval (a.length + b.length)) = ⟨none, S11⟩ := by
    rw [runFor_halted _ (pairCode a b) hh _ hNle]
    exact hrun
  exact ⟨congrArg Cfg.pc hfin, (congrArg (fun c => c.stk 1) hfin).trans hS11_1⟩

theorem la2_bwd_runs2 {cf₁ cg₂ cg₁ : List Bool} {q : Polynomial ℕ} {f₁ : List Bool → List Bool}
    {g₂ g₁ : List Bool × List Bool → List Bool} (hf₁ : Runs1 cf₁ q f₁) (hg₂ : Runs2 cg₂ q g₂)
    (hg₁ : Runs2 cg₁ q g₁) :
    Runs2 (toWord (la2_bwdQ cf₁ cg₂ cg₁)) (la2_qbound q)
      (fun p => g₁ (p.1, g₂ (f₁ p.1, p.2))) := by
  intro x y
  show Statements.Stack.HaltsWithin (Statements.Stack.ofWord (toWord (la2_bwdQ cf₁ cg₂ cg₁)))
    (Statements.LevinReduction.pairCode x y) _ _
  rw [haltsWithin_iff, ofWord_toWord]
  exact la2_bwd_run hf₁ hg₂ hg₁ x y

open Polynomial in
theorem levinRedCompSpec : LevinRedCompSpec := by
  refine ⟨131072, fun cf₁ cg₁ cf₂ cg₂ q f₁ f₂ g₁ g₂ hf₁ hg₁ hf₂ hg₂ => ?_⟩
  have hfwd := la_seq_runs1 (c₁ := cf₁) (c₂ := cf₂) (T := cf₁.length + cf₂.length + 4)
    (le_refl _) hf₁ hf₂
  have hbwd := la2_bwd_runs2 hf₁ hg₂ hg₁
  refine ⟨toWord (la_seqQ (ofWord cf₁) (ofWord cf₂) (cf₁.length + cf₂.length + 4)),
    toWord (la2_bwdQ cf₁ cg₂ cg₁),
    (C 7 * q + q.comp q + C 3) + la2_qbound q,
    B0001.Reductions.lr_runs1_mono hfwd (fun n => B0001.Reductions.lr_le_add_left _ _ n),
    B0001.Reductions.lr_runs2_mono hbwd (fun n => B0001.Reductions.lr_le_add_right _ _ n),
    ?_⟩
  have hf := la_seq_size cf₁ cf₂ (cf₁.length + cf₂.length + 4)
  have hb := la2_bwd_size cf₁ cg₂ cg₁
  grind

end B0001.Concat
