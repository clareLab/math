import B0001.Machine.LevinPhase
import B0001.Statements.Levin

noncomputable section

namespace B0001.Univ

open Turing B0001.TM2Block

abbrev ls_Lp (I : Simulator) (vcode : List Bool) : Block UK (Option Bool) :=
  loop (popTest ls_C) (ls_body I vcode)

def ls_F (I : Simulator) (vcode : List Bool) : Block UK (Option Bool) :=
  seq ls_pre (ls_Lp I vcode)

def levinSearch (I : Simulator) (vcode : List Bool) : B0001.Statements.Levin.BinTM :=
  ⟨toTM (ls_F I vcode) UK.inp UK.out none, Equiv.refl Bool, Equiv.refl Bool⟩

theorem ls_PB0_mono (I : Simulator) (vl cV qV : ℕ) {e b e' b' : ℕ} (he : e ≤ e') (hb : b ≤ b') :
    ls_PB0 I vl cV qV e b ≤ ls_PB0 I vl cV qV e' b' := by
  have t2 := ls_TC_mono I vl cV qV (show 3 * b + e ≤ 3 * b' + e' by omega)
  have m2 : b * 2 * (20 * b + 16 + ls_TC I vl cV qV (3 * b + e)) ≤
      b' * 2 * (20 * b' + 16 + ls_TC I vl cV qV (3 * b' + e')) :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold ls_PB0
  omega

def ls_PC (I : Simulator) (vl cV qV Z : ℕ) : ℕ :=
  ls_PB0 I vl cV qV Z Z + 2 * (Z * Z) + 16 * Z + 6

def ls_TT (I : Simulator) (vl cV qV Z : ℕ) : ℕ := 7 * Z + 4 + Z * (ls_PC I vl cV qV Z + 2)

theorem ls_run_Lp (I : Simulator) (vcode : List Bool) (V : List Bool × List Bool → Bool)
    (cV qV : ℕ) (hV : ls_VH vcode V cV qV) (x : List Bool) (Z : ℕ) :
    ∀ n k, 2 ^ (k + n) + (ulist (x.map bitCode)).length ≤ Z →
      (ls_out V x (2 ^ (k + n))).isSome →
      ∃ y, RunsLe (ls_Lp I vcode) none (ls_toS (ls_H (ulist (x.map bitCode)) k)) none
        (ls_toS { ls_e with out := y }) ((n + 1) * (ls_PC I vcode.length cV qV Z + 2)) := by
  have h0 : ∀ k, TM2.stepAux (popTest ls_C) none (ls_toS (ls_H (ulist (x.map bitCode)) k)) =
      ⟨some (), some true, ls_toS (ls_ps (ulist (x.map bitCode)) (2 ^ k) none [] [])⟩ := by
    intro k
    have h := popTest_some ls_C none (ls_toS (ls_H (ulist (x.map bitCode)) k)) true [] rfl
    rw [ls_u_C] at h
    exact h
  have hPC : ls_PC I vcode.length cV qV Z =
      ls_PB0 I vcode.length cV qV Z Z + 2 * (Z * Z) + 16 * Z + 6 := rfl
  have hacc : ∀ k y, 2 ^ k + (ulist (x.map bitCode)).length ≤ Z →
      ls_out V x (2 ^ k) = some y →
      RunsLe (ls_Lp I vcode) none (ls_toS (ls_H (ulist (x.map bitCode)) k)) none
        (ls_toS { ls_e with out := y }) (ls_PC I vcode.length cV qV Z + 2) := by
    intro k y hZ hy
    have hpk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hb := ls_run_body_some I vcode V cV qV hV x _ rfl k y hy (some true)
    have hyl := (ls_out_sound hy).2
    have hm := ls_PB0_mono I vcode.length cV qV (e' := Z) (b' := Z)
      (e := (ulist (x.map bitCode)).length) (b := 2 ^ k) (by omega) (by omega)
    refine (RunsLe.iter (h0 k) hb
      (RunsLe.exit (popTest_none ls_C none (ls_toS { ls_e with out := y }) rfl))).mono ?_
    omega
  intro n
  induction n with
  | zero =>
      intro k hZ hk
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hk
      exact ⟨y, (hacc k y hZ hy).mono (by omega)⟩
  | succ n ih =>
      intro k hZ hk
      have hpk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hk1 : 2 ^ k ≤ 2 ^ (k + (n + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
      by_cases hk' : (ls_out V x (2 ^ k)).isSome
      · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hk'
        refine ⟨y, (hacc k y (by omega) hy).mono ?_⟩
        simp
      · have hnone : ls_out V x (2 ^ k) = none := Option.not_isSome_iff_eq_none.1 hk'
        have hb := ls_run_body_none I vcode V cV qV hV x _ rfl k hnone (some true)
        have hm := ls_PB0_mono I vcode.length cV qV (e' := Z) (b' := Z)
          (e := (ulist (x.map bitCode)).length) (b := 2 ^ k) (by omega) (by omega)
        have e1 : k + 1 + n = k + (n + 1) := by omega
        obtain ⟨y, hy⟩ := ih (k + 1) (by rw [e1]; exact hZ) (by rw [e1]; exact hk)
        refine ⟨y, (RunsLe.iter (h0 k) hb hy).mono ?_⟩
        grind

theorem ls_init (x : List Bool) :
    ((fun k => if k = UK.inp then x else []) : ∀ k : UK, List (BΓ UK k)) =
      ls_toS { ls_e with inp := x } := by
  funext k
  by_cases h : k = UK.inp
  · subst h; rfl
  · simp [ls_toS, h]

theorem ls_final (y : List Bool) :
    ((fun k => if k = UK.out then y else []) : ∀ k : UK, List (BΓ UK k)) =
      ls_toS { ls_e with out := y } := by
  funext k
  by_cases h : k = UK.out
  · subst h; rfl
  · simp [ls_toS, h]

theorem ls_initList (I : Simulator) (vcode : List Bool) (x : List Bool) :
    initList (toTM (ls_F I vcode) UK.inp UK.out none) x =
      ⟨some (ls_F I vcode).start, none, ls_toS { ls_e with inp := x }⟩ := by
  rw [← ls_init]
  rfl

theorem ls_haltList (I : Simulator) (vcode : List Bool) (y : List Bool) :
    haltList (toTM (ls_F I vcode) UK.inp UK.out none) y =
      ⟨none, none, ls_toS { ls_e with out := y }⟩ := by
  rw [← ls_final]
  rfl

theorem ls_outputs (I : Simulator) (vcode : List Bool)
    (x y : List Bool) (T : ℕ)
    (h : RunsLe (ls_F I vcode) none (ls_toS { ls_e with inp := x }) none
      (ls_toS { ls_e with out := y }) T) :
    (levinSearch I vcode).Outputs x y T := by
  rw [← ls_init, ← ls_final] at h
  obtain ⟨t, ht, hr⟩ := toTM_outputs (ls_F I vcode) UK.inp UK.out none x y T h
  have e1 : x.map (Equiv.refl Bool).symm = x := by simp
  have e2 : y.map (Equiv.refl Bool).symm = y := by simp
  refine ⟨⟨⟨t, ?_⟩, ht⟩⟩
  show (flip bind (TM2.step (ls_F I vcode).code))^[t]
      (some (initList (toTM (ls_F I vcode) UK.inp UK.out none)
        (x.map (Equiv.refl Bool).symm))) =
    some (haltList (toTM (ls_F I vcode) UK.inp UK.out none) (y.map (Equiv.refl Bool).symm))
  grind

theorem ls_time (I : Simulator) (vcode : List Bool) (V : List Bool × List Bool → Bool)
    (cV qV : ℕ) (hV : ls_VH vcode V cV qV) (x : List Bool)
    (i : ℕ) (hi : (ls_out V x (2 ^ i)).isSome) :
    ∃ y T, T ≤ ls_TT I vcode.length cV qV (2 ^ i + 2 * x.length) ∧
      (levinSearch I vcode).Outputs x y T := by
  have hE := (ls_ulist_bits_len x).2
  obtain ⟨y, hy⟩ := ls_run_Lp I vcode V cV qV hV x (2 ^ i + 2 * x.length) i 0
    (by rw [Nat.zero_add]; omega) (by rw [Nat.zero_add]; exact hi)
  have hpre := ls_run_pre x
  have hi2 : i + 1 ≤ 2 ^ i := Nat.lt_two_pow_self
  refine ⟨y, 7 * x.length + 4 + (i + 1) * (ls_PC I vcode.length cV qV
    (2 ^ i + 2 * x.length) + 2), ?_,
    ls_outputs I vcode x y _ (hpre.seq hy)⟩
  have hZ : i + 1 ≤ 2 ^ i + 2 * x.length := by omega
  have := Nat.mul_le_mul_right (ls_PC I vcode.length cV qV
    (2 ^ i + 2 * x.length) + 2) hZ
  unfold ls_TT
  omega

theorem ls_out_V {V : List Bool × List Bool → Bool} {x : List Bool}
    {b : ℕ} {y : List Bool} (h : ls_out V x b = some y) : V (x, y) = true :=
  ls_fold_sound V x (fun y => V (x, y) = true) (ls_cands b) none (fun _ h => by cases h)
    (fun _ _ _ hy => (ls_acc_sound hy).1) y h

theorem ls_sound (I : Simulator) (vcode : List Bool) (V : List Bool × List Bool → Bool)
    (cV qV : ℕ) (hV : ls_VH vcode V cV qV) :
    B0001.Statements.Levin.Sound V (levinSearch I vcode) := by
  intro x y t hO
  obtain ⟨⟨⟨s, hs⟩, -⟩⟩ := hO
  have e1 : x.map (Equiv.refl Bool).symm = x := by simp
  have e2 : y.map (Equiv.refl Bool).symm = y := by simp
  have hs' : (flip bind (TM2.step (ls_F I vcode).code))^[s]
      (some ⟨some (ls_F I vcode).start, none, ls_toS { ls_e with inp := x }⟩) =
      some ⟨none, none, ls_toS { ls_e with out := y }⟩ := by
    have h1 : (flip bind (TM2.step (ls_F I vcode).code))^[s]
        (some (initList (toTM (ls_F I vcode) UK.inp UK.out none)
          (x.map (Equiv.refl Bool).symm))) =
        some (haltList (toTM (ls_F I vcode) UK.inp UK.out none)
          (y.map (Equiv.refl Bool).symm)) := hs
    rw [e1, e2, ls_initList, ls_haltList] at h1
    exact h1
  let hc : ℕ → TM2.Cfg (BΓ UK) (ls_F I vcode).L (Option Bool) := fun j =>
    ⟨some (Sum.inr (ls_Lp I vcode).start), none, ls_toS (ls_H (ulist (x.map bitCode)) j)⟩
  have r0 : ∃ T0, (flip bind (TM2.step (ls_F I vcode).code))^[T0]
      (some ⟨some (ls_F I vcode).start, none, ls_toS { ls_e with inp := x }⟩) = some (hc 0) := by
    obtain ⟨t0, -, hr0⟩ := ls_run_pre x
    exact ⟨t0, iter_liftL ls_pre (ls_Lp I vcode) t0 _ _ hr0⟩
  have h0 : ∀ j, TM2.stepAux (popTest ls_C) none (ls_toS (ls_H (ulist (x.map bitCode)) j)) =
      ⟨some (), some true, ls_toS (ls_ps (ulist (x.map bitCode)) (2 ^ j) none [] [])⟩ := by
    intro j
    have h := popTest_some ls_C none (ls_toS (ls_H (ulist (x.map bitCode)) j)) true [] rfl
    rw [ls_u_C] at h
    exact h
  have rnext : ∀ j, ls_out V x (2 ^ j) = none →
      ∃ t, (flip bind (TM2.step (ls_F I vcode).code))^[t + 1] (some (hc j)) =
        some (hc (j + 1)) := by
    intro j hj
    obtain ⟨tb, -, hrb⟩ := ls_run_body_none I vcode V cV qV hV x _ rfl j hj (some true)
    have e := iter_liftR ls_pre (ls_Lp I vcode) (tb + 1)
      ⟨some (ls_Lp I vcode).start, none, ls_toS (ls_H (ulist (x.map bitCode)) j)⟩
    rw [ls_loop_step (h0 j) hrb] at e
    exact ⟨tb, e⟩
  have racc : ∀ j y', ls_out V x (2 ^ j) = some y' →
      ∃ t, (flip bind (TM2.step (ls_F I vcode).code))^[t] (some (hc j)) =
        some ⟨none, none, ls_toS { ls_e with out := y' }⟩ := by
    intro j y' hj
    obtain ⟨tb, -, hrb⟩ := ls_run_body_some I vcode V cV qV hV x _ rfl j y' hj (some true)
    have hl : (flip bind (TM2.step (ls_Lp I vcode).code))^[1 + tb + 1]
        (some ⟨some (ls_Lp I vcode).start, none, ls_toS (ls_H (ulist (x.map bitCode)) j)⟩) =
        some ⟨none, none, ls_toS { ls_e with out := y' }⟩ :=
      loop_iter (h0 j) hrb (loop_exit (body := ls_body I vcode)
        (popTest_none ls_C none (ls_toS { ls_e with out := y' }) rfl))
    have e := iter_liftR ls_pre (ls_Lp I vcode) (1 + tb + 1)
      ⟨some (ls_Lp I vcode).start, none, ls_toS (ls_H (ulist (x.map bitCode)) j)⟩
    rw [hl] at e
    exact ⟨_, e⟩
  have reach : ∀ n, (∀ j < n, ls_out V x (2 ^ j) = none) →
      ∃ T, n ≤ T ∧ (flip bind (TM2.step (ls_F I vcode).code))^[T]
        (some ⟨some (ls_F I vcode).start, none, ls_toS { ls_e with inp := x }⟩) =
          some (hc n) := by
    intro n
    induction n with
    | zero => intro _; obtain ⟨T0, h⟩ := r0; exact ⟨T0, Nat.zero_le _, h⟩
    | succ n ih =>
        intro hn
        obtain ⟨T, hT, h⟩ := ih (fun j hj => hn j (by omega))
        obtain ⟨t, ht⟩ := rnext n (hn n (by omega))
        exact ⟨t + 1 + T, by omega, by rw [Function.iterate_add_apply, h, ht]⟩
  by_cases hex : ∃ j, (ls_out V x (2 ^ j)).isSome
  · classical
    have hj : (ls_out V x (2 ^ Nat.find hex)).isSome := Nat.find_spec hex
    have hmin : ∀ j < Nat.find hex, ls_out V x (2 ^ j) = none := fun j hj' =>
      Option.not_isSome_iff_eq_none.1 (Nat.find_min hex hj')
    obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.1 hj
    obtain ⟨T, -, hT⟩ := reach _ hmin
    obtain ⟨t', ht'⟩ := racc _ y' hy'
    have hfin : (flip bind (TM2.step (ls_F I vcode).code))^[t' + T]
        (some ⟨some (ls_F I vcode).start, none, ls_toS { ls_e with inp := x }⟩) =
        some ⟨none, none, ls_toS { ls_e with out := y' }⟩ := by
      rw [Function.iterate_add_apply, hT, ht']
    have l1 := ls_iter_le hfin hs'
    have l2 := ls_iter_le hs' hfin
    have heq : s = t' + T := by omega
    rw [heq, hfin] at hs'
    have hst := congrArg TM2.Cfg.stk (Option.some.inj hs')
    have hyy : y' = y := by simpa using congrFun hst UK.out
    rw [← hyy]
    exact ls_out_V hy'
  · obtain ⟨T, hT, h⟩ := reach (s + 1)
      (fun j _ => Option.not_isSome_iff_eq_none.1 (fun h' => hex ⟨j, h'⟩))
    have := ls_iter_le hs' h
    omega

theorem ls_TC_PB (I : Simulator) (vl cV qV : ℕ) : ls_PB (ls_TC I vl cV qV) := by
  have pid : ls_PB fun Q => Q := ls_PB_id
  have pRF : ls_PB (ls_RF I) := ⟨I.a, I.d, fun Q => le_rfl⟩
  have pR : ls_PB (ls_R I) :=
    ⟨I.a * ls_mp I.F, I.d, fun Q => le_of_eq (by unfold ls_R ls_RF; ring)⟩
  have p1 : ls_PB fun Q => Q + ls_R I Q := ls_PB_add pid pR fun Q => le_rfl
  have p2 : ls_PB fun Q => Q + ls_R I Q + 1 := ls_PB_add p1 (ls_PB_const 1) fun Q => le_rfl
  have p3 : ls_PB fun Q => (Q + ls_R I Q + 1) ^ qV := ls_PB_pow qV p2 fun Q => le_rfl
  have p4 : ls_PB fun Q => cV * (Q + ls_R I Q + 1) ^ qV :=
    ls_PB_mul (ls_PB_const cV) p3 fun Q => le_rfl
  have p5 : ls_PB fun Q => vl + Q := ls_PB_add (ls_PB_const vl) pid fun Q => le_rfl
  have p6 : ls_PB fun Q => 4 * ls_R I Q := ls_PB_mul (ls_PB_const 4) pR fun Q => le_rfl
  have p7 : ls_PB fun Q => vl + Q + 4 * ls_R I Q := ls_PB_add p5 p6 fun Q => le_rfl
  have p8 : ls_PB fun Q => vl + Q + 4 * ls_R I Q + cV * (Q + ls_R I Q + 1) ^ qV :=
    ls_PB_add p7 p4 fun Q => le_rfl
  have p9 : ls_PB fun Q => vl + Q + 4 * ls_R I Q + cV * (Q + ls_R I Q + 1) ^ qV + 1 :=
    ls_PB_add p8 (ls_PB_const 1) fun Q => le_rfl
  have p10 : ls_PB fun Q => (vl + Q + 4 * ls_R I Q + cV * (Q + ls_R I Q + 1) ^ qV + 1) ^ I.d :=
    ls_PB_pow I.d p9 fun Q => le_rfl
  have pRH : ls_PB (ls_RH I vl cV qV) := ls_PB_mul (ls_PB_const I.a) p10 fun Q => le_rfl
  have q1 : ls_PB fun Q => Q + ls_R I Q + vl := ls_PB_add p1 (ls_PB_const vl) fun Q => le_rfl
  have q2 : ls_PB fun Q => 16 * (Q + ls_R I Q + vl) :=
    ls_PB_mul (ls_PB_const 16) q1 fun Q => le_rfl
  have q3 : ls_PB fun Q => 16 * (Q + ls_R I Q + vl) + ls_RF I Q := ls_PB_add q2 pRF fun Q => le_rfl
  have q4 : ls_PB fun Q => 16 * (Q + ls_R I Q + vl) + ls_RF I Q + ls_RH I vl cV qV Q :=
    ls_PB_add q3 pRH fun Q => le_rfl
  exact ls_PB_add q4 (ls_PB_const 64) fun Q => le_rfl

theorem ls_TT_PB (I : Simulator) (vl cV qV : ℕ) : ls_PB (ls_TT I vl cV qV) := by
  have pid : ls_PB fun Z => Z := ls_PB_id
  have pT := ls_TC_PB I vl cV qV
  have pZZ : ls_PB fun Z => Z * Z := ls_PB_mul pid pid fun Z => le_rfl
  have b1 : ls_PB fun Z => 3 * Z + Z :=
    ls_PB_add (ls_PB_mul (ls_PB_const 3) pid fun Z => le_rfl) pid fun Z => le_rfl
  have b2 : ls_PB fun Z => ls_TC I vl cV qV (3 * Z + Z) := ls_PB_comp b1 pT fun Z => le_rfl
  have b3 : ls_PB fun Z => 20 * Z + 16 + ls_TC I vl cV qV (3 * Z + Z) :=
    ls_PB_add (ls_PB_add (ls_PB_mul (ls_PB_const 20) pid fun Z => le_rfl) (ls_PB_const 16)
      fun Z => le_rfl) b2 fun Z => le_rfl
  have b4 : ls_PB fun Z => Z * 2 * (20 * Z + 16 + ls_TC I vl cV qV (3 * Z + Z)) :=
    ls_PB_mul (ls_PB_mul pid (ls_PB_const 2) fun Z => le_rfl) b3 fun Z => le_rfl
  have b5 : ls_PB fun Z => Z * 2 * (20 * Z + 16 + ls_TC I vl cV qV (3 * Z + Z)) + 10 * Z + 6 :=
    ls_PB_add (ls_PB_add b4 (ls_PB_mul (ls_PB_const 10) pid fun Z => le_rfl) fun Z => le_rfl)
      (ls_PB_const 6) fun Z => le_rfl
  have c1 : ls_PB fun Z => ls_PB0 I vl cV qV Z Z := b5
  have c2 : ls_PB (ls_PC I vl cV qV) :=
    ls_PB_add (ls_PB_add (ls_PB_add c1 (ls_PB_mul (ls_PB_const 2) pZZ fun Z => le_rfl)
      fun Z => le_rfl) (ls_PB_mul (ls_PB_const 16) pid fun Z => le_rfl) fun Z => le_rfl)
      (ls_PB_const 6) fun Z => le_rfl
  have c3 : ls_PB fun Z => Z * (ls_PC I vl cV qV Z + 2) :=
    ls_PB_mul pid (ls_PB_add c2 (ls_PB_const 2) fun Z => le_rfl) fun Z => le_rfl
  exact ls_PB_add (ls_PB_add (ls_PB_mul (ls_PB_const 7) pid fun Z => le_rfl) (ls_PB_const 4)
    fun Z => le_rfl) c3 fun Z => le_rfl

theorem ls_log (f : ℕ) : ∃ i, f ≤ 2 ^ i ∧ 2 ^ i ≤ 2 * f + 1 := by
  induction f with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ f ih =>
      obtain ⟨i, h1, h2⟩ := ih
      have hp : 1 ≤ 2 ^ i := Nat.one_le_two_pow
      by_cases h : f + 1 ≤ 2 ^ i
      · exact ⟨i, h, by omega⟩
      · refine ⟨i + 1, ?_, ?_⟩ <;> rw [pow_succ] <;> omega

theorem ls_alg (c D a W Z : ℕ) (hZ : Z + 1 ≤ 2 ^ a * (2 * W)) :
    c * (Z + 1) ^ D ≤ c * 2 ^ D * 2 ^ (D * a) * W ^ D := by
  calc c * (Z + 1) ^ D ≤ c * (2 ^ a * (2 * W)) ^ D :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hZ D)
    _ = c * 2 ^ D * 2 ^ (D * a) * W ^ D := by
        rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm a D]; ring

theorem ls_prog (I : Simulator) (vcode : List Bool) (V : List Bool × List Bool → Bool)
    (cV qV : ℕ) (hV : ls_VH vcode V cV qV) :
    ∃ c0 d0 : ℕ, ∀ (x p : List Bool) (f : ℕ) (o : List ℕ),
      HaltsWithin (ofWord p) (x.map bitCode) f o → V (x, decodeBits o) = true →
      ∃ y T, T ≤ c0 * 2 ^ (d0 * p.length) * (f + x.length + 1) ^ d0 ∧
        (levinSearch I vcode).Outputs x y T := by
  obtain ⟨c, D, hcD⟩ := ls_TT_PB I vcode.length cV qV
  refine ⟨c * 2 ^ D, D, fun x p f o hh hv => ?_⟩
  obtain ⟨j, hj1, hj2⟩ := ls_log f
  have hpj : 2 ^ p.length ≤ 2 ^ (p.length + j) := Nat.pow_le_pow_right (by omega) (by omega)
  have hi : (ls_out V x (2 ^ (p.length + j))).isSome := by
    refine ls_out_some (ls_mem_word (p := p) ?_) ?_
    · have h1 := ls_num_lt p
      omega
    · have h3 : f ≤ 2 ^ (p.length + j) :=
        le_trans hj1 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [ls_acc_of hh hv h3]; rfl
  obtain ⟨y, T, hT, hO⟩ := ls_time I vcode V cV qV hV x _ hi
  refine ⟨y, T, le_trans hT (le_trans (hcD _) (ls_alg _ _ _ _ _ ?_)), hO⟩
  have hP : 1 ≤ 2 ^ p.length := Nat.one_le_two_pow
  have hPJ : 2 ^ p.length * 2 ^ j ≤ 2 ^ p.length * (2 * f + 1) := Nat.mul_le_mul_left _ hj2
  have hPW : 2 * x.length + 1 ≤ 2 ^ p.length * (2 * x.length + 1) :=
    Nat.le_mul_of_pos_left _ hP
  grind

theorem ls_complete (I : Simulator) (vcode : List Bool) (V : List Bool × List Bool → Bool)
    (cV qV : ℕ) (hV : ls_VH vcode V cV qV) (hC : CompileSpec) :
    B0001.Statements.Levin.Complete V (levinSearch I vcode) := by
  obtain ⟨c0, d0, hP⟩ := ls_prog I vcode V cV qV hV
  refine ⟨d0, fun M => ?_⟩
  obtain ⟨P, cM, -, hP2⟩ := hC M.tm Bool Bool bitCode bitCode bitCode_injective bitCode_injective
    M.eIn M.eOut
  refine ⟨c0 * 2 ^ (d0 * (toWord P).length) * (cM + 1) ^ d0, fun x w t hO hv => ?_⟩
  have hh := hP2 x w t hO
  rw [← ofWord_toWord P] at hh
  obtain ⟨y, T, hT, hY⟩ := hP x (toWord P) _ _ hh (by rw [decodeBits_bitCode]; exact hv)
  refine ⟨y, T, le_trans hT ?_, hY⟩
  have hin : cM * (t + x.length + 1) + x.length + 1 ≤ (cM + 1) * (t + x.length + 1) := by grind
  calc c0 * 2 ^ (d0 * (toWord P).length) * (cM * (t + x.length + 1) + x.length + 1) ^ d0
      ≤ c0 * 2 ^ (d0 * (toWord P).length) * ((cM + 1) * (t + x.length + 1)) ^ d0 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hin d0)
    _ = c0 * 2 ^ (d0 * (toWord P).length) * (cM + 1) ^ d0 * (t + x.length + 1) ^ d0 := by
        rw [mul_pow]; ring

theorem levinSearch_universal (I : Simulator) (hC : CompileSpec) (V : List Bool × List Bool → Bool)
    (vcode : List Bool) (hV : VCode V vcode) :
    B0001.Statements.Levin.UniversalSearcher V (levinSearch I vcode) := by
  obtain ⟨cV, qV, hVf⟩ := hV
  have hV' : ls_VH vcode V cV qV := hVf
  exact ⟨ls_sound I vcode V cV qV hV', ls_complete I vcode V cV qV hV' hC⟩

end B0001.Univ
