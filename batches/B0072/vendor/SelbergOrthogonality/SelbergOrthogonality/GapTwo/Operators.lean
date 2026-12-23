module

public import SelbergOrthogonality.GapTwo.Legendre

@[expose] public section

noncomputable section
open Real Filter

namespace Selberg.GapTwo

variable {d q : ℝ}

def Agree (l : ℝ) (f g : Phase) : Prop := ∀ e, l < e → f e = g e

def Ok (d : ℝ) (h : Phase) : Prop := h.Good d ∧ h.lexp ≤ 1

def PosSupp (h : Phase) : Prop := ∀ e ∈ h.support, 0 < e

theorem Phase.S_apply (h : Phase) (m : ℤ) (e : ℝ) :
    h.S m e = h e + if e = 1 then (m : ℝ) else 0 := by
  unfold Phase.S
  rw [Finsupp.add_apply, Finsupp.single_apply]
  by_cases he : e = 1
  · simp [he]
  · simp [he, Ne.symm he]

theorem Phase.S_S (h : Phase) (a b : ℤ) : (h.S a).S b = h.S (a + b) := by
  ext e
  simp only [Phase.S_apply]
  split_ifs <;> push_cast <;> ring

theorem Phase.S_zero (h : Phase) : h.S 0 = h := by
  ext e
  simp [Phase.S_apply]

theorem PosSupp.S {h : Phase} (hh : PosSupp h) (m : ℤ) : PosSupp (h.S m) := by
  intro e he
  rw [Finsupp.mem_support_iff, Phase.S_apply] at he
  by_cases h1 : e = 1
  · rw [h1]
    norm_num
  · rw [ite_eq_right h1, add_zero] at he
    exact hh e (Finsupp.mem_support_iff.2 he)

theorem Agree.S {l : ℝ} {f g : Phase} (h : Agree l f g) (m : ℤ) : Agree l (f.S m) (g.S m) := by
  intro e he
  rw [Phase.S_apply, Phase.S_apply, h e he]

theorem Agree.S_one {f : Phase} (m : ℤ) : Agree 1 (f.S m) f := by
  intro e he
  rw [Phase.S_apply, ite_eq_right he.ne', add_zero]

theorem Agree.symm {l : ℝ} {f g : Phase} (h : Agree l f g) : Agree l g f := fun e he => (h e he).symm

theorem T_pos (hd : 1 < d) (hq : 0 < q) {h : Phase} (hh : h.Good d) : PosSupp (Phase.T d q h) :=
  (T_spec hq hd hh).1

theorem lexpT_gt_one (hd1 : 1 < d) (hd2 : d < 2) {κ : ℝ} (hκ1 : κ ≤ 1) (hdk : 1 < d * κ) :
    1 < κ / (d * κ - 1) := by
  rw [lt_div_iff₀ (by linarith)]
  nlinarith

theorem lexpT_T {d κ : ℝ} (hdk : 1 < d * κ) : κ / (d * κ - 1) / (d * (κ / (d * κ - 1)) - 1) = κ := by
  have h1 : d * κ - 1 ≠ 0 := by linarith
  have h2 : d * (κ / (d * κ - 1)) - 1 = 1 / (d * κ - 1) := by
    field_simp
    ring
  rw [h2, div_div, mul_one_div_cancel h1, div_one]

theorem scale_T {d κ : ℝ} (hdk : 1 < d * κ) : d * (κ / (d * κ - 1)) - 1 = 1 / (d * κ - 1) := by
  have h1 : d * κ - 1 ≠ 0 := by linarith
  field_simp
  ring

namespace Op

inductive Kind
  | S (r : ℤ)
  | X (n : ℤ)

end Op

open Op in
def Op.act (d q : ℝ) : Kind → Phase → Phase
  | Kind.S r, h => h.S r
  | Kind.X n, h => Phase.T d q ((Phase.T d q h).S n)

open Op in
def Op.inv : Kind → Kind
  | Kind.S r => Kind.S (-r)
  | Kind.X n => Kind.X (-n)

def runW (d q : ℝ) : List Op.Kind → Phase → Phase
  | [], h => h
  | o :: w, h => runW d q w (Op.act d q o h)

open Op in
def Clean (d q lo : ℝ) : List Kind → Phase → Prop
  | [], _ => True
  | Kind.S r :: w, h => Clean d q lo w (h.S r)
  | Kind.X n :: w, h => Ok d h ∧ lo ≤ h.lexp ∧ Clean d q lo w (Op.act d q (Kind.X n) h)

def winv (w : List Op.Kind) : List Op.Kind := (w.map Op.inv).reverse

theorem runW_append (w₁ w₂ : List Op.Kind) (h : Phase) :
    runW d q (w₁ ++ w₂) h = runW d q w₂ (runW d q w₁ h) := by
  induction w₁ generalizing h with
  | nil => rfl
  | cons o w ih => exact ih _

theorem Clean_append (lo : ℝ) (w₁ w₂ : List Op.Kind) (h : Phase) :
    Clean d q lo (w₁ ++ w₂) h ↔ Clean d q lo w₁ h ∧ Clean d q lo w₂ (runW d q w₁ h) := by
  induction w₁ generalizing h with
  | nil => simp [Clean, runW]
  | cons o w ih =>
    cases o with
    | S r => exact ih _
    | X n =>
      simp only [List.cons_append, Clean, runW]
      rw [ih]
      tauto

theorem Clean.mono {lo lo' : ℝ} (hlo : lo' ≤ lo) :
    ∀ (w : List Op.Kind) (h : Phase), Clean d q lo w h → Clean d q lo' w h
  | [], _, _ => trivial
  | Op.Kind.S r :: w, h, hc => Clean.mono hlo w (h.S r) hc
  | Op.Kind.X _ :: w, _, ⟨h1, h2, h3⟩ => ⟨h1, le_trans hlo h2, Clean.mono hlo w _ h3⟩

section Xblock

variable (hd1 : 1 < d) (hd2 : d < 2) (hq : 0 < q)
include hd1 hd2 hq

theorem X_props {h : Phase} (hh : Ok d h) (n : ℤ) :
    Ok d (Op.act d q (Op.Kind.X n) h) ∧ (Op.act d q (Op.Kind.X n) h).lexp = h.lexp ∧
      Agree (d * h.lexp - 1) (Op.act d q (Op.Kind.X n) h) h ∧
      Op.act d q (Op.Kind.X n) h (d * h.lexp - 1) =
        h (d * h.lexp - 1) - q * C₀ d q (Phase.T d q h) * n := by
  obtain ⟨hg, hl1⟩ := hh
  have hdk : 1 < d * h.lexp := hg.2.1
  set g := Phase.T d q h with hgdef
  have hgg : g.Good d := T_good hd1 hq hg
  have hgl : g.lexp = h.lexp / (d * h.lexp - 1) := T_lexp hd1 hq hg
  have hg1 : 1 < g.lexp := by rw [hgl]; exact lexpT_gt_one hd1 hd2 hl1 hdk
  obtain ⟨hsg, hsl, hslead⟩ := agree_good hgg ((T_pos hd1 hq hg).S n) hg1 (Agree.S_one n).symm
  set s := g.S n with hsdef
  have hsdk : 1 < d * s.lexp := hsg.2.1
  have hXg : (Phase.T d q s).Good d := T_good hd1 hq hsg
  have hXl : (Phase.T d q s).lexp = h.lexp := by
    rw [T_lexp hd1 hq hsg, hsl, hgl]
    exact lexpT_T hdk
  have hscale : d * s.lexp - 1 = 1 / (d * h.lexp - 1) := by rw [hsl, hgl]; exact scale_T hdk
  have hcong := T_congr hd1 hq hsg hgg (by rw [hsl]; exact hg1) (fun e he => (Agree.S_one n e he))
  have hTT : Phase.T d q g = h := T_T hd1 hq hg
  have hdiv : 1 / (d * s.lexp - 1) = d * h.lexp - 1 := by
    rw [hscale]
    field_simp
  refine ⟨⟨hXg, hXl ▸ hl1⟩, hXl, fun e he => ?_, ?_⟩
  · show Phase.T d q s e = h e
    rw [← hTT]
    exact hcong e (by rw [hdiv]; exact he)
  · have hsl' := T_slope hd1 hq hsg hgg (e := 1) (by rw [hsl]; exact hg1)
      (fun e he => Agree.S_one n e he)
    rw [hdiv, hTT, rpow_one, hsdef, Phase.S_apply, ite_eq_left rfl,
      C₀_congr (f := g) (g := s) hsl hslead] at hsl'
    show Phase.T d q s (d * h.lexp - 1) = _
    linarith

theorem X_congr {h h' : Phase} (hh : Ok d h) (hh' : PosSupp h') {l : ℝ} (hl : l < h.lexp)
    (hag : Agree l h' h) (n : ℤ) :
    Ok d h' ∧ h'.lexp = h.lexp ∧ Agree l (Op.act d q (Op.Kind.X n) h') (Op.act d q (Op.Kind.X n) h) ∧
      Op.act d q (Op.Kind.X n) h' l - Op.act d q (Op.Kind.X n) h l =
        (q * C₀ d q ((Phase.T d q h).S n)) ^ (l / (d * h.lexp - 1)) * (q * C₀ d q h) ^ l *
          (h' l - h l) := by
  obtain ⟨hg, hl1⟩ := hh
  have hdk : 1 < d * h.lexp := hg.2.1
  obtain ⟨hg', hl', hlead'⟩ := agree_good hg hh' hl hag.symm
  set g := Phase.T d q h with hgdef
  set g' := Phase.T d q h' with hg'def
  have hgg : g.Good d := T_good hd1 hq hg
  have hgg' : g'.Good d := T_good hd1 hq hg'
  have hgl : g.lexp = h.lexp / (d * h.lexp - 1) := T_lexp hd1 hq hg
  have hg1 : 1 < g.lexp := by rw [hgl]; exact lexpT_gt_one hd1 hd2 hl1 hdk
  have hc1 := T_congr hd1 hq hg hg' hl hag.symm
  have hs1 := T_slope hd1 hq hg hg' hl hag.symm
  set ls := l / (d * h.lexp - 1) with hls
  have hls_lt : ls < g.lexp := by
    rw [hgl, hls]
    exact div_lt_div_of_pos_right hl (by linarith)
  obtain ⟨hsg, hsl, hslead⟩ := agree_good hgg ((T_pos hd1 hq hg).S n) hg1 (Agree.S_one n).symm
  have hag2 : Agree ls (g.S n) (g'.S n) := Agree.S (show Agree ls g g' from fun e he => hc1 e he) n
  have hsg' : (g'.S n).Good d := by
    obtain ⟨h1, -, -⟩ := agree_good hsg ((T_pos hd1 hq hg').S n) (by rw [hsl]; exact hls_lt) hag2
    exact h1
  have hscale : d * (g.S n).lexp - 1 = 1 / (d * h.lexp - 1) := by rw [hsl, hgl]; exact scale_T hdk
  have hdiv : ls / (d * (g.S n).lexp - 1) = l := by
    rw [hscale, hls]
    have : d * h.lexp - 1 ≠ 0 := by linarith
    field_simp
  have hc2 := T_congr hd1 hq hsg hsg' (by rw [hsl]; exact hls_lt) hag2
  have hs2 := T_slope hd1 hq hsg hsg' (e := ls) (by rw [hsl]; exact hls_lt) hag2
  rw [hdiv] at hc2 hs2
  refine ⟨⟨hg', hl' ▸ hl1⟩, hl', fun e he => (hc2 e he).symm, ?_⟩
  show Phase.T d q (g'.S n) l - Phase.T d q (g.S n) l = _
  have hSdiff : (g.S n) ls - (g'.S n) ls = g ls - g' ls := by
    rw [Phase.S_apply, Phase.S_apply]
    ring
  rw [hSdiff, hs1] at hs2
  linarith

theorem X_inv {h : Phase} (hh : Ok d h) (n : ℤ) :
    Op.act d q (Op.Kind.X (-n)) (Op.act d q (Op.Kind.X n) h) = h := by
  obtain ⟨hg, hl1⟩ := hh
  have hdk : 1 < d * h.lexp := hg.2.1
  have hgg : (Phase.T d q h).Good d := T_good hd1 hq hg
  have hg1 : 1 < (Phase.T d q h).lexp := by
    rw [T_lexp hd1 hq hg]
    exact lexpT_gt_one hd1 hd2 hl1 hdk
  obtain ⟨hsg, -, -⟩ := agree_good hgg ((T_pos hd1 hq hg).S n) hg1 (Agree.S_one n).symm
  show Phase.T d q ((Phase.T d q (Phase.T d q ((Phase.T d q h).S n))).S (-n)) = h
  rw [T_T hd1 hq hsg, Phase.S_S, add_neg_cancel, Phase.S_zero, T_T hd1 hq hg]

end Xblock

section Words

variable (hd1 : 1 < d) (hd2 : d < 2) (hq : 0 < q)
include hd1 hd2 hq

theorem runW_inv (lo : ℝ) : ∀ (w : List Op.Kind) (h : Phase), Clean d q lo w h →
    Clean d q lo (winv w) (runW d q w h) ∧ runW d q (winv w) (runW d q w h) = h
  | [], h, _ => ⟨trivial, rfl⟩
  | Op.Kind.S r :: w, h, hc => by
    obtain ⟨h1, h2⟩ := runW_inv lo w (h.S r) hc
    have hw : winv (Op.Kind.S r :: w) = winv w ++ [Op.Kind.S (-r)] := by
      simp [winv, Op.inv]
    rw [hw, Clean_append, runW_append]
    refine ⟨⟨h1, trivial⟩, ?_⟩
    show runW d q [Op.Kind.S (-r)] (runW d q (winv w) (runW d q w (h.S r))) = h
    rw [h2]
    show (h.S r).S (-r) = h
    rw [Phase.S_S, add_neg_cancel, Phase.S_zero]
  | Op.Kind.X n :: w, h, ⟨hok, hlo, hc⟩ => by
    obtain ⟨h1, h2⟩ := runW_inv lo w _ hc
    have hw : winv (Op.Kind.X n :: w) = winv w ++ [Op.Kind.X (-n)] := by
      simp [winv, Op.inv]
    obtain ⟨hok', hl', -, -⟩ := X_props hd1 hd2 hq hok n
    rw [hw, Clean_append, runW_append]
    refine ⟨⟨h1, ?_⟩, ?_⟩
    · show Clean d q lo [Op.Kind.X (-n)] (runW d q (winv w) (runW d q w (Op.act d q (Op.Kind.X n) h)))
      rw [h2]
      exact ⟨hok', hl' ▸ hlo, trivial⟩
    · show runW d q [Op.Kind.X (-n)] (runW d q (winv w) (runW d q w (Op.act d q (Op.Kind.X n) h))) = h
      rw [h2]
      exact X_inv hd1 hd2 hq hok n

theorem runW_congr (lo l : ℝ) (hl : l < lo) : ∀ (w : List Op.Kind) (h : Phase), Clean d q lo w h →
    ∃ s : ℝ, s ≠ 0 ∧ ∀ h', PosSupp h' → Agree l h' h →
      Clean d q lo w h' ∧ PosSupp (runW d q w h') ∧ Agree l (runW d q w h') (runW d q w h) ∧
        runW d q w h' l - runW d q w h l = s * (h' l - h l)
  | [], h, _ => ⟨1, one_ne_zero, fun h' hp ha => ⟨trivial, hp, ha, by simp [runW]⟩⟩
  | Op.Kind.S r :: w, h, hc => by
    obtain ⟨s, hs, H⟩ := runW_congr lo l hl w (h.S r) hc
    refine ⟨s, hs, fun h' hp ha => ?_⟩
    obtain ⟨c1, c2, c3, c4⟩ := H (h'.S r) (hp.S r) (ha.S r)
    refine ⟨c1, c2, c3, ?_⟩
    rw [show runW d q (Op.Kind.S r :: w) h' = runW d q w (h'.S r) from rfl,
      show runW d q (Op.Kind.S r :: w) h = runW d q w (h.S r) from rfl, c4,
      Phase.S_apply, Phase.S_apply]
    ring
  | Op.Kind.X n :: w, h, ⟨hok, hlo, hc⟩ => by
    obtain ⟨s, hs, H⟩ := runW_congr lo l hl w _ hc
    have hd0 : 0 < d := by linarith
    have hl' : l < h.lexp := lt_of_lt_of_le hl hlo
    set c := (q * C₀ d q ((Phase.T d q h).S n)) ^ (l / (d * h.lexp - 1)) * (q * C₀ d q h) ^ l
      with hcdef
    have hcpos : 0 < c := by
      have hg := T_good hd1 hq hok.1
      have hdk : 1 < d * h.lexp := hok.1.2.1
      have hg1 : 1 < (Phase.T d q h).lexp := by
        rw [T_lexp hd1 hq hok.1]
        exact lexpT_gt_one hd1 hd2 hok.2 hdk
      obtain ⟨hsg, -, -⟩ := agree_good hg ((T_pos hd1 hq hok.1).S n) hg1 (Agree.S_one n).symm
      have := C₀_pos hq hd0 hsg
      have := C₀_pos hq hd0 hok.1
      apply mul_pos <;> apply rpow_pos_of_pos <;> positivity
    refine ⟨s * c, mul_ne_zero hs hcpos.ne', fun h' hp ha => ?_⟩
    obtain ⟨hok', hlex, hag, hdiff⟩ := X_congr hd1 hd2 hq hok hp hl' ha n
    have hpX : PosSupp (Op.act d q (Op.Kind.X n) h') := T_pos hd1 hq ((X_props hd1 hd2 hq hok' n).1.1 |> fun _ => by
      have hg' := T_good hd1 hq hok'.1
      have hdk' : 1 < d * h'.lexp := hok'.1.2.1
      have hg1' : 1 < (Phase.T d q h').lexp := by
        rw [T_lexp hd1 hq hok'.1]
        exact lexpT_gt_one hd1 hd2 hok'.2 hdk'
      exact (agree_good hg' ((T_pos hd1 hq hok'.1).S n) hg1' (Agree.S_one n).symm).1)
    obtain ⟨c1, c2, c3, c4⟩ := H _ hpX hag
    refine ⟨⟨hok', hlex ▸ hlo, c1⟩, c2, c3, ?_⟩
    rw [show runW d q (Op.Kind.X n :: w) h' = runW d q w (Op.act d q (Op.Kind.X n) h') from rfl,
      show runW d q (Op.Kind.X n :: w) h = runW d q w (Op.act d q (Op.Kind.X n) h) from rfl, c4, hdiff]
    ring

end Words

def eseq (d : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => d * eseq d k - 1

theorem eseq_le_one (hd1 : 1 < d) (hd2 : d < 2) : ∀ k, eseq d k ≤ 1
  | 0 => le_rfl
  | k + 1 => by
    have := eseq_le_one hd1 hd2 k
    show d * eseq d k - 1 ≤ 1
    nlinarith

theorem eseq_succ_lt (hd1 : 1 < d) (hd2 : d < 2) (k : ℕ) : eseq d (k + 1) < eseq d k := by
  have := eseq_le_one hd1 hd2 k
  show d * eseq d k - 1 < eseq d k
  nlinarith

theorem eseq_bound (hd1 : 1 < d) (hd2 : d < 2) : ∀ k : ℕ, eseq d k ≤ 1 + k * (d - 2)
  | 0 => by simp [eseq]
  | k + 1 => by
    have h1 := eseq_bound hd1 hd2 k
    have h2 := eseq_le_one hd1 hd2 k
    simp only [eseq, Nat.cast_add, Nat.cast_one]
    nlinarith

theorem exists_eseq_lt (hd1 : 1 < d) (hd2 : d < 2) : ∃ k, eseq d (k + 1) < 1 / d := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (2 - d))
  refine ⟨k, lt_of_le_of_lt (eseq_bound hd1 hd2 (k + 1)) ?_⟩
  have h2 : 0 < 2 - d := by linarith
  have h3 : 0 < 1 / d := by positivity
  rw [div_lt_iff₀ h2] at hk
  push_cast
  nlinarith

theorem lexp_lead_of_top {f : Phase} {l : ℝ} (hz : ∀ e, l < e → f e = 0) (hne : f l ≠ 0) :
    f.lexp = l ∧ f.lead = f l := by
  have hmem : l ∈ f.support := Finsupp.mem_support_iff.2 hne
  have hs : f.support.Nonempty := ⟨l, hmem⟩
  have hlexp : f.lexp = l := by
    rw [Phase.lexp, dite_eq_left hs]
    refine le_antisymm (Finset.max'_le _ _ _ fun e he => ?_) (Finset.le_max' _ _ hmem)
    by_contra hc
    push Not at hc
    exact (Finsupp.mem_support_iff.1 he) (hz e hc)
  exact ⟨hlexp, by rw [Phase.lead, hlexp]⟩

def StageData (d q α : ℝ) (k : ℕ) (w : List Op.Kind) : Prop :=
  Clean d q (eseq d k) w (stdPhase d α) ∧ Ok d (runW d q w (stdPhase d α)) ∧
    (runW d q w (stdPhase d α)).lexp = eseq d k ∧ Agree (eseq d k) (runW d q w (stdPhase d α)) (stdPhase d α) ∧
      PosSupp (runW d q w (stdPhase d α))

section Stages

variable (hd1 : 1 < d) (hd2 : d < 2) (hq : 0 < q) {α : ℝ} (hα : 0 < α)
include hd1 hd2 hq hα

theorem stdPhase_pos : PosSupp (stdPhase d α) := by
  have _ := hq
  have _ := hα
  intro e he
  rw [stdPhase, Finsupp.mem_support_iff, Finsupp.single_apply] at he
  split_ifs at he with h
  · rw [← h]
    have : 0 < d := by linarith
    positivity
  · exact absurd rfl he

theorem stage_zero : StageData d q α 0 [Op.Kind.S 1] := by
  have hd0 : 0 < d := by linarith
  have hdne : (1 : ℝ) / d ≠ 1 := by
    rw [ne_eq, div_eq_one_iff_eq hd0.ne']
    linarith
  have hg0 : ∀ e, 1 / d < e → stdPhase d α e = 0 := fun e he => by
    rw [stdPhase, Finsupp.single_apply, ite_eq_right (ne_of_lt he)]
  have hrun : runW d q [Op.Kind.S 1] (stdPhase d α) = (stdPhase d α).S 1 := rfl
  have hz : ∀ e, 1 < e → (stdPhase d α).S 1 e = 0 := fun e he => by
    rw [Phase.S_apply, ite_eq_right (ne_of_gt he), add_zero]
    exact hg0 e (by
      have : 1 / d < 1 := by rw [div_lt_one hd0]; exact hd1
      linarith)
  have h1 : (stdPhase d α).S 1 1 = 1 := by
    rw [Phase.S_apply, ite_eq_left rfl, stdPhase, Finsupp.single_apply, ite_eq_right hdne]
    norm_num
  obtain ⟨hl, hlead⟩ := lexp_lead_of_top hz (by rw [h1]; exact one_ne_zero)
  rw [h1] at hlead
  have hpos : PosSupp ((stdPhase d α).S 1) := (stdPhase_pos hd1 hd2 hq hα).S 1
  refine ⟨trivial, ?_, ?_, ?_, ?_⟩ <;> rw [hrun]
  · refine ⟨⟨⟨1, Finsupp.mem_support_iff.2 (by rw [h1]; exact one_ne_zero)⟩, ?_, ?_, hpos⟩, ?_⟩
    · rw [hl]
      linarith
    · rw [hlead]
      exact one_pos
    · rw [hl]
  · rw [hl]
    rfl
  · exact Agree.S_one 1
  · exact hpos

theorem stage_step {k : ℕ} {w : List Op.Kind} (hS : StageData d q α k w) :
    ∃ A B : ℝ, B ≠ 0 ∧ ∀ n : ℤ,
      Clean d q (eseq d (k + 1)) (w ++ [Op.Kind.X n] ++ winv w) (stdPhase d α) ∧
      Agree (eseq d (k + 1)) (runW d q (w ++ [Op.Kind.X n] ++ winv w) (stdPhase d α)) (stdPhase d α) ∧
      runW d q (w ++ [Op.Kind.X n] ++ winv w) (stdPhase d α) (eseq d (k + 1)) = A + B * n ∧
      PosSupp (runW d q (w ++ [Op.Kind.X n] ++ winv w) (stdPhase d α)) := by
  have _ := hα
  obtain ⟨hc, hok, hlexp, hag, hpos⟩ := hS
  set h := runW d q w (stdPhase d α) with hh
  have hlt := eseq_succ_lt hd1 hd2 k
  obtain ⟨hcinv, hinv⟩ := runW_inv hd1 hd2 hq (eseq d k) w _ hc
  obtain ⟨s, hs, H⟩ := runW_congr hd1 hd2 hq (eseq d k) (eseq d (k + 1)) hlt (winv w) h hcinv
  have hd0 : 0 < d := by linarith
  have hC := C₀_pos hq hd0 (T_good hd1 hq hok.1)
  refine ⟨stdPhase d α (eseq d (k + 1)), -(s * (q * C₀ d q (Phase.T d q h))),
    neg_ne_zero.2 (mul_ne_zero hs (mul_pos hq hC).ne'), fun n => ?_⟩
  obtain ⟨hXok, hXl, hXag, hXc⟩ := X_props hd1 hd2 hq hok n
  have he : d * h.lexp - 1 = eseq d (k + 1) := by rw [hlexp]; rfl
  rw [he] at hXag hXc
  have hpX : PosSupp (Op.act d q (Op.Kind.X n) h) := hXok.1.2.2.2
  obtain ⟨c1, c2, c3, c4⟩ := H _ hpX hXag
  rw [hinv] at c3 c4
  have hrun : runW d q (w ++ [Op.Kind.X n] ++ winv w) (stdPhase d α) =
      runW d q (winv w) (Op.act d q (Op.Kind.X n) h) := by
    rw [runW_append, runW_append]
    rfl
  rw [hrun]
  refine ⟨?_, c3, ?_, c2⟩
  · rw [Clean_append, Clean_append, runW_append]
    exact ⟨⟨Clean.mono hlt.le w _ hc, hok, by rw [hlexp]; exact hlt.le, trivial⟩,
      Clean.mono hlt.le _ _ c1⟩
  · rw [hXc] at c4
    linarith

theorem stage_ok {k : ℕ} {w : List Op.Kind} (hlt : 1 / d < eseq d (k + 1))
    (hc : Clean d q (eseq d (k + 1)) w (stdPhase d α))
    (hag : Agree (eseq d (k + 1)) (runW d q w (stdPhase d α)) (stdPhase d α))
    (hpos : PosSupp (runW d q w (stdPhase d α)))
    (hcoef : 0 < runW d q w (stdPhase d α) (eseq d (k + 1))) : StageData d q α (k + 1) w := by
  have _ := hq
  have _ := hα
  set f := runW d q w (stdPhase d α)
  have hz : ∀ e, eseq d (k + 1) < e → f e = 0 := fun e he => by
    rw [hag e he, stdPhase, Finsupp.single_apply, ite_eq_right (by linarith)]
  obtain ⟨hl, hlead⟩ := lexp_lead_of_top hz hcoef.ne'
  have hd0 : 0 < d := by linarith
  refine ⟨hc, ⟨⟨⟨_, Finsupp.mem_support_iff.2 hcoef.ne'⟩, ?_, by rw [hlead]; exact hcoef, hpos⟩,
    by rw [hl]; exact eseq_le_one hd1 hd2 _⟩, hl, hag, hpos⟩
  rw [hl]
  rw [div_lt_iff₀ hd0] at hlt
  linarith

theorem stage_reach : ∀ k : ℕ, 1 / d < eseq d k → ∃ w, StageData d q α k w
  | 0, _ => ⟨_, stage_zero hd1 hd2 hq hα⟩
  | k + 1, hk => by
    obtain ⟨w, hw⟩ := stage_reach k (lt_of_lt_of_le hk (eseq_succ_lt hd1 hd2 k).le)
    obtain ⟨A, B, hB, H⟩ := stage_step hd1 hd2 hq hα hw
    obtain ⟨n, hn⟩ : ∃ n : ℤ, 0 < A + B * n := by
      obtain ⟨N, hN⟩ := exists_int_gt (|A| / |B|)
      refine ⟨if 0 < B then N else -N, ?_⟩
      have hBa : 0 < |B| := abs_pos.2 hB
      rw [div_lt_iff₀ hBa] at hN
      split_ifs with h
      · rw [abs_of_pos h] at hN
        nlinarith [neg_abs_le A]
      · push Not at h
        have hB' : B < 0 := lt_of_le_of_ne h hB
        rw [abs_of_neg hB'] at hN
        push_cast
        nlinarith [neg_abs_le A]
    obtain ⟨c1, c2, c3, c4⟩ := H n
    exact ⟨_, stage_ok hd1 hd2 hq hα hk c1 c2 c4 (by rw [c3]; exact hn)⟩

end Stages

theorem chain (hd1 : 1 < d) (hd2 : d < 2) (hq : 0 < q) {α : ℝ} (hα : 0 < α) :
    ∃ k : ℕ, 1 / d ≤ eseq d k ∧ eseq d (k + 1) < 1 / d ∧
      (1 / d < eseq d k → ∃ w, StageData d q α k w) ∧
      (eseq d k = 1 / d → ∃ (F : ℤ → List Op.Kind) (A B : ℝ), B ≠ 0 ∧ ∀ n : ℤ,
        Clean d q (eseq d k) (F n) (stdPhase d α) ∧ PosSupp (runW d q (F n) (stdPhase d α)) ∧
        (∀ e, 1 / d < e → runW d q (F n) (stdPhase d α) e = 0) ∧
        runW d q (F n) (stdPhase d α) (1 / d) = A + B * n) := by
  classical
  have hex := exists_eseq_lt hd1 hd2
  set k := Nat.find hex with hk
  have hk1 : eseq d (k + 1) < 1 / d := Nat.find_spec hex
  have hd0 : 0 < d := by linarith
  have hk0 : 1 / d ≤ eseq d k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h]
      show 1 / d ≤ 1
      rw [div_le_one hd0]
      linarith
    · have := Nat.find_min hex (show k - 1 < k by omega)
      rw [Nat.sub_add_cancel h] at this
      exact not_lt.1 this
  refine ⟨k, hk0, hk1, fun h => stage_reach hd1 hd2 hq hα k h, fun heq => ?_⟩
  have hkpos : k ≠ 0 := by
    intro h0
    rw [h0] at heq
    have : (1 : ℝ) / d < 1 := by rw [div_lt_one hd0]; exact hd1
    exact absurd heq (by show (1 : ℝ) ≠ 1 / d; linarith)
  obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [hj] at heq
  have hjlt : 1 / d < eseq d j := by
    have := eseq_succ_lt hd1 hd2 j
    rw [heq] at this
    exact this
  obtain ⟨w, hw⟩ := stage_reach hd1 hd2 hq hα j hjlt
  obtain ⟨A, B, hB, H⟩ := stage_step hd1 hd2 hq hα hw
  refine ⟨fun n => w ++ [Op.Kind.X n] ++ winv w, A, B, hB, fun n => ?_⟩
  obtain ⟨c1, c2, c3, c4⟩ := H n
  rw [hj]
  refine ⟨c1, c4, fun e he => ?_, ?_⟩
  · rw [c2 e (by rw [heq]; exact he), stdPhase, Finsupp.single_apply, ite_eq_right (ne_of_lt he)]
  · rw [← heq]
    exact c3

end Selberg.GapTwo
