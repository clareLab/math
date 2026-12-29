module

public import B0180.Cover.Final
public import B0180.Center.CloseGrid
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

open B0041 B0041.Statements

namespace B0180

open Finset

def cBarGrid (d : ℕ) : ℕ := ∑ i ∈ range (d + 1), cclGrid d i (nTotNorm d) (2 * c0B d + 1)

def cCGrid (d : ℕ) : ℕ :=
  cBarGrid d * vBar d * (1 + (4 * aB d + 3) ^ d) + d * (2 * aB d + 1) ^ d

def cDGrid (d : ℕ) : ℕ := 4 * (2 * cCGrid d) ^ d

theorem cclGrid_self (d N lam : ℕ) (hd : 1 ≤ d) : cclGrid d d N lam = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, d = i + 1 := ⟨d - 1, by omega⟩
  simp [cclGrid]

variable {d : ℕ} [NeZero d] {X : Type*} [Fintype X] [LinearOrder X]
  (s : Fin d → Equiv.Perm X)

noncomputable def costCGrid (K : ℕ) (c : ℕ × X) : ℕ :=
  cclGrid d (levC s c.2 (scl K c.1)) (nTotNorm d) (2 * c0B d + 1) *
    ms (latC s c.2 (scl K c.1)) (levC s c.2 (scl K c.1)) *
      scl K c.1 ^ (d - levC s c.2 (scl K c.1) - 1)

variable {s}

theorem commApprox_PB_grid {K : ℕ} {c : ℕ × X} (hc : c ∈ CS s K) :
    CommApprox (fun j => ⇑(s j)) (PB s K c) (costCGrid s K c) := by
  obtain ⟨hcK, hcx⟩ := mem_CS.1 hc
  have hx := (cent_spec hcx).1
  have hr := one_le_scl K c.1
  set P := (prevC s K c).image Prod.snd with hPdef
  have hprev : ∀ y ∈ P, ∃ c' ∈ CS s K, c'.2 = y ∧ toLex c' < toLex c ∧
      (EC s c'.2 (scl K c'.1) ∩ EC s c.2 (scl K c.1)).Nonempty ∧ jOf s K y = c'.1 ∧
      (c'.1 = c.1 ∨ c'.1 + 1 = c.1) := by
    intro y hy
    obtain ⟨c', hc', rfl⟩ := mem_image.1 hy
    obtain ⟨hc'CS, hlt, hov⟩ := mem_filter.1 hc'
    obtain ⟨hc'K, hc'y⟩ := mem_CS.1 hc'CS
    have hle : c'.1 ≤ c.1 := by
      rcases Prod.Lex.toLex_lt_toLex.1 hlt with h | ⟨h, -⟩
      · exact h.le
      · exact h.le
    exact ⟨c', hc'CS, rfl, hlt, hov, jOf_eq hc'K hc'y,
      scale_of_overlap hcK hle hcx hc'y hov⟩
  have hsc : ∀ y ∈ P, scl K c.1 ≤ scl K (jOf s K y) ∧ scl K (jOf s K y) ≤ 2 * scl K c.1 := by
    intro y hy
    obtain ⟨c', -, -, -, -, hj, h3⟩ := hprev y hy
    rw [hj]
    rcases h3 with h3 | h3
    · rw [h3]
      omega
    · refine ⟨scl_anti K (by omega), ?_⟩
      rw [← h3, scl_succ (by omega)]
  have hP : ∀ y ∈ P, DefectFree s y (aB d * scl K (jOf s K y)) ∧ scl K c.1 ≤ scl K (jOf s K y) ∧
      scl K (jOf s K y) ≤ 2 * scl K c.1 ∧ y = orbitMap s c.2 (cfC s c.2 (scl K c.1) y) ∧
      l1 (cfC s c.2 (scl K c.1) y) ≤ 3 * c1B d * scl K c.1 := by
    intro y hy
    obtain ⟨c', hc'CS, rfl, -, hov, hj, -⟩ := hprev y hy
    obtain ⟨hc'K, hc'y⟩ := mem_CS.1 hc'CS
    have hcl := (cent_spec hc'y).1
    rw [hj]
    have hs := hsc c'.2 hy
    rw [hj] at hs
    refine ⟨hcl, hs.1, hs.2, cfC_spec (exists_c_of_overlap hx hr hs.2 hov)⟩
  have hcard : P.card ≤ nNb d := by
    refine card_cubes_le hx hr P (fun y => c.1 - jOf s K y) (cfC s c.2 (scl K c.1))
      (fun y hy => ?_) (fun y hy => (hP y hy).2.2.2) (fun y hy y' hy' hne he => ?_)
    · obtain ⟨c', -, -, -, -, hj, h3⟩ := hprev y hy
      show c.1 - jOf s K y < 2
      omega
    · obtain ⟨c1, hc1CS, rfl, -, -, hj1, h31⟩ := hprev y hy
      obtain ⟨c2, hc2CS, rfl, -, -, hj2, h32⟩ := hprev y' hy'
      have he' : c.1 - jOf s K c1.2 = c.1 - jOf s K c2.2 := he
      have hjj : c1.1 = c2.1 := by omega
      obtain ⟨-, hy1⟩ := mem_CS.1 hc1CS
      obtain ⟨-, hy2⟩ := mem_CS.1 hc2CS
      rw [hjj] at hy1
      intro hnear
      have hs := hsc c1.2 hy
      rw [hj1] at hs
      refine cent_sep K c2.1 c1.2 hy1 c2.2 hy2 hne (hnear.mono s ?_)
      rw [← hjj]
      exact hs.1
  have key := commApprox_center_norm hx hr P (fun y => scl K (jOf s K y))
    (cfC s c.2 (scl K c.1)) hP hcard
  have he : PB s K c = (EC s c.2 (scl K c.1)).filter fun p =>
      ∀ y ∈ P, p ∉ EC s y (scl K (jOf s K y)) := by
    ext p
    unfold PB
    simp only [mem_filter]
    refine and_congr_right fun hp => ⟨fun h y hy hpy => ?_, fun h c' hc' hlt hpc' => ?_⟩
    · obtain ⟨c', hc'CS, rfl, hlt, -, hj, -⟩ := hprev y hy
      rw [hj] at hpy
      exact h c' hc'CS hlt hpy
    · have hmem : c'.2 ∈ P := mem_image.2 ⟨c', mem_filter.2 ⟨hc', hlt, ⟨p, mem_inter.2 ⟨hpc', hp⟩⟩⟩,
        rfl⟩
      obtain ⟨hc'K, hc'y⟩ := mem_CS.1 hc'
      refine h c'.2 hmem ?_
      rw [jOf_eq hc'K hc'y]
      exact hpc'
  rw [he]
  convert key using 2
  unfold costCGrid
  rfl

theorem commApprox_univ_grid (K : ℕ) : CommApprox (fun j => ⇑(s j)) (univ : Finset X)
    (∑ c ∈ CS s K, costCGrid s K c + d * (UX s K).card) := by
  have h1 := commApprox_biUnion (T := fun j => ⇑(s j)) (PB s K) (costCGrid s K) (CS s K)
    (fun c hc c' hc' hne => PB_disjoint hc hc' hne) fun c hc => commApprox_PB_grid hc
  have h2 := commApprox_id (T := fun j => ⇑(s j)) (UX s K)
  have hd : Disjoint ((CS s K).biUnion (PB s K)) (UX s K) := by
    rw [biUnion_PB, Finset.disjoint_left]
    intro p hp hpU
    exact (mem_filter.1 hpU).2 hp
  have h3 := commApprox_union hd h1 h2
  have e : (CS s K).biUnion (PB s K) ∪ UX s K = univ := by
    rw [biUnion_PB]
    ext p
    simp only [mem_union, mem_univ, iff_true]
    by_cases hp : p ∈ covS s K (K + 1)
    · exact Or.inl hp
    · exact Or.inr (mem_filter.2 ⟨mem_univ p, hp⟩)
  rw [e] at h3
  exact h3

theorem scl_mul_costCGrid_le {K j : ℕ} {x : X} (hx : x ∈ cent s K j) :
    scl K j * costCGrid s K (j, x) ≤ cBarGrid d * vBar d * (ball s x (scl K j / 3)).card := by
  have hxc := (cent_spec hx).1
  have hr := one_le_scl K j
  have hb : levC s x (scl K j) ≤ d := lev_le_d _ _
  unfold costCGrid
  dsimp only
  by_cases hbd : levC s x (scl K j) = d
  · rw [hbd, cclGrid_self d _ _ (NeZero.pos d)]
    simp
  · have hlt : levC s x (scl K j) < d := lt_of_le_of_ne hb hbd
    have hc : cclGrid d (levC s x (scl K j)) (nTotNorm d) (2 * c0B d + 1) ≤ cBarGrid d :=
      single_le_sum (f := fun i => cclGrid d i (nTotNorm d) (2 * c0B d + 1))
        (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))
    have hv := ms_mul_le_ball hxc hr
    have e : scl K j ^ (d - levC s x (scl K j) - 1) * scl K j =
        scl K j ^ (d - levC s x (scl K j)) := by
      rw [← pow_succ]
      congr 1
      omega
    calc scl K j * (cclGrid d (levC s x (scl K j)) (nTotNorm d) (2 * c0B d + 1) *
          ms (latC s x (scl K j)) (levC s x (scl K j)) *
            scl K j ^ (d - levC s x (scl K j) - 1))
        = cclGrid d (levC s x (scl K j)) (nTotNorm d) (2 * c0B d + 1) *
            (ms (latC s x (scl K j)) (levC s x (scl K j)) *
              scl K j ^ (d - levC s x (scl K j))) := by rw [← e]; ring
      _ ≤ cBarGrid d * (vBar d * (ball s x (scl K j / 3)).card) := Nat.mul_le_mul hc hv
      _ = cBarGrid d * vBar d * (ball s x (scl K j / 3)).card := by ring

theorem scl_mul_sum_grid_le (K j : ℕ) :
    scl K j * ∑ x ∈ cent s K j, costCGrid s K (j, x) ≤
      cBarGrid d * vBar d * ((cent s K j).biUnion fun x => ball s x (scl K j / 3)).card := by
  rw [mul_sum, card_biUnion (fun x hx x' hx' hne => ?_), mul_sum]
  · exact sum_le_sum fun x hx => scl_mul_costCGrid_le hx
  · rw [Function.onFun, Finset.disjoint_left]
    intro p hp hp'
    have h1 := (mem_ball s).1 hp
    have h2 := (mem_ball s).1 hp'
    have h3 := Reach.trans s h1 (Reach.symm s h2)
    exact cent_sep K j x hx x' hx' hne (h3.mono s (by omega))

theorem total_le_grid (hd : 2 ≤ d) (K : ℕ)
    (hK : 2 ^ (K * d) * (univ.filter (IsDefect s)).card ≤ Fintype.card X) :
    2 ^ K * (∑ c ∈ CS s K, costCGrid s K c + d * (UX s K).card) ≤ cCGrid d * Fintype.card X := by
  set B := (univ.filter (IsDefect s)).card with hB
  set n := Fintype.card X with hn
  set C := cBarGrid d * vBar d with hC
  have hS : ∀ j ∈ range (K + 1), 2 ^ K * ∑ x ∈ cent s K j, costCGrid s K (j, x) ≤
      if j = 0 then C * n else 2 ^ K * (C * B * (4 * aB d + 3) ^ d * scl K j ^ (d - 1)) := by
    intro j hj
    have hjK : j ≤ K := by have := mem_range.1 hj; omega
    have h1 := scl_mul_sum_grid_le (s := s) K j
    by_cases hj0 : j = 0
    · rw [ite_eq_left hj0]
      subst hj0
      have e : scl K 0 = 2 ^ K := by simp [scl]
      rw [e] at h1
      refine h1.trans (Nat.mul_le_mul_left _ ?_)
      exact card_le_univ _
    · rw [ite_eq_right hj0]
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have h2 := card_balls_le_of_succ (s := s) hjK
      have h3 : scl K (i + 1) * ∑ x ∈ cent s K (i + 1), costCGrid s K (i + 1, x) ≤
          scl K (i + 1) * (C * B * (4 * aB d + 3) ^ d * scl K (i + 1) ^ (d - 1)) := by
        refine h1.trans ?_
        have e : scl K (i + 1) * scl K (i + 1) ^ (d - 1) = scl K (i + 1) ^ d := by
          rw [← pow_succ']
          congr 1
          omega
        calc C * ((cent s K (i + 1)).biUnion fun x => ball s x (scl K (i + 1) / 3)).card
            ≤ C * (B * ((4 * aB d + 3) ^ d * scl K (i + 1) ^ d)) := Nat.mul_le_mul_left _ h2
          _ = scl K (i + 1) * (C * B * (4 * aB d + 3) ^ d * scl K (i + 1) ^ (d - 1)) := by
              rw [← e]
              ring
      have h4 := Nat.le_of_mul_le_mul_left h3 (one_le_scl K _)
      exact Nat.mul_le_mul_left _ h4
  have hsum : 2 ^ K * ∑ c ∈ CS s K, costCGrid s K c ≤
      C * n + 2 ^ K * (C * B * (4 * aB d + 3) ^ d * ∑ j ∈ Ico 1 (K + 1), scl K j ^ (d - 1)) := by
    rw [sum_CS, mul_sum]
    refine (sum_le_sum hS).trans (le_of_eq ?_)
    rw [sum_range_succ', ite_eq_left rfl, add_comm, mul_sum, mul_sum]
    congr 1
    rw [sum_Ico_eq_sum_range, show K + 1 - 1 = K by omega]
    refine sum_congr rfl fun i _ => ?_
    rw [ite_eq_right (Nat.succ_ne_zero i), add_comm 1 i]
  have hgeo := sum_Ico_scl_le hd K
  have hpow : 2 ^ K * 2 ^ (K * (d - 1)) = 2 ^ (K * d) := by
    rw [← pow_add]
    congr 1
    have : 1 ≤ d := by omega
    calc K + K * (d - 1) = K * (1 + (d - 1)) := by ring
      _ = K * d := by congr 1; omega
  have hmid : 2 ^ K * (C * B * (4 * aB d + 3) ^ d * ∑ j ∈ Ico 1 (K + 1), scl K j ^ (d - 1)) ≤
      C * (4 * aB d + 3) ^ d * n := by
    calc 2 ^ K * (C * B * (4 * aB d + 3) ^ d * ∑ j ∈ Ico 1 (K + 1), scl K j ^ (d - 1))
        ≤ 2 ^ K * (C * B * (4 * aB d + 3) ^ d * 2 ^ (K * (d - 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hgeo)
      _ = C * (4 * aB d + 3) ^ d * (2 ^ (K * d) * B) := by rw [← hpow]; ring
      _ ≤ C * (4 * aB d + 3) ^ d * n := Nat.mul_le_mul_left _ hK
  have hU : 2 ^ K * (d * (UX s K).card) ≤ d * (2 * aB d + 1) ^ d * n := by
    have h1 := card_UX_le (s := s) K
    have h2 : 2 ^ K ≤ 2 ^ (K * d) := Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _
      (by omega))
    calc 2 ^ K * (d * (UX s K).card) ≤ 2 ^ (K * d) * (d * (B * (2 * aB d + 1) ^ d)) :=
          Nat.mul_le_mul h2 (Nat.mul_le_mul_left _ h1)
      _ = d * (2 * aB d + 1) ^ d * (2 ^ (K * d) * B) := by ring
      _ ≤ d * (2 * aB d + 1) ^ d * n := Nat.mul_le_mul_left _ hK
  calc 2 ^ K * (∑ c ∈ CS s K, costCGrid s K c + d * (UX s K).card)
      = 2 ^ K * ∑ c ∈ CS s K, costCGrid s K c + 2 ^ K * (d * (UX s K).card) := by ring
    _ ≤ C * n + C * (4 * aB d + 3) ^ d * n + d * (2 * aB d + 1) ^ d * n := by
        have := hsum.trans (Nat.add_le_add_left hmid _)
        omega
    _ = cCGrid d * n := by
        unfold cCGrid
        rw [← hC]
        ring

theorem upper_bound_grid (hd : 2 ≤ d) (s : Fin d → Equiv.Perm X) :
    ∃ σ : Fin d → Equiv.Perm X, PairwiseCommuting σ ∧
      changeCount s σ ^ d ≤ cDGrid d * Fintype.card X ^ (d - 1) *
        defectCount s := by
  by_cases hD : defectCount s = 0
  · refine ⟨s, pairwiseCommuting_of_defect_zero s hD, ?_⟩
    have h0 : changeCount s s = 0 := by
      rw [changeCount_eq_sum]
      simp
    rw [h0, zero_pow (by omega)]
    exact Nat.zero_le _
  · set B := (univ.filter (IsDefect s)).card with hB
    set n := Fintype.card X with hn
    have hB1 : 1 ≤ B := by
      have hpos : 0 < defectCount s := Nat.pos_of_ne_zero hD
      unfold defectCount at hpos
      rw [Nat.card_eq_fintype_card] at hpos
      obtain ⟨⟨⟨x, i, j⟩, hij, hne⟩⟩ := Fintype.card_pos_iff.1 hpos
      refine card_pos.2 ⟨x, mem_filter.2 ⟨mem_univ x, i, j, hij, true, true, ?_⟩⟩
      simpa using hne
    have hBn : B ≤ n := card_le_univ _
    set K := Nat.findGreatest (fun k => 2 ^ (k * d) * B ≤ n) n with hK
    have hK1 : 2 ^ (K * d) * B ≤ n := Nat.findGreatest_spec (P := fun k => 2 ^ (k * d) * B ≤ n)
      (Nat.zero_le n) (by simpa using hBn)
    have hK2 : n < 2 ^ ((K + 1) * d) * B := by
      by_cases hKn : K + 1 ≤ n
      · have := Nat.findGreatest_is_greatest (Nat.lt_succ_self K) hKn
        push Not at this
        exact this
      · have h1 : K + 1 < 2 ^ (K + 1) := Nat.lt_two_pow_self
        have h2 : 2 ^ (K + 1) ≤ 2 ^ ((K + 1) * d) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ (by omega))
        have h3 : 2 ^ ((K + 1) * d) ≤ 2 ^ ((K + 1) * d) * B := Nat.le_mul_of_pos_right _ hB1
        omega
    obtain ⟨t, ht, hcost⟩ := commApprox_univ_grid (s := s) K
    obtain ⟨σ, hσ, hcomm⟩ := exists_perm_of_isCommutingOn ht
    refine ⟨σ, hcomm, ?_⟩
    set E := changeCount s σ with hE
    have hEle : E ≤ ∑ c ∈ CS s K, costCGrid s K c + d * (UX s K).card := by
      refine le_trans (le_of_eq ?_) hcost
      rw [hE, changeCount_eq_sum]
      unfold cost
      refine sum_congr rfl fun j _ => ?_
      congr 1
      refine filter_congr fun x _ => ?_
      rw [hσ]
      exact ne_comm
    have hRE : 2 ^ K * E ≤ cCGrid d * n :=
      (Nat.mul_le_mul_left _ hEle).trans (total_le_grid hd K hK1)
    have h1 : (2 ^ K * E) ^ d ≤ (cCGrid d * n) ^ d := Nat.pow_le_pow_left hRE d
    have h2 : (cCGrid d * n) ^ d ≤ cCGrid d ^ d * n ^ (d - 1) * (2 ^ d * (2 ^ K) ^ d * B) := by
      have e : (cCGrid d * n) ^ d = cCGrid d ^ d * n ^ (d - 1) * n := by
        rw [mul_pow, mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
      have e2 : 2 ^ ((K + 1) * d) = 2 ^ d * (2 ^ K) ^ d := by
        rw [← pow_mul, ← pow_add]
        congr 1
        ring
      rw [e]
      rw [e2] at hK2
      exact Nat.mul_le_mul_left _ hK2.le
    have h3 : (2 ^ K) ^ d * E ^ d ≤ (2 ^ K) ^ d * ((2 * cCGrid d) ^ d * n ^ (d - 1) * B) := by
      have := h1.trans h2
      rw [mul_pow] at this
      calc (2 ^ K) ^ d * E ^ d ≤ cCGrid d ^ d * n ^ (d - 1) * (2 ^ d * (2 ^ K) ^ d * B) := this
        _ = (2 ^ K) ^ d * ((2 * cCGrid d) ^ d * n ^ (d - 1) * B) := by rw [mul_pow]; ring
    have h4 := Nat.le_of_mul_le_mul_left h3 (by positivity)
    have h5 := card_defect_le s
    rw [← hB] at h5
    calc E ^ d ≤ (2 * cCGrid d) ^ d * n ^ (d - 1) * B := h4
      _ ≤ (2 * cCGrid d) ^ d * n ^ (d - 1) * (4 * defectCount s) :=
          Nat.mul_le_mul_left _ h5
      _ = cDGrid d * n ^ (d - 1) * defectCount s := by unfold cDGrid; ring

end B0180
