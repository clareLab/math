module

public import B0041.Cover.Assemble

@[expose] public section

namespace B0041

open Finset

variable {d : ℕ} [NeZero d] {X : Type*} [Fintype X] [LinearOrder X]

noncomputable def uncovered (s : Fin d → Equiv.Perm X) (K : ℕ) : Finset X :=
  univ.filter fun p => p ∉ covS s K (K + 1)

variable {s : Fin d → Equiv.Perm X}

theorem piece_disjoint {K : ℕ} {c c' : ℕ × X} (hc : c ∈ centers s K) (hc' : c' ∈ centers s K)
    (hne : c ≠ c') : Disjoint (piece s K c) (piece s K c') := by
  rw [Finset.disjoint_left]
  intro p hp hp'
  unfold piece at hp hp'
  rcases lt_trichotomy (toLex c) (toLex c') with h | h | h
  · exact (mem_filter.1 hp').2 c hc h (mem_filter.1 hp).1
  · exact hne (toLex.injective h)
  · exact (mem_filter.1 hp).2 c' hc' h (mem_filter.1 hp').1

theorem biUnion_piece (K : ℕ) : (centers s K).biUnion (piece s K) = covS s K (K + 1) := by
  ext p
  constructor
  · intro hp
    obtain ⟨c, hc, hpc⟩ := mem_biUnion.1 hp
    obtain ⟨hcK, hcx⟩ := mem_centers.1 hc
    unfold piece at hpc
    exact mem_covS.2 ⟨c.1, by omega, c.2, hcx, (mem_filter.1 hpc).1⟩
  · intro hp
    obtain ⟨j', hj', y, hy, hpy⟩ := mem_covS.1 hp
    set F := (centers s K).filter fun c => p ∈ region s c.2 (scl K c.1) with hF
    have hmem : (j', y) ∈ F := mem_filter.2 ⟨mem_centers.2 ⟨by omega, hy⟩, hpy⟩
    obtain ⟨c0, hc0, hmin⟩ := exists_min_image F toLex ⟨_, hmem⟩
    obtain ⟨hc0mem, hpc0⟩ := mem_filter.1 hc0
    refine mem_biUnion.2 ⟨c0, hc0mem, ?_⟩
    unfold piece
    refine mem_filter.2 ⟨hpc0, fun c' hc' hlt hpc' => ?_⟩
    exact absurd (hmin c' (mem_filter.2 ⟨hc', hpc'⟩)) (not_le.2 hlt)

theorem commApprox_univ (K : ℕ) : CommApprox (fun j => ⇑(s j)) (univ : Finset X)
    (∑ c ∈ centers s K, centerBound s K c + d * (uncovered s K).card) := by
  have h1 := commApprox_biUnion (T := fun j => ⇑(s j)) (piece s K) (centerBound s K) (centers s K)
    (fun c hc c' hc' hne => piece_disjoint hc hc' hne) fun c hc => commApprox_piece hc
  have h2 := commApprox_id (T := fun j => ⇑(s j)) (uncovered s K)
  have hd : Disjoint ((centers s K).biUnion (piece s K)) (uncovered s K) := by
    rw [biUnion_piece, Finset.disjoint_left]
    intro p hp hpU
    exact (mem_filter.1 hpU).2 hp
  have h3 := commApprox_union hd h1 h2
  have e : (centers s K).biUnion (piece s K) ∪ uncovered s K = univ := by
    rw [biUnion_piece]
    ext p
    simp only [mem_union, mem_univ, iff_true]
    by_cases hp : p ∈ covS s K (K + 1)
    · exact Or.inl hp
    · exact Or.inr (mem_filter.2 ⟨mem_univ p, hp⟩)
  rw [e] at h3
  exact h3

theorem scl_mul_centerBound_le {K j : ℕ} {x : X} (hx : x ∈ cent s K j) :
    scl K j * centerBound s K (j, x) ≤ cBar d * vBar d * (ball s x (scl K j / 3)).card := by
  have hxc := (cent_spec hx).1
  have hr := one_le_scl K j
  have hb : levC s x (scl K j) ≤ d := lev_le_d _ _
  unfold centerBound
  dsimp only
  by_cases hbd : levC s x (scl K j) = d
  · rw [hbd, commBound_self d _ _ (NeZero.pos d)]
    simp
  · have hlt : levC s x (scl K j) < d := lt_of_le_of_ne hb hbd
    have hc : commBound d (levC s x (scl K j)) (nTot d) (2 * c0B d + 1) ≤ cBar d :=
      single_le_sum (f := fun i => commBound d i (nTot d) (2 * c0B d + 1))
          (fun _ _ => Nat.zero_le _)
        (mem_range.2 (by omega))
    have hv := ms_mul_le_ball hxc hr
    have e : scl K j ^ (d - levC s x (scl K j) - 1) * scl K j =
        scl K j ^ (d - levC s x (scl K j)) := by
      rw [← pow_succ]
      congr 1
      omega
    calc scl K j * (commBound d (levC s x (scl K j)) (nTot d) (2 * c0B d + 1) *
          ms (latC s x (scl K j)) (levC s x (scl K j)) *
            scl K j ^ (d - levC s x (scl K j) - 1))
        = commBound d (levC s x (scl K j)) (nTot d) (2 * c0B d + 1) *
            (ms (latC s x (scl K j)) (levC s x (scl K j)) *
              scl K j ^ (d - levC s x (scl K j))) := by rw [← e]; ring
      _ ≤ cBar d * (vBar d * (ball s x (scl K j / 3)).card) := Nat.mul_le_mul hc hv
      _ = cBar d * vBar d * (ball s x (scl K j / 3)).card := by ring

theorem scl_mul_sum_le (K j : ℕ) :
    scl K j * ∑ x ∈ cent s K j, centerBound s K (j, x) ≤
      cBar d * vBar d * ((cent s K j).biUnion fun x => ball s x (scl K j / 3)).card := by
  rw [mul_sum, card_biUnion (fun x hx x' hx' hne => ?_), mul_sum]
  · exact sum_le_sum fun x hx => scl_mul_centerBound_le hx
  · rw [Function.onFun, Finset.disjoint_left]
    intro p hp hp'
    have h1 := (mem_ball s).1 hp
    have h2 := (mem_ball s).1 hp'
    have h3 := Reach.trans s h1 (Reach.symm s h2)
    exact cent_sep K j x hx x' hx' hne (h3.mono s (by omega))

theorem card_balls_le_of_succ {K i : ℕ} (hi : i + 1 ≤ K) :
    ((cent s K (i + 1)).biUnion fun x => ball s x (scl K (i + 1) / 3)).card ≤
      (univ.filter (IsDefect s)).card * ((4 * aB d + 3) ^ d * scl K (i + 1) ^ d) := by
  set r := scl K (i + 1) with hr
  have hr1 : 1 ≤ r := one_le_scl K _
  have hsub : ((cent s K (i + 1)).biUnion fun x => ball s x (r / 3)) ⊆
      (univ.filter (IsDefect s)).biUnion fun β => ball s β ((2 * aB d + 1) * r) := by
    intro p hp
    obtain ⟨x, hx, hpx⟩ := mem_biUnion.1 hp
    obtain ⟨β, hβ, hxβ⟩ := exists_defect_of_not_defectFree (cent_not_defectFree hi hx)
    refine mem_biUnion.2 ⟨β, mem_filter.2 ⟨mem_univ β, hβ⟩, (mem_ball s).2 ?_⟩
    refine (Reach.trans s (Reach.symm s hxβ) ((mem_ball s).1 hpx)).mono s ?_
    have : r / 3 ≤ r := Nat.div_le_self r 3
    nlinarith
  refine (card_le_card hsub).trans ((card_reach_defect_le s _).trans (Nat.mul_le_mul_left _ ?_))
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) d

theorem card_uncovered_le (K : ℕ) :
    (uncovered s K).card ≤ (univ.filter (IsDefect s)).card * (2 * aB d + 1) ^ d := by
  have hsub : uncovered s K ⊆ (univ.filter (IsDefect s)).biUnion fun β => ball s β (aB d) := by
    intro p hp
    have hnc : ¬ DefectFree s p (aB d * scl K K) := fun hc =>
      (mem_filter.1 hp).2 (defectFree_mem_covS K K hc)
    rw [show scl K K = 1 by simp [scl], mul_one] at hnc
    obtain ⟨β, hβ, hpβ⟩ := exists_defect_of_not_defectFree hnc
    exact mem_biUnion.2 ⟨β, mem_filter.2 ⟨mem_univ β, hβ⟩, (mem_ball s).2 (Reach.symm s hpβ)⟩
  exact (card_le_card hsub).trans (card_reach_defect_le s _)

theorem sum_centers (K : ℕ) (f : ℕ × X → ℕ) :
    ∑ c ∈ centers s K, f c = ∑ j ∈ range (K + 1), ∑ x ∈ cent s K j, f (j, x) := by
  unfold centers
  rw [sum_biUnion]
  · refine sum_congr rfl fun j _ => ?_
    rw [sum_image]
    intro x _ x' _ h
    exact (Prod.mk.inj h).2
  · intro j _ j' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c hc hc'
    obtain ⟨x, -, rfl⟩ := mem_image.1 hc
    obtain ⟨x', -, h⟩ := mem_image.1 hc'
    exact hne (Prod.mk.inj h).1.symm

theorem total_le (hd : 2 ≤ d) (K : ℕ)
    (hK : 2 ^ (K * d) * (univ.filter (IsDefect s)).card ≤ Fintype.card X) :
    2 ^ K * (∑ c ∈ centers s K, centerBound s K c + d * (uncovered s K).card) ≤
      cC d * Fintype.card X := by
  set B := (univ.filter (IsDefect s)).card with hB
  set n := Fintype.card X with hn
  set C := cBar d * vBar d with hC
  have hS : ∀ j ∈ range (K + 1), 2 ^ K * ∑ x ∈ cent s K j, centerBound s K (j, x) ≤
      if j = 0 then C * n else 2 ^ K * (C * B * (4 * aB d + 3) ^ d * scl K j ^ (d - 1)) := by
    intro j hj
    have hjK : j ≤ K := by have := mem_range.1 hj; omega
    have h1 := scl_mul_sum_le (s := s) K j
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
      have h3 : scl K (i + 1) * ∑ x ∈ cent s K (i + 1), centerBound s K (i + 1, x) ≤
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
  have hsum : 2 ^ K * ∑ c ∈ centers s K, centerBound s K c ≤
      C * n + 2 ^ K * (C * B * (4 * aB d + 3) ^ d * ∑ j ∈ Ico 1 (K + 1), scl K j ^ (d - 1)) := by
    rw [sum_centers, mul_sum]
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
  have hU : 2 ^ K * (d * (uncovered s K).card) ≤ d * (2 * aB d + 1) ^ d * n := by
    have h1 := card_uncovered_le (s := s) K
    have h2 : 2 ^ K ≤ 2 ^ (K * d) := Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _
      (by omega))
    calc 2 ^ K * (d * (uncovered s K).card) ≤ 2 ^ (K * d) * (d * (B * (2 * aB d + 1) ^ d)) :=
          Nat.mul_le_mul h2 (Nat.mul_le_mul_left _ h1)
      _ = d * (2 * aB d + 1) ^ d * (2 ^ (K * d) * B) := by ring
      _ ≤ d * (2 * aB d + 1) ^ d * n := Nat.mul_le_mul_left _ hK
  calc 2 ^ K * (∑ c ∈ centers s K, centerBound s K c + d * (uncovered s K).card)
      = 2 ^ K * ∑ c ∈ centers s K, centerBound s K c + 2 ^ K * (d * (uncovered s K).card) := by ring
    _ ≤ C * n + C * (4 * aB d + 3) ^ d * n + d * (2 * aB d + 1) ^ d * n := by
        have := hsum.trans (Nat.add_le_add_left hmid _)
        omega
    _ = cC d * n := by
        unfold cC
        rw [← hC]
        ring

theorem exists_commuting_changeCount_pow_le (hd : 2 ≤ d) (s : Fin d → Equiv.Perm X) :
    ∃ σ : Fin d → Equiv.Perm X, Statements.PairwiseCommuting σ ∧
      Statements.changeCount s σ ^ d ≤ cD d * Fintype.card X ^ (d - 1) *
        Statements.defectCount s := by
  by_cases hD : Statements.defectCount s = 0
  · refine ⟨s, pairwiseCommuting_of_defect_zero s hD, ?_⟩
    have h0 : Statements.changeCount s s = 0 := by
      rw [changeCount_eq_sum]
      simp
    rw [h0, zero_pow (by omega)]
    exact Nat.zero_le _
  · set B := (univ.filter (IsDefect s)).card with hB
    set n := Fintype.card X with hn
    have hB1 : 1 ≤ B := by
      have hpos : 0 < Statements.defectCount s := Nat.pos_of_ne_zero hD
      unfold Statements.defectCount at hpos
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
    obtain ⟨t, ht, hchg⟩ := commApprox_univ (s := s) K
    obtain ⟨σ, hσ, hcomm⟩ := exists_perm_of_isCommutingOn ht
    refine ⟨σ, hcomm, ?_⟩
    set E := Statements.changeCount s σ with hE
    have hEle : E ≤ ∑ c ∈ centers s K, centerBound s K c + d * (uncovered s K).card := by
      refine le_trans (le_of_eq ?_) hchg
      rw [hE, changeCount_eq_sum]
      unfold changeOn
      refine sum_congr rfl fun j _ => ?_
      congr 1
      refine filter_congr fun x _ => ?_
      rw [hσ]
      exact ne_comm
    have hRE : 2 ^ K * E ≤ cC d * n := (Nat.mul_le_mul_left _ hEle).trans (total_le hd K hK1)
    have h1 : (2 ^ K * E) ^ d ≤ (cC d * n) ^ d := Nat.pow_le_pow_left hRE d
    have h2 : (cC d * n) ^ d ≤ cC d ^ d * n ^ (d - 1) * (2 ^ d * (2 ^ K) ^ d * B) := by
      have e : (cC d * n) ^ d = cC d ^ d * n ^ (d - 1) * n := by
        rw [mul_pow, mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
      have e2 : 2 ^ ((K + 1) * d) = 2 ^ d * (2 ^ K) ^ d := by
        rw [← pow_mul, ← pow_add]
        congr 1
        ring
      rw [e]
      rw [e2] at hK2
      exact Nat.mul_le_mul_left _ hK2.le
    have h3 : (2 ^ K) ^ d * E ^ d ≤ (2 ^ K) ^ d * ((2 * cC d) ^ d * n ^ (d - 1) * B) := by
      have := h1.trans h2
      rw [mul_pow] at this
      calc (2 ^ K) ^ d * E ^ d ≤ cC d ^ d * n ^ (d - 1) * (2 ^ d * (2 ^ K) ^ d * B) := this
        _ = (2 ^ K) ^ d * ((2 * cC d) ^ d * n ^ (d - 1) * B) := by rw [mul_pow]; ring
    have h4 := Nat.le_of_mul_le_mul_left h3 (by positivity)
    have h5 := card_defect_le s
    rw [← hB] at h5
    calc E ^ d ≤ (2 * cC d) ^ d * n ^ (d - 1) * B := h4
      _ ≤ (2 * cC d) ^ d * n ^ (d - 1) * (4 * Statements.defectCount s) :=
          Nat.mul_le_mul_left _ h5
      _ = cD d * n ^ (d - 1) * Statements.defectCount s := by unfold cD; ring

end B0041
