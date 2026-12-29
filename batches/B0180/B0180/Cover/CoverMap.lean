module

public import B0180.Cover.AssembleGrid
public import B0180.Cover.Orbit
public import B0180.Center.CenterMap
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

open B0041 B0041.Statements

namespace B0180

open Finset

section Generic

variable {Y : Type*} [DecidableEq Y] {d : ℕ} {T : Fin d → Y → Y}

open Classical in
noncomputable def blockIndex {ι : Type*} (I : Finset ι) (B : ι → Finset Y) (z : Y) : Option ι :=
  if h : ∃ i ∈ I, z ∈ B i then some (Classical.choose h) else none

def blockMaps {ι : Type*} (ts : ι → Fin d → Y → Y) : Option ι → Fin d → Y → Y
  | some i => ts i
  | none => fun _ z => z

theorem blockIndex_of_mem {ι : Type*} {I : Finset ι} {B : ι → Finset Y}
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j)) {i : ι} (hi : i ∈ I) {z : Y}
    (hz : z ∈ B i) : blockIndex I B z = some i := by
  have h : ∃ i ∈ I, z ∈ B i := ⟨i, hi, hz⟩
  unfold blockIndex
  rw [dite_eq_left h]
  obtain ⟨h1, h2⟩ := Classical.choose_spec h
  by_contra hne
  have hne' : Classical.choose h ≠ i := fun e => hne (by rw [e])
  exact Finset.disjoint_left.1 (hd _ h1 i hi hne') h2 hz

theorem blockIndex_of_not {ι : Type*} {I : Finset ι} {B : ι → Finset Y} {z : Y}
    (hz : ∀ i ∈ I, z ∉ B i) : blockIndex I B z = none := by
  unfold blockIndex
  rw [dite_eq_right]
  rintro ⟨i, hi, h⟩
  exact hz i hi h

theorem mem_of_blockIndex {ι : Type*} {I : Finset ι} {B : ι → Finset Y} {z : Y} {i : ι}
    (he : blockIndex I B z = some i) : i ∈ I ∧ z ∈ B i := by
  unfold blockIndex at he
  split_ifs at he with h
  · obtain ⟨h1, h2⟩ := Classical.choose_spec h
    rw [Option.some.inj he] at h1 h2
    exact ⟨h1, h2⟩

theorem approximatedBy_blocks {ι : Type*} [DecidableEq ι] (I : Finset ι) (B : ι → Finset Y)
    (c : ι → ℕ) (ts : ι → Fin d → Y → Y)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j))
    (h : ∀ i ∈ I, ApproximatedBy T (B i) (c i) (ts i)) (R : Finset Y) (hRB : ∀ i ∈ I, B i ⊆ R) :
    ApproximatedBy T R (∑ i ∈ I, c i + d * (R.filter fun z => ∀ i ∈ I, z ∉ B i).card)
      (fiberMap (blockIndex I B) (blockMaps ts)) := by
  set U := R.filter fun z => ∀ i ∈ I, z ∉ B i with hU
  set c' : Option ι → ℕ := fun k => k.elim (d * U.card) c with hc'
  have key := approximatedBy_fibers (T := T) (blockIndex I B) c' (blockMaps ts)
    (insert none (I.image some)) R (fun z _ => ?_) (fun k hk => ?_)
  · refine key.mono (le_of_eq ?_)
    rw [sum_insert (by simp), sum_image (fun _ _ _ _ e => Option.some.inj e)]
    simp only [hc', Option.elim]
    ring
  · by_cases hz : ∃ i ∈ I, z ∈ B i
    · obtain ⟨i, hi, hzi⟩ := hz
      rw [blockIndex_of_mem hd hi hzi]
      exact mem_insert_of_mem (mem_image_of_mem _ hi)
    · push Not at hz
      rw [blockIndex_of_not hz]
      exact mem_insert_self _ _
  · rcases mem_insert.1 hk with rfl | hk
    · have e : (R.filter fun z => blockIndex I B z = none) = U := by
        ext z
        simp only [hU, mem_filter]
        constructor
        · rintro ⟨hz, he⟩
          refine ⟨hz, fun i hi hzi => ?_⟩
          rw [blockIndex_of_mem hd hi hzi] at he
          exact Option.some_ne_none _ he
        · rintro ⟨hz, hn⟩
          exact ⟨hz, blockIndex_of_not hn⟩
      rw [e]
      refine ⟨⟨fun _ z hz => hz, fun _ _ _ _ _ he => he, fun _ _ _ _ => rfl⟩, ?_⟩
      show ∑ j, (U.filter fun z => z ≠ T j z).card ≤ d * U.card
      calc ∑ j, (U.filter fun z => z ≠ T j z).card ≤ ∑ _j : Fin d, U.card :=
            sum_le_sum fun j _ => card_filter_le _ _
        _ = d * U.card := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hk
      have e : (R.filter fun z => blockIndex I B z = some i) = B i := by
        ext z
        simp only [mem_filter]
        constructor
        · rintro ⟨-, he⟩
          exact (mem_of_blockIndex he).2
        · intro hz
          exact ⟨hRB i hi hz, blockIndex_of_mem hd hi hz⟩
      rw [e]
      exact h i hi

end Generic

variable {d : ℕ} [NeZero d] {X : Type*} [Fintype X] [LinearOrder X] (s : Fin d → Equiv.Perm X)

noncomputable def pbMap (K : ℕ) (c : ℕ × X) : Fin d → X → X :=
  centerMap s c.2 (scl K c.1) ((prevC s K c).image Prod.snd) (fun y => scl K (jOf s K y))
    (cfC s c.2 (scl K c.1))

noncomputable def coverMap (K : ℕ) : Fin d → X → X :=
  fiberMap (blockIndex (CS s K) (PB s K)) (blockMaps (pbMap s K))

variable {s}

theorem approximatedBy_PB_grid {K : ℕ} {c : ℕ × X} (hc : c ∈ CS s K) :
    ApproximatedBy (fun j => ⇑(s j)) (PB s K c) (costCGrid s K c) (pbMap s K c) := by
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
  have key := approximatedBy_center_norm hx hr P (fun y => scl K (jOf s K y))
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
  · unfold costCGrid
    rfl
  · rfl

theorem approximatedBy_univ_grid (K : ℕ) :
    ApproximatedBy (fun j => ⇑(s j)) (univ : Finset X)
      (∑ c ∈ CS s K, costCGrid s K c + d * (UX s K).card) (coverMap s K) := by
  have key := approximatedBy_blocks (T := fun j => ⇑(s j)) (CS s K) (PB s K) (costCGrid s K)
    (pbMap s K) (fun c hc c' hc' hne => PB_disjoint hc hc' hne) (fun c hc =>
          approximatedBy_PB_grid hc)
    univ (fun _ _ => subset_univ _)
  have e : (univ.filter fun z => ∀ c ∈ CS s K, z ∉ PB s K c) = UX s K := by
    ext p
    simp only [UX, mem_filter, mem_univ, true_and]
    rw [← biUnion_PB, mem_biUnion]
    constructor
    · rintro h ⟨c, hc, hp⟩
      exact h c hc hp
    · intro h c hc hp
      exact h ⟨c, hc, hp⟩
  rw [e] at key
  exact key

theorem coverMap_of_mem_PB {K : ℕ} {c : ℕ × X} (hc : c ∈ CS s K) {z : X} (hz : z ∈ PB s K c)
    (j : Fin d) : coverMap s K j z = pbMap s K c j z := by
  unfold coverMap fiberMap
  rw [blockIndex_of_mem (fun c hc c' hc' hne => PB_disjoint hc hc' hne) hc hz]
  rfl

theorem coverMap_mem_PB {K : ℕ} {c : ℕ × X} (hc : c ∈ CS s K) {z : X} (hz : z ∈ PB s K c)
    (j : Fin d) : coverMap s K j z ∈ PB s K c := by
  rw [coverMap_of_mem_PB hc hz]
  exact (approximatedBy_PB_grid hc).1.maps j z hz

theorem coverMap_of_mem_UX {K : ℕ} {z : X} (hz : z ∈ UX s K) (j : Fin d) :
    coverMap s K j z = z := by
  have hn : ∀ c ∈ CS s K, z ∉ PB s K c := by
    intro c hc hzc
    have : z ∈ covS s K (K + 1) := by
      rw [← biUnion_PB]
      exact mem_biUnion.2 ⟨c, hc, hzc⟩
    exact (mem_filter.1 hz).2 this
  unfold coverMap fiberMap
  rw [blockIndex_of_not hn]
  rfl

variable (s) in
noncomputable def scaleIndex : ℕ :=
  Nat.findGreatest (fun k => 2 ^ (k * d) * (univ.filter (IsDefect s)).card ≤ Fintype.card X)
    (Fintype.card X)

theorem bijective_coverMap (K : ℕ) (j : Fin d) : Function.Bijective (coverMap s K j) :=
  Finite.injective_iff_bijective.1 fun z z' he =>
    (approximatedBy_univ_grid (s := s) K).1.inj j (mem_univ z) (mem_univ z') he

variable (s) in
noncomputable def correction : Fin d → Equiv.Perm X := fun j =>
  if defectCount s = 0 then s j
  else Equiv.ofBijective (coverMap s (scaleIndex s) j) (bijective_coverMap _ j)

theorem correction_spec (hd : 2 ≤ d) (s : Fin d → Equiv.Perm X) :
    PairwiseCommuting (correction s) ∧
      Statements.CorrectionEstimates s (correction s) (Fintype.card X) := by
  have hcount : Statements.signedDefectCount s = (univ.filter (IsDefect s)).card := by
    rw [Statements.signedDefectCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold Statements.CorrectionEstimates
  rw [hcount]
  by_cases hD : defectCount s = 0
  · have hc : correction s = s := funext fun j => by simp [correction, hD]
    rw [hc]
    refine ⟨pairwiseCommuting_of_defect_zero s hD, ?_, fun x => ?_⟩
    · have h0 : changeCount s s = 0 := by
        rw [changeCount_eq_sum]
        simp
      rw [h0, zero_pow (by omega)]
      exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    · have hB := card_defect_le s
      rw [hD, mul_zero] at hB
      rw [hD, zero_mul, Nat.eq_zero_of_le_zero hB, zero_mul]
      exact ⟨Nat.zero_le _, Nat.zero_le _⟩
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
    set K := scaleIndex s with hK
    have hK1 : 2 ^ (K * d) * B ≤ n := Nat.findGreatest_spec (P := fun k => 2 ^ (k * d) * B ≤ n)
      (Nat.zero_le n) (by simpa using hBn)
    have hK2 : n < 2 ^ ((K + 1) * d) * B := by
      by_cases hKn : K + 1 ≤ n
      · have := Nat.findGreatest_is_greatest (P := fun k => 2 ^ (k * d) * B ≤ n)
          (Nat.lt_succ_self K) hKn
        push Not at this
        exact this
      · have h1 : K + 1 < 2 ^ (K + 1) := Nat.lt_two_pow_self
        have h2 : 2 ^ (K + 1) ≤ 2 ^ ((K + 1) * d) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ (by omega))
        have h3 : 2 ^ ((K + 1) * d) ≤ 2 ^ ((K + 1) * d) * B := Nat.le_mul_of_pos_right _ hB1
        omega
    obtain ⟨ht, hcost⟩ := approximatedBy_univ_grid (s := s) K
    have hσ : ∀ j z, correction s j z = coverMap s K j z := fun j z => by
      simp [correction, hD, hK]
    have hcomm : PairwiseCommuting (correction s) := fun i j => by
      ext z
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hσ, hσ, hσ, hσ]
      exact ht.comm i j z (mem_univ z)
    have hDB := defectCount_le_card_defect s
    rw [← hB] at hDB
    refine ⟨hcomm, ?_, fun x => ?_⟩
    · set E := changeCount s (correction s) with hE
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
      refine ⟨?_, h4⟩
      calc E ^ d ≤ (2 * cCGrid d) ^ d * n ^ (d - 1) * B := h4
        _ ≤ (2 * cCGrid d) ^ d * n ^ (d - 1) * (4 * defectCount s) :=
            Nat.mul_le_mul_left _ h5
        _ = cDGrid d * n ^ (d - 1) * defectCount s := by unfold cDGrid; ring
    · have hM1 : 1 ≤ (2 * c0B d + 1) ^ d := Nat.one_le_pow _ _ (by omega)
      by_cases hx : x ∈ UX s K
      · have ho := card_orbit_le (t := correction s) (A := {x}) (fun j z hz => by
          rw [mem_singleton] at hz ⊢
          rw [hσ, hz]
          exact coverMap_of_mem_UX hx j) (mem_singleton_self x)
        rw [card_singleton] at ho
        refine ⟨?_, (Nat.mul_le_mul (le_refl B) ho).trans (by
          rw [mul_one]
          exact hBn.trans (Nat.le_mul_of_pos_left _ hM1))⟩
        calc defectCount s * Nat.card (MulAction.orbit
              (Subgroup.closure (Set.range (correction s))) x)
            ≤ B * d.choose 2 * 1 := Nat.mul_le_mul hDB ho
          _ ≤ d.choose 2 * (2 * c0B d + 1) ^ d * n := by
            rw [mul_one, mul_comm B]
            exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hM1) hBn
      · have hxc : x ∈ (CS s K).biUnion (PB s K) := by
          rw [biUnion_PB]
          by_contra h
          exact hx (mem_filter.2 ⟨mem_univ x, h⟩)
        obtain ⟨c, hc, hxc⟩ := mem_biUnion.1 hxc
        have ho := card_orbit_le (t := correction s) (A := PB s K c) (fun j z hz => by
          rw [hσ]
          exact coverMap_mem_PB hc hz j) hxc
        have hcard := card_PB_le (s := s) (K := K) (c := c)
        have hr : scl K c.1 ^ d * B ≤ n := by
          have : scl K c.1 ^ d ≤ 2 ^ (K * d) := by
            rw [pow_mul]
            refine Nat.pow_le_pow_left ?_ d
            unfold scl
            exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
          exact (Nat.mul_le_mul_right _ this).trans hK1
        refine ⟨?_, (Nat.mul_le_mul (le_refl B) (ho.trans hcard)).trans (by
          rw [mul_comm B, mul_assoc]
          exact Nat.mul_le_mul_left _ hr)⟩
        calc defectCount s * Nat.card (MulAction.orbit
              (Subgroup.closure (Set.range (correction s))) x)
            ≤ B * d.choose 2 * ((2 * c0B d + 1) ^ d * scl K c.1 ^ d) :=
              Nat.mul_le_mul hDB (ho.trans hcard)
          _ = d.choose 2 * (2 * c0B d + 1) ^ d * (scl K c.1 ^ d * B) := by ring
          _ ≤ d.choose 2 * (2 * c0B d + 1) ^ d * n := Nat.mul_le_mul_left _ hr

end B0180
