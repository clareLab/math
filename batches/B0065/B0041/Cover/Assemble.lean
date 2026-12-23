module

public import B0041.Cover.Overlap
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

namespace B0041

open Finset

def cBar (d : ℕ) : ℕ := ∑ i ∈ range (d + 1), commBound d i (nTot d) (2 * c0B d + 1)

def cC (d : ℕ) : ℕ := cBar d * vBar d * (1 + (4 * aB d + 3) ^ d) + d * (2 * aB d + 1) ^ d

def cD (d : ℕ) : ℕ := 4 * (2 * cC d) ^ d

theorem commBound_self (d N lam : ℕ) (hd : 1 ≤ d) : commBound d d N lam = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, d = i + 1 := ⟨d - 1, by omega⟩
  simp [commBound]

theorem geom_le {d : ℕ} (hd : 2 ≤ d) : ∀ K : ℕ, ∑ m ∈ range K, 2 ^ (m * (d - 1)) ≤ 2 ^ (K * (d - 1))
  | 0 => by simp
  | K + 1 => by
    rw [sum_range_succ]
    have ih := geom_le hd K
    have h2 : 2 ≤ 2 ^ (d - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc ∑ m ∈ range K, 2 ^ (m * (d - 1)) + 2 ^ (K * (d - 1)) ≤ 2 * 2 ^ (K * (d - 1)) := by omega
      _ ≤ 2 ^ (d - 1) * 2 ^ (K * (d - 1)) := Nat.mul_le_mul_right _ h2
      _ = 2 ^ ((K + 1) * (d - 1)) := by rw [← pow_add]; congr 1; ring

theorem sum_Ico_scl_le {d : ℕ} (hd : 2 ≤ d) (K : ℕ) :
    ∑ j ∈ Ico 1 (K + 1), scl K j ^ (d - 1) ≤ 2 ^ (K * (d - 1)) := by
  rw [sum_Ico_eq_sum_range, show K + 1 - 1 = K by omega]
  have e : ∀ m ∈ range K, scl K (1 + m) ^ (d - 1) = 2 ^ ((K - 1 - m) * (d - 1)) := by
    intro m hm
    unfold scl
    rw [← pow_mul]
    congr 2
    omega
  rw [sum_congr rfl e, sum_range_reflect (fun m => 2 ^ (m * (d - 1))) K]
  exact geom_le hd K

section Generic

variable {Y : Type*} [DecidableEq Y] {d : ℕ} {T : Fin d → Y → Y}

theorem commApprox_biUnion {ι : Type*} [DecidableEq ι] (B : ι → Finset Y) (c : ι → ℕ) :
    ∀ I : Finset ι, (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j)) →
      (∀ i ∈ I, CommApprox T (B i) (c i)) → CommApprox T (I.biUnion B) (∑ i ∈ I, c i) := by
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro _ _
    simpa using (commApprox_empty (T := T))
  | insert i I hi ih =>
    intro hd hc
    rw [biUnion_insert, sum_insert hi]
    refine commApprox_union ?_ (hc i (mem_insert_self i I)) (ih (fun a ha b hb hab =>
      hd a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) hab)
      fun a ha => hc a (mem_insert_of_mem ha))
    rw [disjoint_biUnion_right]
    intro j hj
    exact hd i (mem_insert_self i I) j (mem_insert_of_mem hj) fun e => hi (by rw [e]; exact hj)

theorem commApprox_id (U : Finset Y) : CommApprox T U (d * U.card) := by
  refine ⟨fun _ z => z, ⟨fun _ z hz => hz, fun _ => fun a _ b _ h => h, fun _ _ _ _ => rfl⟩, ?_⟩
  unfold changeOn
  calc ∑ j, (U.filter fun z => z ≠ T j z).card ≤ ∑ _j : Fin d, U.card :=
        sum_le_sum fun j _ => card_filter_le _ _
    _ = d * U.card := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

end Generic

variable {d : ℕ} [NeZero d] {X : Type*} [Fintype X] [LinearOrder X]
  (s : Fin d → Equiv.Perm X)

noncomputable def centers (K : ℕ) : Finset (ℕ × X) :=
  (range (K + 1)).biUnion fun j => (cent s K j).image fun x => (j, x)

noncomputable def centerBound (K : ℕ) (c : ℕ × X) : ℕ :=
  commBound d (levC s c.2 (scl K c.1)) (nTot d) (2 * c0B d + 1) *
    ms (latC s c.2 (scl K c.1)) (levC s c.2 (scl K c.1)) *
      scl K c.1 ^ (d - levC s c.2 (scl K c.1) - 1)

open Classical in
noncomputable def piece (K : ℕ) (c : ℕ × X) : Finset X :=
  (region s c.2 (scl K c.1)).filter fun p =>
    ∀ c' ∈ centers s K, toLex c' < toLex c → p ∉ region s c'.2 (scl K c'.1)

open Classical in
noncomputable def prevC (K : ℕ) (c : ℕ × X) : Finset (ℕ × X) :=
  (centers s K).filter fun c' => toLex c' < toLex c ∧
    (region s c'.2 (scl K c'.1) ∩ region s c.2 (scl K c.1)).Nonempty

open Classical in
noncomputable def jOf (K : ℕ) (y : X) : ℕ :=
  if h : ∃ j, j ≤ K ∧ y ∈ cent s K j then Classical.choose h else 0

open Classical in
noncomputable def cfC (x : X) (r : ℕ) (y : X) : Fin d → ℤ :=
  if h : ∃ c, y = orbitMap s x c ∧ l1 c ≤ 3 * c1B d * r then Classical.choose h else 0

variable {s}

theorem mem_centers {K : ℕ} {c : ℕ × X} : c ∈ centers s K ↔ c.1 ≤ K ∧ c.2 ∈ cent s K c.1 := by
  unfold centers
  constructor
  · intro h
    obtain ⟨j, hj, h2⟩ := mem_biUnion.1 h
    obtain ⟨x, hx, rfl⟩ := mem_image.1 h2
    exact ⟨by have := mem_range.1 hj; omega, hx⟩
  · rintro ⟨h1, h2⟩
    exact mem_biUnion.2 ⟨c.1, mem_range.2 (by omega), mem_image.2 ⟨c.2, h2, rfl⟩⟩

theorem jOf_eq {K j : ℕ} {y : X} (hj : j ≤ K) (hy : y ∈ cent s K j) : jOf s K y = j := by
  have h : ∃ j, j ≤ K ∧ y ∈ cent s K j := ⟨j, hj, hy⟩
  unfold jOf
  rw [dite_eq_left h]
  exact cent_unique (Classical.choose_spec h).2 hy

omit [NeZero d] [Fintype X] [LinearOrder X] in
theorem cfC_spec {x y : X} {r : ℕ} (h : ∃ c, y = orbitMap s x c ∧ l1 c ≤ 3 * c1B d * r) :
    y = orbitMap s x (cfC s x r y) ∧ l1 (cfC s x r y) ≤ 3 * c1B d * r := by
  unfold cfC
  rw [dite_eq_left h]
  exact Classical.choose_spec h

theorem commApprox_piece {K : ℕ} {c : ℕ × X} (hc : c ∈ centers s K) :
    CommApprox (fun j => ⇑(s j)) (piece s K c) (centerBound s K c) := by
  obtain ⟨hcK, hcx⟩ := mem_centers.1 hc
  have hx := (cent_spec hcx).1
  have hr := one_le_scl K c.1
  set P := (prevC s K c).image Prod.snd with hPdef
  have hprev : ∀ y ∈ P, ∃ c' ∈ centers s K, c'.2 = y ∧ toLex c' < toLex c ∧
      (region s c'.2 (scl K c'.1) ∩ region s c.2 (scl K c.1)).Nonempty ∧ jOf s K y = c'.1 ∧
      (c'.1 = c.1 ∨ c'.1 + 1 = c.1) := by
    intro y hy
    obtain ⟨c', hc', rfl⟩ := mem_image.1 hy
    obtain ⟨hc'centers, hlt, hov⟩ := mem_filter.1 hc'
    obtain ⟨hc'K, hc'y⟩ := mem_centers.1 hc'centers
    have hle : c'.1 ≤ c.1 := by
      rcases Prod.Lex.toLex_lt_toLex.1 hlt with h | ⟨h, -⟩
      · exact h.le
      · exact h.le
    exact ⟨c', hc'centers, rfl, hlt, hov, jOf_eq hc'K hc'y,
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
    obtain ⟨c', hc'centers, rfl, -, hov, hj, -⟩ := hprev y hy
    obtain ⟨hc'K, hc'y⟩ := mem_centers.1 hc'centers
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
    · obtain ⟨c1, hc1mem, rfl, -, -, hj1, h31⟩ := hprev y hy
      obtain ⟨c2, hc2mem, rfl, -, -, hj2, h32⟩ := hprev y' hy'
      have he' : c.1 - jOf s K c1.2 = c.1 - jOf s K c2.2 := he
      have hjj : c1.1 = c2.1 := by omega
      obtain ⟨-, hy1⟩ := mem_centers.1 hc1mem
      obtain ⟨-, hy2⟩ := mem_centers.1 hc2mem
      rw [hjj] at hy1
      intro hdist
      have hs := hsc c1.2 hy
      rw [hj1] at hs
      refine cent_sep K c2.1 c1.2 hy1 c2.2 hy2 hne (hdist.mono s ?_)
      rw [← hjj]
      exact hs.1
  have key := commApprox_center hx hr P (fun y => scl K (jOf s K y))
      (cfC s c.2 (scl K c.1)) hP hcard
  have he : piece s K c = (region s c.2 (scl K c.1)).filter fun p =>
      ∀ y ∈ P, p ∉ region s y (scl K (jOf s K y)) := by
    ext p
    unfold piece
    simp only [mem_filter]
    refine and_congr_right fun hp => ⟨fun h y hy hpy => ?_, fun h c' hc' hlt hpc' => ?_⟩
    · obtain ⟨c', hc'centers, rfl, hlt, -, hj, -⟩ := hprev y hy
      rw [hj] at hpy
      exact h c' hc'centers hlt hpy
    · have hmem : c'.2 ∈ P := mem_image.2 ⟨c', mem_filter.2 ⟨hc', hlt, ⟨p, mem_inter.2 ⟨hpc', hp⟩⟩⟩,
        rfl⟩
      obtain ⟨hc'K, hc'y⟩ := mem_centers.1 hc'
      refine h c'.2 hmem ?_
      rw [jOf_eq hc'K hc'y]
      exact hpc'
  rw [he]
  convert key using 2
  unfold centerBound
  rfl

end B0041
