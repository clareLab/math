module

public import B0025.Lower

@[expose] public section

namespace B0025
open Finset B0023 B0023.Statements B0025.Statements

variable {M : ℕ}

section Three

def level : Bool → ℕ
  | false => 1
  | true => 2

theorem level_le (b : Bool) : level b ≤ 3 := by
  cases b <;> decide

def inner (q : Fin M × Bool) : Thresholds M 3 := Thresholds.of q.1 (level q.2) (level_le _)

def inFit (z : Ex M 3) (q : Fin M × Bool) : Prop := fits z (inner q)

def wrong (j : Fin M) (z : Ex M 3) : Prop := ∀ b, ¬ inFit z (j, b)

def live (s : Sample Unit (Ex M 3)) : Prop := ∃ c, Agrees inFit s c

open Classical in
noncomputable def witness (j : Fin M) (S : Finset (Ex M 3)) : Finset (Ex M 3) :=
  if h : ∃ z ∈ S, wrong j z then {h.choose} else ∅

theorem witness_sub {j : Fin M} {S : Finset (Ex M 3)} {z : Ex M 3} (hz : z ∈ witness j S) :
    z ∈ S := by
  unfold witness at hz
  split at hz
  · rename_i h
    rw [mem_singleton.mp hz]
    exact h.choose_spec.1
  · simp at hz

theorem witness_card (j : Fin M) (S : Finset (Ex M 3)) : (witness j S).card ≤ 1 := by
  unfold witness
  split <;> simp

theorem witness_mem {j : Fin M} {S : Finset (Ex M 3)} (h : ∃ z ∈ S, wrong j z) :
    ∃ z ∈ witness j S, z ∈ S ∧ wrong j z :=
  ⟨h.choose, by simp [witness, h], h.choose_spec⟩

theorem live_mono {s t : Sample Unit (Ex M 3)} (h : live s) (sub : ∀ i, t i ⊆ s i) : live t := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun i z hz => hc i z (sub i hz)⟩

theorem dead_of {s : Sample Unit (Ex M 3)} (h : ¬ live s) : ∀ q, ∃ z ∈ s (), ¬ inFit z q := by
  intro q
  by_contra no
  exact h ⟨fun _ => q, fun i z hz => by
    cases i
    by_contra n
    exact no ⟨z, hz, n⟩⟩

theorem one_label {S : Finset (Ex M 3)} (real : ∃ h : Thresholds M 3, ∀ z ∈ S, fits z h)
    (dead : ∀ q, ∃ z ∈ S, ¬ inFit z q) : (∀ z ∈ S, z.2 = false) ∨ (∀ z ∈ S, z.2 = true) := by
  obtain ⟨h, hf⟩ := real
  obtain ⟨j, t, ht, e⟩ := h.2
  have val : ∀ z ∈ S, cut j t z.1 = z.2 := fun z hz => by rw [← e]; exact hf z hz
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl | rfl
  · exact .inr fun z hz => by rw [← val z hz, cut_zero]
  · obtain ⟨z, hz, no⟩ := dead (j, false)
    exact absurd (val z hz) no
  · obtain ⟨z, hz, no⟩ := dead (j, true)
    exact absurd (val z hz) no
  · exact .inl fun z hz => by rw [← val z hz]; exact cut_top j z.1

theorem witnesses {S : Finset (Ex M 3)} (one : (∀ z ∈ S, z.2 = false) ∨ (∀ z ∈ S, z.2 = true))
    (dead : ∀ q, ∃ z ∈ S, ¬ inFit z q) (j : Fin M) : ∃ z ∈ S, wrong j z := by
  rcases one with neg | pos
  · obtain ⟨z, hz, no⟩ := dead (j, true)
    refine ⟨z, hz, fun b => ?_⟩
    have h2 := neg z hz
    have no' : ¬ cut j 2 z.1 = z.2 := no
    show ¬ cut j (level b) z.1 = z.2
    rw [h2, cut_false] at no' ⊢
    cases b <;> simp [level] at no' ⊢ <;> omega
  · obtain ⟨z, hz, no⟩ := dead (j, false)
    refine ⟨z, hz, fun b => ?_⟩
    have h2 := pos z hz
    have no' : ¬ cut j 1 z.1 = z.2 := no
    show ¬ cut j (level b) z.1 = z.2
    rw [h2, cut_true] at no' ⊢
    cases b <;> simp [level] at no' ⊢ <;> omega

theorem not_live {s : Sample Unit (Ex M 3)} (w : ∀ j, ∃ z ∈ s (), wrong j z) : ¬ live s := by
  rintro ⟨c, hc⟩
  obtain ⟨z, hz, hw⟩ := w (c ()).1
  exact hw (c ()).2 (hc () z hz)

open Classical in
noncomputable def keep3 (C : Compression Unit (inFit (M := M)) M) (s : Sample Unit (Ex M 3))
    (i : Unit) : Finset (Ex M 3) :=
  if live s then C.keep s i else univ.biUnion fun j => witness j (s i)

open Classical in
noncomputable def out3 (hM : 0 < M) (C : Compression Unit (inFit (M := M)) M)
    (s : Sample Unit (Ex M 3)) (i : Unit) : Thresholds M 3 :=
  if live s then inner (C.out s i)
  else if ∃ z ∈ s i, z.2 = false then Thresholds.of ⟨0, hM⟩ 3 le_rfl
  else Thresholds.of ⟨0, hM⟩ 0 (Nat.zero_le _)

theorem three (hM : 0 < M) : Nonempty (Compression Unit (fits (M := M) (N := 3)) M) := by
  have : NeZero (2 * M) := ⟨by omega⟩
  obtain ⟨A⟩ := (single_iff (2 * M) M).mpr (by omega)
  have : Nonempty (Fin M × Bool) := ⟨(⟨0, hM⟩, false)⟩
  obtain ⟨B⟩ := restrict (Fintype.equivOfCardEq (α := Fin M × Bool) (β := Fin (2 * M)) (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fin,
      Nat.mul_comm])).toEmbedding A
  obtain ⟨C⟩ := of_scheme B (inFit (M := M))
  refine ⟨⟨keep3 C, out3 hM C, ?_, ?_, ?_, ?_⟩⟩
  · intro s _ i z hz
    by_cases hl : live s
    · rw [keep3, ite_eq_left hl] at hz
      exact C.subset s hl i hz
    · rw [keep3, ite_eq_right hl] at hz
      obtain ⟨j, -, hz⟩ := mem_biUnion.mp hz
      exact witness_sub hz
  · rintro s ⟨f, hf⟩ i z hz
    cases i
    by_cases hl : live s
    · rw [out3, ite_eq_left hl]
      exact C.correct s hl () z hz
    · have one := one_label ⟨f (), hf ()⟩ (dead_of hl)
      rw [out3, ite_eq_right hl]
      by_cases hn : ∃ z ∈ s (), z.2 = false
      · rw [ite_eq_left hn, fits_of, cut_top]
        rcases one with neg | pos
        · exact (neg z hz).symm
        · obtain ⟨y, hy, hy2⟩ := hn
          rw [pos y hy] at hy2
          exact absurd hy2 (by decide)
      · rw [ite_eq_right hn, fits_of, cut_zero]
        cases hz2 : z.2
        · exact absurd ⟨z, hz, hz2⟩ hn
        · rfl
  · rintro s t ⟨f, hf⟩ kept sub
    funext i
    cases i
    by_cases hl : live s
    · have hlt : live t := live_mono hl sub
      have e := C.stays s t hl (fun i => by
        have := kept i
        rwa [keep3, ite_eq_left hl] at this) sub
      unfold out3
      rw [ite_eq_left hl, ite_eq_left hlt, e]
    · have dead := dead_of hl
      have one := one_label ⟨f (), hf ()⟩ dead
      have wt : ∀ j, ∃ z ∈ t (), z ∈ s () ∧ wrong j z := fun j => by
        obtain ⟨z, hz, hs, hw⟩ := witness_mem (witnesses one dead j)
        have : z ∈ keep3 C s () := by
          rw [keep3, ite_eq_right hl]
          exact mem_biUnion.mpr ⟨j, mem_univ _, hz⟩
        exact ⟨z, kept () this, hs, hw⟩
      have hlt : ¬ live t := not_live fun j => by
        obtain ⟨z, hz, -, hw⟩ := wt j
        exact ⟨z, hz, hw⟩
      have e : (∃ z ∈ t (), z.2 = false) ↔ (∃ z ∈ s (), z.2 = false) := by
        constructor
        · rintro ⟨z, hz, hz2⟩
          exact ⟨z, sub () hz, hz2⟩
        · rintro ⟨z, hz, hz2⟩
          obtain ⟨y, hyt, hys, -⟩ := wt ⟨0, hM⟩
          rcases one with neg | pos
          · exact ⟨y, hyt, neg y hys⟩
          · rw [pos z hz] at hz2
            exact absurd hz2 (by decide)
      unfold out3
      rw [ite_eq_right hl, ite_eq_right hlt]
      by_cases hn : ∃ z ∈ s (), z.2 = false
      · rw [ite_eq_left hn, ite_eq_left (e.mpr hn)]
      · rw [ite_eq_right hn, ite_eq_right (mt e.mp hn)]
  · intro s _
    rw [Fintype.sum_unique]
    show (keep3 C s ()).card ≤ M
    by_cases hl : live s
    · have hc := C.bound s hl
      rw [Fintype.sum_unique] at hc
      rw [keep3, ite_eq_left hl]
      exact hc
    · rw [keep3, ite_eq_right hl]
      calc _ ≤ (univ : Finset (Fin M)).card * 1 :=
            card_biUnion_le_card_mul _ _ _ fun j _ => witness_card j _
        _ = M := by simp

end Three

section Two

def dual (hM : 0 < M) : Option (Option (Fin M)) → Thresholds M 2
  | none => Thresholds.of ⟨0, hM⟩ 2 le_rfl
  | some none => Thresholds.of ⟨0, hM⟩ 0 (Nat.zero_le _)
  | some (some j) => Thresholds.of j 1 (by omega)

theorem dual_onto (hM : 0 < M) : Function.Surjective (dual hM) := by
  intro h
  obtain ⟨j, t, ht, e⟩ := h.2
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
  · refine ⟨some none, Thresholds.ext ?_⟩
    rw [e]
    funext x
    simp [dual]
  · exact ⟨some (some j), Thresholds.ext (by rw [e]; rfl)⟩
  · refine ⟨none, Thresholds.ext ?_⟩
    rw [e]
    funext x
    simp only [dual, Thresholds.of_val]
    rw [cut_top, cut_top]

theorem two_upper (hM : 0 < M) :
    Nonempty (Compression Unit (fits (M := M) (N := 2)) (M / 2 + 1)) := by
  have : NeZero (M + 2) := ⟨by omega⟩
  obtain ⟨A⟩ := (single_iff (M + 2) (M / 2 + 1)).mpr (by omega)
  obtain ⟨B⟩ := restrict
    (Fintype.equivOfCardEq (α := Option (Option (Fin M))) (β := Fin (M + 2))
      (by simp)).toEmbedding A
  obtain ⟨C⟩ := of_scheme B fun (z : Ex M 2) h => fits z (dual hM h)
  exact Compression.transfer (dual hM) (dual_onto hM) C

def unit2 : Option (Fin M) → Ex M 2
  | none => (fun _ => 1, true)
  | some i => (fun l => if i = l then 1 else 0, false)

theorem hollow2 (hM : 0 < M) : Hollow (fits (M := M) (N := 2)) unit2 := by
  constructor
  · intro h
    obtain ⟨j, t, -, e⟩ := h.2
    by_cases ht : t ≤ 1
    · refine ⟨some j, fun f => ?_⟩
      have : cut j t (unit2 (some j)).1 = false := by rw [← e]; exact f
      simp [cut_false, unit2] at this
      omega
    · refine ⟨none, fun f => ?_⟩
      have : cut j t (unit2 none).1 = true := by rw [← e]; exact f
      simp [cut_true, unit2] at this
      omega
  · intro x
    cases x with
    | none =>
      refine ⟨Thresholds.of ⟨0, hM⟩ 2 le_rfl, fun y ne => ?_⟩
      cases y with
      | none => exact absurd rfl ne
      | some l => exact fits_of.mpr (cut_top _ _)
    | some i =>
      refine ⟨Thresholds.of i 1 (by omega), fun y ne => ?_⟩
      rw [fits_of]
      cases y with
      | none => simp [unit2, cut]
      | some l =>
        have hl : l ≠ i := fun h => ne (h ▸ rfl)
        simp [unit2, cut, hl]

theorem two_lower (hM : 0 < M) {k : ℕ}
    (C : Nonempty (Compression Unit (fits (M := M) (N := 2)) k)) : (M + 1) / 2 ≤ k := by
  obtain ⟨C⟩ := C
  obtain ⟨S⟩ := of_hollow (hollow2 hM) C
  have le := S.safe.lower S.bound
  simp only [Fintype.card_unit, Fintype.card_option, Fintype.card_fin] at le
  omega

end Two

end B0025
