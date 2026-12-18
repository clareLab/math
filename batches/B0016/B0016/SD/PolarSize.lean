module

public import B0016.SD.Polarize

@[expose] public section

namespace B0016

open B0016.Statements

def Within (C : Sampler) (B : ℕ) : Prop :=
  C.instrs.length ≤ B ∧ (C.instrs.flatMap serInstr).length + C.out.length ≤ B ∧
    instrsWidth C.instrs ≤ B ∧ (∀ a ∈ C.instrs.flatMap serInstr, a ≤ B) ∧ ∀ a ∈ C.out, a ≤ B

theorem Within.mono {C : Sampler} {B B' : ℕ} (h : Within C B) (hB : B ≤ B') : Within C B' :=
  ⟨h.1.trans hB, h.2.1.trans hB, h.2.2.1.trans hB, fun a ha => (h.2.2.2.1 a ha).trans hB,
    fun a ha => (h.2.2.2.2 a ha).trans hB⟩

theorem lt_encNats_length (l : List ℕ) : ∀ a ∈ l, a < (encNats l).length := by
  induction l with
  | nil => intro a ha; simp at ha
  | cons b l ih =>
    intro a ha
    rw [encNats_cons_length]
    rcases List.mem_cons.1 ha with rfl | ha
    · omega
    · have := ih a ha
      omega

theorem within_size (C : Sampler) : Within C (Sampler.size C) := by
  have hs := size_eq C
  have h₁ := length_le_encNats (C.instrs.flatMap serInstr)
  have h₂ := instrsWidth_le_size C
  unfold instrsSize at hs
  refine ⟨by omega, by omega, h₂, fun a ha => ?_, fun a ha => ?_⟩
  · have := lt_encNats_length _ a ha
    omega
  · have := lt_encNats_length _ a ha
    omega

theorem size_le_of_within {C : Sampler} {B : ℕ} (h : Within C B) :
    Sampler.size C ≤ (B + 2) ^ 2 := by
  obtain ⟨hG, hN, -, hE, hO⟩ := h
  have h₁ := encNats_le_of_forall_le _ B hE
  have h₂ := encNats_le_of_forall_le _ B hO
  have h₃ := Nat.mul_le_mul_right (B + 1) hN
  rw [size_eq]
  unfold instrsSize
  nlinarith

theorem forall₂_flatMap_shift (k δ : ℕ) (gs : List Instr) :
    List.Forall₂ (fun a b => a ≤ b + δ) ((gs.map (shiftInstr k δ)).flatMap serInstr)
      (gs.flatMap serInstr) := by
  induction gs with
  | nil => exact .nil
  | cons g gs ih =>
    simp only [List.map_cons, List.flatMap_cons]
    exact forall₂_bump_append δ (forall₂_serInstr_shift k δ g) ih

theorem le_of_forall₂_bump {δ m : ℕ} {l' l : List ℕ}
    (h : List.Forall₂ (fun a b => a ≤ b + δ) l' l) :
    (∀ b ∈ l, b ≤ m) → ∀ a ∈ l', a ≤ m + δ := by
  induction h with
  | nil => intro _ a ha; simp at ha
  | cons hab _ ih =>
    intro hl a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · have := hl _ List.mem_cons_self
      omega
    · exact ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) a ha

theorem flatMap_drop_length_le (k : ℕ) (gs : List Instr) :
    ((gs.drop k).flatMap serInstr).length ≤ (gs.flatMap serInstr).length := by
  conv_rhs => rw [← List.take_append_drop k gs]
  rw [List.flatMap_append, List.length_append]
  omega

theorem mem_flatMap_drop {k : ℕ} {gs : List Instr} {a : ℕ}
    (h : a ∈ (gs.drop k).flatMap serInstr) : a ∈ gs.flatMap serInstr := by
  rw [List.mem_flatMap] at h ⊢
  obtain ⟨g, hg, ha⟩ := h
  exact ⟨g, List.mem_of_mem_drop hg, ha⟩

theorem within_prodS {C D : Sampler} {B₁ B₂ : ℕ} (hC : Within C B₁) (hD : Within D B₂)
    (k : ℕ) : Within (prodS k C D) (B₁ + B₂) := by
  obtain ⟨g₁, n₁, w₁, e₁, o₁⟩ := hC
  obtain ⟨g₂, n₂, w₂, e₂, o₂⟩ := hD
  have hF := forall₂_flatMap_shift k (instrsWidth C.instrs - k) (D.instrs.drop k)
  have hFl := hF.length_eq
  have hd := flatMap_drop_length_le k D.instrs
  have hδ : instrsWidth C.instrs - k ≤ B₁ := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [prodS, tailInstrs, List.length_append, List.length_map, List.length_drop]
    omega
  · simp only [prodS, tailInstrs, List.flatMap_append, List.length_append, List.length_map]
    omega
  · rw [instrsWidth_prodS]
    have := instrsWidth_drop_le k D.instrs
    omega
  · intro a ha
    simp only [prodS, tailInstrs, List.flatMap_append, List.mem_append] at ha
    rcases ha with ha | ha
    · have := e₁ a ha
      omega
    · have := le_of_forall₂_bump hF (fun b hb => e₂ b (mem_flatMap_drop hb)) a ha
      omega
  · intro a ha
    simp only [prodS, List.mem_append, List.mem_map] at ha
    rcases ha with ha | ⟨b, hb, rfl⟩
    · have := o₁ a ha
      omega
    · have := shiftIdx_le k (instrsWidth C.instrs - k) b
      have := o₂ b hb
      omega

theorem within_padS {C : Sampler} {B : ℕ} (hC : Within C B) (L : ℕ) :
    Within (padS L C) (B + L + 2) := by
  obtain ⟨g, n, w, e, o⟩ := hC
  have hs : [Instr.const false].flatMap serInstr = [1, 0] := rfl
  have h1 : instrsWidth [Instr.const false] = 1 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [padS, List.length_append, List.length_singleton]
    omega
  · simp only [padS, List.flatMap_append, hs, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil]
    omega
  · simp only [padS, instrsWidth_append, h1]
    omega
  · intro a ha
    simp only [padS, List.flatMap_append, hs, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at ha
    rcases ha with ha | rfl | rfl
    · have := e a ha
      omega
    · omega
    · omega
  · intro a ha
    simp only [padS, List.mem_append] at ha
    rcases ha with ha | ha
    · have := o a ha
      omega
    · rw [List.eq_of_mem_replicate ha]
      omega

theorem muxFold_count (w c : ℕ) (ps : List (ℕ × ℕ)) :
    ((muxFold w c ps).1.flatMap serInstr).length = 12 * ps.length := by
  induction ps generalizing w with
  | nil => rfl
  | cons p ps ih =>
    rw [muxFold_cons, List.flatMap_append, List.length_append, ih]
    simp only [muxG, serInstr, List.flatMap_cons, List.flatMap_nil, List.length_append,
      List.length_cons, List.length_nil]
    omega

theorem muxFold_entries (c m : ℕ) (ps : List (ℕ × ℕ)) (h2 : 2 ≤ m) (hc : c ≤ m)
    (hp : ∀ p ∈ ps, p.1 ≤ m ∧ p.2 ≤ m) :
    ∀ w, w + 4 * ps.length ≤ m → ∀ a ∈ (muxFold w c ps).1.flatMap serInstr, a ≤ m := by
  induction ps with
  | nil => intro w _ a ha; simp [muxFold] at ha
  | cons p ps ih =>
    intro w hw a ha
    rw [muxFold_cons, List.flatMap_append, List.mem_append] at ha
    have hp₁ := hp p List.mem_cons_self
    rw [List.length_cons] at hw
    rcases ha with ha | ha
    · simp only [muxG, serInstr, List.flatMap_cons, List.flatMap_nil, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false, List.append_nil] at ha
      omega
    · exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) (w + 4) (by omega) a ha

theorem within_muxS {Z : Sampler} {B : ℕ} (hZr : Within Z B) (L₁ L₂ : ℕ) (flip : Bool) :
    Within (muxS Z L₁ L₂ flip) (B + 13 * (L₁ + L₂) + 4) := by
  obtain ⟨g, n, w, e, o⟩ := hZr
  have hgo : ∀ i, Z.out.getD i 0 ≤ B := fun i => by
    by_cases hi : i < Z.out.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact o _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]
      omega
  have hW := muxTail_fst_length (instrsWidth Z.instrs) L₁ L₂ Z.out flip
  have hO := muxTail_snd_lt (instrsWidth Z.instrs) L₁ L₂ Z.out flip
  have hOl := muxTail_snd_length (instrsWidth Z.instrs) L₁ L₂ Z.out flip
  refine ⟨?_, ?_, ?_, ?_, fun a ha => by have := hO a ha; omega⟩
  · simp only [muxS, muxTail, List.length_append, muxFold_fst_length, List.length_map,
      List.length_range, List.length_cons, List.length_nil]
    omega
  · show ((Z.instrs ++ (muxTail (instrsWidth Z.instrs) L₁ L₂ Z.out flip).1).flatMap
      serInstr).length + (muxTail (instrsWidth Z.instrs) L₁ L₂ Z.out flip).2.length ≤ _
    rw [hOl]
    simp only [muxTail, List.flatMap_append, List.length_append, muxFold_count,
      List.length_map, List.length_range, List.flatMap_cons, List.flatMap_nil, serInstr,
      List.length_cons, List.length_nil]
    omega
  · simp only [muxS, instrsWidth_append, hW]
    omega
  · intro a ha
    simp only [muxS, muxTail, List.flatMap_append, List.mem_append, or_assoc] at ha
    rcases ha with ha | ha | ha | ha
    · have := e a ha
      omega
    · simp only [serInstr, List.flatMap_cons, List.flatMap_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, List.append_nil] at ha
      omega
    · refine muxFold_entries _ _ _ (by omega) (by omega) (fun p hp => ?_) _ ?_ a ha
      · simp only [List.mem_map, List.mem_range] at hp
        obtain ⟨r, _, rfl⟩ := hp
        exact ⟨by have := hgo r; omega, by have := hgo (L₁ + r); omega⟩
      · simp only [List.length_map, List.length_range]
        omega
    · refine muxFold_entries _ _ _ (by omega) (by split_ifs <;> omega) (fun p hp => ?_) _ ?_
        a ha
      · simp only [List.mem_map, List.mem_range] at hp
        obtain ⟨r, _, rfl⟩ := hp
        exact ⟨by have := hgo (2 * L₁ + r); omega, by have := hgo (2 * L₁ + L₂ + r); omega⟩
      · simp only [List.length_map, List.length_range, muxFold_fst_length]
        omega

theorem within_mixS {P Q : Sampler × Sampler} {B B' : ℕ} (hP₁ : Within P.1 B)
    (hP₂ : Within P.2 B) (hQ₁ : Within Q.1 B') (hQ₂ : Within Q.2 B') (k : ℕ) (flip : Bool) :
    Within (mixS k flip P Q) (17 * (B + B') + 12) := by
  have l₁ : max P.1.out.length P.2.out.length ≤ B :=
    max_le (by have := hP₁.2.1; omega) (by have := hP₂.2.1; omega)
  have l₂ : max Q.1.out.length Q.2.out.length ≤ B' :=
    max_le (by have := hQ₁.2.1; omega) (by have := hQ₂.2.1; omega)
  rw [mixS_eq_muxS]
  have hZr := within_prodS
    (within_prodS (within_padS hP₁ (max P.1.out.length P.2.out.length))
      (within_padS hP₂ (max P.1.out.length P.2.out.length)) k)
    (within_prodS (within_padS hQ₁ (max Q.1.out.length Q.2.out.length))
      (within_padS hQ₂ (max Q.1.out.length Q.2.out.length)) k) k
  exact (within_muxS hZr _ _ flip).mono (by omega)

theorem within_andS {P Q : Sampler × Sampler} {B B' : ℕ} (hP₁ : Within P.1 B)
    (hP₂ : Within P.2 B) (hQ₁ : Within Q.1 B') (hQ₂ : Within Q.2 B') (k : ℕ) :
    Within (andS k P Q).1 (17 * (B + B') + 12) ∧ Within (andS k P Q).2 (17 * (B + B') + 12) :=
  ⟨within_mixS hP₁ hP₂ hQ₁ hQ₂ k false, within_mixS hP₁ hP₂ hQ₁ hQ₂ k true⟩

theorem within_orS {P Q : Sampler × Sampler} {B B' : ℕ} (hP₁ : Within P.1 B)
    (hP₂ : Within P.2 B) (hQ₁ : Within Q.1 B') (hQ₂ : Within Q.2 B') (k : ℕ) :
    Within (orS k P Q).1 (B + B') ∧ Within (orS k P Q).2 (B + B') :=
  ⟨within_prodS hP₁ hQ₁ k, within_prodS hP₂ hQ₂ k⟩

theorem within_andPow {P : Sampler × Sampler} {B : ℕ} (h₁ : Within P.1 B) (h₂ : Within P.2 B)
    (k j : ℕ) :
    Within (andPow k j P).1 (64 ^ j * (B + 1)) ∧ Within (andPow k j P).2 (64 ^ j * (B + 1)) := by
  induction j with
  | zero =>
    rw [andPow_zero, pow_zero, one_mul]
    exact ⟨h₁.mono (by omega), h₂.mono (by omega)⟩
  | succ j ih =>
    rw [andPow_succ]
    have hX : B + 1 ≤ 64 ^ j * (B + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    have hb : 17 * (B + 64 ^ j * (B + 1)) + 12 ≤ 64 ^ (j + 1) * (B + 1) := by
      rw [pow_succ]
      nlinarith
    exact ⟨(within_mixS h₁ h₂ ih.1 ih.2 k false).mono hb,
      (within_mixS h₁ h₂ ih.1 ih.2 k true).mono hb⟩

end B0016
