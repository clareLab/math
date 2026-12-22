import B0004.VectorLogic
import B0004.Statements.Vector

namespace B0004

open Finset Statements

section VecMain

variable (I : VecInst) (k : ℕ)

def vencode (A : Fin k → Fin (I.cols.length + 1)) : VS I k → Bool
  | .one => true
  | .sel a p => decide (p = A a)
  | .pre a p => decide (A a ≤ p)

lemma tgt_xor (l : VS I k → Bool) (A : Fin k → Fin (I.cols.length + 1)) (hone : l .one = true)
    (hsel : ∀ a p, l (.sel a p) = decide (p = A a)) (i : Fin I.h) :
    xorL l (tgtEq I k i).1 = (true ^^ xorL (fun a => cval I (A a) i) (List.finRange k)) := by
  simp only [tgtEq, xorL_cons, hone, xorL_flatMap, xorL_map]
  congr 2
  funext a
  have h : (fun p : Fin I.cols.length => l (.sel a p.succ)) = fun p => decide (p.succ = A a) :=
    funext fun p => hsel a p.succ
  rw [h, xor_sel]

lemma parity_group (A : Fin k → Fin (I.cols.length + 1)) (i : Fin I.h) :
    (if xorL (fun a => cval I (A a) i) (List.finRange k) then (1 : ZMod 2) else 0) =
      ∑ p : Fin I.cols.length, if I.cols.get p i = true then
        ((univ.filter fun a => A a = p.succ).card : ZMod 2) else 0 := by
  rw [xorL_zmod, ← Fin.sum_univ_def]
  simp only [cval_zmod]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  split_ifs with hc
  · rw [natCast_card_filter]
    apply sum_congr rfl
    intro a _
    simp [hc]
  · apply sum_eq_zero
    intro a _
    rw [if_neg]
    rintro ⟨_, h⟩
    exact hc h

lemma sum_S (S : Finset (Fin I.cols.length)) (i : Fin I.h) :
    (∑ p : Fin I.cols.length, if I.cols.get p i = true then
      (if p ∈ S then (1 : ZMod 2) else 0) else 0) =
      ((S.filter fun p => I.cols.get p i = true).card : ZMod 2) := by
  rw [natCast_card_filter]
  rw [← sum_subset (subset_univ S) (f := fun p => if I.cols.get p i = true then
    (if p ∈ S then (1 : ZMod 2) else 0) else 0)]
  · apply sum_congr rfl
    intro p hp
    simp [hp]
  · intro p _ hp
    simp [hp]

lemma bool_of_zmod {b : Bool} {P : Prop} [Decidable P]
    (h : (if b then (1 : ZMod 2) else 0) = if P then 1 else 0) : b = decide P := by
  by_cases hP : P
  · rw [if_pos hP] at h
    cases b
    · simp at h
    · simp [hP]
  · rw [if_neg hP] at h
    cases b
    · simp [hP]
    · simp at h

lemma vencode_eqsOK (A : Fin k → Fin (I.cols.length + 1))
    (htgt : ∀ i, xorL (fun a => cval I (A a) i) (List.finRange k) = I.target i) :
    EqsOK (vecSystem I k) (vencode I k A) := by
  intro q hq
  rcases veqs_cases I k q hq with rfl | ⟨a, p, rfl⟩ | ⟨a, rfl⟩ | ⟨i, rfl⟩
  · rfl
  · simp only [vPrefixEq]
    split_ifs with h0
    · show (decide (A a ≤ p) ^^ (decide (p = A a) ^^ false)) = false
      have e1 : decide (A a ≤ p) = decide (p = A a) := by
        apply decide_eq_decide.mpr
        rw [Fin.le_iff_val_le_val, Fin.ext_iff, h0]
        omega
      rw [e1]
      cases decide (p = A a) <;> rfl
    · show (decide (A a ≤ p) ^^ (decide (A a ≤ predPos p) ^^ (decide (p = A a) ^^ false))) = false
      have e1 : decide (A a ≤ p) = decide ((A a).val ≤ p.val) :=
        decide_eq_decide.mpr Fin.le_iff_val_le_val
      have e2 : decide (A a ≤ predPos p) = decide ((A a).val ≤ p.val - 1) :=
        decide_eq_decide.mpr Fin.le_iff_val_le_val
      have e3 : decide (p = A a) = decide (p.val = (A a).val) := decide_eq_decide.mpr Fin.ext_iff
      rw [e1, e2, e3]
      exact chain_nat _ _ (by omega)
  · show (decide (A a ≤ Fin.last _) ^^ (true ^^ false)) = false
    rw [decide_eq_true (Fin.le_last _)]
    rfl
  · rw [tgt_xor I k (vencode I k A) A rfl (fun a p => rfl) i, htgt i]
    show (true ^^ I.target i) = !I.target i
    cases I.target i <;> rfl

lemma vencode_condOK (A : Fin k → Fin (I.cols.length + 1)) :
    CondOK (vecSystem I k) (vencode I k A) := by
  intro γ hγ hact
  obtain ⟨a, p, rfl⟩ := vconds_cases I k γ hγ
  simp only [vPrefixCond] at hact ⊢
  have hp : p = A a := by simpa [vencode] using hact
  split_ifs with h0
  · rfl
  · show (decide (A a ≤ predPos p) ^^ false) = false
    rw [decide_eq_false]
    · rfl
    · rw [Fin.le_iff_val_le_val, ← hp]
      simp only [predPos]
      omega

lemma vdecode_side (l : VS I k → Bool) (hl : EqsOK (vecSystem I k) l)
    (hg : CondOK (vecSystem I k) l) (a : Fin k) :
    ∃ A : Fin (I.cols.length + 1), ∀ p : Fin (I.cols.length + 1),
      l (.sel a p) = decide (p = A) ∧ l (.pre a p) = decide (A ≤ p) := by
  have hQ : 0 < I.cols.length + 1 := by omega
  let s : ℕ → Bool := fun p => if h : p < I.cols.length + 1 then l (.sel a ⟨p, h⟩) else false
  let c : ℕ → Bool := fun p => if h : p < I.cols.length + 1 then l (.pre a ⟨p, h⟩) else false
  have hs : ∀ p : Fin (I.cols.length + 1), s p = l (.sel a p) := fun p => by
    simp only [s]; rw [dif_pos p.isLt]
  have hc : ∀ p : Fin (I.cols.length + 1), c p = l (.pre a p) := fun p => by
    simp only [c]; rw [dif_pos p.isLt]
  have hone : l .one = true := by
    have := hl _ (vmem_one I k)
    simpa [xorL] using this
  have h0 : c 0 = s 0 := by
    have h := hl _ (vmem_prefix I k a ⟨0, hQ⟩)
    have hp : vPrefixEq a (⟨0, hQ⟩ : Fin (I.cols.length + 1)) =
        ([.pre a ⟨0, hQ⟩, .sel a ⟨0, hQ⟩] : List (VS I k)) := if_pos rfl
    rw [hp] at h
    simp only [xorL_cons, xorL_nil, Bool.xor_false, bne_eq_false_iff_eq] at h
    rw [hc ⟨0, hQ⟩, hs ⟨0, hQ⟩]
    exact h
  have hstep : ∀ p, p + 1 < I.cols.length + 1 → c (p + 1) = (c p ^^ s (p + 1)) := by
    intro p hp
    have h := hl _ (vmem_prefix I k a ⟨p + 1, hp⟩)
    have hne : ((⟨p + 1, hp⟩ : Fin (I.cols.length + 1)) : ℕ) ≠ 0 := by simp
    simp only [vPrefixEq, if_neg hne, xorL_cons, xorL_nil, Bool.xor_false] at h
    have hpred : predPos (⟨p + 1, hp⟩ : Fin (I.cols.length + 1)) = ⟨p, by omega⟩ := by
      apply Fin.ext; simp [predPos]
    rw [hpred] at h
    rw [hc ⟨p + 1, hp⟩, hc ⟨p, by omega⟩, hs ⟨p + 1, hp⟩]
    revert h
    cases l (.pre a ⟨p + 1, hp⟩) <;> cases l (.pre a ⟨p, by omega⟩) <;>
      cases l (.sel a ⟨p + 1, hp⟩) <;> simp
  have hlast : c (I.cols.length + 1 - 1) = true := by
    have h := hl _ (vmem_last I k a)
    simp only [xorL_cons, xorL_nil, Bool.xor_false, hone] at h
    show c (Fin.last I.cols.length).val = true
    rw [hc (Fin.last I.cols.length)]
    revert h
    cases l (.pre a (Fin.last _)) <;> simp
  have hcond : ∀ p, p + 1 < I.cols.length + 1 → s (p + 1) = true → c p = false := by
    intro p hp hsp
    rw [hs ⟨p + 1, hp⟩] at hsp
    have h := hg _ (vmem_cond I k a ⟨p + 1, hp⟩) hsp
    have hne : ((⟨p + 1, hp⟩ : Fin (I.cols.length + 1)) : ℕ) ≠ 0 := by simp
    simp only [vPrefixCond, if_neg hne, xorL_cons, xorL_nil, Bool.xor_false] at h
    have hpred : predPos (⟨p + 1, hp⟩ : Fin (I.cols.length + 1)) = ⟨p, by omega⟩ := by
      apply Fin.ext; simp [predPos]
    rw [hpred] at h
    rw [hc ⟨p, by omega⟩]
    exact h
  obtain ⟨p0, hp0, hall⟩ := one_hot hQ s c h0 hstep hlast hcond
  refine ⟨⟨p0, hp0⟩, fun p => ?_⟩
  obtain ⟨h1, h2⟩ := hall p p.isLt
  rw [hs p] at h1
  rw [hc p] at h2
  refine ⟨h1.trans (decide_eq_decide.mpr (Fin.ext_iff (a := p) (b := ⟨p0, hp0⟩))).symm,
    h2.trans (decide_eq_decide.mpr
      (Fin.le_iff_val_le_val (a := (⟨p0, hp0⟩ : Fin (I.cols.length + 1))) (b := p))).symm⟩

lemma veqsOK_one (l : VS I k → Bool) (hl : EqsOK (vecSystem I k) l) : l .one = true := by
  have := hl _ (vmem_one I k)
  simpa [xorL] using this

theorem vec_symSol_iff : (SymSol (vecSystem I k)).Nonempty ↔ I.Yes k := by
  constructor
  · rintro ⟨l, hl⟩
    simp only [SymSol, mem_filter, mem_univ, true_and] at hl
    obtain ⟨hlo, hgo⟩ := hl
    have hside := vdecode_side I k l hlo hgo
    choose A hA using hside
    have hone := veqsOK_one I k l hlo
    have htgt : ∀ i, xorL (fun a => cval I (A a) i) (List.finRange k) = I.target i := by
      intro i
      have h : (true ^^ xorL (fun a => cval I (A a) i) (List.finRange k)) = !I.target i := by
        have h0 := hlo _ (vmem_tgt I k i)
        rw [tgt_xor I k l A hone (fun a p => (hA a p).1) i] at h0
        exact h0
      revert h
      cases xorL (fun a => cval I (A a) i) (List.finRange k) <;> cases I.target i <;> simp
    refine ⟨univ.filter fun p => Odd (univ.filter fun a => A a = p.succ).card, ?_, ?_⟩
    · have hsub : ((univ.filter fun p : Fin I.cols.length =>
          Odd (univ.filter fun a => A a = p.succ).card).image fun p => p.val + 1) ⊆
          univ.image (fun a => (A a : ℕ)) := by
        intro n hn
        simp only [mem_image, mem_filter, mem_univ, true_and] at hn
        obtain ⟨p, hp, rfl⟩ := hn
        obtain ⟨a, ha⟩ : (univ.filter fun a => A a = p.succ).Nonempty := by
          rw [← card_pos]; exact hp.pos
        simp only [mem_filter, mem_univ, true_and] at ha
        simp only [mem_image, mem_univ, true_and]
        exact ⟨a, by rw [ha]; simp⟩
      calc (univ.filter fun p : Fin I.cols.length =>
            Odd (univ.filter fun a => A a = p.succ).card).card
          = ((univ.filter fun p : Fin I.cols.length =>
            Odd (univ.filter fun a => A a = p.succ).card).image fun p => p.val + 1).card :=
            (card_image_of_injective _ (fun p q h => Fin.ext (by simpa using h))).symm
        _ ≤ (univ.image (fun a => (A a : ℕ))).card := card_le_card hsub
        _ ≤ (univ : Finset (Fin k)).card := card_image_le
        _ = k := by rw [card_univ, Fintype.card_fin]
    · intro i
      have hg := parity_group I k A i
      rw [htgt i] at hg
      have hz : ∀ p : Fin I.cols.length, ((univ.filter fun a => A a = p.succ).card : ZMod 2) =
          if p ∈ univ.filter (fun p => Odd (univ.filter fun a => A a = p.succ).card)
            then 1 else 0 := by
        intro p
        rw [zmod_card]
        simp
      simp only [hz] at hg
      rw [sum_S, zmod_card] at hg
      exact (bool_of_zmod hg).symm
  · rintro ⟨S, hS, hxor⟩
    let e := S.orderEmbOfFin rfl
    let A : Fin k → Fin (I.cols.length + 1) := fun a =>
      if h : (a : ℕ) < S.card then (e ⟨a, h⟩).succ else 0
    have hcount : ∀ p : Fin I.cols.length, (univ.filter fun a => A a = p.succ).card =
        if p ∈ S then 1 else 0 := by
      intro p
      split_ifs with hp
      · have hr : p ∈ Set.range e := by rw [range_orderEmbOfFin]; exact hp
        obtain ⟨j, rfl⟩ := hr
        rw [card_eq_one]
        refine ⟨⟨j, by omega⟩, ?_⟩
        ext a
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro ha
          simp only [A] at ha
          split_ifs at ha with h
          · have := e.injective (Fin.succ_injective _ ha)
            apply Fin.ext
            simp only
            have := congrArg Fin.val this
            simpa using this
          · exact absurd ha.symm (Fin.succ_ne_zero _)
        · rintro rfl
          simp only [A, dif_pos j.isLt]
      · rw [card_eq_zero, filter_eq_empty_iff]
        intro a _ ha
        simp only [A] at ha
        split_ifs at ha with h
        · exact hp (Fin.succ_injective _ ha ▸ S.orderEmbOfFin_mem rfl _)
        · exact (Fin.succ_ne_zero _) ha.symm
    have htgt : ∀ i, xorL (fun a => cval I (A a) i) (List.finRange k) = I.target i := by
      intro i
      have hg := parity_group I k A i
      have hz : ∀ p : Fin I.cols.length, ((univ.filter fun a => A a = p.succ).card : ZMod 2) =
          if p ∈ S then 1 else 0 := by
        intro p
        rw [hcount p]
        split_ifs <;> simp
      simp only [hz] at hg
      rw [sum_S, zmod_card] at hg
      rw [bool_of_zmod hg]
      exact hxor i
    refine ⟨vencode I k A, ?_⟩
    simp only [SymSol, mem_filter, mem_univ, true_and]
    exact ⟨vencode_eqsOK I k A htgt, vencode_condOK I k A⟩

lemma card_filter_get {α : Type} (l : List α) (P : α → Bool) :
    (univ.filter fun g : Fin l.length => P (l.get g) = true).card =
      (l.map fun x => if P x = true then 1 else 0).sum := by
  rw [card_filter, ← Fin.sum_univ_fun_getElem l (fun x => if P x = true then 1 else 0)]
  rfl

theorem vec_cond_count (l : VS I k → Bool) (hl : l ∈ SymSol (vecSystem I k)) :
    (univ.filter fun g : Fin (vecSystem I k).conds.length =>
      l ((vecSystem I k).conds.get g).cond = true).card = k := by
  simp only [SymSol, mem_filter, mem_univ, true_and] at hl
  have hside := vdecode_side I k l hl.1 hl.2
  choose A hA using hside
  rw [card_filter_get (vecSystem I k).conds (fun γ => l γ.cond), vconds_def, sum_map_flatMap]
  have h1 : ∀ a : Fin k, (((List.finRange (I.cols.length + 1)).map (vPrefixCond a)).map
      fun γ : CondXor (VS I k) => if l γ.cond = true then 1 else 0).sum = 1 := by
    intro a
    rw [List.map_map, ← Fin.sum_univ_def]
    have : ∀ p,
        (((fun γ : CondXor (VS I k) => if l γ.cond = true then 1 else 0) ∘ vPrefixCond a) p) =
          if p = A a then 1 else 0 := by
      intro p
      simp only [Function.comp, vPrefixCond, (hA a p).1, decide_eq_true_eq]
    simp only [this, sum_ite_eq', mem_univ, if_true]
  rw [List.map_congr_left (fun a _ => h1 a), List.map_const', List.sum_replicate,
    List.length_finRange, smul_eq_mul, mul_one]

end VecMain

end B0004
