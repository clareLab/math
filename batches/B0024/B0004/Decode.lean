import B0004.Encoding

namespace B0004

open Finset Statements

section Decode

variable (P : CSP) (e : ℕ)

lemma eqsOK_one (l : AddrSym P e → Bool) (hl : EqsOK (addrSystem P e) l) : l .one = true := by
  have := hl _ (mem_eqs_one P e)
  simpa [xorL] using this

lemma decode_side (l : AddrSym P e → Bool) (hl : EqsOK (addrSystem P e) l)
    (hg : CondOK (addrSystem P e) l)
    (j : Fin P.cons.length) (b : Bool) :
    ∃ A : Fin (2 ^ e), ∀ p : Fin (2 ^ e),
      l (.sel j b p) = decide (p = A) ∧ l (.pre j b p) = decide (A ≤ p) := by
  have hQ : 0 < 2 ^ e := Nat.two_pow_pos e
  let s : ℕ → Bool := fun p => if h : p < 2 ^ e then l (.sel j b ⟨p, h⟩) else false
  let c : ℕ → Bool := fun p => if h : p < 2 ^ e then l (.pre j b ⟨p, h⟩) else false
  have hs : ∀ p : Fin (2 ^ e), s p = l (.sel j b p) := fun p => by simp [s, p.isLt]
  have hc : ∀ p : Fin (2 ^ e), c p = l (.pre j b p) := fun p => by simp [c, p.isLt]
  have hone := eqsOK_one P e l hl
  have h0 : c 0 = s 0 := by
    have h := hl _ (mem_eqs_prefix P e j b ⟨0, hQ⟩)
    have hp : prefixEq j b (⟨0, hQ⟩ : Fin (2 ^ e)) =
        ([.pre j b ⟨0, hQ⟩, .sel j b ⟨0, hQ⟩] : List (AddrSym P e)) := if_pos rfl
    rw [hp] at h
    simp only [xorL_cons, xorL_nil, Bool.xor_false, bne_eq_false_iff_eq] at h
    rw [hc ⟨0, hQ⟩, hs ⟨0, hQ⟩]
    exact h
  have hstep : ∀ p, p + 1 < 2 ^ e → c (p + 1) = (c p ^^ s (p + 1)) := by
    intro p hp
    have h := hl _ (mem_eqs_prefix P e j b ⟨p + 1, hp⟩)
    have hne : ((⟨p + 1, hp⟩ : Fin (2 ^ e)) : ℕ) ≠ 0 := by simp
    simp only [prefixEq, if_neg hne, xorL_cons, xorL_nil, Bool.xor_false] at h
    have hpred : predPos (⟨p + 1, hp⟩ : Fin (2 ^ e)) = ⟨p, by omega⟩ := by
      apply Fin.ext; simp [predPos]
    rw [hpred] at h
    rw [hc ⟨p + 1, hp⟩, hc ⟨p, by omega⟩, hs ⟨p + 1, hp⟩]
    revert h
    cases l (.pre j b ⟨p + 1, hp⟩) <;> cases l (.pre j b ⟨p, by omega⟩) <;>
      cases l (.sel j b ⟨p + 1, hp⟩) <;> simp
  have hlast : c (2 ^ e - 1) = true := by
    have h := hl _ (mem_eqs_last P e j b)
    simp only [xorL_cons, xorL_nil, Bool.xor_false, hone] at h
    show c (lastPos e).val = true
    rw [hc (lastPos e)]
    revert h
    cases l (.pre j b (lastPos e)) <;> simp
  have hcond : ∀ p, p + 1 < 2 ^ e → s (p + 1) = true → c p = false := by
    intro p hp hsp
    rw [hs ⟨p + 1, hp⟩] at hsp
    have h := hg _ (mem_conds_prefix P e j b ⟨p + 1, hp⟩) hsp
    have hne : ((⟨p + 1, hp⟩ : Fin (2 ^ e)) : ℕ) ≠ 0 := by simp
    simp only [prefixCond, if_neg hne, xorL_cons, xorL_nil, Bool.xor_false] at h
    have hpred : predPos (⟨p + 1, hp⟩ : Fin (2 ^ e)) = ⟨p, by omega⟩ := by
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
      (Fin.le_iff_val_le_val (a := (⟨p0, hp0⟩ : Fin (2 ^ e))) (b := p))).symm⟩

theorem decode (l : AddrSym P e → Bool) (hl : EqsOK (addrSystem P e) l)
    (hg : CondOK (addrSystem P e) l) :
    ∃ x a, Valid P e x a ∧ encode P e x a = l := by
  have hside := decode_side P e l hl hg
  choose A hA using hside
  let a : Fin P.cons.length → Fin (2 ^ e) × Fin (2 ^ e) := fun j => (A j false, A j true)
  let x : Fin P.n → Bool := fun v => l (.src v)
  have haddr : ∀ j b, addr a j b = A j b := by
    intro j b; cases b <;> rfl
  have hone := eqsOK_one P e l hl
  have hbkt : ∀ j b u, l (.bkt j b u) = decide (label P.w (A j b) = u) := by
    intro j b u
    have h := hl _ (mem_eqs_bucket P e j b u)
    simp only [bucketEq, xorL_cons, xorL_map] at h
    have e1 : (fun p => l (.sel j b p)) = fun p => decide (p = A j b) :=
      funext fun p => (hA j b p).1
    rw [e1, xor_bucket] at h
    exact (bne_eq_false_iff_eq).1 h
  have hlook : ∀ j u, l (.look j u) =
      decide ((bxor u (label P.w (A j true))).val ∈ (P.cons.get j).2) := by
    intro j u
    have h := hl _ (mem_eqs_look P e j u)
    simp only [lookEq, xorL_cons, xorL_map] at h
    have e1 : (fun c : Fin (2 ^ P.w) => l (.bkt j true (bxor u c))) =
        fun c => decide (label P.w (A j true) = bxor u c) :=
      funext fun c => hbkt j true (bxor u c)
    rw [e1, xor_look] at h
    exact (bne_eq_false_iff_eq).1 h
  refine ⟨x, a, ?_, ?_⟩
  · intro j
    constructor
    · have hact : l (.sel j false (A j false)) = true := by
        rw [(hA j false (A j false)).1]
        exact decide_eq_true rfl
      have hgt := hg _ (mem_conds_look P e j (A j false)) hact
      simp only [xorL_cons, xorL_nil, Bool.xor_false, hone, hlook] at hgt
      have h2 : decide ((bxor (label P.w (A j false)) (label P.w (A j true))).val ∈
          (P.cons.get j).2) = true := by
        revert hgt
        cases decide ((bxor (label P.w (A j false)) (label P.w (A j true))).val ∈
          (P.cons.get j).2) <;> simp
      have h3 := of_decide_eq_true h2
      rw [bxor_val] at h3
      exact h3
    · intro t
      have h := hl _ (mem_eqs_bit P e j t)
      simp only [bitEq, xorL_cons, xorL_flatMap, xorL_map, xorL_nil, hbkt, xor_bits,
        Bool.xor_false] at h
      show ((label P.w (A j false)).val ^^^ (label P.w (A j true)).val).testBit t =
        l (.src ((P.cons.get j).1 t))
      rw [Nat.testBit_xor]
      revert h
      cases l (.src ((P.cons.get j).1 t)) <;> cases (label P.w (A j false)).val.testBit t <;>
        cases (label P.w (A j true)).val.testBit t <;> simp
  · funext s
    cases s with
    | one => exact hone.symm
    | src v => rfl
    | sel j b p =>
      show decide (p = addr a j b) = l (.sel j b p)
      rw [haddr, (hA j b p).1]
    | pre j b p =>
      show decide (addr a j b ≤ p) = l (.pre j b p)
      rw [haddr, (hA j b p).2]
    | bkt j b u =>
      show decide (label P.w (addr a j b) = u) = l (.bkt j b u)
      rw [haddr, hbkt]
    | look j u =>
      show decide ((bxor u (label P.w (a j).2)).val ∈ (P.cons.get j).2) = l (.look j u)
      rw [hlook]

end Decode

end B0004
