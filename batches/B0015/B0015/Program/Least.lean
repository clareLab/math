module

public import B0015.Program.Count

@[expose] public section

namespace B0015.Poly

open B0015.Statements B0015 Polynomial

def lowTagStep (w n d m : Ex) : Ex :=
  .ifz (lowE (Ex.sh 1 2 w) (lift 2 n) (lift 2 d) (lift 2 m) (.bv 0)) (.bv 1) (.bv 0)

def lowTagE (w n d m : Ex) : Ex := .fold (widthE m) (.num 0) (lowTagStep w n d m)

def lowTagNE (w n : Ex) : Ex := lowTagE w n (depthE n) (sideE n)

section Sem

variable {w : Ex} {L : ℕ → List ℕ} {β : List ℕ} {z : Search.Assignment}

theorem sem_lowTagStep (n d m : Ex) (hw : ∀ i, w.sem L (i :: β) = bitNat (z i))
    (hm : m.sem L β = 2 ^ d.sem L β) (i x : ℕ) :
    (lowTagStep w n d m).sem L (i :: x :: β) =
      if Search.lowAt (n.sem L β) (d.sem L β) z i = true then i else x := by
  have hw' : ∀ j, (Ex.sh 1 2 w).sem L (j :: i :: x :: β) = bitNat (z j) := by
    intro j
    rw [Ex.sem_sh]
    exact hw j
  have hm' : (lift 2 m).sem L (i :: x :: β) = 2 ^ (lift 2 d).sem L (i :: x :: β) := by
    rw [sem_lift2, sem_lift2, hm]
  have hl := sem_lowE (lift 2 n) (lift 2 d) (lift 2 m) (.bv 0) hw' hm'
  rw [sem_lift2, sem_lift2] at hl
  show (if _ = 0 then _ else _) = _
  rw [hl]
  show _ = if Search.lowAt (n.sem L β) (d.sem L β) z ((Ex.bv 0).sem L (i :: x :: β)) = true
    then i else x
  cases Search.lowAt (n.sem L β) (d.sem L β) z ((Ex.bv 0).sem L (i :: x :: β)) <;> rfl

theorem sem_lowTagE (n d m : Ex) (hw : ∀ i, w.sem L (i :: β) = bitNat (z i))
    (hm : m.sem L β = 2 ^ d.sem L β) :
    (lowTagE w n d m).sem L β = Search.lowTagAt (n.sem L β) (d.sem L β) z := by
  show dfold _ ((widthE m).sem L β) 0 = _
  rw [sem_widthE L β hm, dfold_congr _ _ (fun i _ x => sem_lowTagStep n d m hw hm i x),
    dfold_find (fun i => Search.lowAt (n.sem L β) (d.sem L β) z i = true), Search.lowTagAt]
  simp only [Bool.decide_eq_true]

theorem sem_lowTagNE (n : Ex) (hw : ∀ i, w.sem L (i :: β) = bitNat (z i)) :
    (lowTagNE w n).sem L β = Search.lowTagAt (n.sem L β) (Search.depth (n.sem L β)) z := by
  have hm : (sideE n).sem L β = 2 ^ (depthE n).sem L β := by
    rw [sem_sideE, sem_depthE]
  rw [lowTagNE, sem_lowTagE n (depthE n) (sideE n) hw hm, sem_depthE]

theorem lowTagE_lt (n d m : Ex) (hw : ∀ i, w.sem L (i :: β) = bitNat (z i))
    (hm : m.sem L β = 2 ^ d.sem L β) :
    (lowTagE w n d m).sem L β < Search.width (d.sem L β) := by
  rw [sem_lowTagE n d m hw hm]
  exact Search.lowTagAt_lt z

theorem lowTagE_low (n d m : Ex) (hw : ∀ i, w.sem L (i :: β) = bitNat (z i))
    (hm : m.sem L β = 2 ^ d.sem L β) :
    Search.lowAt (n.sem L β) (d.sem L β) z ((lowTagE w n d m).sem L β) = true := by
  rw [sem_lowTagE n d m hw hm]
  exact Search.lowTagAt_low z

theorem lowTagE_reply (n d m : Ex) {y : Word} (hw : ∀ i, w.sem L (i :: β) = bitNat (wordBit y i))
    (hm : m.sem L β = 2 ^ d.sem L β) :
    (lowTagE w n d m).sem L β = Search.lowTagAt (n.sem L β) (d.sem L β) (wordBit y) :=
  sem_lowTagE n d m hw hm

end Sem

theorem poly_lowTagStep {w n d m : Ex} (hw : w.PolyBounded) (hn : n.PolyBounded)
    (hd : d.PolyBounded) (hm : m.PolyBounded) :
    (lowTagStep w n d m).PolyBounded :=
  poly_ifz (poly_lowE (poly_sh hw 1 2) (poly_lift hn 2) (poly_lift hd 2) (poly_lift hm 2)
      (poly_bv 0))
    (poly_bv 1) (poly_bv 0)

theorem poly_lowTagE {w n d m : Ex} (hw : w.PolyBounded) (hn : n.PolyBounded) (hd : d.PolyBounded)
    (hm : m.PolyBounded) :
    (lowTagE w n d m).PolyBounded := by
  obtain ⟨pw, hpw⟩ := (poly_widthE hm).bound
  refine poly_fold_le (poly_widthE hm) (poly_num 0) (poly_lowTagStep hw hn hd hm) pw
    (fun _ _ _ _ _ => Nat.zero_le _) ?_
  intro V L β hβ hL i hi a ha
  have hb := hpw V L β hβ hL
  show (if _ = 0 then a else i) ≤ _
  split_ifs <;> omega

theorem poly_lowTagNE {w n : Ex} (hw : w.PolyBounded) (hn : n.PolyBounded) :
    (lowTagNE w n).PolyBounded :=
  poly_lowTagE hw hn (poly_depthE hn) (poly_sideE hn)

end B0015.Poly
