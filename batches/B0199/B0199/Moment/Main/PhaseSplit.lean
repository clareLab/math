module

public import B0199.Moment.Main.DeletedCells

@[expose] public section

noncomputable section

namespace B0199.Moment.Main

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField

section Generic

variable {β M : Type} [DecidableEq β] [Zero M]

def extendPair {α : Type} [Zero α] (U : Finset β) (p q : β) (t : (↥U → α) × α × α) : β → α :=
  fun y => if y = p then t.2.1 else if y = q then t.2.2 else if h : y ∈ U then t.1 ⟨y, h⟩ else 0

set_option linter.deprecated false in
theorem extendPair_left {α : Type} [Zero α] (U : Finset β) (p q : β) (t : (↥U → α) × α × α) :
    extendPair U p q t p = t.2.1 := if_pos rfl

set_option linter.deprecated false in
theorem extendPair_right {α : Type} [Zero α] (U : Finset β) {p q : β} (hpq : p ≠ q)
    (t : (↥U → α) × α × α) : extendPair U p q t q = t.2.2 := by
  unfold extendPair
  rw [if_neg (Ne.symm hpq), if_pos rfl]

set_option linter.deprecated false in
theorem extendPair_of_mem {α : Type} [Zero α] {U : Finset β} {p q : β} (hp : p ∉ U)
    (hq : q ∉ U) (t : (↥U → α) × α × α) (x : ↥U) : extendPair U p q t x.1 = t.1 x := by
  have h1 : x.1 ≠ p := fun e => hp (e ▸ x.2)
  have h2 : x.1 ≠ q := fun e => hq (e ▸ x.2)
  unfold extendPair
  rw [if_neg h1, if_neg h2, dif_pos x.2]

theorem shapeEquiv_symm_apply {α : Type} [Zero α] {g : β →₀ M} {p q : β} {γ : M × M}
    (h : p ∉ g.support ∧ q ∉ g.support ∧ p ≠ q ∧ γ.1 ≠ 0 ∧ γ.2 ≠ 0)
    (t : (↥g.support → α) × α × α) (x : ↥(pairUpdate g p q γ).support) :
    (shapeEquiv h).symm t x = extendPair g.support p q t x.1 := by
  change (B0198.Moment.insertPairEquiv g.support h.1 h.2.1 h.2.2.1).symm t
    ⟨x.1, (support_pairUpdate h.2.2.2.1 h.2.2.2.2).le x.2⟩ = _
  by_cases h1 : x.1 = p
  · have e : (⟨x.1, (support_pairUpdate h.2.2.2.1 h.2.2.2.2).le x.2⟩ :
        ↥(insert p (insert q g.support))) = ⟨p, Finset.mem_insert_self p _⟩ := Subtype.ext h1
    rw [e, B0198.Moment.insertPairEquiv_symm_apply_left, h1, extendPair_left]
  · by_cases h2 : x.1 = q
    · have e : (⟨x.1, (support_pairUpdate h.2.2.2.1 h.2.2.2.2).le x.2⟩ :
          ↥(insert p (insert q g.support))) =
          ⟨q, Finset.mem_insert_of_mem (Finset.mem_insert_self q _)⟩ := Subtype.ext h2
      rw [e, B0198.Moment.insertPairEquiv_symm_apply_right, h2, extendPair_right _ h.2.2.1]
    · have hx : x.1 ∈ g.support := by
        have hx' : x.1 ∈ insert p (insert q g.support) :=
          (support_pairUpdate h.2.2.2.1 h.2.2.2.2).le x.2
        rcases Finset.mem_insert.1 hx' with e | hx''
        · exact absurd e h1
        · rcases Finset.mem_insert.1 hx'' with e | hx'''
          · exact absurd e h2
          · exact hx'''
      have e : (⟨x.1, (support_pairUpdate h.2.2.2.1 h.2.2.2.2).le x.2⟩ :
          ↥(insert p (insert q g.support))) =
          ⟨(⟨x.1, hx⟩ : ↥g.support).1, B0198.Moment.mem_insert_insert_of_mem hx⟩ := rfl
      rw [e, B0198.Moment.insertPairEquiv_symm_apply_of_mem,
        extendPair_of_mem h.1 h.2.1 t ⟨x.1, hx⟩]

end Generic

variable {D : Datum}

def firstTerm (d : LowDatum D) (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p)
    (x : PrimeIdeal D.F) (sx : Residue D d.lattice 1) (lx : Residue D d.lattice 1 →+ ZMod D.p) :
    ZMod D.p :=
  dualLift d sx lx (zS (selPhi D x)) - lx (frobeniusOffset d x sx)

def crossTerm (d : LowDatum D) (x y : PrimeIdeal D.F) (sx : Residue D d.lattice 1)
    (lx : Residue D d.lattice 1 →+ ZMod D.p) (cy : ZMod D.p) (sy : Residue D d.lattice 1) :
    ZMod D.p :=
  dualLift d sx lx (sectionExtended d y (labelVector d cy sy) (selPhi D x))

theorem apply_secondValue (d : LowDatum D) {P : Finset (PrimeIdeal D.F)}
    (γ : PrimeIdeal D.F → ZMod D.p) (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p)
    (x : P) (s : P → Residue D d.lattice 1) (l : Residue D d.lattice 1 →+ ZMod D.p) :
    l (secondValue d γ zS x s) =
      firstTerm d zS x.1 (s x) l + ∑ y : P, crossTerm d x.1 y.1 (s x) l (γ y.1) (s y) := by
  have : NeZero D.p := ⟨(Fact.out : D.p.Prime).ne_zero⟩
  unfold secondValue firstTerm crossTerm
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, map_add, map_sum, map_sub,
    map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, dualLift_apply, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  ring

def phaseConst (d : LowDatum D) (g : PrimeIdeal D.F →₀ ZMod D.p)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p)
    (s : ↥g.support → Residue D d.lattice 1)
    (l : ↥g.support → (Residue D d.lattice 1 →+ ZMod D.p)) : ZMod D.p :=
  ∑ x : ↥g.support, (firstTerm d zS x.1 (s x) (l x) +
    ∑ y : ↥g.support, crossTerm d x.1 y.1 (s x) (l x) (g y.1) (s y))

def phaseRow (d : LowDatum D) (g : PrimeIdeal D.F →₀ ZMod D.p)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p)
    (s : ↥g.support → Residue D d.lattice 1)
    (l : ↥g.support → (Residue D d.lattice 1 →+ ZMod D.p)) (p : PrimeIdeal D.F) (c : ZMod D.p)
    (sp : Residue D d.lattice 1) (lp : Residue D d.lattice 1 →+ ZMod D.p) : ZMod D.p :=
  firstTerm d zS p sp lp + crossTerm d p p sp lp c sp +
    ∑ x : ↥g.support, (crossTerm d x.1 p (s x) (l x) c sp + crossTerm d p x.1 sp lp (g x.1) (s x))

open scoped Classical in
theorem phase_pairUpdate (d : LowDatum D) {g : PrimeIdeal D.F →₀ ZMod D.p}
    {p q : PrimeIdeal D.F} {γ : ZMod D.p × ZMod D.p}
    (h : p ∉ g.support ∧ q ∉ g.support ∧ p ≠ q ∧ γ.1 ≠ 0 ∧ γ.2 ≠ 0)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p)
    (t : (↥g.support → Residue D d.lattice 1) × Residue D d.lattice 1 × Residue D d.lattice 1)
    (t' : (↥g.support → (Residue D d.lattice 1 →+ ZMod D.p)) ×
      (Residue D d.lattice 1 →+ ZMod D.p) × (Residue D d.lattice 1 →+ ZMod D.p)) :
    ∑ x, (shapeEquiv h).symm t' x
        (secondValue d (pairUpdate g p q γ) zS x ((shapeEquiv h).symm t)) =
      phaseConst d g zS t.1 t'.1 + phaseRow d g zS t.1 t'.1 p γ.1 t.2.1 t'.2.1 +
        phaseRow d g zS t.1 t'.1 q γ.2 t.2.2 t'.2.2 +
        crossTerm d p q t.2.1 t'.2.1 γ.2 t.2.2 + crossTerm d q p t.2.2 t'.2.2 γ.1 t.2.1 := by
  obtain ⟨hp, hq, hpq, h1, h2⟩ := h
  set G := pairUpdate g p q γ with hG
  set sF := extendPair g.support p q t with hsF
  set lF := extendPair g.support p q t' with hlF
  have e1 : ∀ x : ↥G.support, (shapeEquiv ⟨hp, hq, hpq, h1, h2⟩).symm t' x
      (secondValue d G zS x ((shapeEquiv ⟨hp, hq, hpq, h1, h2⟩).symm t)) =
      firstTerm d zS x.1 (sF x.1) (lF x.1) +
        ∑ y ∈ G.support, crossTerm d x.1 y (sF x.1) (lF x.1) (G y) (sF y) := by
    intro x
    rw [apply_secondValue]
    simp only [shapeEquiv_symm_apply, ← hsF, ← hlF]
    rw [Finset.sum_coe_sort G.support
      (fun y => crossTerm d x.1 y (sF x.1) (lF x.1) (G y) (sF y))]
  rw [Finset.sum_congr rfl fun x _ => e1 x]
  rw [Finset.sum_coe_sort G.support (fun x => firstTerm d zS x (sF x) (lF x) +
    ∑ y ∈ G.support, crossTerm d x y (sF x) (lF x) (G y) (sF y))]
  have hS : G.support = insert p (insert q g.support) := support_pairUpdate h1 h2
  have hpS : p ∉ insert q g.support := fun h' => (Finset.mem_insert.1 h').elim hpq hp
  have hsU : ∀ x : ↥g.support, sF x.1 = t.1 x := extendPair_of_mem hp hq t
  have hlU : ∀ x : ↥g.support, lF x.1 = t'.1 x := extendPair_of_mem hp hq t'
  have hGU : ∀ x : ↥g.support, G x.1 = g x.1 := fun x =>
    pairUpdate_apply_of_ne g (show x.1 ≠ p from fun e => hp (e ▸ x.2))
      (show x.1 ≠ q from fun e => hq (e ▸ x.2)) γ
  have hsp : sF p = t.2.1 := extendPair_left _ _ _ _
  have hsq : sF q = t.2.2 := extendPair_right _ hpq _
  have hlp : lF p = t'.2.1 := extendPair_left _ _ _ _
  have hlq : lF q = t'.2.2 := extendPair_right _ hpq _
  have hGp : G p = γ.1 := pairUpdate_apply_left _ _ _ _
  have hGq : G q = γ.2 := pairUpdate_apply_right _ hpq _
  have hsum : ∀ f : PrimeIdeal D.F → ZMod D.p,
      ∑ y ∈ G.support, f y = f p + f q + ∑ x : ↥g.support, f x.1 := by
    intro f
    rw [hS, Finset.sum_insert hpS, Finset.sum_insert hq, Finset.sum_coe_sort g.support f]
    ring
  rw [hsum]
  simp only [hsum, hsU, hlU, hGU, hsp, hsq, hlp, hlq, hGp, hGq]
  unfold phaseConst phaseRow
  simp only [Finset.sum_add_distrib]
  ring

end B0199.Moment.Main
