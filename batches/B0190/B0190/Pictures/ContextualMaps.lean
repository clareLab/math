module

public import B0190.Pictures.AuxiliaryFactors

@[expose] public section

namespace B0190

noncomputable section

open scoped Classical

variable {I T X Y S W V : Type*} [Fintype I] [Fintype W] [Fintype V] {M D : ℕ}
  {d : I → Fin (M + 1) → ℕ} (f : T → I) {L : T → Type*}
  (u : ∀ t, L t → X × LevelPoint d (f t)) (v : ∀ t, L t → Y × LevelPoint d (f t))
  (a : T × X × S ≃ W) (b : T × Y × S ≃ V)

def RespectsFactors (e : Configurations d W D ≃ Configurations d V D) : Prop :=
  ∀ t l s (p : Configurations d W D), p.1.1 = a (t, (u t l).1, s) →
    p.1.2 (f t) = (u t l).2 →
    (e p).1.1 = b (t, (v t l).1, s) ∧
    (e p).1.2 = Function.update p.1.2 (f t) (v t l).2 ∧ (e p).2.val = p.2.val

theorem respectsFactors_symm {e : Configurations d W D ≃ Configurations d V D}
    (h : RespectsFactors f u v a b e)
    (hw : ∀ t l, Fintype.card W * d (f t) (u t l).2.1 =
      Fintype.card V * d (f t) (v t l).2.1) :
    RespectsFactors f v u b a e.symm := by
  intro t l s q hq hq'
  let x := a (t, (u t l).1, s)
  let r := Function.update q.1.2 (f t) (u t l).2
  have he : auxiliaryDenominator d V q.1 = auxiliaryDenominator d W (x, r) :=
    auxiliaryDenominator_update d q.1.1 x q.1.2 (f t) (u t l).2 (by rw [hq', hw])
  let p : Configurations d W D := ⟨(x, r), q.2.val, by rw [← he]; exact q.2.isLt⟩
  obtain ⟨h₁, h₂, h₃⟩ := h t l s p rfl (Function.update_self _ _ _)
  have hp : e p = q := by
    refine copies_ext D _ _ (Prod.ext (h₁.trans hq.symm) (h₂.trans ?_)) h₃
    change Function.update r (f t) (v t l).2 = q.1.2
    rw [← hq', Function.update_idem, Function.update_eq_self]
  have h' : e.symm q = p := e.symm_apply_eq.mpr hp.symm
  rw [h']
  exact ⟨rfl, rfl, rfl⟩

theorem exists_equiv_in_context [Nonempty W] [Nonempty V]
    (ha : IsCommonMultiple W (LevelFibre d) D)
    (hb : IsCommonMultiple V (LevelFibre d) D)
    (hu : ∀ t, Function.Injective (u t)) (hv : ∀ t, Function.Injective (v t))
    (hw : ∀ t l, Fintype.card W * d (f t) (u t l).2.1 =
      Fintype.card V * d (f t) (v t l).2.1) :
    ∃ e : Configurations d W D ≃ Configurations d V D,
      RespectsFactors f u v a b e ∧ RespectsFactors f v u b a e.symm := by
  let R (p : W × Auxiliary d) (q : V × Auxiliary d) :=
    ∃ t l s, p.1 = a (t, (u t l).1, s) ∧ p.2 (f t) = (u t l).2 ∧
      q.1 = b (t, (v t l).1, s) ∧ q.2 = Function.update p.2 (f t) (v t l).2
  let Z := {z : (W × Auxiliary d) × (V × Auxiliary d) // R z.1 z.2}
  let l : Z → W × Auxiliary d := fun z => z.val.1
  let r : Z → V × Auxiliary d := fun z => z.val.2
  have hl : Function.Injective l := by
    rintro ⟨⟨p, q⟩, t, i, s, h₁, h₂, h₃, h₄⟩ ⟨⟨p', q'⟩, t', i', s', k₁, k₂, k₃, k₄⟩ h
    change p = p' at h
    subst p'
    obtain ⟨rfl, hi⟩ := Prod.mk.inj (a.injective (h₁.symm.trans k₁))
    obtain ⟨hi', rfl⟩ := Prod.mk.inj hi
    have hh := hu _ (Prod.ext hi' (h₂.symm.trans k₂))
    subst i'
    exact Subtype.ext (Prod.ext rfl (Prod.ext (h₃.trans k₃.symm) (h₄.trans k₄.symm)))
  have hr : Function.Injective r := by
    rintro ⟨⟨p, q⟩, t, i, s, h₁, h₂, h₃, h₄⟩ ⟨⟨p', q'⟩, t', i', s', k₁, k₂, k₃, k₄⟩ h
    change q = q' at h
    subst q'
    obtain ⟨rfl, hi⟩ := Prod.mk.inj (b.injective (h₃.symm.trans k₃))
    obtain ⟨hi', rfl⟩ := Prod.mk.inj hi
    have hh := hv _ (Prod.ext hi' (by
      have hh := congrFun (h₄.symm.trans k₄) (f t)
      simpa using hh))
    subst i'
    refine Subtype.ext (Prod.ext (Prod.ext (h₁.trans k₁.symm) ?_) rfl)
    funext j
    by_cases hj : j = f t
    · subst j
      exact h₂.trans k₂.symm
    · simpa [hj] using congrFun (h₄.symm.trans k₄) j
  have hd : ∀ z, auxiliaryDenominator d V (r z) = auxiliaryDenominator d W (l z) := by
    rintro ⟨⟨p, q⟩, t, i, s, _, h₂, _, h₄⟩
    change auxiliaryDenominator d V (q.1, q.2) = auxiliaryDenominator d W (p.1, p.2)
    rw [h₄]
    exact (auxiliaryDenominator_update d _ _ _ _ _ (by rw [h₂, hw])).symm
  obtain ⟨e, he⟩ := exists_equiv_copies D _ _ l r hl hr hd
    ((card_configurations d W ha).trans (card_configurations d V hb).symm)
  have hf : RespectsFactors f u v a b e := by
    intro t i s p h₁ h₂
    let q := (b (t, (v t i).1, s), Function.update p.1.2 (f t) (v t i).2)
    let z : Z := ⟨(p.1, q), t, i, s, h₁, h₂, rfl, rfl⟩
    obtain ⟨hh, ht⟩ := he z p rfl
    exact ⟨congrArg Prod.fst hh, congrArg Prod.snd hh, ht⟩
  exact ⟨e, hf, respectsFactors_symm f u v a b hf hw⟩

end

end B0190
