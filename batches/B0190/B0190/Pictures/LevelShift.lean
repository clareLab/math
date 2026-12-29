module

public import B0190.Pictures.PartialMaps

@[expose] public section

namespace B0190

noncomputable section

variable {M D : ℕ} (A B : Fin (M + 1) → Type*) [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

abbrev LevelSpace (D : ℕ) := Copies D (denominator A)

def RespectsLevels (t : ∀ i : Fin M, A i.castSucc ≃ B i.succ)
    (e : LevelSpace A D ≃ LevelSpace B D) : Prop :=
  ∀ (i : Fin M) x p, p.1 = ⟨i.castSucc, x⟩ →
    (e p).1 = ⟨i.succ, t i x⟩ ∧ (e p).2.val = p.2.val

def RespectsInverseLevels (t : ∀ i : Fin M, A i.castSucc ≃ B i.succ)
    (e : LevelSpace A D ≃ LevelSpace B D) : Prop :=
  ∀ (i : Fin M) x p, p.1 = ⟨i.succ, x⟩ →
    (e.symm p).1 = ⟨i.castSucc, (t i).symm x⟩ ∧ (e.symm p).2.val = p.2.val

theorem exists_level_shift (t : ∀ i : Fin M, A i.castSucc ≃ B i.succ)
    (ha : ∀ i, (M + 1) * Fintype.card (A i) ∣ D)
    (hb : ∀ i, (M + 1) * Fintype.card (B i) ∣ D) :
    ∃ e : LevelSpace A D ≃ LevelSpace B D,
      RespectsLevels A B t e ∧ RespectsInverseLevels A B t e := by
  let I := Σ i : Fin M, A i.castSucc
  let f : I → Σ i, A i := fun x => ⟨x.1.castSucc, x.2⟩
  let g : I → Σ i, B i := fun x => ⟨x.1.succ, t x.1 x.2⟩
  have hf : Function.Injective f := by
    rintro ⟨i, x⟩ ⟨j, y⟩ he
    have hij : i = j := Fin.ext (congrArg (fun z => z.1.val) he)
    subst j
    exact congrArg (Sigma.mk i) (eq_of_heq (Sigma.mk.inj he).2)
  have hg : Function.Injective g := by
    rintro ⟨i, x⟩ ⟨j, y⟩ he
    have hij : i = j := Fin.ext (Nat.succ.inj (congrArg (fun z => z.1.val) he))
    subst j
    have hx : t i x = t i y := eq_of_heq (Sigma.mk.inj he).2
    exact congrArg (Sigma.mk i) ((t i).injective hx)
  have he (x : I) : denominator B (g x) = denominator A (f x) :=
    congrArg (Fintype.card (Fin (M + 1)) * ·) (Fintype.card_congr (t x.1).symm)
  have hc : Fintype.card (LevelSpace A D) = Fintype.card (LevelSpace B D) :=
    (card_copies D A (by simpa using ha)).trans (card_copies D B (by simpa using hb)).symm
  obtain ⟨e, ht⟩ := exists_equiv_copies D _ _ f g hf hg he hc
  refine ⟨e, fun i x => ht ⟨i, x⟩, ?_⟩
  intro i x p hp
  refine inverse_copies D f g he e ht ⟨i, (t i).symm x⟩ p ?_
  rw [hp]
  simp [g]

theorem card_level (i : Fin (M + 1))
    (ha : ∀ i, (M + 1) * Fintype.card (A i) ∣ D) :
    (M + 1) * (Finset.univ.filter fun p : LevelSpace A D => p.1.1 = i).card = D := by
  simpa using card_copies_over D A {i} (by simpa using ha)

end

end B0190
