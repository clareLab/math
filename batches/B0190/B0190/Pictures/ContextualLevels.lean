module

public import B0190.Pictures.ContextualMaps

@[expose] public section

namespace B0190

noncomputable section

open scoped Classical

variable {I T X Y S W V : Type*} [Fintype W] [Fintype V] {M D : ℕ}
  (d : I → Fin (M + 1) → ℕ) (f : T → I)

abbrev InputLevels (X : Type*) (t : T) := Σ j : Fin M, X × Fin (d (f t) j.castSucc)

def levelSource (t : T) (p : InputLevels d f X t) : X × LevelPoint d (f t) :=
  (p.2.1, ⟨p.1.castSucc, p.2.2⟩)

variable (e : ∀ t (j : Fin M), X × Fin (d (f t) j.castSucc) ≃ Y × Fin (d (f t) j.succ))

def levelTarget (t : T) (p : InputLevels d f X t) : Y × LevelPoint d (f t) :=
  ((e t p.1 p.2).1, ⟨p.1.succ, (e t p.1 p.2).2⟩)

theorem levelSource_injective (t : T) : Function.Injective (levelSource (X := X) d f t) := by
  rintro ⟨j, x, u⟩ ⟨l, y, v⟩ h
  have hj : j = l := Fin.ext (congrArg (fun p => p.2.1.val) h)
  subst l
  have hx : x = y := congrArg Prod.fst h
  have hu : u = v := eq_of_heq (Sigma.mk.inj (congrArg Prod.snd h)).2
  rw [hx, hu]

theorem levelTarget_injective (t : T) : Function.Injective (levelTarget d f e t) := by
  rintro ⟨j, x⟩ ⟨l, y⟩ h
  have hj : j = l := Fin.ext (Nat.succ.inj (congrArg (fun p => p.2.1.val) h))
  subst l
  have hh := congrArg Prod.fst h
  have he : e t j x = e t j y :=
    Prod.ext hh (eq_of_heq (Sigma.mk.inj (congrArg Prod.snd h)).2)
  rw [(e t j).injective he]

theorem mem_range_levelSource (t : T) (x : X) (p : LevelPoint d (f t)) :
    (x, p) ∈ Set.range (levelSource d f t) ↔ p.1 ≠ Fin.last M := by
  constructor
  · rintro ⟨⟨j, x, u⟩, he⟩
    rw [← show (⟨j.castSucc, u⟩ : LevelPoint d (f t)) = p from congrArg Prod.snd he]
    exact Fin.castSucc_ne_last j
  · obtain ⟨j, u⟩ := p
    intro h
    change j ≠ Fin.last M at h
    obtain ⟨l, hl⟩ := Fin.exists_castSucc_eq.mpr h
    subst j
    exact ⟨⟨l, x, u⟩, rfl⟩

theorem mem_range_levelTarget (t : T) (y : Y) (p : LevelPoint d (f t)) :
    (y, p) ∈ Set.range (levelTarget d f e t) ↔ p.1 ≠ 0 := by
  constructor
  · rintro ⟨⟨j, x⟩, he⟩
    rw [← show (⟨j.succ, (e t j x).2⟩ : LevelPoint d (f t)) = p from congrArg Prod.snd he]
    exact Fin.succ_ne_zero j
  · obtain ⟨j, u⟩ := p
    intro h
    change j ≠ 0 at h
    obtain ⟨l, hl⟩ := Fin.exists_succ_eq.mpr h
    subst j
    obtain ⟨x, hx⟩ := (e t l).surjective (y, u)
    exact ⟨⟨l, x⟩, by simp [levelTarget, hx]⟩

theorem exists_equiv_of_levels [Fintype I] [Fintype T] [Fintype X] [Fintype Y] [Fintype S]
    [Nonempty W] [Nonempty V] (a : T × X × S ≃ W) (b : T × Y × S ≃ V)
    (ha : IsCommonMultiple W (LevelFibre d) D)
    (hb : IsCommonMultiple V (LevelFibre d) D) :
    ∃ E : Configurations d W D ≃ Configurations d V D,
      RespectsFactors f (levelSource d f) (levelTarget d f e) a b E ∧
      RespectsFactors f (levelTarget d f e) (levelSource d f) b a E.symm := by
  apply exists_equiv_in_context _ _ _ a b ha hb (levelSource_injective d f)
    (levelTarget_injective d f e)
  rintro t ⟨j, x⟩
  have he := Fintype.card_congr (e t j)
  simp only [Fintype.card_prod, Fintype.card_fin] at he
  rw [← Fintype.card_congr a, ← Fintype.card_congr b]
  simp only [levelSource, levelTarget, Fintype.card_prod]
  calc
    _ = Fintype.card T * Fintype.card S * (Fintype.card X * d (f t) j.castSucc) := by ring
    _ = _ := by rw [he]; ring

end

end B0190
