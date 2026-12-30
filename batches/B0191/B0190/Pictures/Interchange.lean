module

public import B0190.Pictures.ContextualLevels
public import B0190.Pictures.ExchangeBounds

@[expose] public section

namespace B0190

noncomputable section

open scoped Classical

variable {I T U X Y Z R S W A B C : Type*} [Fintype I] [Fintype W] [Fintype A]
  [Fintype B] [Fintype C] {M D : ℕ} {d : I → Fin (M + 1) → ℕ}

def exchangePairs (a : T × X × U × Y × S ≃ W) : U × Y × T × X × S ≃ W where
  toFun p := a (p.2.2.1, p.2.2.2.1, p.1, p.2.1, p.2.2.2.2)
  invFun w := let p := a.symm w
              (p.2.2.1, p.2.2.2.1, p.1, p.2.1, p.2.2.2.2)
  left_inv p := by simp
  right_inv w := by simp

variable {L : T → Type*} {K : U → Type*} {f : T → I} {g : U → I}
  {u : ∀ t, L t → X × LevelPoint d (f t)} {v : ∀ t, L t → Z × LevelPoint d (f t)}
  {r : ∀ j, K j → Y × LevelPoint d (g j)} {s : ∀ j, K j → R × LevelPoint d (g j)}
  {a : T × X × U × Y × S ≃ W} {b : T × Z × U × Y × S ≃ A}
  {c : T × X × U × R × S ≃ B} {e : T × Z × U × R × S ≃ C}
  {F : Configurations d W D ≃ Configurations d A D}
  {G : Configurations d W D ≃ Configurations d B D}
  {H : Configurations d A D ≃ Configurations d C D}
  {J : Configurations d B D ≃ Configurations d C D}

theorem interchange (hf : RespectsFactors f u v a b F)
    (hg : RespectsFactors g r s (exchangePairs a) (exchangePairs c) G)
    (hh : RespectsFactors g r s (exchangePairs b) (exchangePairs e) H)
    (hj : RespectsFactors f u v c e J) (p : Configurations d W D)
    (t : T) (x : X) (j : U) (y : Y) (w : S)
    (hp : p.1.1 = a (t, x, j, y, w)) (hne : f t ≠ g j)
    (hx : (x, p.1.2 (f t)) ∈ Set.range (u t))
    (hy : (y, p.1.2 (g j)) ∈ Set.range (r j)) : H (F p) = J (G p) := by
  obtain ⟨l, hl⟩ := hx
  obtain ⟨k, hk⟩ := hy
  have h₁ : x = (u t l).1 := congrArg Prod.fst hl.symm
  have h₂ : y = (r j k).1 := congrArg Prod.fst hk.symm
  have h₃ : p.1.2 (f t) = (u t l).2 := congrArg Prod.snd hl.symm
  have h₄ : p.1.2 (g j) = (r j k).2 := congrArg Prod.snd hk.symm
  obtain ⟨fa, fb, fc⟩ := hf t l (j, y, w) p (by rw [hp, h₁]) h₃
  obtain ⟨ga, gb, gc⟩ := hg j k (t, x, w) p (by rw [hp, h₂]; rfl) h₄
  obtain ⟨ha, hb, hc⟩ := hh j k (t, (v t l).1, w) (F p)
    (by rw [fa, h₂]; rfl) (by rw [fb, Function.update_of_ne hne.symm, h₄])
  obtain ⟨ja, jb, jc⟩ := hj t l (j, (s j k).1, w) (G p)
    (by rw [ga, h₁]; rfl) (by rw [gb, Function.update_of_ne hne, h₃])
  apply copies_ext D
  · apply Prod.ext
    · exact ha.trans ja.symm
    · rw [hb, jb, fb, gb, Function.update_comm hne]
  · rw [hc, jc, fc, gc]

theorem card_collision_in_context [Nonempty W] {N : ℕ}
    (hd : IsCommonMultiple W (LevelFibre d) D)
    (h : W ≃ Fin N × X × Fin N × Y × S) [Fintype X] [Fintype Y] [Fintype S] :
    (Finset.univ.filter fun p : Configurations d W D =>
      (h p.1.1).1 = (h p.1.1).2.2.1).card * N = D := by
  let V := X × Fin N × Y × S
  let Q := Copies D (stateDenominator W (LevelFibre d))
  let C := V × Q
  let E : Configurations d W D ≃ Fin N × C :=
    (configurationEquiv d W D).trans ((Equiv.prodCongr h (Equiv.refl Q)).trans
      (Equiv.prodAssoc _ _ _))
  let k : C → Fin N := fun p => p.1.2.1
  let R := Finset.univ.filter fun p : Fin N × C => p.1 = k p.2
  have hr : R.card = Fintype.card C := by
    unfold R
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
    simp
  have he : (Finset.univ.filter fun p : Configurations d W D =>
      (h p.1.1).1 = (h p.1.1).2.2.1).card = R.card := by
    apply Finset.card_equiv E
    intro p
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  refine Eq.trans ?_ (card_configurations d W hd)
  rw [he, hr, Fintype.card_congr E, mul_comm]
  exact (by simp only [C, Fintype.card_prod, Fintype.card_fin])

end

end B0190
