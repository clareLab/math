module

public import B0190.Pictures.Interchange

@[expose] public section

namespace B0190

noncomputable section

open scoped Classical

variable {I X Y Z R S W A B C : Type*} [Fintype I] [Fintype W] [Fintype A]
  [Fintype B] [Fintype C] {M D N : ℕ} {d : I → Fin (M + 1) → ℕ}
  {L K : Fin N → Type*} {f g : Fin N → I}
  {u : ∀ t, L t → X × LevelPoint d (f t)} {v : ∀ t, L t → Z × LevelPoint d (f t)}
  {r : ∀ j, K j → Y × LevelPoint d (g j)} {s : ∀ j, K j → R × LevelPoint d (g j)}
  {a : Fin N × X × Fin N × Y × S ≃ W} {b : Fin N × Z × Fin N × Y × S ≃ A}
  {c : Fin N × X × Fin N × R × S ≃ B} {e : Fin N × Z × Fin N × R × S ≃ C}
  {F : Configurations d W D ≃ Configurations d A D}
  {G : Configurations d W D ≃ Configurations d B D}
  {H : Configurations d A D ≃ Configurations d C D}
  {J : Configurations d B D ≃ Configurations d C D}

def CoversLevels (f : Fin N → I) (u : ∀ t, L t → X × LevelPoint d (f t))
    (l : Fin (M + 1)) : Prop :=
  ∀ t x (p : LevelPoint d (f t)), p.1 ≠ l → (x, p) ∈ Set.range (u t)

omit [Fintype I] in
theorem coversLevels_source (d : I → Fin (M + 1) → ℕ) (f : Fin N → I) :
    CoversLevels f (levelSource (X := X) d f) (Fin.last M) :=
  fun t x p => (mem_range_levelSource d f t x p).mpr

omit [Fintype I] in
theorem coversLevels_target (d : I → Fin (M + 1) → ℕ) (f : Fin N → I)
    (E : ∀ t (j : Fin M), X × Fin (d (f t) j.castSucc) ≃ Y × Fin (d (f t) j.succ)) :
    CoversLevels f (levelTarget d f E) 0 :=
  fun t y p => (mem_range_levelTarget d f E t y p).mpr

theorem interchange_estimate [Fintype X] [Fintype Y] [Fintype S] [Nonempty W] [NeZero N]
    (hd : IsCommonMultiple W (LevelFibre d) D)
    (hf : RespectsFactors f u v a b F)
    (hg : RespectsFactors g r s (exchangePairs a) (exchangePairs c) G)
    (hh : RespectsFactors g r s (exchangePairs b) (exchangePairs e) H)
    (hj : RespectsFactors f u v c e J) (hne : ∀ i j, i ≠ j → f i ≠ g j)
    {l m : Fin (M + 1)} (hu : CoversLevels f u l) (hr : CoversLevels g r m) :
    ((Finset.univ.filter fun p => H (F p) ≠ J (G p)).card : ℝ) ≤
      (1 / (N : ℝ) + 2 / (M + 1 : ℝ)) * D := by
  let U := Configurations d W D
  let i (x : W) := (a.symm x).1
  let j (x : W) := (a.symm x).2.2.1
  let P := Finset.univ.filter fun p : U => i p.1.1 = j p.1.1
  let Q := Finset.univ.filter fun p : U => (p.1.2 (f (i p.1.1))).1 = l
  let T := Finset.univ.filter fun p : U => (p.1.2 (g (j p.1.1))).1 = m
  have hp : P.card * N = D := card_collision_in_context hd a.symm
  have hq : Q.card * (M + 1) = D :=
    card_configurations_level d W hd (fun x => f (i x)) (fun _ => l)
  have ht : T.card * (M + 1) = D :=
    card_configurations_level d W hd (fun x => g (j x)) (fun _ => m)
  have hsub : (Finset.univ.filter fun p => H (F p) ≠ J (G p)) ⊆ P ∪ Q ∪ T := by
    intro p hp'
    by_contra hn
    simp only [P, Q, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or] at hn
    let x := a.symm p.1.1
    apply (Finset.mem_filter.mp hp').2
    exact interchange hf hg hh hj p (i p.1.1) x.2.1 (j p.1.1) x.2.2.2.1 x.2.2.2.2
      (a.apply_symm_apply _).symm (hne _ _ hn.1.1)
      (hu _ _ _ hn.1.2) (hr _ _ _ hn.2)
  have hn := NeZero.pos N
  have hp' : (P.card : ℝ) = D / (N : ℝ) :=
    (eq_div_iff (by positivity)).mpr (by exact_mod_cast hp)
  have hq' : (Q.card : ℝ) = D / (M + 1 : ℝ) :=
    (eq_div_iff (by positivity)).mpr (by exact_mod_cast hq)
  have ht' : (T.card : ℝ) = D / (M + 1 : ℝ) :=
    (eq_div_iff (by positivity)).mpr (by exact_mod_cast ht)
  calc
    _ ≤ (P.card : ℝ) + Q.card + T.card := by
      exact_mod_cast (Finset.card_le_card hsub).trans ((Finset.card_union_le (P ∪ Q) T).trans
        (Nat.add_le_add_right (Finset.card_union_le P Q) _))
    _ = _ := by rw [hp', hq', ht']; ring

end

end B0190
