module

public import B0189.Incidence.Splitting
public import B0189.Bounds

@[expose] public section

namespace B0189.Length

open CategoryTheory CategoryTheory.Limits Statements

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type} [SmallCategory C] [Abelian C] {W : C} (l : Length C)

def InIndependentSet (G : Graph) (m : ℕ) (v : Fin G.n) : Prop :=
  ∃ (j : Fin m → Fin G.n) (i : Fin m), j i = v ∧ ∀ a b, a ≠ b → ¬G.rel (j a) (j b)

theorem clique_cover (G : Graph) (m : ℕ) (x : Fin G.n)
    (hc : ∀ v, v ≠ x → InIndependentSet G m v)
    (T : W ⟶ W) (M : (⨁ fun _ : Fin G.n => W) ⟶ (⨁ fun _ : Fin G.n => W))
    (ht : ∀ i, biproduct.ι (fun _ : Fin G.n => W) i ≫ M ≫
      biproduct.π (fun _ : Fin G.n => W) i = T)
    (hz : ∀ i j, ¬ G.rel i j → biproduct.ι (fun _ : Fin G.n => W) i ≫ M ≫
      biproduct.π (fun _ : Fin G.n => W) j = 0)
    (hd : l.val (image M) ≤ (m : ℝ) * l.val (image T)) :
    ∃ (P : Fin G.n → End (image M)) (a : W ⟶ image M) (b : image M ⟶ W),
      a ≫ b = T ∧ (∀ i, i ≠ x → P i * P i = P i ∧
        (l.endDimension (image M)).dim (P i) = l.val (image T)) ∧
      (∀ i j, i ≠ x → j ≠ x → ¬ G.rel i j → P i * P j = 0) ∧
      (∀ i, i ≠ x → ¬ G.rel i x → a ≫ (P i).asHom = 0 ∧ (P i).asHom ≫ b = 0) := by
  classical
  let f := fun i => biproduct.ι (fun _ : Fin G.n => W) i ≫ factorThruImage M
  let g := fun i => image.ι M ≫ biproduct.π (fun _ : Fin G.n => W) i
  have he (i j) : f i ≫ g j = biproduct.ι (fun _ : Fin G.n => W) i ≫ M ≫
      biproduct.π (fun _ : Fin G.n => W) j := by
    unfold f g
    rw [Category.assoc, ← Category.assoc (factorThruImage M), image.fac]
  have hs : ∀ v, ∃ p : End (image M), v ≠ x → IsSplitting T (f v) (g v) p := by
    intro v
    by_cases hv : v = x
    · exact ⟨0, fun h => (h hv).elim⟩
    obtain ⟨j, i, rfl, hj⟩ := hc v hv
    have hk : IsDiagonal T (fun k => f (j k)) (fun k => g (j k)) :=
      ⟨fun k => (he _ _).trans (ht _), fun k n h => (he _ _).trans (hz _ _ (hj k n h))⟩
    obtain ⟨p, hp⟩ := hk.splitting l (by simpa only [Fintype.card_fin] using hd) i
    exact ⟨p, fun _ => hp⟩
  choose P hP using hs
  refine ⟨P, f x, g x, (he x x).trans (ht x), fun i hi =>
    ⟨(hP i hi).idempotent, (hP i hi).dim l⟩, ?_, ?_⟩
  · intro i j hi hj hij
    exact (hP i hi).disjoint (hP j hj) ((he j i).trans (hz j i (fun h => hij (G.symm j i h))))
  · intro i hi hix
    exact ⟨(hP i hi).column ((he x i).trans (hz x i (fun h => hix (G.symm x i h)))),
      (hP i hi).row ((he i x).trans (hz i x hix))⟩

end B0189.Length
