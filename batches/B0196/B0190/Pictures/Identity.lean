module

public import B0190.Pictures.Compatibility

@[expose] public section

namespace B0190.Statements

noncomputable section

namespace Diagram

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a b c d : List α}

def identity (P : Presentation α) (G : α → Type*) [∀ x, Group (G x)] (a : List α) :
    Diagram P G a a :=
  straight G P a 1

theorem incidence_permutation (e : Fin a.length ≃ Fin b.length) (he : ∀ i, b.get (e i) = a.get i)
    (u v : Fin (permutation P G e he 1).cells → Colours G) (x y : Colours G) :
    (permutation P G e he 1).Incidence u v x y ↔ ∀ i : Fin a.length, x i = y (e i) := by
  let Δ := permutation P G e he 1
  constructor
  · intro h i
    let s : Site (P.sourceWord a Δ.rule) := Site.boundary _ i
    exact (h s).trans (act_one (Δ.label s) rfl _)
  · intro h
    rintro ⟨⟨_ | c, i⟩, hi⟩
    · let s : Site (P.sourceWord a Δ.rule) := ⟨(none, i), hi⟩
      exact (h ⟨i, hi⟩).trans (act_one (Δ.label s) rfl _).symm
    · exact Fin.elim0 c

theorem incidence_identity (u v : Fin (identity P G a).cells → Colours G) (x y : Colours G) :
    (identity P G a).Incidence u v x y ↔ ∀ i : Fin a.length, x i = y i :=
  incidence_permutation (P := P) (Equiv.refl _) (fun _ => rfl) u v x y

theorem identity_comp (Δ : Diagram P G a b) : ((identity P G a).comp Δ).Equivalent Δ := by
  obtain ⟨e, _, hr, hw⟩ := ((identity P G a).isComposite_comp Δ).incidence
  let k : Fin Δ.cells ≃ Fin ((identity P G a).comp Δ).cells :=
    Equiv.ofBijective (fun i => e (.inr i)) (by
      constructor
      · exact fun _ _ h => Sum.inr.inj (e.injective h)
      · intro i
        obtain ⟨j | j, rfl⟩ := e.surjective i
        · exact Fin.elim0 j
        · exact ⟨j, rfl⟩)
  apply Equivalent.symm
  refine ⟨k, hr, ?_⟩
  intro u v x y
  rw [hw]
  constructor
  · rintro ⟨z, hx, hz⟩
    have hh := (incidence_identity _ _ _ _).mp hx
    intro s
    have ht := hz s
    rcases s.cases_boundary_cell with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact (hh i).trans ht
    · exact ht
  · exact fun h => ⟨x, (incidence_identity _ _ _ _).mpr (fun _ => rfl), h⟩

theorem permutation_comp_symm (e : Fin a.length ≃ Fin b.length)
    (he : ∀ i, b.get (e i) = a.get i) (he' : ∀ j, a.get (e.symm j) = b.get j) :
    ((permutation P G e.symm he' 1).comp (permutation P G e he 1)).Equivalent
      (identity P G b) := by
  obtain ⟨k, _, _, hw⟩ := ((permutation P G e.symm he' 1).isComposite_comp
    (permutation P G e he 1)).incidence
  apply Equivalent.symm
  let f : Fin (identity P G b).cells ≃
      Fin ((permutation P G e.symm he' 1).comp (permutation P G e he 1)).cells :=
    (Equiv.equivOfIsEmpty (Fin 0) (Fin 0 ⊕ Fin 0)).trans k
  refine ⟨f, fun i => Fin.elim0 i, ?_⟩
  intro u v x y
  simp only [hw, incidence_identity, incidence_permutation]
  constructor
  · rintro ⟨z, hx, hy⟩ i
    simpa using (hx i).trans (hy (e.symm i))
  · intro h
    refine ⟨fun j => if hj : j < a.length then y (e ⟨j, hj⟩) else y 0, ?_, ?_⟩
    · intro i
      simpa using h i
    · intro i
      simp

theorem inverse_allowed {g : Geometry} (e : Fin a.length ≃ Fin b.length)
    (σ : ℕ → ℕ) (hσ : ∀ i, (e i).val = σ i) (hg : g.Allows a.length σ) :
    ∃ τ : ℕ → ℕ, (∀ i, (e.symm i).val = τ i) ∧ g.Allows b.length τ := by
  have he : a.length = b.length := by simpa using Fintype.card_congr e
  cases g with
  | planar =>
    refine ⟨id, ?_, Geometry.allows_id _ _⟩
    intro i
    obtain ⟨j, rfl⟩ := e.surjective i
    rw [Equiv.symm_apply_apply, id_eq, hσ, hg _ j.isLt]
  | braided =>
    refine ⟨fun j => if h : j < b.length then (e.symm ⟨j, h⟩).val else 0, ?_, trivial⟩
    intro i
    simp
  | annular =>
    obtain ⟨k, hk⟩ := hg
    let t := a.length - k % a.length
    refine ⟨fun j => (j + t) % b.length, ?_, t, fun _ _ => rfl⟩
    intro i
    obtain ⟨j, rfl⟩ := e.surjective i
    rw [Equiv.symm_apply_apply, hσ, hk _ j.isLt, ← he]
    dsimp only
    have ht : k % a.length + t = a.length :=
      Nat.add_sub_of_le (Nat.mod_lt k (Nat.zero_lt_of_lt j.isLt)).le
    rw [← Nat.add_mod_mod j.val k, Nat.mod_add_mod, Nat.add_assoc,
      ht, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

end Diagram

end

end B0190.Statements
