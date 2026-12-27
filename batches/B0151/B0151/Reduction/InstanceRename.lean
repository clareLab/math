module

public import B0151.Reduction.Rename
public import B0151.Game.Solution

@[expose] public section

namespace B0040

namespace LinCons

open B0151

variable {m : ℕ}

def toConstraint [NeZero m] : LinCons ℕ m → Constraint m
  | .zero x => .zero x
  | .tri x y z c => .tri x y z ⟨c.val, ZMod.val_lt c⟩

theorem exists_eq_of_mem_vars [NeZero m] {V : Type} (κ : V → ℕ) (c : LinCons V m) {x : ℕ}
    (hx : x ∈ ((c.map κ).toConstraint).vars) : ∃ v, κ v = x := by
  cases c with
  | zero a =>
    simp only [map, toConstraint, Constraint.vars, List.mem_singleton] at hx
    exact ⟨a, hx.symm⟩
  | tri a b d c =>
    simp only [map, toConstraint, Constraint.vars, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨a, rfl⟩
    · exact ⟨b, rfl⟩
    · exact ⟨d, rfl⟩

end LinCons

end B0040

namespace B0151

open B0040

namespace LinList

variable {m : ℕ} [NeZero m]

theorem toLinCons_toConstraint (L : LinList m) (κ : L.V → ℕ) (X : Instance m)
    (h3 : ∀ v, κ v ∈ X.vars) (c : LinCons L.V m) (hc : (c.map κ).toConstraint ∈ X) :
    X.toLinCons _ hc = c.map fun v => (⟨κ v, h3 v⟩ : X.vars) := by
  cases c with
  | zero a => rfl
  | tri a b d c =>
    show LinCons.tri _ _ _ (((c.val : ℕ) : ZMod m)) = LinCons.tri _ _ _ c
    rw [ZMod.natCast_zmod_val]

theorem exists_rename_instance (L : LinList m) (κ : L.V → ℕ) (hκ : Function.Injective κ)
    (X : Instance m) (h1 : ∀ c ∈ L.cons, (c.map κ).toConstraint ∈ X)
    (h2 : ∀ c' ∈ X, ∃ c ∈ L.cons, (c.map κ).toConstraint = c') (h3 : ∀ v, κ v ∈ X.vars) :
    ∃ e : L.V ≃ X.toLin.V, (∀ c ∈ L.cons, c.map e ∈ X.toLin.cons) ∧
      ∀ c' ∈ X.toLin.cons, ∃ c ∈ L.cons, c.map e = c' := by
  have hsurj : Function.Surjective fun v => (⟨κ v, h3 v⟩ : X.vars) := by
    rintro ⟨x, hx⟩
    simp only [Instance.vars, List.mem_toFinset, List.mem_flatMap] at hx
    obtain ⟨c', hc', hxc⟩ := hx
    obtain ⟨c, -, rfl⟩ := h2 c' hc'
    obtain ⟨v, rfl⟩ := LinCons.exists_eq_of_mem_vars κ c hxc
    exact ⟨v, rfl⟩
  refine ⟨Equiv.ofBijective (fun v => (⟨κ v, h3 v⟩ : X.vars))
    ⟨fun u v huv => hκ (congrArg Subtype.val huv), hsurj⟩, fun c hc => ?_, fun c' hc' => ?_⟩
  · have e1 := toLinCons_toConstraint L κ X h3 c (h1 c hc)
    show _ ∈ X.attach.map (fun c => X.toLinCons c.1 c.2)
    exact List.mem_map.mpr ⟨⟨_, h1 c hc⟩, List.mem_attach _ _, e1⟩
  · obtain ⟨d, hd, -, -, rfl⟩ := X.mem_toLin hc'
    obtain ⟨c, hc, rfl⟩ := h2 d hd
    exact ⟨c, hc, (toLinCons_toConstraint L κ X h3 c hd).symm⟩

theorem hasOpSol_iff_instance (L : LinList m) (κ : L.V → ℕ) (hκ : Function.Injective κ)
    (X : Instance m) (h1 : ∀ c ∈ L.cons, (c.map κ).toConstraint ∈ X)
    (h2 : ∀ c' ∈ X, ∃ c ∈ L.cons, (c.map κ).toConstraint = c') (h3 : ∀ v, κ v ∈ X.vars) :
    (L.HasOpSol ↔ X.toLin.HasOpSol) ∧ (L.HasFinOpSol ↔ X.toLin.HasFinOpSol) := by
  obtain ⟨e, he1, he2⟩ := exists_rename_instance L κ hκ X h1 h2 h3
  exact hasOpSol_iff_of_rename e he1 he2

end LinList

end B0151
