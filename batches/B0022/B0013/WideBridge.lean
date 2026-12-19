module

public import B0013.WideIndex

@[expose] public section

namespace B0013.Wide
open Statements Finset

variable {h m n : Nat}

theorem lift {J A : Type} [Numbered A] (ix : J → A) (inj : Function.Injective ix)
    (b : J → Bool) : ∃ z : Assignment, z ∘ tag ∘ ix = b := by
  classical
  let g := tag ∘ ix
  have unique : Function.Injective g := (injective A).comp inj
  let z (i : Nat) := if h : ∃ j, g j = i then b h.choose else false
  refine ⟨z, ?_⟩
  funext j
  change z (g j) = b j
  have e : ∃ s, g s = g j := ⟨j, rfl⟩
  simp only [z, dite_eq_left e, unique e.choose_spec]

theorem projection (F : Payload h m n) (a x u v : Assignment) :
    eval (matrix F) (step (put a (X h m n) x) (later h m n) u v) = true ↔
      Check F (a ∘ tag (A := Wire h m n) ∘ outside) (x ∘ tag (A := Wire h m n) ∘ ask)
        (u ∘ tag (A := Wire h m n) ∘ cell) (v ∘ tag (A := Wire h m n) ∘ answer) := by
  rw [matrix, encoded, sat_emit]
  apply iff_of_eq
  congr 1 <;> funext z <;>
    simp [step, put, X, later, Function.comp_def, region_mem, outside, cell, ask, answer,
      -Prod.exists, -Sum.exists]

theorem suffix (F : Payload h m n) (a : Assignment) :
    (∃ x, ∀ u, ∃ v, eval (matrix F) (step (put a (X h m n) x) (later h m n) u v) = true) ↔
      DNF F (a ∘ tag (A := Wire h m n) ∘ outside) := by
  rw [← game]
  constructor
  · rintro ⟨x, yes⟩
    refine ⟨x ∘ tag (A := Wire h m n) ∘ ask, fun u => ?_⟩
    obtain ⟨z, hz⟩ := lift (cell (n := n)) (fun _ _ e => Sum.inl.inj (Sum.inr.inj e)) u
    obtain ⟨v, hv⟩ := yes z
    rw [projection, hz] at hv
    exact ⟨_, hv⟩
  rintro ⟨x, yes⟩
  obtain ⟨b, hb⟩ := lift (ask (n := n)) (fun _ _ e => Sum.inr.inj (Sum.inl.inj e)) x
  refine ⟨b, fun u => ?_⟩
  obtain ⟨v, hv⟩ := yes (u ∘ tag (A := Wire h m n) ∘ cell)
  obtain ⟨r, hr⟩ := lift (answer (n := n)) (fun _ _ e => Sum.inr.inj (Sum.inr.inj e)) v
  exact ⟨r, by rwa [projection, hb, hr]⟩

theorem fails (F : Payload h m n) (a : Assignment) :
    Fails (X h m n) (later h m n) (matrix F).toFinset a ↔
      ¬ DNF F (a ∘ tag (A := Wire h m n) ∘ outside) := by
  classical
  rw [← suffix]
  simp only [Fails, Lose, miss_iff]
  push Not
  rfl

theorem four (F : Payload h m n) (a : Assignment) :
    Four (matrix F) (initial h m n) (later h m n) a ↔ ∀ y, DNF F y := by
  have fixed (b : Assignment) :
      put a (Y h m n) b ∘ tag ∘ (outside (h := h) (m := m) (n := n)) =
        b ∘ tag (A := Wire h m n) ∘ outside := by
    funext j
    have mem : tag (A := Wire h m n) (outside j) ∈ Y h m n := (region_mem ..).mpr ⟨j, rfl⟩
    simp only [Function.comp_apply, put, ite_eq_left mem]
  constructor
  · intro test y
    obtain ⟨b, hb⟩ := lift (outside (h := h) (m := m))
      (fun _ _ e => Sum.inl.inj (Sum.inl.inj e)) y
    have yes := (suffix F (put a (Y h m n) b)).mp (test b)
    rwa [fixed, hb] at yes
  exact fun yes b => (suffix F (put a (Y h m n) b)).mpr (yes _)

end B0013.Wide
