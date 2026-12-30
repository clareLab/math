module

public import B0190.Pictures.LevelCounts
public import B0190.Pictures.PartialMaps

@[expose] public section

namespace B0190

noncomputable section

open scoped Classical

variable {I : Type*} [Fintype I] {M D : ℕ} (d : I → Fin (M + 1) → ℕ)

abbrev LevelPoint (i : I) := Σ j : Fin (M + 1), Fin (d i j)

abbrev Auxiliary := ∀ i, LevelPoint d i

abbrev LevelFibre (l : I → Fin (M + 1)) := ∀ i, Fin (d i (l i))

def levelCoordinates : Auxiliary d ≃ Σ l, LevelFibre d l where
  toFun p := ⟨fun i => (p i).1, fun i => (p i).2⟩
  invFun p i := ⟨p.1 i, p.2 i⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (W : Type*) [Fintype W]

def auxiliaryDenominator (p : W × Auxiliary d) :=
  stateDenominator W (LevelFibre d) (levelCoordinates d p.2)

abbrev Configurations (D : ℕ) := Copies D (auxiliaryDenominator d W)

def configurationEquiv (D : ℕ) :
    Configurations d W D ≃ States W (LevelFibre d) D where
  toFun p := (p.1.1, ⟨levelCoordinates d p.1.2, p.2⟩)
  invFun p := ⟨(p.1, (levelCoordinates d).symm p.2.1), p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_configurations [Nonempty W] (hd : IsCommonMultiple W (LevelFibre d) D) :
    Fintype.card (Configurations d W D) = D :=
  (Fintype.card_congr (configurationEquiv d W D)).trans (card_states _ _ _ hd)

theorem card_configurations_level [Nonempty W] (hd : IsCommonMultiple W (LevelFibre d) D)
    (f : W → I) (t : W → Fin (M + 1)) :
    (Finset.univ.filter fun p : Configurations d W D =>
      (p.1.2 (f p.1.1)).1 = t p.1.1).card * (M + 1) = D := by
  have hh := card_forbidden_level W D (LevelFibre d) hd f t
  rw [Fintype.card_fin] at hh
  refine Eq.trans (congrArg (· * (M + 1)) ?_) hh
  apply Finset.card_equiv (configurationEquiv d W D)
  intro x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

theorem auxiliaryDenominator_eq (x : W) (p : Auxiliary d) :
    auxiliaryDenominator d W (x, p) =
      Fintype.card W * (Fintype.card (I → Fin (M + 1)) * ∏ i, d i (p i).1) := by
  have he : Fintype.card (LevelFibre d (fun i => (p i).1)) = ∏ i, d i (p i).1 := by
    have h := Fintype.card_pi (α := fun i => Fin (d i (p i).1))
    simp only [Fintype.card_fin] at h
    exact h
  rw [← he]
  rfl

variable {W} {V : Type*} [Fintype V]

theorem auxiliaryDenominator_update (x : W) (y : V) (p : Auxiliary d) (i : I)
    (u : LevelPoint d i)
    (h : Fintype.card W * d i (p i).1 = Fintype.card V * d i u.1) :
    auxiliaryDenominator d W (x, p) =
      auxiliaryDenominator d V (y, Function.update p i u) := by
  rw [auxiliaryDenominator_eq, auxiliaryDenominator_eq,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => d j ((Function.update p i u) j).1) (Finset.mem_univ i),
    Function.update_self]
  have he : (∏ j ∈ Finset.univ.erase i, d j ((Function.update p i u) j).1) =
      ∏ j ∈ Finset.univ.erase i, d j (p j).1 := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [he, mul_left_comm (Fintype.card W), mul_left_comm (Fintype.card V),
    ← mul_assoc (Fintype.card W), ← mul_assoc (Fintype.card V), h]

theorem exists_configuration_size {J : Type*} [Fintype J] (V : J → Type*)
    [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)] (hp : ∀ i l, 0 < d i l) :
    ∃ D : ℕ, 0 < D ∧ ∀ j, IsCommonMultiple (V j) (LevelFibre d) D := by
  let : ∀ l, Nonempty (LevelFibre d l) := fun l => ⟨fun i => ⟨0, hp i (l i)⟩⟩
  let c (p : J × (I → Fin (M + 1))) :=
    Fintype.card (V p.1) * (Fintype.card (I → Fin (M + 1)) * Fintype.card (LevelFibre d p.2))
  refine ⟨∏ p, c p, Finset.prod_pos fun _ _ =>
    Nat.mul_pos Fintype.card_pos (Nat.mul_pos Fintype.card_pos Fintype.card_pos), ?_⟩
  exact fun j l => Finset.dvd_prod_of_mem c (Finset.mem_univ (j, l))

end

end B0190
