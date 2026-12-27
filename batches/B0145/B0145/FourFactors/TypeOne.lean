module

public import B0145.FourFactors.Certificate
public import B0017.SevenSubgroups

@[expose] public section

namespace B0145.FourFactors

open Statements B0017.Statements

variable {E : Type} [AddCommGroup E]

def splitEquiv (E : Type) [AddCommGroup E] : W × E ≃ Cube × (Fin 2 × E × Fin 2) where
  toFun x := ((x.1.1, x.1.2.1, x.1.2.2.1), (hi x.1.2.2.2, x.2, lo x.1.2.2.2))
  invFun y := ((y.1.1, y.1.2.1, y.1.2.2, digit y.2.2.2 + dbl y.2.1), y.2.2.1)
  left_inv x := by
    have one : ∀ z : Fin 4, digit (lo z) + dbl (hi z) = z := by decide
    change ((x.1.1, x.1.2.1, x.1.2.2.1, digit (lo x.1.2.2.2) + dbl (hi x.1.2.2.2)), x.2) = x
    rw [one]
  right_inv y := by
    have one : ∀ a b : Fin 2, hi (digit a + dbl b) = b := by decide
    have two : ∀ a b : Fin 2, lo (digit a + dbl b) = a := by decide
    change ((y.1.1, y.1.2.1, y.1.2.2), (hi (digit y.2.2.2 + dbl y.2.1), y.2.2.1,
      lo (digit y.2.2.2 + dbl y.2.1))) = y
    rw [one, two]

theorem splitEquiv_symm_add (x y : W × E) :
    (splitEquiv E).symm (splitEquiv E x + splitEquiv E y) =
      x + y + (((0, 0, 0, dbl (lo x.1.2.2.2 * lo y.1.2.2.2)) : W), (0 : E)) := by
  have one : ∀ z z' : Fin 4, digit (lo z + lo z') + dbl (hi z + hi z') =
      z + z' + dbl (lo z * lo z') := by decide
  exact Prod.ext (Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm
    (Prod.ext (add_zero _).symm (one _ _)))) (add_zero _).symm

theorem low_mem_seven : ∀ v : V, v ∈ sub 7 → v.2.2.2 = 0 := by
  intro v
  rw [mem_sub]
  revert v
  decide +kernel

theorem split_add_mem {H : AddSubgroup (W × E)} (exp : ∀ t : E, t + t = 0)
    (h : reduction H ≤ sub 7 ∨ e3 ∈ reduction H) {x y : W × E} (hx : x ∈ H) (hy : y ∈ H) :
    (splitEquiv E).symm (splitEquiv E x + splitEquiv E y) ∈ H := by
  rw [splitEquiv_symm_add]
  rcases (show ∀ c : Fin 2, c = 0 ∨ c = 1 by decide) (lo x.1.2.2.2 * lo y.1.2.2.2) with hc | hc
  · rw [hc, show (((0, 0, 0, dbl 0) : W), (0 : E)) = 0 from rfl, add_zero]
    exact H.add_mem hx hy
  · rcases h with h | h
    · have lx := low_mem_seven _ (h ⟨x, hx, rfl⟩)
      change lo x.1.2.2.2 = 0 at lx
      rw [lx, zero_mul] at hc
      exact absurd hc (by decide)
    · rw [hc, show (((0, 0, 0, dbl 1) : W), (0 : E)) = (up e3, 0) from rfl]
      exact H.add_mem (H.add_mem hx hy) (double_mem exp h)

theorem four_smul_eq_zero (exp : ∀ t : E, t + t = 0) (g : Cube × (Fin 2 × E × Fin 2)) :
    g + g + g + g = 0 := by
  have a : ∀ z : Fin 4, z + z + z + z = 0 := by decide
  have b : ∀ z : Fin 2, z + z + z + z = 0 := by decide
  have c : ∀ t : E, t + t + t + t = 0 := fun t => by rw [exp, zero_add, exp]
  exact Prod.ext (Prod.ext (a _) (Prod.ext (a _) (a _)))
    (Prod.ext (b _) (Prod.ext (c _) (b _)))

def splitImage (exp : ∀ t : E, t + t = 0) (H : AddSubgroup (W × E))
    (h : reduction H ≤ sub 7 ∨ e3 ∈ reduction H) : AddSubgroup (Cube × (Fin 2 × E × Fin 2)) where
  carrier := splitEquiv E '' (H : Set (W × E))
  zero_mem' := ⟨0, H.zero_mem, Prod.ext rfl (Prod.ext (by decide : hi 0 = 0)
    (Prod.ext rfl (by decide : lo 0 = 0)))⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨_, split_add_mem exp h hx hy, Equiv.apply_symm_apply _ _⟩
  neg_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    have closed : ∀ {a b}, a ∈ splitEquiv E '' (H : Set (W × E)) →
        b ∈ splitEquiv E '' (H : Set (W × E)) → a + b ∈ splitEquiv E '' (H : Set (W × E)) := by
      rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      exact ⟨_, split_add_mem exp h hx hy, Equiv.apply_symm_apply _ _⟩
    have m : splitEquiv E x ∈ splitEquiv E '' (H : Set (W × E)) := ⟨x, hx, rfl⟩
    have eq : -splitEquiv E x = splitEquiv E x + splitEquiv E x + splitEquiv E x :=
      neg_eq_of_add_eq_zero_right (by rw [← add_assoc, ← add_assoc]; exact four_smul_eq_zero exp _)
    rw [eq]
    exact closed (closed m m) m

theorem mem_splitImage (exp : ∀ t : E, t + t = 0) (H : AddSubgroup (W × E))
    (h : reduction H ≤ sub 7 ∨ e3 ∈ reduction H) (x : W × E) :
    splitEquiv E x ∈ splitImage exp H h ↔ x ∈ H :=
  show splitEquiv E x ∈ splitEquiv E '' (H : Set (W × E)) ↔ x ∈ H from
    (splitEquiv E).injective.mem_set_image

theorem normalForm_mixed [Finite E] (exp : ∀ t : E, t + t = 0) {I : Type} [Fintype I]
    (small : Fintype.card I ≤ 7) (H : I → AddSubgroup (W × E))
    (h : ∀ i, reduction (H i) ≤ sub 7 ∨ e3 ∈ reduction (H i)) :
    IsMixedRepresentable (logIndex 2 H) := by
  have b : ∀ z : Fin 2, z + z = 0 := by decide
  have exp' : ∀ t : Fin 2 × E × Fin 2, t + t = 0 := fun t =>
    Prod.ext (b _) (Prod.ext (exp _) (b _))
  have mix := B0017.Z4Cube.at_most_seven exp' small fun i => splitImage exp (H i) (h i)
  have eq : logIndex 2 (fun i => splitImage exp (H i) (h i)) = logIndex 2 H := by
    funext s
    have card : Nat.card ↥(s.inf H) = Nat.card ↥(s.inf fun i => splitImage exp (H i) (h i)) := by
      refine Nat.card_congr ((splitEquiv E).subtypeEquiv fun x => ?_)
      simp only [Finset.inf_eq_iInf, AddSubgroup.mem_iInf, mem_splitImage]
    rw [logIndex, logIndex, ← card, Nat.card_congr (splitEquiv E)]
  rw [← eq]
  exact mix

end B0145.FourFactors
