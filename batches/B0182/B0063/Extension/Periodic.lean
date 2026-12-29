module

public import B0063.Extension.Lifting
public import B0058.Homogeneity.Main

@[expose] public section

namespace B0063

open Finset Function B0058 B0058.Nilspace Nilspace

variable {W E A : Type*} [AddCommGroup A] [AddAction A E] {NW : Nilspace W} {NE : Nilspace E}
  {P : E → W} {t : ℕ}

namespace IsExtension

theorem isPolynomialMap_comp (hP : IsExtension A NW NE.toCubeStructure P t) {G : Type*}
    [AddCommGroup G] {g : G → E} (hg : NE.IsPolynomialMap g) :
    NW.IsPolynomialMap (fun x => P (g x)) :=
  fun m x h => hP.map_mem m _ (hg m x h)

theorem isPolynomialMap_vadd (hP : IsExtension A NW NE.toCubeStructure P t) {n : ℕ}
    {Δ : (Fin n → ℤ) → A} (hΔ : IsPolynomialLT (t + 1) Δ) {g : (Fin n → ℤ) → E}
    (hg : NE.IsPolynomialMap g) : NE.IsPolynomialMap (fun x => Δ x +ᵥ g x) := by
  intro m x h
  rw [← mem_cubeOn_fin]
  exact hP.vadd_mem_cubeOn (hg.mem_cubeOn x h) (hΔ m x h)

theorem exists_periodic_lift (hP : IsExtension A NW NE.toCubeStructure P t) (ht : 1 ≤ t)
    {p : ℕ} [NeZero p] (hE : NE.IsHomogeneous p) {n : ℕ} {b : (Fin n → ℤ) → W}
    (hb : NW.IsPolynomialMap b) (hbp : IsPeriodic p b) :
    ∃ g : (Fin n → ℤ) → E, NE.IsPolynomialMap g ∧ IsPeriodic p g ∧ ∀ x, P (g x) = b x := by
  obtain ⟨g, hg, hgb⟩ := hP.exists_lift_polynomialMap ht hb
  refine ⟨periodize p g, isHomogeneous_iff.1 hE _ _ hg, periodize_isPeriodic p g, fun x => ?_⟩
  have h1 : (fun y => P (periodize p g y)) = periodize p b := by
    funext y
    simp only [periodize]
    rw [hgb]
  have h2 := congrFun h1 x
  rw [hbp.periodize_eq] at h2
  exact h2

theorem isHomogeneous (hP : IsExtension A NW NE.toCubeStructure P t) {p : ℕ} (hp : p.Prime)
    (hA : ∀ a : A, p • a = 0) (hW : NW.IsHomogeneous p)
    (hL : ∀ (n : ℕ) (b : (Fin n → ℤ) → W), NW.IsPolynomialMap b → IsPeriodic p b →
      ∃ g : (Fin n → ℤ) → E, NE.IsPolynomialMap g ∧ IsPeriodic p g ∧ ∀ x, P (g x) = b x) :
    NE.IsHomogeneous p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [isHomogeneous_iff]
  intro n g hg
  obtain ⟨β, hβ, hβp, hβb⟩ := hL n (periodize p (fun x => P (g x)))
    (isHomogeneous_iff.1 hW _ _ (hP.isPolynomialMap_comp hg)) (periodize_isPeriodic p _)
  have hred : ∀ x : Fin n → ℤ, (∀ i, 0 ≤ x i ∧ x i < p) →
      (fun i => (((x i : ℤ) : ZMod p).val : ℤ)) = x := by
    intro x hx
    funext i
    rw [ZMod.val_intCast, Int.emod_eq_of_lt (hx i).1 (hx i).2]
  have hbox : ∀ x : Fin n → ℤ, ∀ i, 0 ≤ (((x i : ℤ) : ZMod p).val : ℤ) ∧
      (((x i : ℤ) : ZMod p).val : ℤ) < p :=
    fun x i => ⟨Nat.cast_nonneg _, by exact_mod_cast ZMod.val_lt _⟩
  have hrel : ∀ x : Fin n → ℤ, (∀ i, 0 ≤ x i ∧ x i < p) → P (β x) = P (g x) := by
    intro x hx
    rw [hβb x]
    show P (g (fun i => (((x i : ℤ) : ZMod p).val : ℤ))) = P (g x)
    rw [hred x hx]
  have hδ : IsPolynomialLTOn (t + 1) {x : Fin n → ℤ | ∀ i, 0 ≤ x i ∧ x i < p}
      (fun x => actionDifference A (β x) (g x)) := by
    intro m x h hU
    exact hP.isDegreeLT_actionDifference (hβ.mem_cubeOn x h) (hg.mem_cubeOn x h)
      (fun v => hrel _ (hU v))
  obtain ⟨Δ, hΔ, hΔp, hΔe⟩ := exists_periodic_eq_on_box hp hA hδ
  have hGg : ∀ x : Fin n → ℤ, (∀ i, 0 ≤ x i ∧ x i < p) → Δ x +ᵥ β x = g x := by
    intro x hx
    rw [hΔe x hx]
    exact hP.vadd_actionDifference (hrel x hx)
  have hper : IsPeriodic p (fun x => Δ x +ᵥ β x) := by
    intro x i
    simp only
    rw [hΔp x i, hβp x i]
  have heq : (fun x : Fin n → ℤ => g (fun i => (((x i : ℤ) : ZMod p).val : ℤ))) =
      fun x => Δ x +ᵥ β x := by
    rw [← hper.periodize_eq]
    funext x
    show g (fun i => (((x i : ℤ) : ZMod p).val : ℤ)) =
      Δ (fun i => (((x i : ℤ) : ZMod p).val : ℤ)) +ᵥ β (fun i => (((x i : ℤ) : ZMod p).val : ℤ))
    rw [hGg _ (hbox x)]
  rw [heq]
  exact hP.isPolynomialMap_vadd hΔ hβ

end IsExtension

end B0063
