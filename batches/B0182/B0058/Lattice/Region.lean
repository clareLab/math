module

public import B0058.Lattice.Newton
public import B0058.Lattice.Periodic

@[expose] public section

namespace B0058

open Finset Function

variable {A : Type*} [AddCommGroup A] {n : ℕ}

theorem parallelepiped_snoc_eq {m : ℕ} (x : Fin n → ℤ) (h : Fin m → Fin n → ℤ)
    (a : Fin n → ℤ) (v : Fin (m + 1) → Fin 2) :
    parallelepiped x (Fin.snoc h a : Fin (m + 1) → Fin n → ℤ) v =
      parallelepiped x h (Fin.init v) + ((v (Fin.last m) : ℕ) : ℤ) • a := by
  conv_lhs => rw [← Fin.snoc_init_self v]
  rw [parallelepiped_snoc]
  simp only [parallelepiped]
  abel

namespace IsPolynomialLTOn

variable {r : ℕ} {U : Set (Fin n → ℤ)}

theorem subset {U' : Set (Fin n → ℤ)} (hU : U' ⊆ U) {F : (Fin n → ℤ) → A}
    (hF : IsPolynomialLTOn r U F) : IsPolynomialLTOn r U' F :=
  fun m x h hU' => hF m x h fun v => hU (hU' v)

theorem add {F G : (Fin n → ℤ) → A} (hF : IsPolynomialLTOn r U F)
    (hG : IsPolynomialLTOn r U G) : IsPolynomialLTOn r U (fun x => F x + G x) :=
  fun m x h hU => (hF m x h hU).add (hG m x h hU)

theorem sub {F G : (Fin n → ℤ) → A} (hF : IsPolynomialLTOn r U F)
    (hG : IsPolynomialLTOn r U G) : IsPolynomialLTOn r U (fun x => F x - G x) :=
  fun m x h hU => (hF m x h hU).sub (hG m x h hU)

theorem sum {α : Type*} (s : Finset α) {F : α → (Fin n → ℤ) → A}
    (hF : ∀ a ∈ s, IsPolynomialLTOn r U (F a)) :
    IsPolynomialLTOn r U (fun x => ∑ a ∈ s, F a x) :=
  fun m x h hU => IsDegreeLT.sum s fun a ha => hF a ha m x h hU

theorem smul_of_le {a b : ℕ} {f : (Fin n → ℤ) → ℤ} {G : (Fin n → ℤ) → A}
    (hf : IsPolynomialLT (a + 1) f) (hG : IsPolynomialLTOn b U G) (h : b ≠ 0 → a + b ≤ r) :
    IsPolynomialLTOn r U (fun x => f x • G x) := by
  intro m x k hU
  by_cases hb : b = 0
  · subst hb
    obtain ⟨c, hc, hGc⟩ := hG m x k hU
    have hc0 : ∀ S, c S = 0 := fun S => hc S (Nat.zero_le _)
    have : (fun v => f (parallelepiped x k v) • G (parallelepiped x k v)) = fun _ => (0 : A) := by
      funext v
      rw [show G (parallelepiped x k v) = monomialSum c v from hGc v]
      simp [monomialSum, hc0]
    rw [this]
    exact IsDegreeLT.zero r
  · exact ((hf m x k).smul (hG m x k hU)).mono (by have := h hb; omega)

theorem comp_affine {n' : ℕ} {U' : Set (Fin n' → ℤ)} {F : (Fin n → ℤ) → A}
    (hF : IsPolynomialLTOn r U F) (L : (Fin n' → ℤ) →+ (Fin n → ℤ)) (c : Fin n → ℤ)
    (hL : ∀ y ∈ U', L y + c ∈ U) : IsPolynomialLTOn r U' (fun y => F (L y + c)) := by
  intro m x h hU
  have hp : ∀ v, L (parallelepiped x h v) + c = parallelepiped (L x + c) (fun i => L (h i)) v := by
    intro v
    rw [parallelepiped_map]
    simp only [parallelepiped]
    abel
  have := hF m (L x + c) (fun i => L (h i)) fun v => hp v ▸ hL _ (hU v)
  convert this using 1
  funext v
  exact congrArg F (hp v)

theorem fwdDiff {F : (Fin n → ℤ) → A} (hF : IsPolynomialLTOn r U F) (a : Fin n → ℤ)
    {U' : Set (Fin n → ℤ)}
    (hU : ∀ (m : ℕ) (x : Fin n → ℤ) (h : Fin m → Fin n → ℤ), (∀ v, parallelepiped x h v ∈ U') →
      ∀ v, parallelepiped x (Fin.snoc h a : Fin (m + 1) → Fin n → ℤ) v ∈ U) :
    IsPolynomialLTOn (r - 1) U' (_root_.fwdDiff a F) := by
  rw [isPolynomialLTOn_iff] at hF ⊢
  intro r' hr h x hx
  rw [iteratedDiff_fwdDiff]
  exact hF (r' + 1) (by omega) _ x (hU r' x h hx)

end IsPolynomialLTOn

theorem IsPeriodic.comp_affine {p : ℕ} {α : Type*} {m : ℕ} {f : (Fin n → ℤ) → α}
    (hf : IsPeriodic p f) (L : (Fin m → ℤ) →+ (Fin n → ℤ)) (c : Fin n → ℤ) :
    IsPeriodic p (fun y => f (L y + c)) := by
  intro y i
  simp only [map_add, map_zsmul]
  rw [add_right_comm, hf.add_smul]

theorem IsPeriodic.comp_update {p : ℕ} {α : Type*} {f : (Fin n → ℤ) → α} (hf : IsPeriodic p f)
    (i : Fin n) (t : ℤ) : IsPeriodic p (fun x => f (Function.update x i t)) := by
  have h : (fun x => f (Function.update x i t)) =
      fun y => f (coordinateProjection i y + t • unitVector i) := by
    funext x
    rw [coordinateProjection_apply, ← update_eq_add_smul_unitVector]
  rw [h]
  exact hf.comp_affine _ _

theorem unitVector_apply_self (i : Fin n) : unitVector i i = 1 := by
  simp [unitVector]

theorem unitVector_apply_of_ne {i j : Fin n} (h : j ≠ i) : unitVector i j = 0 := by
  simp [unitVector, h]

theorem smul_add_prime_smul {p : ℕ} (hA : ∀ z : A, p • z = 0) (t : ℤ) (z : A) :
    (t + p) • z = t • z := by
  rw [add_smul, natCast_zsmul, hA, add_zero]

end B0058
