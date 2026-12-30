module

public import B0190.Pictures.Replication
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace B0190

noncomputable section

open scoped Classical

variable {I J W : Type*} [Fintype I] [Fintype J] [Fintype W]

theorem card_coordinate_condition (i : I) (f : (I → J) → J)
    (hf : ∀ x t, f (Function.update x i t) = f x) :
    (Finset.univ.filter fun x : I → J => x i = f x).card * Fintype.card J =
      Fintype.card (I → J) := by
  let S := {x : I → J // x i = f x}
  let e : S × J ≃ (I → J) := {
    toFun p := Function.update p.1.val i p.2
    invFun x := (⟨Function.update x i (f x), by rw [hf, Function.update_self]⟩, x i)
    left_inv := by
      rintro ⟨⟨x, hx⟩, t⟩
      apply Prod.ext
      · apply Subtype.ext
        simp only [hf, Function.update_idem, ← hx, Function.update_eq_self]
      · exact Function.update_self _ _ _
    right_inv := by
      intro x
      simp }
  simpa only [S, Fintype.card_prod, Fintype.card_subtype] using Fintype.card_congr e

theorem card_coordinate_collision {i j : I} (h : i ≠ j) :
    (Finset.univ.filter fun x : I → J => x i = x j).card * Fintype.card J =
      Fintype.card (I → J) :=
  card_coordinate_condition i (fun x : I → J => x j) fun _ _ =>
    Function.update_of_ne h.symm _ _

theorem card_coordinate_value (i : I) (t : J) :
    (Finset.univ.filter fun x : I → J => x i = t).card * Fintype.card J =
      Fintype.card (I → J) :=
  card_coordinate_condition i (fun _ => t) fun _ _ => rfl

variable (W) {K : Type*} [Fintype K] (A : K → Type*) [∀ l, Fintype (A l)] (D : ℕ)

def stateDenominator (p : Σ l, A l) := Fintype.card W * denominator A p

abbrev States := W × Copies D (stateDenominator W A)

def IsCommonMultiple : Prop :=
  ∀ l, Fintype.card W * (Fintype.card K * Fintype.card (A l)) ∣ D

theorem card_states_over [Nonempty W] [Nonempty K] (hd : IsCommonMultiple W A D)
    (P : W → K → Prop) (n b : ℕ) (hb : ∀ x,
      (Finset.univ.filter (P x)).card * n = Fintype.card K * b) :
    (Finset.univ.filter fun p : States W A D => P p.1 p.2.1.1).card * n = D * b := by
  apply Nat.eq_of_mul_eq_mul_left
    (Nat.mul_pos (Fintype.card_pos (α := W)) (Fintype.card_pos (α := K)))
  rw [Finset.card_filter, Fintype.sum_prod_type, ← mul_assoc, Finset.mul_sum]
  have hx (x : W) :
      Fintype.card W * Fintype.card K *
        (∑ p : Copies D (stateDenominator W A), if P x p.1.1 then 1 else 0) =
      (Finset.univ.filter (P x)).card * D := by
    rw [Fintype.sum_sigma, Fintype.sum_sigma, Finset.mul_sum, Finset.card_filter,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : P x l
    · change Fintype.card W * Fintype.card K *
        (∑ _ : A l, ∑ _ : Fin (D / (Fintype.card W * (Fintype.card K * Fintype.card (A l)))),
          if P x l then 1 else 0) = (if P x l then 1 else 0) * D
      simp only [h, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, mul_one, one_mul]
      rw [← mul_assoc, mul_assoc (Fintype.card W) (Fintype.card K), Nat.mul_div_cancel' (hd l)]
    · simp [h]
  simp_rw [hx]
  rw [Finset.sum_mul]
  simp_rw [mul_right_comm _ D n, hb, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.cast_id]
  ring

theorem card_states [Nonempty W] [Nonempty K] (hd : IsCommonMultiple W A D) :
    Fintype.card (States W A D) = D := by
  simpa using card_states_over W A D hd (fun _ _ => True) 1 1 (by simp)

theorem card_forbidden_level [Nonempty W] [Nonempty J] (B : (I → J) → Type*)
    [∀ l, Fintype (B l)] (hd : IsCommonMultiple W B D) (f : W → I) (t : W → J) :
    (Finset.univ.filter fun p : States W B D =>
      p.2.1.1 (f p.1) = t p.1).card * Fintype.card J = D := by
  simpa using card_states_over W B D hd (fun x l => l (f x) = t x)
    (Fintype.card J) 1 (fun x => by simpa using card_coordinate_value (f x) (t x))

end

end B0190
