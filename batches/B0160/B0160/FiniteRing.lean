module

public import B0160.Image.Product
public import B0160.Main
public import B0160.Sharpness

@[expose] public section

namespace B0160

open Statements

universe u v w w'

theorem sum_sum_sum_comm {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    (f : α → β → ι → ℝ) : ∑ x, ∑ y, ∑ i, f x y i = ∑ i, ∑ x, ∑ y, f x y i :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

theorem isUnit_natCast_ringEquiv_pi {S : Type*} [CommRing S] {ι : Type*} {R : ι → Type*}
    [∀ i, CommRing (R i)] (e : S ≃+* ∀ i, R i) {k : ℕ} (hk : IsUnit (k : S)) (i : ι) :
    IsUnit (k : R i) := by
  simpa using hk.map ((Pi.evalRingHom R i).comp e.toRingHom)

theorem mul_sum_le_of_forall {α ι : Type*} [Fintype α] [Fintype ι] (k C : ℝ) (a : α → ι → ℝ)
    (b : α → α → ι → ℝ) (h : ∀ i, k * ∑ x, a x i ≤ C * ∑ x, ∑ y, b x y i) :
    k * ∑ x, ∑ i, a x i ≤ C * ∑ x, ∑ y, ∑ i, b x y i := by
  rw [sum_sum_sum_comm, Finset.sum_comm (f := a), Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h i

theorem mul_sum_le_of_forall_add {α ι : Type*} [Fintype α] [Fintype ι] (k C K : ℝ) (a : ι → ℝ)
    (b : α → α → ι → ℝ) (c : α → ι → ℝ)
    (h : ∀ i, k * a i ≤ C * ∑ x, ∑ y, b x y i + K * ∑ x, c x i) :
    k * ∑ i, a i ≤ C * ∑ x, ∑ y, ∑ i, b x y i + K * ∑ x, ∑ i, c x i := by
  rw [sum_sum_sum_comm, Finset.sum_comm (f := c), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => h i

theorem pointwise_image_finite_abelian_finite_ring :
    ∀ (A : Type u) [AddCommGroup A] [Fintype A] (S : Type v) [CommRing S] [Finite S],
      IsUnit (Fintype.card A : S) →
      ∀ (m : Type w) (n : Type w') [Fintype m] [Fintype n] (F : A → Matrix m n S) (a : A),
        (Fintype.card A : ℝ) ^ 2 * logImage (F a) ≤
          24 * ∑ x, ∑ y, logImage (F (x + y) - F x - F y) +
            Fintype.card A * ∑ x, logImage (F (x + a) - F x - F a) := by
  intro A _ _ S _ _ hA m n _ _ F a
  obtain ⟨ι, _, R, _, _, _, ⟨e⟩⟩ := exists_ringEquiv_pi_isLocalRing S
  have h := fun i => pointwise_image_finite_abelian A (R i) (isUnit_natCast_ringEquiv_pi e hA i)
    m n (fun x => (F x).map fun r => e r i) a
  simp only [logImage_sub_sub_eq_sum e, logImage_eq_sum_of_ringEquiv e (F _)]
  exact mul_sum_le_of_forall_add _ _ _ _ _ _ h

theorem average_image_finite_abelian_finite_ring :
    ∀ (A : Type u) [AddCommGroup A] [Fintype A] (S : Type v) [CommRing S] [Finite S],
      IsUnit (Fintype.card A : S) →
      ∀ (m : Type w) (n : Type w') [Fintype m] [Fintype n] (F : A → Matrix m n S),
        (Fintype.card A : ℝ) * ∑ x, logImage (F x) ≤
          25 * ∑ x, ∑ y, logImage (F (x + y) - F x - F y) := by
  intro A _ _ S _ _ hA m n _ _ F
  obtain ⟨ι, _, R, _, _, _, ⟨e⟩⟩ := exists_ringEquiv_pi_isLocalRing S
  have h := fun i => average_image_finite_abelian A (R i) (isUnit_natCast_ringEquiv_pi e hA i)
    m n fun x => (F x).map fun r => e r i
  simp only [logImage_sub_sub_eq_sum e, logImage_eq_sum_of_ringEquiv e (F _)]
  exact mul_sum_le_of_forall _ _ _ _ h

theorem average_image_finite_groups_finite_ring :
    ∀ (G : Type u) [Group G] [Fintype G] (S : Type v) [CommRing S] [Finite S],
      IsUnit (Fintype.card G : S) →
      ∀ (m : Type w) (n : Type w') [Fintype m] [Fintype n] (F : G → Matrix m n S),
        (Fintype.card G : ℝ) * ∑ x, logImage (F x) ≤
          153 * ∑ x, ∑ y, logImage (F (x * y) - F x - F y) := by
  intro G _ _ S _ _ hG m n _ _ F
  obtain ⟨ι, _, R, _, _, _, ⟨e⟩⟩ := exists_ringEquiv_pi_isLocalRing S
  have h := fun i => average_image_finite_groups G (R i) (isUnit_natCast_ringEquiv_pi e hG i)
    m n fun x => (F x).map fun r => e r i
  simp only [logImage_sub_sub_eq_sum e, logImage_eq_sum_of_ringEquiv e (F _)]
  exact mul_sum_le_of_forall _ _ _ _ h

theorem no_average_image_bound {G : Type*} [Group G] [Fintype G] {S : Type*} [CommRing S]
    [Finite S] (hG : ¬ IsUnit (Nat.card (Group.Abelianization G) : S)) :
    ∃ F : G → Matrix (Fin 1) (Fin 1) S, ∀ C : ℝ,
      C * ∑ x, ∑ y, logImage (F (x * y) - F x - F y) <
        (Fintype.card G : ℝ) * ∑ x, logImage (F x) := by
  obtain ⟨F, hF, x, hx⟩ := nonzero_additive_of_nonunit_order G S hG
  refine ⟨F, fun C => ?_⟩
  have hD : ∀ a b : G, F (a * b) - F a - F b = 0 := fun a b => by
    rw [hF]
    abel
  simp only [hD, logImage_zero, Finset.sum_const_zero, mul_zero]
  have hpos : 0 < ∑ a, logImage (F a) :=
    lt_of_lt_of_le hx (Finset.single_le_sum (f := fun a => logImage (F a))
      (fun a _ => logImage_nonneg _) (Finset.mem_univ x))
  have hG0 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  exact mul_pos hG0 hpos

theorem no_average_image_bound_abelian {A : Type*} [AddCommGroup A] [Fintype A] {S : Type*}
    [CommRing S] [Finite S] (hA : ¬ IsUnit (Fintype.card A : S)) :
    ∃ F : A → Matrix (Fin 1) (Fin 1) S, ∀ C : ℝ,
      C * ∑ x, ∑ y, logImage (F (x + y) - F x - F y) <
        (Fintype.card A : ℝ) * ∑ x, logImage (F x) := by
  have hcard : Nat.card (Group.Abelianization (Multiplicative A)) = Fintype.card A := by
    rw [← Nat.card_congr (Group.Abelianization.equivOfComm (H := Multiplicative A)).toEquiv,
      Nat.card_eq_fintype_card, Fintype.card_multiplicative]
  obtain ⟨F, hF, x, hx⟩ := nonzero_additive_of_nonunit_order (Multiplicative A) S (by rwa [hcard])
  refine ⟨fun a => F (Multiplicative.ofAdd a), fun C => ?_⟩
  have hD : ∀ a b : A, F (Multiplicative.ofAdd (a + b)) - F (Multiplicative.ofAdd a) -
      F (Multiplicative.ofAdd b) = 0 := fun a b => by
    rw [ofAdd_add, hF]
    abel
  simp only [hD, logImage_zero, Finset.sum_const_zero, mul_zero]
  have hpos : 0 < ∑ a, logImage (F (Multiplicative.ofAdd a)) :=
    lt_of_lt_of_le hx (Finset.single_le_sum (f := fun a => logImage (F (Multiplicative.ofAdd a)))
      (fun a _ => logImage_nonneg _) (Finset.mem_univ (Multiplicative.toAdd x)))
  have hA0 : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  exact mul_pos hA0 hpos

theorem uniform_image_finite_order_finite_ring :
    Statements.UniformImageFiniteOrder.{u, v, w, w'} := by
  intro G _ S _ _ m n _ _ F r hF x k hk hxk hkS
  have : NeZero k := ⟨hk.ne'⟩
  have key : (Fintype.card (ZMod k) : ℝ) ^ 2 * logImage (F (x ^ (1 : ZMod k).val)) ≤
      24 * ∑ i, ∑ j, logImage (defect (fun j : ZMod k => F (x ^ j.val)) i j) +
        Fintype.card (ZMod k) * ∑ i, logImage (defect (fun j : ZMod k => F (x ^ j.val)) i 1) :=
    pointwise_image_finite_abelian_finite_ring (ZMod k) S (by rwa [ZMod.card]) m n
      (fun j => F (x ^ j.val)) 1
  rw [pow_val_one hxk, ZMod.card] at key
  have hd : ∀ i j : ZMod k, logImage (defect (fun j => F (x ^ j.val)) i j) ≤ r := fun i j => by
    simp only [defect]
    rw [B0074.pow_val_add hxk]
    exact hF _ _
  have hX : ∑ i : ZMod k, ∑ j : ZMod k, logImage (defect (fun j => F (x ^ j.val)) i j) ≤
      k * (k * r) := by
    calc _ ≤ ∑ _i : ZMod k, ∑ _j : ZMod k, r :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hd i j
      _ = k * (k * r) := by simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hY : ∑ i : ZMod k, logImage (defect (fun j => F (x ^ j.val)) i 1) ≤ k * r := by
    calc _ ≤ ∑ _i : ZMod k, r := Finset.sum_le_sum fun i _ => hd i 1
      _ = k * r := by simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (k : ℝ) ^ 2 * logImage (F x) ≤ (k : ℝ) ^ 2 * (25 * r) := by
    calc (k : ℝ) ^ 2 * logImage (F x) ≤ _ := key
      _ ≤ 24 * (k * (k * r)) + k * (k * r) :=
          add_le_add (by linarith) (mul_le_mul_of_nonneg_left hY hk0.le)
      _ = (k : ℝ) ^ 2 * (25 * r) := by ring
  exact le_of_mul_le_mul_left h1 (pow_pos hk0 2)

theorem average_image_bounds_finite_abelian : Statements.AverageImageFiniteAbelian.{u, v, w, w'} :=
  fun A _ _ S _ _ => ⟨fun hA m n _ _ F =>
    ⟨fun a => pointwise_image_finite_abelian_finite_ring A S hA m n F a,
      average_image_finite_abelian_finite_ring A S hA m n F⟩,
    fun hA => no_average_image_bound_abelian hA⟩

theorem average_image_bounds_finite_groups : Statements.AverageImageFiniteGroups.{u, v, w, w'} :=
  fun G _ _ S _ _ => ⟨fun hG m n _ _ F => average_image_finite_groups_finite_ring G S hG m n F,
    fun hG => no_average_image_bound hG⟩

end B0160
