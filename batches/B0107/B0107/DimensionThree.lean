module

public import B0107.CodeLowerBound

@[expose] public section

namespace B0107

open Finset

theorem sideInformation_sub {k : ℕ} {M : Type*} [AddCommGroup M] (y : Point k)
    (z z' : Message k M) :
    sideInformation y (z - z') = sideInformation y z - sideInformation y z' := by
  funext x i j
  simp only [sideInformation, Pi.sub_apply]
  split_ifs <;> abel

theorem decodable_of_kernel {k : ℕ} {M A : Type*} [AddCommGroup M] [AddCommGroup A]
    (E : Message k M → A) (hE : ∀ z z', E (z - z') = E z - E z')
    (h : ∀ y z, sideInformation y z = 0 → E z = 0 → z y 0 = 0) : Decodable E := by
  classical
  refine ⟨fun y s e => if hz : ∃ z, sideInformation y z = s ∧ E z = e then hz.choose y 0 else 0,
    fun y z => ?_⟩
  have hz : ∃ z', sideInformation y z' = sideInformation y z ∧ E z' = E z := ⟨z, rfl, rfl⟩
  dsimp only
  rw [dite_eq_left hz]
  obtain ⟨h1, h2⟩ := hz.choose_spec
  have h3 := h y (hz.choose - z) (by rw [sideInformation_sub, h1, sub_self])
    (by rw [hE, h2, sub_self])
  rw [Pi.sub_apply, Pi.sub_apply, sub_eq_zero] at h3
  exact h3

def majority (x : Point 1) : ZMod 2 := x 0 * x 1 + x 1 * x 2 + x 2 * x 0

def linearCoefficient (x : Point 1) (j : Coordinate 1) : ZMod 2 :=
  if x j = x (j + 2) then 1 else 0

def majorityBroadcast : Message 1 (ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) where
  toFun z g := ∑ x, ∑ j,
    (if majority x = ((g : ℕ) : ZMod 2) then linearCoefficient x j else 0) * z x j
  map_add' z z' := by
    funext g
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' a z := by
    funext g
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun j _ => by ring

theorem agreementProduct_eq_of_one (x y : Point 1) (i : Coordinate 1) :
    agreementProduct x y i = 1 + x (i + 1) + y (i + 1) := by
  rw [agreementProduct_eq_prod, prod_range_one]
  simp [agreement]

theorem sum_linearCoefficient (x y : Point 1) (h : majority x = majority y) :
    ∑ j, linearCoefficient x j * agreementProduct x y j = if x = y then 1 else 0 := by
  have huniv : (univ : Finset (Coordinate 1)) = {0, 1, 2} := by decide
  have hcoord : ∀ j : Coordinate 1, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  have e1 : (0 : Coordinate 1) + 1 = 1 := by decide
  have e2 : (1 : Coordinate 1) + 1 = 2 := by decide
  have e3 : (2 : Coordinate 1) + 1 = 0 := by decide
  have e4 : (0 : Coordinate 1) + 2 = 2 := by decide
  have e5 : (1 : Coordinate 1) + 2 = 0 := by decide
  have e6 : (2 : Coordinate 1) + 2 = 1 := by decide
  simp only [majority] at h
  have hsum3 : ∀ f : Coordinate 1 → ZMod 2, ∑ j, f j = f 0 + (f 1 + f 2) := by
    intro f
    rw [huniv, sum_insert (by decide : (0 : Coordinate 1) ∉ ({1, 2} : Finset (Coordinate 1))),
      sum_insert (by decide : (1 : Coordinate 1) ∉ ({2} : Finset (Coordinate 1))), sum_singleton]
  simp only [agreementProduct_eq_of_one, linearCoefficient]
  rw [hsum3]
  simp only [e1, e2, e3, e4, e5, e6]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl]
    have key : ∀ a b c : ZMod 2,
        (if a = c then (1 : ZMod 2) else 0) * (1 + b + b) +
          ((if b = a then 1 else 0) * (1 + c + c) + (if c = b then 1 else 0) * (1 + a + a)) =
          1 := by
      decide
    exact key _ _ _
  · rw [ite_eq_right hxy]
    have hne : ¬ (x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2) := by
      rintro ⟨h0, h1, h2⟩
      apply hxy
      funext j
      rcases hcoord j with rfl | rfl | rfl <;> assumption
    have key : ∀ a b c a' b' c' : ZMod 2,
        a * b + b * c + c * a = a' * b' + b' * c' + c' * a' →
        ¬ (a = a' ∧ b = b' ∧ c = c') →
        (if a = c then (1 : ZMod 2) else 0) * (1 + b + b') +
          ((if b = a then 1 else 0) * (1 + c + c') + (if c = b then 1 else 0) * (1 + a + a')) =
          0 := by
      decide
    exact key _ _ _ _ _ _ h hne

theorem majorityBroadcast_decodable : Decodable ⇑majorityBroadcast := by
  refine decodable_of_kernel _ (fun z z' => map_sub _ z z') fun y z hS hE => ?_
  have hz : ∀ x i, z x i = z x (pivot y x) * agreementProduct x y i := by
    intro x i
    have h := eq_representative_add y z x i
    rw [hS, map_zero, Pi.zero_apply, Pi.zero_apply, zero_add] at h
    exact h
  have h0 := congrFun hE ⟨(majority y).val, ZMod.val_lt _⟩
  change ∑ x, ∑ j, (if majority x = (((majority y).val : ℕ) : ZMod 2) then
    linearCoefficient x j else 0) * z x j = 0 at h0
  rw [ZMod.natCast_zmod_val] at h0
  have hblock : ∀ x, ∑ j, (if majority x = majority y then linearCoefficient x j else 0) *
      z x j = if x = y then z y 0 else 0 := by
    intro x
    by_cases hm : majority x = majority y
    · simp only [hm, ↓reduceIte]
      calc ∑ j, linearCoefficient x j * z x j =
          z x (pivot y x) * ∑ j, linearCoefficient x j * agreementProduct x y j := by
            rw [mul_sum]
            exact sum_congr rfl fun j _ => by rw [hz x j]; ring
        _ = if x = y then z y 0 else 0 := by
            rw [sum_linearCoefficient x y hm]
            by_cases hxy : x = y
            · subst hxy
              simp [pivot_self]
            · simp [hxy]
    · have hxy : x ≠ y := fun h => hm (by rw [h])
      simp [hm, hxy]
  simp only [hblock, sum_ite_eq', mem_univ, ↓reduceIte] at h0
  exact h0

theorem linear_broadcast_dimension_three : Statements.LinearBroadcastDimensionThree :=
  ⟨majorityBroadcast, majorityBroadcast_decodable⟩

end B0107
