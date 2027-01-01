module

public import B0199.Galois.Companion

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Matrix

variable (p : ℕ) [Fact p.Prime] {m : ℕ}

theorem tensorColumns_coefficientMap (A : Matrix (Fin (p - 1)) (Fin (p - 1)) ℚ_[p])
    (x : SpaceP p (m * (p - 1))) :
    tensorColumns p m (coefficientMap p m A x) = fun k => ∑ j, A k j • tensorColumns p m x j := by
  change tensorColumns p m ((tensorColumns p m).symm (LinearMap.pi
    (fun k => ∑ j, A k j • LinearMap.proj j) (tensorColumns p m x))) = _
  rw [LinearEquiv.apply_symm_apply]
  funext k
  simp [LinearMap.sum_apply]

theorem coefficientMap_ext {f g : Module.End ℚ_[p] (SpaceP p (m * (p - 1)))}
    (h : ∀ x, tensorColumns p m (f x) = tensorColumns p m (g x)) : f = g :=
  LinearMap.ext fun x => (tensorColumns p m).injective (h x)

theorem coefficientMap_mul (A B : Matrix (Fin (p - 1)) (Fin (p - 1)) ℚ_[p]) :
    coefficientMap p m (A * B) = coefficientMap p m A * coefficientMap p m B := by
  refine coefficientMap_ext p fun x => ?_
  rw [mul_apply_eq_comp, tensorColumns_coefficientMap, tensorColumns_coefficientMap,
    tensorColumns_coefficientMap]
  funext k
  simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem coefficientMap_one :
    coefficientMap p m (1 : Matrix (Fin (p - 1)) (Fin (p - 1)) ℚ_[p]) = 1 := by
  refine coefficientMap_ext p fun x => ?_
  rw [tensorColumns_coefficientMap]
  funext k
  simp [Matrix.one_apply]

theorem coefficientMap_add (A B : Matrix (Fin (p - 1)) (Fin (p - 1)) ℚ_[p]) :
    coefficientMap p m (A + B) = coefficientMap p m A + coefficientMap p m B := by
  refine coefficientMap_ext p fun x => ?_
  rw [LinearMap.add_apply, map_add, tensorColumns_coefficientMap, tensorColumns_coefficientMap,
    tensorColumns_coefficientMap]
  funext k
  simp [add_smul, Finset.sum_add_distrib]

theorem coefficientMap_zero :
    coefficientMap p m (0 : Matrix (Fin (p - 1)) (Fin (p - 1)) ℚ_[p]) = 0 := by
  refine coefficientMap_ext p fun x => ?_
  rw [tensorColumns_coefficientMap, LinearMap.zero_apply, map_zero]
  funext k
  simp

theorem coefficientMap_pow (A : Matrix (Fin (p - 1)) (Fin (p - 1)) ℚ_[p]) (k : ℕ) :
    coefficientMap p m (A ^ k) = coefficientMap p m A ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, coefficientMap_one]
  | succ k ih => rw [pow_succ, pow_succ, coefficientMap_mul, ih]

theorem coefficientMap_sum {ι : Type} (s : Finset ι)
    (A : ι → Matrix (Fin (p - 1)) (Fin (p - 1)) ℚ_[p]) :
    coefficientMap p m (∑ i ∈ s, A i) = ∑ i ∈ s, coefficientMap p m (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, coefficientMap_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coefficientMap_add, ih]

theorem zetaOp_pow (k : ℕ) : zetaOp p m ^ k = coefficientMap p m (companionP p ^ k) := by
  rw [coefficientMap_pow]
  rfl

theorem aeval_zetaOp_cyclotomic :
    Polynomial.aeval (zetaOp p m) (Polynomial.cyclotomic p ℚ_[p]) = 0 := by
  rw [Polynomial.cyclotomic_prime, map_sum]
  simp only [Polynomial.aeval_X_pow]
  simp_rw [zetaOp_pow]
  rw [← coefficientMap_sum, companionP_sum_pow_eq_zero, coefficientMap_zero]

theorem zetaOp_pow_prime : zetaOp p m ^ p = 1 := by
  rw [zetaOp_pow, companionP_pow_prime, coefficientMap_one]

theorem coefficientMap_tensorMap (A : Matrix (Fin (p - 1)) (Fin (p - 1)) ℚ_[p])
    (f : Module.End ℚ_[p] (SpaceP p m)) (x : SpaceP p (m * (p - 1))) :
    coefficientMap p m A (tensorMap p f x) = tensorMap p f (coefficientMap p m A x) := by
  apply (tensorColumns p m).injective
  rw [tensorColumns_coefficientMap, tensorColumns_tensorMap, tensorColumns_tensorMap,
    tensorColumns_coefficientMap]
  funext k
  simp [map_sum, map_smul]

theorem zetaOp_tensorMap (f : Module.End ℚ_[p] (SpaceP p m)) (x : SpaceP p (m * (p - 1))) :
    zetaOp p m (tensorMap p f x) = tensorMap p f (zetaOp p m x) :=
  coefficientMap_tensorMap p _ f x

theorem tensorD_apply {G : Type} [Group G] (ρ : Representation ℚ_[p] G (SpaceP p m)) (g : G) :
    tensorD p ρ g = tensorMap p (ρ g) := rfl

theorem tensorMap_add (f g : Module.End ℚ_[p] (SpaceP p m)) :
    tensorMap p (f + g) = tensorMap p f + tensorMap p g := by
  refine coefficientMap_ext p fun x => ?_
  rw [LinearMap.add_apply, map_add, tensorColumns_tensorMap, tensorColumns_tensorMap,
    tensorColumns_tensorMap]
  rfl

theorem tensorMap_smul (c : ℚ_[p]) (f : Module.End ℚ_[p] (SpaceP p m)) :
    tensorMap p (c • f) = c • tensorMap p f := by
  refine coefficientMap_ext p fun x => ?_
  rw [LinearMap.smul_apply, map_smul, tensorColumns_tensorMap, tensorColumns_tensorMap]
  rfl

theorem tensorMap_mul (f g : Module.End ℚ_[p] (SpaceP p m)) :
    tensorMap p (f * g) = tensorMap p f * tensorMap p g := by
  refine coefficientMap_ext p fun x => ?_
  rw [mul_apply_eq_comp, tensorColumns_tensorMap, tensorColumns_tensorMap,
    tensorColumns_tensorMap]
  rfl

theorem tensorMap_one : tensorMap p (1 : Module.End ℚ_[p] (SpaceP p m)) = 1 := by
  refine coefficientMap_ext p fun x => ?_
  rw [tensorColumns_tensorMap]
  rfl

theorem weilD_apply (e : LinearMap.BilinForm ℚ_[p] (SpaceP p m)) (x y : SpaceP p (m * (p - 1))) :
    weilD p e x y = ∑ j, ∑ k, traceWeight p j k *
      e (tensorColumns p m x j) (tensorColumns p m y k) := by
  simp [weilD]

theorem weilD_tensorMap (e : LinearMap.BilinForm ℚ_[p] (SpaceP p m))
    (f : Module.End ℚ_[p] (SpaceP p m)) (c : ℚ_[p]) (he : ∀ x y, e (f x) (f y) = c * e x y)
    (x y : SpaceP p (m * (p - 1))) :
    weilD p e (tensorMap p f x) (tensorMap p f y) = c * weilD p e x y := by
  rw [weilD_apply, weilD_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tensorColumns_tensorMap, tensorColumns_tensorMap]
  simp only [he]
  ring

theorem traceWeight_identity (a b : Fin (p - 1)) :
    ∑ j : Fin (p - 1), ∑ k : Fin (p - 1), companionP p j a * companionP p k b *
      traceWeight p j k = traceWeight p a b := by
  set C := companionP p
  set D := C ^ (p - 1) with hD
  have hw : ∀ j k : Fin (p - 1), traceWeight p j k =
      Matrix.trace (deltaP p * C ^ (j : ℕ) * D ^ (k : ℕ)) := by
    intro j k
    rw [traceWeight, hD, ← pow_mul]
  have hlin : ∀ (Y : Matrix (Fin (p - 1)) (Fin (p - 1)) ℚ_[p]) (c : Fin (p - 1) → ℚ_[p])
      (X : Fin (p - 1) → Matrix (Fin (p - 1)) (Fin (p - 1)) ℚ_[p]),
      ∑ k, c k * Matrix.trace (Y * X k) = Matrix.trace (Y * ∑ k, c k • X k) := by
    intro Y c X
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hlin' : ∀ (Y : Matrix (Fin (p - 1)) (Fin (p - 1)) ℚ_[p]) (c : Fin (p - 1) → ℚ_[p])
      (X : Fin (p - 1) → Matrix (Fin (p - 1)) (Fin (p - 1)) ℚ_[p]),
      ∑ k, c k * Matrix.trace (X k * Y) = Matrix.trace ((∑ k, c k • X k) * Y) := by
    intro Y c X
    rw [Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hC := companionP_sum_pow p C (companionP_sum_pow_eq_zero p)
  have hDs := companionP_sum_pow p D (companionP_inv_sum_pow_eq_zero p)
  calc ∑ j, ∑ k, C j a * C k b * traceWeight p j k
      = ∑ j, C j a * ∑ k, C k b * Matrix.trace ((deltaP p * C ^ (j : ℕ)) * D ^ (k : ℕ)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hw]
        ring
    _ = ∑ j, C j a * Matrix.trace (deltaP p * C ^ (j : ℕ) * D ^ ((b : ℕ) + 1)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hlin, hDs b]
    _ = ∑ j, C j a * Matrix.trace (C ^ (j : ℕ) * (D ^ ((b : ℕ) + 1) * deltaP p)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = Matrix.trace (C ^ ((a : ℕ) + 1) * (D ^ ((b : ℕ) + 1) * deltaP p)) := by
        rw [hlin', hC a]
    _ = Matrix.trace (deltaP p * (C ^ ((a : ℕ) + 1) * D ^ ((b : ℕ) + 1))) := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    _ = traceWeight p a b := by
        have hp := (Fact.out : p.Prime).one_lt
        have : C ^ ((a : ℕ) + 1) * D ^ ((b : ℕ) + 1) = C ^ (a : ℕ) * D ^ (b : ℕ) := by
          rw [hD, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
            show (a : ℕ) + 1 + (p - 1) * ((b : ℕ) + 1) = (a : ℕ) + (p - 1) * (b : ℕ) + p * 1 by
              rw [Nat.mul_succ]; omega, pow_add, companionP_pow_mul, mul_one]
        rw [this, hw, Matrix.mul_assoc]

theorem sum_four_rearrange {R ι : Type} [CommRing R] [Fintype ι] (W C : ι → ι → R)
    (E : ι → ι → R) :
    ∑ j, ∑ k, W j k * ∑ a, ∑ b, C j a * C k b * E a b =
      ∑ a, ∑ b, (∑ j, ∑ k, C j a * C k b * W j k) * E a b := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  calc ∑ j, ∑ k, ∑ a, ∑ b, W j k * (C j a * C k b * E a b)
      = ∑ j, ∑ a, ∑ k, ∑ b, W j k * (C j a * C k b * E a b) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ a, ∑ j, ∑ k, ∑ b, W j k * (C j a * C k b * E a b) := Finset.sum_comm
    _ = ∑ a, ∑ j, ∑ b, ∑ k, W j k * (C j a * C k b * E a b) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ j, ∑ k, W j k * (C j a * C k b * E a b) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ j, ∑ k, C j a * C k b * W j k * E a b := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        ring

theorem weilD_zetaOp (e : LinearMap.BilinForm ℚ_[p] (SpaceP p m))
    (x y : SpaceP p (m * (p - 1))) :
    weilD p e (zetaOp p m x) (zetaOp p m y) = weilD p e x y := by
  have he : ∀ j k, e (tensorColumns p m (zetaOp p m x) j) (tensorColumns p m (zetaOp p m y) k) =
      ∑ a, ∑ b, companionP p j a * companionP p k b *
        e (tensorColumns p m x a) (tensorColumns p m y b) := by
    intro j k
    simp only [zetaOp, tensorColumns_coefficientMap, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [weilD_apply, weilD_apply]
  simp only [he]
  rw [sum_four_rearrange (R := ℚ_[p]) (ι := Fin (p - 1)) (fun j k => traceWeight p j k)
    (fun j a => companionP p j a) (fun a b => e (tensorColumns p m x a) (tensorColumns p m y b))]
  simp only [traceWeight_identity]

end B0199.Cyclic
