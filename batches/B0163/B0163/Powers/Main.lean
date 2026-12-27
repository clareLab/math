module

public import B0163.Powers.Operators
public import B0163.Powers.Polynomial
public import B0163.Powers.Derivative
public import B0163.Statements.Main
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

namespace B0163

open Matrix

universe u

variable {k : Type*} [Field k] {d : ℕ}

theorem units_map_val {K L : Type*} [Field K] [Field L] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : K →+* L) (U : GL ι K) :
    ((Units.map φ.mapMatrix.toMonoidHom U : GL ι L) : Matrix ι ι L) =
      (U : Matrix ι ι K).map φ :=
  rfl

theorem units_map_pow_val {K L : Type*} [Field K] [Field L] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (φ : K →+* L) (U : GL ι K) (n : ℕ) :
    (((Units.map φ.mapMatrix.toMonoidHom U) ^ n : GL ι L) : Matrix ι ι L) =
      ((U ^ n : GL ι K) : Matrix ι ι K).map φ := by
  rw [← map_pow]
  rfl

theorem rank_sub_one_le_of_primitiveRoot {m : ℕ} (hm : 16 ≤ m) (hmk : (m : k) ≠ 0) {ζ : k}
    (hζ : IsPrimitiveRoot ζ m) (f : ℕ → GL (Fin d) k) (hf0 : f 0 = 1) {h : ℕ}
    (hdef : ∀ a b, a + b ≤ m →
      ((f (a + b) : Matrix (Fin d) (Fin d) k) - f a * f b).rank ≤ h)
    (h1 : ((f 1 : Matrix (Fin d) (Fin d) k) - 1).rank ≤ h) {l : ℕ} (hl : l ≤ m) :
    ((f l : Matrix (Fin d) (Fin d) k) - 1).rank ≤ 7508 * h := by
  have : NeZero m := ⟨by omega⟩
  have hm0 : 0 < m := by omega
  set φ := genericEmbedding k with hφ
  set Au : GL (Fin d × ZMod m) k := cyclicShift with hAu
  set Bu : GL (Fin d × ZMod m) k := perturbedShift f with hBu
  set A' : GL (Fin d × ZMod m) (FractionRing (MvPolynomial ℕ k)) :=
    Units.map φ.mapMatrix.toMonoidHom Au with hA'
  set B' : GL (Fin d × ZMod m) (FractionRing (MvPolynomial ℕ k)) :=
    Units.map φ.mapMatrix.toMonoidHom Bu with hB'
  have hcommK : ∀ a, ∀ j < m, (((A' ^ a : GL (Fin d × ZMod m) _) :
      Matrix (Fin d × ZMod m) (Fin d × ZMod m) (FractionRing (MvPolynomial ℕ k))) *
        ((B' ^ j : GL (Fin d × ZMod m) _) :
      Matrix (Fin d × ZMod m) (Fin d × ZMod m) (FractionRing (MvPolynomial ℕ k))) -
      ((B' ^ j : GL (Fin d × ZMod m) _) :
      Matrix (Fin d × ZMod m) (Fin d × ZMod m) (FractionRing (MvPolynomial ℕ k))) *
        ((A' ^ a : GL (Fin d × ZMod m) _) :
      Matrix (Fin d × ZMod m) (Fin d × ZMod m) (FractionRing (MvPolynomial ℕ k)))).rank ≤
        4 * (m * h) := by
    intro a j hj
    rw [hA', hB', units_map_pow_val, units_map_pow_val, ← Matrix.map_mul, ← Matrix.map_mul,
      ← Matrix.map_sub _ (map_sub φ), rank_map_eq]
    exact rank_commutator_cyclicShift_perturbedShift_le f hf0 hdef a hj.le
  set p := ∑ j ∈ Finset.range (m + 1), genericCoefficient k j •
    ((B' ^ j : GL (Fin d × ZMod m) _) : Matrix (Fin d × ZMod m) (Fin d × ZMod m)
      (FractionRing (MvPolynomial ℕ k))) with hp
  have hpoly : ∀ a, (((A' ^ a : GL (Fin d × ZMod m) _) : Matrix (Fin d × ZMod m)
      (Fin d × ZMod m) (FractionRing (MvPolynomial ℕ k))) * p -
      p * ((A' ^ a : GL (Fin d × ZMod m) _) :
        Matrix (Fin d × ZMod m) (Fin d × ZMod m) (FractionRing (MvPolynomial ℕ k)))).rank ≤
      134 * (4 * (m * h)) := fun a =>
    rank_commutator_polynomial_le _ B' m _ hm (hcommK a) _
  have hA'm : A' ^ m = 1 := by
    rw [hA', ← map_pow, hAu, cyclicShift_pow_self, map_one]
  let τ : Multiplicative (ZMod m) →* GL (Fin d × ZMod m) (FractionRing (MvPolynomial ℕ k)) :=
    { toFun := fun g => A' ^ (Multiplicative.toAdd g).val
      map_one' := by simp
      map_mul' := fun x y => by
        show A' ^ (Multiplicative.toAdd (x * y)).val =
          A' ^ (Multiplicative.toAdd x).val * A' ^ (Multiplicative.toAdd y).val
        rw [toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ hA'm, pow_add] }
  have hmK : (m : FractionRing (MvPolynomial ℕ k)) ≠ 0 := by
    rw [← map_natCast φ]
    exact (map_ne_zero φ).2 hmk
  have hG : (Fintype.card (Multiplicative (ZMod m)) : FractionRing (MvPolynomial ℕ k)) ≠ 0 := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
    exact hmK
  obtain ⟨X, hXc, hXr⟩ := exists_commuting_rank_le τ hG p (134 * (4 * (m * h)))
    fun g => hpoly (Multiplicative.toAdd g).val
  have hτ1 : τ (Multiplicative.ofAdd 1) = A' := by
    show A' ^ (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod m))).val = A'
    rw [toAdd_ofAdd, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), pow_one]
  have hXA : X * (Au : Matrix (Fin d × ZMod m) (Fin d × ZMod m) k).map φ =
      (Au : Matrix (Fin d × ZMod m) (Fin d × ZMod m) k).map φ * X := by
    have := hXc (Multiplicative.ofAdd 1)
    rw [hτ1, hA', units_map_val] at this
    exact this.symm
  have hpeq : p = ∑ i ∈ Finset.range (m + 1), genericCoefficient k i •
      ((Bu : Matrix (Fin d × ZMod m) (Fin d × ZMod m) k) ^ i).map φ := by
    rw [hp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hB', units_map_pow_val, Units.val_pow_eq_pow_val]
  have hAm : (Au : Matrix (Fin d × ZMod m) (Fin d × ZMod m) k) ^ m = 1 := by
    rw [← Units.val_pow_eq_pow_val, hAu, cyclicShift_pow_self, Units.val_one]
  rw [hpeq] at hXr
  have hDer := rank_pow_sub_pow_le_of_commuting hmk hζ _ _ hAm X hXA _ hXr l hl
  have hBA := rank_perturbedShift_sub_cyclicShift_le f hf0 hdef h1
  have hCB := rank_perturbedShift_pow_sub_le f hf0 hdef hl
  have hlow := mul_rank_le_rank_blockShift_const (l : ZMod m)
    ((f l : Matrix (Fin d) (Fin d) k) - 1)
  have e : blockShift (l : ZMod m) (fun _ => (f l : Matrix (Fin d) (Fin d) k) - 1) =
      blockShift (l : ZMod m) (fun _ => (f l : Matrix (Fin d) (Fin d) k)) -
        ((Au ^ l : GL (Fin d × ZMod m) k) : Matrix (Fin d × ZMod m) (Fin d × ZMod m) k) := by
    rw [hAu, cyclicShift_pow_val, blockShift_sub]
    rfl
  rw [e] at hlow
  have htri := rank_sub_le_sub_add_sub
    (blockShift (l : ZMod m) (fun _ => (f l : Matrix (Fin d) (Fin d) k)))
    ((Bu ^ l : GL (Fin d × ZMod m) k) : Matrix (Fin d × ZMod m) (Fin d × ZMod m) k)
    ((Au ^ l : GL (Fin d × ZMod m) k) : Matrix (Fin d × ZMod m) (Fin d × ZMod m) k)
  rw [rank_sub_comm (blockShift (l : ZMod m) (fun _ => (f l : Matrix (Fin d) (Fin d) k)))
    ((Bu ^ l : GL (Fin d × ZMod m) k) : Matrix (Fin d × ZMod m) (Fin d × ZMod m) k)] at htri
  have hCB' : (((Bu ^ l : GL (Fin d × ZMod m) k) : Matrix (Fin d × ZMod m) (Fin d × ZMod m) k) -
      blockShift (l : ZMod m) (fun _ => (f l : Matrix (Fin d) (Fin d) k))).rank ≤
      2 * (m * h) := hCB
  have hBA' : ((Bu : Matrix (Fin d × ZMod m) (Fin d × ZMod m) k) - Au).rank ≤ 2 * (m * h) := hBA
  have hDer' : (((Bu ^ l : GL (Fin d × ZMod m) k) : Matrix (Fin d × ZMod m) (Fin d × ZMod m) k) -
      ((Au ^ l : GL (Fin d × ZMod m) k) : Matrix (Fin d × ZMod m) (Fin d × ZMod m) k)).rank ≤
      7 * (2 * (134 * (4 * (m * h)))) +
        ((Bu : Matrix (Fin d × ZMod m) (Fin d × ZMod m) k) - Au).rank := by
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    exact hDer
  have hsum : m * ((f l : Matrix (Fin d) (Fin d) k) - 1).rank ≤ 7508 * (m * h) := by
    omega
  have hfin : m * ((f l : Matrix (Fin d) (Fin d) k) - 1).rank ≤ m * (7508 * h) := by
    rw [mul_left_comm]
    exact hsum
  exact Nat.le_of_mul_le_mul_left hfin hm0

theorem rank_sub_one_le_of_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (X Y Z : Matrix ι ι k) :
    (Z - 1).rank ≤ (Z - X * Y).rank + (X - 1).rank + (Y - 1).rank := by
  have e : Z - 1 = (Z - X * Y) + (X - 1) * Y + (Y - 1) := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    abel
  rw [e]
  have b := rank_add_le ((Z - X * Y) + (X - 1) * Y) (Y - 1)
  have c := rank_add_le (Z - X * Y) ((X - 1) * Y)
  have a := Matrix.rank_mul_le_left (X - 1) Y
  omega

theorem rank_sub_one_le_iterate (g : ℕ → GL (Fin d) k) (hg0 : g 0 = 1) {n h : ℕ}
    (hdef : ∀ a b, a + b ≤ n →
      ((g (a + b) : Matrix (Fin d) (Fin d) k) - g a * g b).rank ≤ h)
    (h1 : ((g 1 : Matrix (Fin d) (Fin d) k) - 1).rank ≤ h) :
    ∀ j ≤ n, ((g j : Matrix (Fin d) (Fin d) k) - 1).rank ≤ 2 * j * h := by
  intro j
  induction j with
  | zero => intro _; simp [hg0]
  | succ j ih =>
    intro hj
    have a0 := rank_sub_one_le_of_mul (g 1 : Matrix (Fin d) (Fin d) k)
      (g j : Matrix (Fin d) (Fin d) k) (g (j + 1) : Matrix (Fin d) (Fin d) k)
    have a1 := hdef 1 j (by omega)
    rw [add_comm 1 j] at a1
    have a3 := ih (by omega)
    have : 2 * (j + 1) * h = 2 * j * h + h + h := by ring
    omega

theorem rank_sub_one_le_of_algebraicClosure (g : ℕ → GL (Fin d) k) (hg0 : g 0 = 1) {m h : ℕ}
    (hm : 16 ≤ m) (hmk : (m : k) ≠ 0)
    (hdef : ∀ a b, a + b ≤ m →
      ((g (a + b) : Matrix (Fin d) (Fin d) k) - g a * g b).rank ≤ h)
    (h1 : ((g 1 : Matrix (Fin d) (Fin d) k) - 1).rank ≤ h) :
    ((g m : Matrix (Fin d) (Fin d) k) - 1).rank ≤ 7508 * h := by
  have : NeZero (m : k) := ⟨hmk⟩
  set ι := algebraMap k (AlgebraicClosure k) with hι
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure k) m
  have hmL : (m : AlgebraicClosure k) ≠ 0 := by
    rw [← map_natCast ι]
    exact (map_ne_zero ι).2 hmk
  set g' : ℕ → GL (Fin d) (AlgebraicClosure k) :=
    fun j => Units.map ι.mapMatrix.toMonoidHom (g j) with hg'
  have hrank : ∀ M : Matrix (Fin d) (Fin d) k, (M.map ι).rank = M.rank := rank_map_eq ι
  have hg'0 : g' 0 = 1 := by simp only [hg', hg0, map_one]
  have hg'def : ∀ a b, a + b ≤ m →
      ((g' (a + b) : Matrix (Fin d) (Fin d) (AlgebraicClosure k)) - g' a * g' b).rank ≤ h := by
    intro a b hab
    simp only [hg', units_map_val]
    rw [← Matrix.map_mul, ← Matrix.map_sub _ (map_sub ι), hrank]
    exact hdef a b hab
  have hone : ∀ M : Matrix (Fin d) (Fin d) k, M.map ι - 1 = (M - 1).map ι := fun M => by
    rw [Matrix.map_sub _ (map_sub ι), Matrix.map_one _ (map_zero ι) (map_one ι)]
  have hg'1 : ((g' 1 : Matrix (Fin d) (Fin d) (AlgebraicClosure k)) - 1).rank ≤ h := by
    simp only [hg', units_map_val]
    rw [hone, hrank]
    exact h1
  have := rank_sub_one_le_of_primitiveRoot hm hmL hζ g' hg'0 hg'def hg'1 le_rfl
  simp only [hg', units_map_val] at this
  rwa [hone, hrank] at this

theorem rank_sub_one_le_of_near_multiplicative (f : ℕ → GL (Fin d) k) {n h : ℕ}
    (hdef : ∀ a b, a + b ≤ n →
      ((f (a + b) : Matrix (Fin d) (Fin d) k) - f a * f b).rank ≤ h)
    (h1 : ((f 1 : Matrix (Fin d) (Fin d) k) - 1).rank ≤ h) :
    ((f n : Matrix (Fin d) (Fin d) k) - 1).rank ≤ 7510 * h := by
  have hzero : ((f 0 : Matrix (Fin d) (Fin d) k) - 1).rank ≤ h := by
    have h00 := hdef 0 0 (by omega)
    have e : (f (0 + 0) : Matrix (Fin d) (Fin d) k) - f 0 * f 0 =
        (f 0 : Matrix (Fin d) (Fin d) k) * (1 - f 0) := by
      rw [add_zero, Matrix.mul_sub, Matrix.mul_one]
    rw [e, rank_units_mul, rank_sub_comm] at h00
    exact h00
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact hzero.trans (by omega)
  set g : ℕ → GL (Fin d) k := fun j => if j = 0 then 1 else f j with hg
  have hg0 : g 0 = 1 := by simp [hg]
  have hgj : ∀ j, j ≠ 0 → g j = f j := fun j hj => by simp [hg, hj]
  have hgdef : ∀ a b, a + b ≤ n →
      ((g (a + b) : Matrix (Fin d) (Fin d) k) - g a * g b).rank ≤ h := by
    intro a b hab
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      simp [hg0]
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      simp [hg0]
    rw [hgj _ (by omega), hgj _ (by omega), hgj _ (by omega)]
    exact hdef a b hab
  have hg1 : ((g 1 : Matrix (Fin d) (Fin d) k) - 1).rank ≤ h := by
    rw [hgj 1 one_ne_zero]
    exact h1
  rw [← hgj n (by omega)]
  by_cases hsmall : n ≤ 16
  · have := rank_sub_one_le_iterate g hg0 hgdef hg1 n le_rfl
    have hb : 2 * n * h ≤ 7510 * h := Nat.mul_le_mul_right _ (by omega)
    omega
  by_cases hnk : (n : k) = 0
  · have hmk : ((n - 1 : ℕ) : k) ≠ 0 := by
      rw [Nat.cast_sub (by omega), hnk, Nat.cast_one, zero_sub]
      exact neg_ne_zero.2 one_ne_zero
    have hcore := rank_sub_one_le_of_algebraicClosure g hg0 (m := n - 1) (by omega) hmk
      (fun a b hab => hgdef a b (by omega)) hg1
    have a0 := rank_sub_one_le_of_mul (g 1 : Matrix (Fin d) (Fin d) k)
      (g (n - 1) : Matrix (Fin d) (Fin d) k) (g n : Matrix (Fin d) (Fin d) k)
    have a1 := hgdef 1 (n - 1) (by omega)
    rw [show 1 + (n - 1) = n by omega] at a1
    omega
  · exact (rank_sub_one_le_of_algebraicClosure g hg0 (by omega) hnk hgdef hg1).trans
      (by omega)

theorem mul_sub_mul_eq_conj_commutator {R : Type*} [Ring R] (x p q y z : R) (hpq : p * q = 1)
    (hqp : q * p = 1) :
    x * q * (y * z) - x * y * (q * z) = x * q * (y * p - p * y) * q * z := by
  rw [mul_sub, sub_mul, sub_mul]
  congr 1
  · simp only [mul_assoc]
    rw [← mul_assoc p q, hpq, one_mul]
  · simp only [mul_assoc]
    rw [← mul_assoc q p, hqp, one_mul]

theorem rank_pow_sub_pow_le_of_almost_commuting :
    ∀ (k : Type u) [Field k] (n d h : ℕ) (U V : GL (Fin d) k),
      ((U : Matrix (Fin d) (Fin d) k) - V).rank ≤ h →
      (∀ a b : ℕ, a + b ≤ n →
        (((U ^ a * V ^ b : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) -
          ((V ^ b * U ^ a : GL (Fin d) k) : Matrix (Fin d) (Fin d) k)).rank ≤ h) →
      (((U ^ n : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) -
        ((V ^ n : GL (Fin d) k) : Matrix (Fin d) (Fin d) k)).rank ≤ 7510 * h := by
  intro k _ n d h U V hUV hcomm
  set f : ℕ → GL (Fin d) k := fun j => U⁻¹ ^ j * V ^ j with hf
  have hdef : ∀ a b, a + b ≤ n →
      ((f (a + b) : Matrix (Fin d) (Fin d) k) - f a * f b).rank ≤ h := by
    intro a b hab
    have hP : ((U ^ b : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) *
        ((U⁻¹ ^ b : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) = 1 := by
      rw [← Units.val_mul, inv_pow, mul_inv_cancel, Units.val_one]
    have hP' : ((U⁻¹ ^ b : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) *
        ((U ^ b : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) = 1 := by
      rw [← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one]
    have e : (f (a + b) : Matrix (Fin d) (Fin d) k) - f a * f b =
        ((U⁻¹ ^ a : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) *
          ((U⁻¹ ^ b : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) *
          (((V ^ a : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) *
            ((U ^ b : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) -
            ((U ^ b : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) *
            ((V ^ a : GL (Fin d) k) : Matrix (Fin d) (Fin d) k)) *
          ((U⁻¹ ^ b : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) *
          ((V ^ b : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) := by
      simp only [hf, pow_add, Units.val_mul]
      exact mul_sub_mul_eq_conj_commutator _ _ _ _ _ hP hP'
    rw [e, rank_mul_units, rank_mul_units, ← Units.val_mul, rank_units_mul, rank_sub_comm]
    have := hcomm b a (by omega)
    rwa [Units.val_mul, Units.val_mul] at this
  have h1 : ((f 1 : Matrix (Fin d) (Fin d) k) - 1).rank ≤ h := by
    have e : (f 1 : Matrix (Fin d) (Fin d) k) - 1 =
        ((U⁻¹ : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) *
          ((V : Matrix (Fin d) (Fin d) k) - U) := by
      simp only [hf, pow_one, Units.val_mul, Matrix.mul_sub, Units.inv_mul]
    rw [e, rank_units_mul, rank_sub_comm]
    exact hUV
  have hn := rank_sub_one_le_of_near_multiplicative f hdef h1
  have e : (f n : Matrix (Fin d) (Fin d) k) - 1 =
      ((U⁻¹ ^ n : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) *
        (((V ^ n : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) - (U ^ n : GL (Fin d) k)) := by
    have hP' : ((U⁻¹ ^ n : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) *
        ((U ^ n : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) = 1 := by
      rw [← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one]
    simp only [hf, Units.val_mul, Matrix.mul_sub, hP']
  rw [e, rank_units_mul, rank_sub_comm] at hn
  exact hn.trans (by omega)

theorem int_near_homomorphism_bounded :
    ∀ (k : Type u) [Field k] (d h : ℕ) (f : ℤ → GL (Fin d) k),
      (∀ a b, ((f (a + b) : Matrix (Fin d) (Fin d) k) - f a * f b).rank ≤ h) →
      ((f 1 : Matrix (Fin d) (Fin d) k) - 1).rank ≤ h →
      ∀ n, ((f n : Matrix (Fin d) (Fin d) k) - 1).rank ≤ 7512 * h := by
  intro k _ d h f hdef h1 n
  set g : ℕ → GL (Fin d) k := fun j => f j with hg
  have hgdef : ∀ N, ∀ a b, a + b ≤ N →
      ((g (a + b) : Matrix (Fin d) (Fin d) k) - g a * g b).rank ≤ h := by
    intro N a b _
    simp only [hg, Nat.cast_add]
    exact hdef a b
  have hpos : ∀ N : ℕ, ((f N : Matrix (Fin d) (Fin d) k) - 1).rank ≤ 7510 * h := fun N =>
    rank_sub_one_le_of_near_multiplicative g (hgdef N) (by simpa [hg] using h1)
  have hzero : ((f 0 : Matrix (Fin d) (Fin d) k) - 1).rank ≤ h := by
    have h00 := hdef 0 0
    have e : (f (0 + 0) : Matrix (Fin d) (Fin d) k) - f 0 * f 0 =
        (f 0 : Matrix (Fin d) (Fin d) k) * (1 - f 0) := by
      rw [add_zero, Matrix.mul_sub, Matrix.mul_one]
    rw [e, rank_units_mul, rank_sub_comm] at h00
    exact h00
  rcases le_total 0 n with hn | hn
  · obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    exact (hpos N).trans (by omega)
  obtain ⟨N, rfl⟩ := Int.exists_eq_neg_ofNat hn
  have hinv : (((f N)⁻¹ : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) *
      (f N : Matrix (Fin d) (Fin d) k) = 1 := Units.inv_mul _
  have e : (f (-(N : ℤ)) : Matrix (Fin d) (Fin d) k) - 1 =
      (((f N)⁻¹ : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) *
        (((f N : Matrix (Fin d) (Fin d) k) * f (-(N : ℤ)) - f 0) +
          ((f 0 : Matrix (Fin d) (Fin d) k) - 1)) +
        ((((f N)⁻¹ : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) - 1) := by
    rw [sub_add_sub_cancel, Matrix.mul_sub, ← Matrix.mul_assoc, hinv, Matrix.one_mul,
      Matrix.mul_one]
    abel
  rw [e]
  have a1 := hdef (N : ℤ) (-(N : ℤ))
  rw [add_neg_cancel, rank_sub_comm] at a1
  have a2 : ((((f N)⁻¹ : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) - 1).rank ≤ 7510 * h := by
    rw [← rank_units_sub_one]
    exact hpos N
  have b := rank_add_le ((((f N)⁻¹ : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) *
    (((f N : Matrix (Fin d) (Fin d) k) * (f (-(N : ℤ)) : Matrix (Fin d) (Fin d) k) -
      (f 0 : Matrix (Fin d) (Fin d) k)) + ((f 0 : Matrix (Fin d) (Fin d) k) - 1)))
    ((((f N)⁻¹ : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) - 1)
  rw [rank_units_mul] at b
  have c := rank_add_le ((f N : Matrix (Fin d) (Fin d) k) *
    (f (-(N : ℤ)) : Matrix (Fin d) (Fin d) k) - (f 0 : Matrix (Fin d) (Fin d) k))
    ((f 0 : Matrix (Fin d) (Fin d) k) - 1)
  omega

theorem powers_of_almost_commuting : Statements.PowersOfAlmostCommuting.{u} :=
  ⟨fun _ _ _ _ _ f hdef h1 => rank_sub_one_le_of_near_multiplicative f hdef h1,
    rank_pow_sub_pow_le_of_almost_commuting, int_near_homomorphism_bounded⟩

end B0163
