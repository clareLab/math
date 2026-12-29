module

public import B0182.Necessity.Quotient
public import B0057.Configuration
public import B0057.Equidistribution
public import B0057.Gowers.Average
public import Mathlib.Data.Nat.Factorization.Induction

@[expose] public section

namespace B0182

open Finset
open scoped BigOperators ComplexConjugate Classical

section Combination

variable {G : Type*} [AddCommGroup G]

def combinationHom {m s n : ℕ} (c : Fin s → Fin n → ZMod m) : (Fin n → G) →+ (Fin s → G) where
  toFun h i := ∑ j, (c i j).val • h j
  map_zero' := by
    funext i
    simp
  map_add' h h' := by
    funext i
    simp [smul_add, sum_add_distrib]

theorem combinationHom_apply {m s n : ℕ} (c : Fin s → Fin n → ZMod m) (h : Fin n → G)
    (i : Fin s) : combinationHom c h i = ∑ j, (c i j).val • h j :=
  rfl

theorem combinationHom_append {m a b n : ℕ} (c : Fin a → Fin n → ZMod m)
    (c' : Fin b → Fin n → ZMod m) (h : Fin n → G) :
    combinationHom (Fin.append c c') h = Fin.append (combinationHom c h) (combinationHom c' h) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [combinationHom_apply]

theorem prod_surjective_of_append {m s n : ℕ} {c c' : Fin s → Fin n → ZMod m}
    (h : Function.Surjective (combinationHom (G := G) (Fin.append c c'))) :
    Function.Surjective ((combinationHom (G := G) c).prod (combinationHom c')) := by
  rintro ⟨z, z'⟩
  obtain ⟨x, hx⟩ := h (Fin.append z z')
  refine ⟨x, ?_⟩
  rw [combinationHom_append] at hx
  rw [AddMonoidHom.prod_apply, Prod.mk.injEq]
  constructor
  · funext i
    simpa using congrFun hx (Fin.castAdd s i)
  · funext i
    have hi := congrFun hx (Fin.natAdd s i)
    rwa [Fin.append_right, Fin.append_right] at hi

def HasRightInverse {q r n : ℕ} (y : Fin r → Fin n → ZMod q) : Prop :=
  ∃ W : Fin n → Fin r → ZMod q, ∀ i k, ∑ j, y i j * W j k = if i = k then 1 else 0

theorem combinationHom_surjective {q r n : ℕ} [NeZero q] (hG : ∀ g : G, q • g = 0)
    {y : Fin r → Fin n → ZMod q} (hy : HasRightInverse y) :
    Function.Surjective (combinationHom (G := G) y) := by
  obtain ⟨W, hW⟩ := hy
  have : Module (ZMod q) G := AddCommGroup.zmodModule hG
  have hsmul : ∀ (a : ZMod q) (g : G), a.val • g = a • g := fun a g => by
    rw [← Nat.cast_smul_eq_nsmul (ZMod q), ZMod.natCast_zmod_val]
  intro z
  refine ⟨fun j => ∑ k, W j k • z k, funext fun i => ?_⟩
  simp only [combinationHom_apply, hsmul, smul_sum, smul_smul]
  rw [sum_comm]
  simp only [← sum_smul, hW, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, ite_true]

theorem hasRightInverse_of_hasLeftInverse {q r n : ℕ} {y : Fin r → Fin n → ZMod q}
    (hy : B0057.HasLeftInverse y) : HasRightInverse y := by
  obtain ⟨L, hL⟩ := hy
  refine ⟨fun j k => L (Pi.single j 1) k, fun i k => ?_⟩
  dsimp only
  have e : y i = ∑ j, y i j • Pi.single j (1 : ZMod q) := B0057.eq_sum_single_smul _
  have h := congrFun (hL i) k
  rw [e, map_sum] at h
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at h
  rw [h]
  by_cases hik : i = k
  · subst hik
    simp
  · simp [hik, Ne.symm hik]

theorem hasRightInverse_of_coprime {a b r n : ℕ} (hab : a.Coprime b)
    {y : Fin r → Fin n → ZMod (a * b)}
    (ha : HasRightInverse fun i j => ZMod.castHom (dvd_mul_right a b) (ZMod a) (y i j))
    (hb : HasRightInverse fun i j => ZMod.castHom (dvd_mul_left b a) (ZMod b) (y i j)) :
    HasRightInverse y := by
  obtain ⟨Wa, hWa⟩ := ha
  obtain ⟨Wb, hWb⟩ := hb
  set e := ZMod.chineseRemainder hab with he
  have hfst : ∀ x, (e x).1 = ZMod.castHom (dvd_mul_right a b) (ZMod a) x := fun x =>
    RingHom.congr_fun (Subsingleton.elim ((RingHom.fst (ZMod a) (ZMod b)).comp e.toRingHom)
      (ZMod.castHom (dvd_mul_right a b) (ZMod a))) x
  have hsnd : ∀ x, (e x).2 = ZMod.castHom (dvd_mul_left b a) (ZMod b) x := fun x =>
    RingHom.congr_fun (Subsingleton.elim ((RingHom.snd (ZMod a) (ZMod b)).comp e.toRingHom)
      (ZMod.castHom (dvd_mul_left b a) (ZMod b))) x
  have hsa : ∀ u v, ZMod.castHom (dvd_mul_right a b) (ZMod a) (e.symm (u, v)) = u := fun u v => by
    rw [← hfst, e.apply_symm_apply]
  have hsb : ∀ u v, ZMod.castHom (dvd_mul_left b a) (ZMod b) (e.symm (u, v)) = v := fun u v => by
    rw [← hsnd, e.apply_symm_apply]
  refine ⟨fun j k => e.symm (Wa j k, Wb j k), fun i k => e.injective (Prod.ext ?_ ?_)⟩
  · rw [hfst, hfst, map_sum]
    simp only [map_mul, hsa]
    refine (hWa i k).trans ?_
    split_ifs <;> simp
  · rw [hsnd, hsnd, map_sum]
    simp only [map_mul, hsb]
    refine (hWb i k).trans ?_
    split_ifs <;> simp

theorem castHom_castHom {p a b : ℕ} (hpa : p ∣ a) (hab : a ∣ b) (x : ZMod b) :
    ZMod.castHom hpa (ZMod p) (ZMod.castHom hab (ZMod a) x) =
      ZMod.castHom (hpa.trans hab) (ZMod p) x :=
  RingHom.congr_fun (Subsingleton.elim ((ZMod.castHom hpa (ZMod p)).comp
    (ZMod.castHom hab (ZMod a))) _) x

theorem hasRightInverse_of_linearIndependent {r n : ℕ} :
    ∀ m : ℕ, 0 < m → ∀ y : Fin r → Fin n → ZMod m, (∀ p : ℕ, p.Prime → ∀ hpm : p ∣ m,
      LinearIndependent (ZMod p) fun i j => ZMod.castHom hpm (ZMod p) (y i j)) →
        HasRightInverse y := by
  intro m
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    intro _ y hy
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have hpq : p ∣ p ^ e := dvd_pow_self p he.ne'
    exact hasRightInverse_of_hasLeftInverse
      (B0057.hasLeftInverse_of_linearIndependent rfl hpq (hy p hp hpq))
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | one =>
    intro _ y _
    have : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.2 rfl
    exact ⟨0, fun _ _ => Subsingleton.elim _ _⟩
  | coprime a b ha hb hab iha ihb =>
    intro _ y hy
    refine hasRightInverse_of_coprime hab (iha (by omega) _ fun p hp hpa => ?_)
      (ihb (by omega) _ fun p hp hpb => ?_)
    · simpa only [castHom_castHom] using hy p hp (hpa.trans (dvd_mul_right a b))
    · simpa only [castHom_castHom] using hy p hp (hpb.trans (dvd_mul_left b a))

theorem expect_not_hasRightInverse_le (m r n : ℕ) [NeZero m] :
    𝔼 y : Fin r → Fin n → ZMod m, (if HasRightInverse y then (0 : ℝ) else 1) ≤
      ∑ p ∈ m.primeFactors, (r : ℝ) * p ^ r / p ^ n := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  let red : ∀ p ∈ m.primeFactors, (Fin r → Fin n → ZMod m) →+ (Fin r → Fin n → ZMod p) :=
    fun p hp =>
      { toFun := fun y i j => ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p) (y i j)
        map_zero' := by funext i j; exact map_zero _
        map_add' := fun y y' => by funext i j; exact map_add _ _ _ }
  have hpt : ∀ y : Fin r → Fin n → ZMod m, (if HasRightInverse y then (0 : ℝ) else 1) ≤
      ∑ p ∈ m.primeFactors.attach, (if LinearIndependent (ZMod (p : ℕ)) (red p p.2 y)
        then (0 : ℝ) else 1) := by
    intro y
    by_cases hy : HasRightInverse y
    · simp only [hy, ↓reduceIte]
      exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
    · simp only [hy, ↓reduceIte]
      by_contra hlt
      push Not at hlt
      apply hy
      refine hasRightInverse_of_linearIndependent m hm y fun p hp hpm => ?_
      have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpm, hm.ne'⟩
      by_contra hli
      have hli' : ¬ LinearIndependent (ZMod p) (red p hmem y) := hli
      have h1 := single_le_sum (f := fun q : m.primeFactors =>
        if LinearIndependent (ZMod (q : ℕ)) (red q q.2 y) then (0 : ℝ) else 1)
        (fun _ _ => by split_ifs <;> norm_num) (mem_attach _ ⟨p, hmem⟩)
      simp only [hli', ↓reduceIte] at h1
      linarith
  calc 𝔼 y : Fin r → Fin n → ZMod m, (if HasRightInverse y then (0 : ℝ) else 1)
      ≤ 𝔼 y : Fin r → Fin n → ZMod m, ∑ p ∈ m.primeFactors.attach,
          (if LinearIndependent (ZMod (p : ℕ)) (red p p.2 y) then (0 : ℝ) else 1) :=
        expect_le_expect fun y _ => hpt y
    _ = ∑ p ∈ m.primeFactors.attach, 𝔼 y : Fin r → Fin n → ZMod m,
          (if LinearIndependent (ZMod (p : ℕ)) (red p p.2 y) then (0 : ℝ) else 1) := by
        rw [expect_sum_comm]
    _ ≤ ∑ p ∈ m.primeFactors.attach, (r : ℝ) * ((p : ℕ) : ℝ) ^ r / ((p : ℕ) : ℝ) ^ n := by
        refine sum_le_sum fun p _ => ?_
        have hp := Nat.prime_of_mem_primeFactors p.2
        have : Fact (p : ℕ).Prime := ⟨hp⟩
        have hsurj : Function.Surjective (red p p.2) := fun v =>
          ⟨fun i j => ((v i j).val : ZMod m), funext fun i => funext fun j => by
            change ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod (p : ℕ))
              (((v i j).val : ℕ) : ZMod m) = v i j
            rw [map_natCast, ZMod.natCast_zmod_val]⟩
        refine (B0057.expect_comp_surjective (red p p.2) hsurj
          (fun v => if LinearIndependent (ZMod (p : ℕ)) v then (0 : ℝ) else 1)).trans_le ?_
        exact B0057.expect_not_linearIndependent_le (p : ℕ) n r
    _ = ∑ p ∈ m.primeFactors, (r : ℝ) * (p : ℝ) ^ r / (p : ℝ) ^ n :=
        sum_attach m.primeFactors fun p => (r : ℝ) * (p : ℝ) ^ r / (p : ℝ) ^ n

end Combination

section Variance

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem expect_norm_sq_expect_sub_le {I : Type*} [Fintype I] [Nonempty I] {m s n : ℕ}
    (κ : I → Fin s → Fin n → ZMod m) (Ψ : I → (Fin s → G) → ℂ) (β : I → ℂ) {C : ℝ}
    (hΨ : ∀ i y, ‖Ψ i y‖ ≤ C) (hβ : ∀ i, 𝔼 y, Ψ i y = β i) :
    𝔼 h : Fin n → G, ‖𝔼 i, (Ψ i (combinationHom (κ i) h) - β i)‖ ^ 2 ≤
      4 * C ^ 2 * 𝔼 i, 𝔼 i', (if Function.Surjective
        ((combinationHom (G := G) (κ i)).prod (combinationHom (κ i'))) then (0 : ℝ) else 1) := by
  have hC : ∀ i, ‖β i‖ ≤ C := fun i => by
    rw [← hβ i]
    exact norm_expect_le.trans
      ((expect_le_expect fun y _ => hΨ i y).trans_eq (Fintype.expect_const C))
  obtain ⟨Z, hZ⟩ : ∃ Z : I → (Fin n → G) → ℂ,
      ∀ i h, Z i h = Ψ i (combinationHom (κ i) h) - β i :=
    ⟨_, fun _ _ => rfl⟩
  have hZb : ∀ i h, ‖Z i h‖ ≤ 2 * C := fun i h => by
    rw [hZ]
    linarith [norm_sub_le (Ψ i (combinationHom (κ i) h)) (β i), hΨ i (combinationHom (κ i) h),
      hC i]
  simp only [← hZ]
  have e2 : ∀ h, ‖𝔼 i, Z i h‖ ^ 2 = (𝔼 i, 𝔼 i', Z i h * conj (Z i' h)).re := fun h => by
    have e : (𝔼 i, Z i h) * conj (𝔼 i, Z i h) = 𝔼 i, 𝔼 i', Z i h * conj (Z i' h) := by
      rw [B0057.conj_expect, expect_mul_expect]
    rw [← e, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  calc 𝔼 h, ‖𝔼 i, Z i h‖ ^ 2 = 𝔼 h, (𝔼 i, 𝔼 i', Z i h * conj (Z i' h)).re :=
        expect_congr rfl fun h _ => e2 h
    _ = (𝔼 i, 𝔼 i', 𝔼 h, Z i h * conj (Z i' h)).re := by
        rw [← Complex.re_expect, expect_comm]
        congr 1
        refine expect_congr rfl fun i _ => ?_
        rw [expect_comm]
    _ ≤ 𝔼 i, 𝔼 i', ‖𝔼 h, Z i h * conj (Z i' h)‖ :=
        (Complex.re_le_norm _).trans
          (norm_expect_le.trans
            (expect_le_expect fun i _ => norm_expect_le))
    _ ≤ 𝔼 i, 𝔼 i', 4 * C ^ 2 * (if Function.Surjective
          ((combinationHom (G := G) (κ i)).prod (combinationHom (κ i'))) then (0 : ℝ) else 1) := by
        refine expect_le_expect fun i _ => expect_le_expect fun i' _ => ?_
        split_ifs with hs
        · have key := expect_comp_surjective _ hs fun yy : (Fin s → G) × (Fin s → G) =>
            (Ψ i yy.1 - β i) * conj (Ψ i' yy.2 - β i')
          simp only [AddMonoidHom.prod_apply] at key
          simp only [hZ]
          rw [key, B0057.expect_prod_type]
          dsimp only
          have hz : 𝔼 a : Fin s → G, (Ψ i a - β i) = 0 := by
            rw [expect_sub_distrib, hβ, Fintype.expect_const, sub_self]
          have hprod : 𝔼 a : Fin s → G, 𝔼 b : Fin s → G, (Ψ i a - β i) * conj (Ψ i' b - β i') =
              (𝔼 a : Fin s → G, (Ψ i a - β i)) * 𝔼 b : Fin s → G, conj (Ψ i' b - β i') := by
            rw [expect_mul_expect]
          rw [hprod, hz, zero_mul, norm_zero, mul_zero]
        · rw [mul_one]
          refine norm_expect_le.trans
            ((expect_le_expect fun h _ => ?_).trans_eq (Fintype.expect_const _))
          rw [norm_mul, Complex.norm_conj]
          have h1 := hZb i h
          have h2 := hZb i' h
          have h4 := norm_nonneg (Z i' h)
          calc ‖Z i h‖ * ‖Z i' h‖ ≤ (2 * C) * (2 * C) :=
                mul_le_mul h1 h2 h4 (by linarith [norm_nonneg (Z i h)])
            _ = 4 * C ^ 2 := by ring
    _ = 4 * C ^ 2 * 𝔼 i, 𝔼 i', (if Function.Surjective
          ((combinationHom (G := G) (κ i)).prod (combinationHom (κ i'))) then (0 : ℝ) else 1) := by
        rw [mul_expect]
        exact expect_congr rfl fun i _ => by rw [mul_expect]

theorem expect_norm_sq_sampling_le {X : Type*} [Fintype X] [Nonempty X] {m s n : ℕ} [NeZero m]
    (hG : ∀ g : G, m • g = 0) (Ψ : X → (Fin s → G) → ℂ) (β : X → ℂ) {C : ℝ}
    (hΨ : ∀ x y, ‖Ψ x y‖ ≤ C) (hβ : ∀ x, 𝔼 y, Ψ x y = β x) :
    𝔼 h : Fin n → G, ‖𝔼 x, 𝔼 c : Fin s → Fin n → ZMod m, (Ψ x (combinationHom c h) - β x)‖ ^ 2 ≤
      4 * C ^ 2 * ∑ p ∈ m.primeFactors, ((s + s : ℕ) : ℝ) * p ^ (s + s) / p ^ n := by
  have h1 := expect_norm_sq_expect_sub_le (I := X × (Fin s → Fin n → ZMod m)) Prod.snd
    (fun i => Ψ i.1) (fun i => β i.1) (fun i y => hΨ i.1 y) (fun i => hβ i.1)
  have hx : ∀ F : (Fin s → Fin n → ZMod m) → ℝ,
      𝔼 i : X × (Fin s → Fin n → ZMod m), F i.2 = 𝔼 c, F c := fun F => by
    simp only [B0057.expect_prod_type, Fintype.expect_const]
  refine (le_of_eq ?_).trans (h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  · refine expect_congr rfl fun h _ => ?_
    rw [B0057.expect_prod_type (fun i : X × (Fin s → Fin n → ZMod m) =>
      Ψ i.1 (combinationHom i.2 h) - β i.1)]
  calc 𝔼 i : X × (Fin s → Fin n → ZMod m), 𝔼 i' : X × (Fin s → Fin n → ZMod m),
        (if Function.Surjective ((combinationHom (G := G) i.2).prod (combinationHom i'.2))
          then (0 : ℝ) else 1)
      ≤ 𝔼 i : X × (Fin s → Fin n → ZMod m), 𝔼 i' : X × (Fin s → Fin n → ZMod m),
          (if HasRightInverse (Fin.append i.2 i'.2) then (0 : ℝ) else 1) := by
        refine expect_le_expect fun i _ => expect_le_expect fun i' _ => ?_
        by_cases hr : HasRightInverse (Fin.append i.2 i'.2)
        · have hs := prod_surjective_of_append (G := G) (combinationHom_surjective hG hr)
          simp only [hs, hr, ↓reduceIte, le_refl]
        · simp only [hr, ↓reduceIte]
          split_ifs <;> norm_num
    _ = 𝔼 c : Fin s → Fin n → ZMod m, 𝔼 c' : Fin s → Fin n → ZMod m,
          (if HasRightInverse (Fin.append c c') then (0 : ℝ) else 1) := by
        rw [hx fun c => 𝔼 i' : X × (Fin s → Fin n → ZMod m),
          (if HasRightInverse (Fin.append c i'.2) then (0 : ℝ) else 1)]
        exact expect_congr rfl fun c _ =>
          hx fun c' => if HasRightInverse (Fin.append c c') then (0 : ℝ) else 1
    _ = 𝔼 y : Fin (s + s) → Fin n → ZMod m, (if HasRightInverse y then (0 : ℝ) else 1) :=
        B0057.AffineInvariantFamily.expect_append_eq
          fun y => if HasRightInverse y then (0 : ℝ) else 1
    _ ≤ _ := expect_not_hasRightInverse_le m (s + s) n

end Variance

end B0182
