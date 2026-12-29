module

public import B0177.Rank.Minimal
public import B0177.Relation.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public noncomputable section

namespace B0177

open Matrix PPFormula

universe u

variable {R : Type u} [Ring R] (r : SylvesterRank R)

namespace PPFormula

theorem dim_map_le_of_implies {ν ν' : Type} [Fintype ν] [Fintype ν'] [DecidableEq ν']
    {φ φ' : PPFormula R ν} (h : φ'.Implies φ) (P : Matrix ν' ν R) :
    (map P φ).dim r ≤ (map P φ').dim r + φ.dim r - φ'.dim r := by
  have e₁ := dim_eq_kernel_add_map r P φ
  have e₂ := dim_eq_kernel_add_map r P φ'
  have e₃ : (PPFormula.graph P φ').zeroFiber.dim r ≤ (PPFormula.graph P φ).zeroFiber.dim r := by
    refine dim_le_of_implies r fun M _ _ x hx => ?_
    rw [mem_kernel_sol] at hx ⊢
    exact ⟨h M hx.1, hx.2⟩
  linarith

theorem dim_pow (L : PPFormula R Unit) (n : ℕ) : (L.pow (Fin n)).dim r = n * L.dim r := by
  have h : ∀ n : ℕ, r.restrictedRank L (1 : RM R n n) = n * L.dim r := by
    intro n
    induction n with
    | zero =>
      have h0 : (1 : RM R 0 0) = 0 := Matrix.ext fun i _ => i.elim0
      rw [h0, r.restrictedRank_zero]
      simp
    | succ n ih =>
      rw [← directSum_one n 1, r.restrictedRank_directSum, ih, r.restrictedRank_one]
      push_cast
      ring
  rw [← h n, SylvesterRank.restrictedRank]
  refine dim_eq_of_sol_eq r fun M _ _ => ?_
  ext x
  rw [mem_map_sol]
  exact ⟨fun hx => ⟨x, hx, one_smulVec x⟩, fun ⟨y, hy, hyx⟩ => by rwa [← hyx, one_smulVec]⟩

theorem restrictedRank_eq_add (L K I : PPFormula R Unit) (hK : K.SMulClosed) (hI : I.SMulClosed)
    (hKL : K.Implies L) (hIL : I.Implies L) (hsum : K.dim r + I.dim r = L.dim r)
    (hint : (K.inf I).dim r = 0) {m n : ℕ} (M : RM R m n) :
    r.restrictedRank L M = r.restrictedRank K M + r.restrictedRank I M := by
  have hadd : ∀ (X : Type u) [AddCommGroup X] [Module R X] {x y : Fin n → X},
      x ∈ (L.pow (Fin n)).sol X → y ∈ (L.pow (Fin n)).sol X → x + y ∈ (L.pow (Fin n)).sol X :=
    fun X _ _ x y hx hy => (L.pow (Fin n)).add_mem_sol hx hy
  have hpowK : (K.pow (Fin n)).Implies (L.pow (Fin n)) := fun X _ _ x hx =>
    (mem_pow_sol L x).2 fun j => hKL X ((mem_pow_sol K x).1 hx j)
  have hpowI : (I.pow (Fin n)).Implies (L.pow (Fin n)) := fun X _ _ x hx =>
    (mem_pow_sol L x).2 fun j => hIL X ((mem_pow_sol I x).1 hx j)
  have hinter : ((map M (K.pow (Fin n))).inf (map M (I.pow (Fin n)))).dim r = 0 := by
    refine le_antisymm ?_ (dim_nonneg r _)
    have h := dim_le_of_implies r (φ := (map M (K.pow (Fin n))).inf (map M (I.pow (Fin n))))
      (ψ := (K.inf I).pow (Fin m)) (fun X _ _ z hz => by
        rw [mem_inf_sol, mem_map_sol, mem_map_sol] at hz
        obtain ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩ := hz
        have h₁ := (mem_pow_sol K _).1 (smulVec_mem_pow hK M hx)
        have h₂ := (mem_pow_sol I _).1 (hxy ▸ smulVec_mem_pow hI M hy)
        exact (mem_pow_sol _ _).2 fun j => (mem_inf_sol K I _).2 ⟨h₁ j, h₂ j⟩)
    rw [dim_pow, hint, mul_zero] at h
    exact h
  refine le_antisymm ?_ ?_
  · have hV : (K.sup I).dim r = L.dim r := by
      have := dim_sup_add_dim_inf r K I
      linarith
    have hVL : ((K.sup I).pow (Fin n)).Implies (L.pow (Fin n)) := fun X _ _ x hx =>
      (mem_pow_sol L x).2 fun j => by
        have hj := (mem_pow_sol _ x).1 hx j
        rw [mem_sup_sol] at hj
        obtain ⟨a, ha, b, hb, hab⟩ := hj
        rw [← hab]
        exact L.add_mem_sol (hKL X ha) (hIL X hb)
    have h₁ := dim_map_le_of_implies r hVL M
    rw [dim_pow, dim_pow, hV, add_sub_cancel_right] at h₁
    have h₂ : (map M ((K.sup I).pow (Fin n))).Implies
        ((map M (K.pow (Fin n))).sup (map M (I.pow (Fin n)))) := by
      intro X _ _ z hz
      rw [mem_map_sol] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      have hj : ∀ j, ∃ a b : X, (fun _ : Unit => a) ∈ K.sol X ∧ (fun _ : Unit => b) ∈ I.sol X ∧
          a + b = x j := by
        intro j
        have h := (mem_pow_sol _ x).1 hx j
        rw [mem_sup_sol] at h
        obtain ⟨a, ha, b, hb, hab⟩ := h
        refine ⟨a (), b (), ?_, ?_, congrFun hab ()⟩
        · convert ha using 1
        · convert hb using 1
      choose a b ha hb hab using hj
      rw [mem_sup_sol]
      refine ⟨smulVec M a, (mem_map_sol _ _ _).2 ⟨a, (mem_pow_sol K a).2 ha, rfl⟩, smulVec M b,
        (mem_map_sol _ _ _).2 ⟨b, (mem_pow_sol I b).2 hb, rfl⟩, ?_⟩
      rw [← smulVec_add]
      congr 1
      ext j
      exact hab j
    have h₃ := dim_le_of_implies r h₂
    have h₄ := dim_sup_le r (map M (K.pow (Fin n))) (map M (I.pow (Fin n)))
    exact h₁.trans (h₃.trans h₄)
  · have h₁ : ((map M (K.pow (Fin n))).sup (map M (I.pow (Fin n)))).Implies
        (map M (L.pow (Fin n))) := by
      intro X _ _ z hz
      rw [mem_sup_sol] at hz
      obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := hz
      rw [mem_map_sol] at hz₁ hz₂ ⊢
      obtain ⟨x, hx, rfl⟩ := hz₁
      obtain ⟨y, hy, rfl⟩ := hz₂
      exact ⟨x + y, hadd X (hpowK X hx) (hpowI X hy), smulVec_add M x y⟩
    have h₂ := dim_le_of_implies r h₁
    have h₃ := dim_sup_add_dim_inf r (map M (K.pow (Fin n))) (map M (I.pow (Fin n)))
    rw [hinter, add_zero] at h₃
    unfold SylvesterRank.restrictedRank
    linarith

section Integers

variable {M : Type*} [AddCommGroup M] [Module R M]

theorem kerSmul_implies_rangeSmul {p P : ℕ} (h : Nat.Coprime p P) :
    (kerSmul p : PPFormula R Unit).Implies (rangeSmul P) := by
  intro X _ _ x hx
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 h
  have hx' : (p : R) • x () = 0 := (mem_kerSmul_sol p (x ())).1 (by convert hx using 1)
  have e : x = fun _ => x () := funext fun _ => rfl
  rw [e, mem_rangeSmul_sol]
  refine ⟨(v : R) • x (), ?_⟩
  have h1 : ((u : R) * p + (v : R) * P) • x () = x () := by
    rw [show (u : R) * p + (v : R) * P = ((u * p + v * P : ℤ) : R) by simp, huv,
      Int.cast_one, one_smul]
  rw [add_smul, mul_smul, hx', smul_zero, zero_add, mul_smul] at h1
  rw [← mul_smul, Nat.cast_comm, mul_smul]
  exact h1

theorem rangeSmul_mul_implies (p P : ℕ) :
    (rangeSmul (p * P) : PPFormula R Unit).Implies (rangeSmul P) := by
  intro X _ _ x hx
  have e : x = fun _ => x () := funext fun _ => rfl
  rw [e, mem_rangeSmul_sol] at hx ⊢
  obtain ⟨w, hw⟩ := hx
  refine ⟨(p : R) • w, ?_⟩
  rw [← mul_smul, ← Nat.cast_mul, mul_comm P p, hw]

theorem rangeSmul_mul_implies' (p P : ℕ) :
    (rangeSmul (p * P) : PPFormula R Unit).Implies (rangeSmul p) := by
  rw [mul_comm]
  exact rangeSmul_mul_implies P p

end Integers

theorem dim_rangeSmul (c : ℕ) : (rangeSmul c : PPFormula R Unit).dim r = r.rankOf (c : R) := by
  rw [rangeSmul, dim_map_top]
  rfl

theorem dim_kerSmul_inf_rangeSmul (c : ℕ) :
    ((kerSmul c).inf (rangeSmul c) : PPFormula R Unit).dim r =
      r.rankOf (c : R) - r.rankOf ((c : R) ^ 2) := by
  have h := dim_eq_kernel_add_map r (Matrix.of fun _ _ => (c : R) : Matrix Unit Unit R)
    (rangeSmul c)
  have e₁ : (PPFormula.graph (Matrix.of fun _ _ => (c : R) : Matrix Unit Unit R)
      (rangeSmul c)).zeroFiber.dim r =
        ((kerSmul c).inf (rangeSmul c) : PPFormula R Unit).dim r := by
    refine dim_eq_of_sol_eq r fun X _ _ => ?_
    ext x
    rw [mem_kernel_sol, mem_inf_sol, and_comm]
    refine and_congr_left fun _ => ?_
    rw [kerSmul, mem_ker_sol]
  have e₂ : (map (Matrix.of fun _ _ => (c : R) : Matrix Unit Unit R) (rangeSmul c)).dim r =
      (rangeSmul (c * c) : PPFormula R Unit).dim r := by
    refine dim_eq_of_sol_eq r fun X _ _ => ?_
    ext z
    have ez : z = fun _ => z () := funext fun _ => rfl
    rw [mem_map_sol, ez, mem_rangeSmul_sol]
    constructor
    · rintro ⟨x, hx, hxz⟩
      have ex : x = fun _ => x () := funext fun _ => rfl
      rw [ex, mem_rangeSmul_sol] at hx
      obtain ⟨w, hw⟩ := hx
      refine ⟨w, ?_⟩
      have h2 : (c : R) • x () = z () := by
        have := congrFun hxz ()
        rwa [smulVec_unit] at this
      rw [← h2, ← hw, ← mul_smul, Nat.cast_mul]
    · rintro ⟨w, hw⟩
      refine ⟨fun _ => (c : R) • w, (mem_rangeSmul_sol c _).2 ⟨w, rfl⟩, ?_⟩
      rw [smulVec_unit, ← mul_smul, ← Nat.cast_mul, hw]
  rw [e₁, e₂, dim_rangeSmul, dim_rangeSmul, Nat.cast_mul, ← pow_two] at h
  linarith

theorem dim_kerSmul_inf_rangeSmul_eq_zero {p : ℕ}
    (hp : r.rankOf ((p : R) ^ 2) = r.rankOf (p : R)) :
    ((kerSmul p).inf (rangeSmul p) : PPFormula R Unit).dim r = 0 := by
  rw [dim_kerSmul_inf_rangeSmul, hp, sub_self]

theorem restrictedRank_rangeSmul_eq_add {p P : ℕ} (hcop : Nat.Coprime p P)
    (hp : r.rankOf ((p : R) ^ 2) = r.rankOf (p : R)) {m n : ℕ} (M : RM R m n) :
    r.restrictedRank (rangeSmul P) M =
      r.restrictedRank (kerSmul p) M + r.restrictedRank (rangeSmul (p * P)) M := by
  refine restrictedRank_eq_add r _ _ _ (kerSmul_sMulClosed p) (rangeSmul_sMulClosed _)
    (kerSmul_implies_rangeSmul hcop) (rangeSmul_mul_implies p P) ?_ ?_ M
  · have h := dim_eq_kernel_add_map r (Matrix.of fun _ _ => (p : R) : Matrix Unit Unit R)
      (rangeSmul P)
    have e₁ : (PPFormula.graph (Matrix.of fun _ _ => (p : R) : Matrix Unit Unit R)
        (rangeSmul P)).zeroFiber.dim r = (kerSmul p : PPFormula R Unit).dim r := by
      refine dim_eq_of_sol_eq r fun X _ _ => ?_
      ext x
      rw [mem_kernel_sol, kerSmul, mem_ker_sol]
      exact ⟨fun h => h.2, fun h => ⟨kerSmul_implies_rangeSmul hcop X ((mem_ker_sol _ x).2 h),
        h⟩⟩
    have e₂ : (map (Matrix.of fun _ _ => (p : R) : Matrix Unit Unit R) (rangeSmul P)).dim r =
        (rangeSmul (p * P) : PPFormula R Unit).dim r := by
      refine dim_eq_of_sol_eq r fun X _ _ => ?_
      ext z
      have ez : z = fun _ => z () := funext fun _ => rfl
      rw [mem_map_sol, ez, mem_rangeSmul_sol]
      constructor
      · rintro ⟨x, hx, hxz⟩
        have ex : x = fun _ => x () := funext fun _ => rfl
        rw [ex, mem_rangeSmul_sol] at hx
        obtain ⟨w, hw⟩ := hx
        refine ⟨w, ?_⟩
        have h2 : (p : R) • x () = z () := by
          have := congrFun hxz ()
          rwa [smulVec_unit] at this
        rw [← h2, ← hw, ← mul_smul, Nat.cast_mul]
      · rintro ⟨w, hw⟩
        refine ⟨fun _ => (P : R) • w, (mem_rangeSmul_sol P _).2 ⟨w, rfl⟩, ?_⟩
        rw [smulVec_unit, ← mul_smul, ← Nat.cast_mul, hw]
    rw [e₁, e₂] at h
    linarith
  · refine le_antisymm ?_ (dim_nonneg r _)
    have h := dim_le_of_implies r (φ := (kerSmul p).inf (rangeSmul (p * P)))
      (ψ := (kerSmul p).inf (rangeSmul p))
      (implies_inf (inf_implies_left _ _)
        (implies_trans (inf_implies_right _ _) (rangeSmul_mul_implies' p P)))
    rwa [dim_kerSmul_inf_rangeSmul_eq_zero r hp] at h

def primeProduct (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

theorem coprime_nth_prime_primeProduct (k : ℕ) :
    Nat.Coprime (Nat.nth Nat.Prime k) (primeProduct k) := by
  refine Nat.coprime_prod_right_iff.2 fun i hi => ?_
  have hlt : i < k := Finset.mem_range.1 hi
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  exact (Nat.coprime_primes (Nat.prime_nth_prime k) (Nat.prime_nth_prime i)).2
    (hmono hlt).ne'

theorem restrictedRank_rangeSmul_one {m n : ℕ} (M : RM R m n) :
    r.restrictedRank (rangeSmul 1) M = r.rank M := by
  rw [← r.rankOn_fin, ← dim_map_top, SylvesterRank.restrictedRank]
  refine dim_eq_of_sol_eq r fun X _ _ => ?_
  ext z
  rw [mem_map_sol, mem_map_sol]
  refine exists_congr fun x => and_congr_left fun _ => ?_
  refine ⟨fun _ => mem_top_sol x, fun _ => (mem_pow_sol _ x).2 fun j => ?_⟩
  rw [mem_rangeSmul_sol]
  exact ⟨x j, by rw [Nat.cast_one, one_smul]⟩

theorem rank_eq_sum_restrictedRank
    (h1 : ∀ p : ℕ, p.Prime → r.rankOf ((p : R) ^ 2) = r.rankOf (p : R)) (k : ℕ) {m n : ℕ}
    (M : RM R m n) :
    r.rank M = ∑ i ∈ Finset.range k, r.restrictedRank (kerSmul (Nat.nth Nat.Prime i)) M +
      r.restrictedRank (rangeSmul (primeProduct k)) M := by
  induction k with
  | zero =>
    rw [Finset.sum_range_zero, zero_add, primeProduct, Finset.prod_range_zero,
      restrictedRank_rangeSmul_one]
  | succ k ih =>
    have hP : primeProduct (k + 1) = Nat.nth Nat.Prime k * primeProduct k := by
      rw [primeProduct, primeProduct, Finset.prod_range_succ, mul_comm]
    rw [ih, Finset.sum_range_succ, restrictedRank_rangeSmul_eq_add r
      (coprime_nth_prime_primeProduct k) (h1 _ (Nat.prime_nth_prime k)) M, hP]
    ring

end PPFormula

end B0177
