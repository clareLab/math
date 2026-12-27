module

public import B0151.Game.Solution
public import B0064.Spectral.Projection
public import Mathlib.Algebra.Star.StarProjection

@[expose] public section

namespace B0151

open B0040 B0064

section Projection

variable {𝔄 : Type*} [Ring 𝔄] [Algebra ℂ 𝔄] {m : ℕ}

noncomputable def spectralProjection (m : ℕ) (u : 𝔄) (a : Fin m) : 𝔄 :=
  spectralIdempotent m (ω m) u a

theorem mul_spectralProjection (hm : 0 < m) {u : 𝔄} (hu : u ^ m = 1) (a : Fin m) :
    u * spectralProjection m u a = ω m ^ (a : ℕ) • spectralProjection m u a :=
  mul_spectralIdempotent hm (ω_prim hm) hu a

theorem spectralProjection_mul (hm : 0 < m) {u : 𝔄} (hu : u ^ m = 1) (a b : Fin m) :
    spectralProjection m u a * spectralProjection m u b =
      if a = b then spectralProjection m u a else 0 := by
  rw [spectralProjection, spectralProjection,
    spectralIdempotent_mul hm (ω_prim hm) hu a.isLt b.isLt]
  simp only [Fin.val_inj]

theorem sum_spectralProjection (hm : 0 < m) (u : 𝔄) : ∑ a, spectralProjection m u a = 1 := by
  rw [← sum_spectralIdempotent (u := u) hm (ω_prim hm), ← Fin.sum_univ_eq_sum_range]
  rfl

theorem commute_spectralProjection {u v : 𝔄} (h : Commute v u) (a : Fin m) :
    Commute v (spectralProjection m u a) :=
  commute_spectralIdempotent h a

theorem eq_zero_of_smul_eq_smul {x : 𝔄} {c d : ℂ} (h : c • x = d • x) (hcd : c ≠ d) : x = 0 := by
  have h' : (c - d) • x = 0 := by rw [sub_smul, h, sub_self]
  exact (smul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hcd)

theorem ω_pow_ne (hm : 0 < m) {a b : ℕ} (ha : a < m) (hb : b < m) (hab : a ≠ b) :
    ω m ^ a ≠ ω m ^ b := fun h => hab ((ω_prim hm).pow_inj ha hb h)

variable [StarRing 𝔄] [StarModule ℂ 𝔄]

theorem star_spectralProjection (hm : 0 < m) {u : 𝔄} (hu : u ^ m = 1) (hs : star u * u = 1)
    (a : Fin m) : star (spectralProjection m u a) = spectralProjection m u a := by
  set P := spectralProjection m u
  have hω : ∀ k : ℕ, star (ω m ^ k) * ω m ^ k = 1 := fun k => by
    rw [star_pow, ← mul_pow, star_ω_mul_ω, one_pow]
  have hQ : ∀ b : Fin m, star (P b) * u = ω m ^ (b : ℕ) • star (P b) := by
    intro b
    have e := congrArg star (mul_spectralProjection hm hu b)
    rw [star_mul, star_smul] at e
    calc star (P b) * u = (ω m ^ (b : ℕ) * star (ω m ^ (b : ℕ))) • (star (P b) * u) := by
          rw [mul_comm (ω m ^ (b : ℕ)), hω, one_smul]
      _ = ω m ^ (b : ℕ) • (star (ω m ^ (b : ℕ)) • star (P b) * u) := by
          rw [mul_smul, smul_mul_assoc]
      _ = ω m ^ (b : ℕ) • star (P b) := by
          rw [← e, mul_assoc, hs, mul_one]
  have hz : ∀ b c : Fin m, b ≠ c → star (P b) * P c = 0 := by
    intro b c hbc
    refine eq_zero_of_smul_eq_smul (c := ω m ^ (b : ℕ)) (d := ω m ^ (c : ℕ)) ?_
      (ω_pow_ne hm b.isLt c.isLt (fun h => hbc (Fin.ext h)))
    rw [← smul_mul_assoc, ← hQ, mul_assoc, mul_spectralProjection hm hu, mul_smul_comm]
  have h1 : star (P a) = star (P a) * P a := by
    conv_lhs => rw [← mul_one (star (P a)), ← sum_spectralProjection hm u]
    rw [Finset.mul_sum, Finset.sum_eq_single a (fun c _ hc => hz a c (Ne.symm hc))
      (fun h => absurd (Finset.mem_univ a) h)]
  have h2 : P a = star (P a) * P a := by
    have hsum : ∑ b, star (P b) = 1 := by rw [← star_sum, sum_spectralProjection hm u, star_one]
    conv_lhs => rw [← one_mul (P a), ← hsum]
    rw [Finset.sum_mul, Finset.sum_eq_single a (fun c _ hc => hz c a hc)
      (fun h => absurd (Finset.mem_univ a) h)]
  rw [h1, ← h2]

theorem isStarProjection_spectralProjection (hm : 0 < m) {u : 𝔄} (hu : u ^ m = 1)
    (hs : star u * u = 1) (a : Fin m) : IsStarProjection (spectralProjection m u a) where
  isIdempotentElem := by
    show _ * _ = _
    rw [spectralProjection_mul hm hu, ite_eq_left rfl]
  isSelfAdjoint := star_spectralProjection hm hu hs a

omit [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] in
theorem isStarProjection_mul {p q : 𝔄} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : Commute p q) : IsStarProjection (p * q) where
  isIdempotentElem := by
    show p * q * (p * q) = p * q
    rw [mul_assoc, ← mul_assoc q, ← h.eq, mul_assoc, hq.isIdempotentElem.eq, ← mul_assoc,
      hp.isIdempotentElem.eq]
  isSelfAdjoint := by
    show star (p * q) = p * q
    rw [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq, h.eq]

end Projection

section Alice

variable {𝔄 : Type*} [Ring 𝔄] [Algebra ℂ 𝔄] {m : ℕ}

noncomputable def aliceOp (m : ℕ) (u : ℕ → 𝔄) :
    (c : Constraint m) → (Fin c.vars.length → Fin m) → 𝔄
  | .zero x, y => spectralProjection m (u x) (y ⟨0, by simp [Constraint.vars]⟩)
  | .tri x y z _, v => spectralProjection m (u x) (v ⟨0, by simp [Constraint.vars]⟩) *
      spectralProjection m (u y) (v ⟨1, by simp [Constraint.vars]⟩) *
      spectralProjection m (u z) (v ⟨2, by simp [Constraint.vars]⟩)

def tripleEquiv (m : ℕ) : (Fin 3 → Fin m) ≃ Fin m × Fin m × Fin m where
  toFun v := (v 0, v 1, v 2)
  invFun t := ![t.1, t.2.1, t.2.2]
  left_inv v := by
    funext p
    fin_cases p <;> rfl
  right_inv t := rfl

theorem sum_aliceOp (hm : 0 < m) (u : ℕ → 𝔄) (c : Constraint m) :
    ∑ y, aliceOp m u c y = 1 := by
  cases c with
  | zero x =>
    change ∑ y : Fin 1 → Fin m, spectralProjection m (u x) (y 0) = 1
    rw [← sum_spectralProjection hm (u x)]
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin m)) _ _ fun y => rfl
  | tri x y z b =>
    change ∑ v : Fin 3 → Fin m, spectralProjection m (u x) (v 0) *
      spectralProjection m (u y) (v 1) * spectralProjection m (u z) (v 2) = 1
    refine (Fintype.sum_equiv (tripleEquiv m) _ (fun t => spectralProjection m (u x) t.1 *
      spectralProjection m (u y) t.2.1 * spectralProjection m (u z) t.2.2) fun v => rfl).trans ?_
    simp only [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, sum_spectralProjection hm, mul_one]

theorem commute_spectralProjection_spectralProjection {u v : 𝔄} (h : Commute u v)
    (a b : Fin m) : Commute (spectralProjection m u a) (spectralProjection m v b) :=
  commute_spectralProjection (commute_spectralProjection h.symm a).symm b

theorem mul_triple_of_first {w p₀ p₁ p₂ : 𝔄} {c : ℂ} (h : w * p₀ = c • p₀) :
    w * (p₀ * p₁ * p₂) = c • (p₀ * p₁ * p₂) := by
  rw [← mul_assoc, ← mul_assoc, h, smul_mul_assoc, smul_mul_assoc]

theorem mul_triple_of_second {w p₀ p₁ p₂ : 𝔄} {c : ℂ} (h₀ : Commute w p₀)
    (h : w * p₁ = c • p₁) : w * (p₀ * p₁ * p₂) = c • (p₀ * p₁ * p₂) := by
  rw [← mul_assoc, ← mul_assoc, h₀.eq, mul_assoc p₀, h, mul_smul_comm, smul_mul_assoc]

theorem mul_triple_of_third {w p₀ p₁ p₂ : 𝔄} {c : ℂ} (h₀ : Commute w p₀) (h₁ : Commute w p₁)
    (h : w * p₂ = c • p₂) : w * (p₀ * p₁ * p₂) = c • (p₀ * p₁ * p₂) := by
  rw [← mul_assoc, (h₀.mul_right h₁).eq, mul_assoc, h, mul_smul_comm]

omit [Algebra ℂ 𝔄] in
theorem triple_mul_of_first {p₀ p₁ p₂ q : 𝔄} (h₁ : Commute p₁ q) (h₂ : Commute p₂ q)
    (h : p₀ * q = 0) : p₀ * p₁ * p₂ * q = 0 := by
  rw [show p₀ * p₁ * p₂ * q = p₀ * (p₁ * p₂ * q) by simp only [mul_assoc], (h₁.mul_left h₂).eq,
    ← mul_assoc, h, zero_mul]

omit [Algebra ℂ 𝔄] in
theorem triple_mul_of_second {p₀ p₁ p₂ q : 𝔄} (h₂ : Commute p₂ q) (h : p₁ * q = 0) :
    p₀ * p₁ * p₂ * q = 0 := by
  rw [mul_assoc, h₂.eq, ← mul_assoc, mul_assoc p₀, h, mul_zero, zero_mul]

omit [Algebra ℂ 𝔄] in
theorem triple_mul_of_third {p₀ p₁ p₂ q : 𝔄} (h : p₂ * q = 0) : p₀ * p₁ * p₂ * q = 0 := by
  rw [mul_assoc, h, mul_zero]

theorem mul_aliceOp (hm : 0 < m) {u : ℕ → 𝔄} {c : Constraint m}
    (hu : ∀ x ∈ c.vars, u x ^ m = 1) (hc : ∀ x ∈ c.vars, ∀ y ∈ c.vars, Commute (u x) (u y))
    (p : Fin c.vars.length) (y : Fin c.vars.length → Fin m) :
    u (c.vars.get p) * aliceOp m u c y = ω m ^ (y p : ℕ) • aliceOp m u c y := by
  cases c with
  | zero x =>
    obtain rfl : p = ⟨0, by simp [Constraint.vars]⟩ := Fin.ext (by
      have h := p.isLt
      simp only [Constraint.vars, List.length_singleton, Nat.lt_one_iff] at h
      exact h)
    exact mul_spectralProjection hm (hu x (by simp [Constraint.vars])) _
  | tri x y' z b =>
    have hx : x ∈ (Constraint.tri x y' z b).vars := by simp [Constraint.vars]
    have hy : y' ∈ (Constraint.tri x y' z b).vars := by simp [Constraint.vars]
    have hz : z ∈ (Constraint.tri x y' z b).vars := by simp [Constraint.vars]
    obtain ⟨k, hk⟩ := p
    have hk3 : k < 3 := by simpa [Constraint.vars] using hk
    interval_cases k
    · exact mul_triple_of_first (mul_spectralProjection hm (hu x hx) _)
    · exact mul_triple_of_second (commute_spectralProjection (hc y' hy x hx) _)
        (mul_spectralProjection hm (hu y' hy) _)
    · exact mul_triple_of_third (commute_spectralProjection (hc z hz x hx) _)
        (commute_spectralProjection (hc z hz y' hy) _) (mul_spectralProjection hm (hu z hz) _)

theorem aliceOp_mul_spectralProjection (hm : 0 < m) {u : ℕ → 𝔄} {c : Constraint m}
    (hu : ∀ x ∈ c.vars, u x ^ m = 1) (hc : ∀ x ∈ c.vars, ∀ y ∈ c.vars, Commute (u x) (u y))
    {p : Fin c.vars.length} {y : Fin c.vars.length → Fin m} {a : Fin m} (hp : y p ≠ a) :
    aliceOp m u c y * spectralProjection m (u (c.vars.get p)) a = 0 := by
  cases c with
  | zero x =>
    obtain rfl : p = ⟨0, by simp [Constraint.vars]⟩ := Fin.ext (by
      have h := p.isLt
      simp only [Constraint.vars, List.length_singleton, Nat.lt_one_iff] at h
      exact h)
    show spectralProjection m (u x) _ * spectralProjection m (u x) a = 0
    rw [spectralProjection_mul hm (hu x (by simp [Constraint.vars])), ite_eq_right hp]
  | tri x y' z b =>
    have hx : x ∈ (Constraint.tri x y' z b).vars := by simp [Constraint.vars]
    have hy : y' ∈ (Constraint.tri x y' z b).vars := by simp [Constraint.vars]
    have hz : z ∈ (Constraint.tri x y' z b).vars := by simp [Constraint.vars]
    obtain ⟨k, hk⟩ := p
    have hk3 : k < 3 := by simpa [Constraint.vars] using hk
    interval_cases k
    · exact triple_mul_of_first
        (commute_spectralProjection_spectralProjection (hc y' hy x hx) _ _)
        (commute_spectralProjection_spectralProjection (hc z hz x hx) _ _)
        (by
          show spectralProjection m (u x) _ * spectralProjection m (u x) a = 0
          rw [spectralProjection_mul hm (hu x hx), ite_eq_right hp])
    · exact triple_mul_of_second
        (commute_spectralProjection_spectralProjection (hc z hz y' hy) _ _)
        (by
          show spectralProjection m (u y') _ * spectralProjection m (u y') a = 0
          rw [spectralProjection_mul hm (hu y' hy), ite_eq_right hp])
    · exact triple_mul_of_third (by
        show spectralProjection m (u z) _ * spectralProjection m (u z) a = 0
        rw [spectralProjection_mul hm (hu z hz), ite_eq_right hp])

theorem aliceOp_eq_zero_of_not_sat (hm : 0 < m) {u : ℕ → 𝔄} {c : Constraint m}
    (hu : ∀ x ∈ c.vars, u x ^ m = 1) (hc : ∀ x ∈ c.vars, ∀ y ∈ c.vars, Commute (u x) (u y))
    (hzero : ∀ x, c = .zero x → u x = 1)
    (htri : ∀ x y z b, c = .tri x y z b → u x * u y * u z = ω m ^ (b : ℕ) • 1)
    {y : Fin c.vars.length → Fin m} (hy : ¬ c.Sat y) : aliceOp m u c y = 0 := by
  cases c with
  | zero x =>
    set A := aliceOp m u (.zero x) y
    have e : u x * A = ω m ^ (y ⟨0, by simp [Constraint.vars]⟩ : ℕ) • A :=
      mul_aliceOp hm hu hc ⟨0, by simp [Constraint.vars]⟩ y
    have e' : ω m ^ 0 • A = ω m ^ (y ⟨0, by simp [Constraint.vars]⟩ : ℕ) • A := by
      rw [pow_zero, one_smul, ← e, hzero x rfl, one_mul]
    exact eq_zero_of_smul_eq_smul e' (ω_pow_ne hm hm (y _).isLt fun h => hy h.symm)
  | tri x y' z b =>
    set A := aliceOp m u (.tri x y' z b) y
    have e₀ : u x * A = ω m ^ (y ⟨0, by simp [Constraint.vars]⟩ : ℕ) • A :=
      mul_aliceOp hm hu hc ⟨0, by simp [Constraint.vars]⟩ y
    have e₁ : u y' * A = ω m ^ (y ⟨1, by simp [Constraint.vars]⟩ : ℕ) • A :=
      mul_aliceOp hm hu hc ⟨1, by simp [Constraint.vars]⟩ y
    have e₂ : u z * A = ω m ^ (y ⟨2, by simp [Constraint.vars]⟩ : ℕ) • A :=
      mul_aliceOp hm hu hc ⟨2, by simp [Constraint.vars]⟩ y
    have key : ω m ^ (b : ℕ) • A = ω m ^ (((y ⟨0, by simp [Constraint.vars]⟩ : ℕ) +
        y ⟨1, by simp [Constraint.vars]⟩ + y ⟨2, by simp [Constraint.vars]⟩) % m) • A := by
      calc ω m ^ (b : ℕ) • A = u x * u y' * u z * A := by
            rw [htri x y' z b rfl, smul_mul_assoc, one_mul]
        _ = u x * (u y' * (u z * A)) := by simp only [mul_assoc]
        _ = ω m ^ ((y ⟨0, by simp [Constraint.vars]⟩ : ℕ) + y ⟨1, by simp [Constraint.vars]⟩ +
            y ⟨2, by simp [Constraint.vars]⟩) • A := by
            rw [e₂, mul_smul_comm, mul_smul_comm, e₁, mul_smul_comm, e₀, smul_smul, smul_smul,
              pow_add, pow_add]
            congr 1
            ring
        _ = _ := by rw [ω_pow_mod hm]
    exact eq_zero_of_smul_eq_smul key (ω_pow_ne hm b.isLt (Nat.mod_lt _ hm) fun h => hy h.symm)

variable [StarRing 𝔄] [StarModule ℂ 𝔄]

theorem isStarProjection_aliceOp (hm : 0 < m) {u : ℕ → 𝔄} {c : Constraint m}
    (hu : ∀ x ∈ c.vars, u x ^ m = 1) (hs : ∀ x ∈ c.vars, star (u x) * u x = 1)
    (hc : ∀ x ∈ c.vars, ∀ y ∈ c.vars, Commute (u x) (u y)) (y : Fin c.vars.length → Fin m) :
    IsStarProjection (aliceOp m u c y) := by
  cases c with
  | zero x =>
    exact isStarProjection_spectralProjection hm (hu x (by simp [Constraint.vars]))
      (hs x (by simp [Constraint.vars])) _
  | tri x y' z b =>
    have hx : x ∈ (Constraint.tri x y' z b).vars := by simp [Constraint.vars]
    have hy : y' ∈ (Constraint.tri x y' z b).vars := by simp [Constraint.vars]
    have hz : z ∈ (Constraint.tri x y' z b).vars := by simp [Constraint.vars]
    exact isStarProjection_mul (isStarProjection_mul
      (isStarProjection_spectralProjection hm (hu x hx) (hs x hx) _)
      (isStarProjection_spectralProjection hm (hu y' hy) (hs y' hy) _)
      (commute_spectralProjection_spectralProjection (hc x hx y' hy) _ _))
      (isStarProjection_spectralProjection hm (hu z hz) (hs z hz) _)
      ((commute_spectralProjection_spectralProjection (hc x hx z hz) _ _).mul_left
        (commute_spectralProjection_spectralProjection (hc y' hy z hz) _ _))

end Alice

end B0151
