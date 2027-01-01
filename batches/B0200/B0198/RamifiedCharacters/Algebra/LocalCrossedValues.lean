module

public import B0198.RamifiedCharacters.Algebra.LocalDivisibility
public import B0198.RamifiedCharacters.Algebra.BinaryGenerators
public import B0198.RamifiedCharacters.Algebra.AffineExponent

public section

namespace B0198.RamifiedCharacters

open Multiplicative

variable {V : Type} [AddCommGroup V] {k : ℕ}

theorem SignedTranslation.act_one {G : Type} [Group G] (a : SignedTranslation G)
    (v : Coefficients V) : a.act 1 v = v := by
  have hs := a.sign_mul 1 1
  have hi := a.bits_mul 1 1
  rw [one_mul] at hs hi
  have hs' : a.s 1 = false := by rw [hs, Bool.xor_self]
  have hi' : a.i 1 = ⟨false, false⟩ := by
    rw [hi]
    simp [compose]
  rw [act, hs', hi']
  rfl

theorem product_crossed {M : Type} [AddCommGroup M] [DistribMulAction (InertiaProduct k) M]
    (hk : 0 < k) (hm : ∀ z : M, (2 ^ k : ℕ) • z = 0)
    (σ : M →+ M) (hs : Function.Involutive σ) (t : Bool)
    (ax : ∀ z : M, inertiaBasis k • z = -σ z)
    (ay : ∀ z : M, frobeniusBasis k • z = if t then σ z else z) (u w : M) :
    ∃ c : InertiaProduct k → M, (∀ g h, c (g * h) = c g + g • c h) ∧
      c (inertiaBasis k) = u + σ u ∧ c (frobeniusBasis k) = w - σ w := by
  let G := InertiaProduct k
  let A := Multiplicative M ⋊[multiplicativeAction G M] G
  let x : A := ⟨ofAdd (u + σ u), inertiaBasis k⟩
  let y : A := ⟨ofAdd (w - σ w), frobeniusBasis k⟩
  obtain ⟨hx, hy, hxy⟩ := affine_generators (inertiaBasis k) (frobeniusBasis k)
    (inertia_basis_sq k) (inertia_product_exponent hk _) (Commute.all _ _) hk hm σ hs t ax ay u w
  obtain ⟨f, fx, fy⟩ := inertia_product_hom x y hx hy hxy
  have hr : ∀ g, (f g).right = g := by
    apply inertia_product_induction
    · rw [fx]
    · rw [fy]
    intro g h hg hh
    rw [map_mul, SemidirectProduct.mul_right, hg, hh]
  refine ⟨fun g => (f g).left.toAdd, ?_, ?_, ?_⟩
  · intro g h
    dsimp only
    rw [map_mul, affine_mul, hr]
  · dsimp only
    rw [fx]; rfl
  dsimp only
  rw [fy]; rfl

theorem local_crossed_values (hk : 2 ≤ k) (h4 : ∀ z : V, z + z + (z + z) = 0)
    (a : SignedTranslation (InertiaProduct k)) (b lam t : Bool)
    (sx : a.s (inertiaBasis k) = (!lam)) (sy : a.s (frobeniusBasis k) = (lam && t))
    (ix : a.i (inertiaBasis k) = ⟨!b, b⟩) (iy : a.i (frobeniusBasis k) = ⟨!b && t, b && t⟩)
    (p m l : V) :
    ∃ c : InertiaProduct k → Coefficients V, (∀ g h, c (g * h) = c g + a.act g (c h)) ∧
      c (inertiaBasis k) = interchange b (p + sign lam p, sign lam p, 0, 0) ∧
      c (frobeniusBasis k) =
        interchange b (m - sign lam m, -sign lam m, l - sign lam l, -sign lam l) := by
  let : DistribMulAction (InertiaProduct k) (Coefficients V) :=
    { smul := a.act
      one_smul := a.act_one
      mul_smul := a.act_mul
      smul_zero := fun g => by
        change a.act g (0 : Coefficients V) = 0
        simp [SignedTranslation.act, sign, translate_zero]
      smul_add := a.act_add }
  let σ : Coefficients V →+ Coefficients V :=
    { toFun := fun z => -a.act (inertiaBasis k) z
      map_zero' := by simp [SignedTranslation.act, sign, translate_zero]
      map_add' := fun x y => by rw [a.act_add, neg_add] }
  have hs : Function.Involutive σ := by
    intro z
    change -a.act (inertiaBasis k) (-a.act (inertiaBasis k) z) = z
    change -(inertiaBasis k • (-(inertiaBasis k • z))) = z
    rw [smul_neg, neg_neg, ← mul_smul, ← sq, inertia_basis_sq, one_smul]
  have ax (z : Coefficients V) : inertiaBasis k • z = -σ z := (neg_neg _).symm
  have ay (z : Coefficients V) : frobeniusBasis k • z = if t then σ z else z := by
    change a.act (frobeniusBasis k) z = if t then -a.act (inertiaBasis k) z else z
    rw [SignedTranslation.act, SignedTranslation.act, sx, sy, ix, iy]
    cases t <;> cases lam <;> simp [sign, translate_neg]
    all_goals rfl
  have hm (z : Coefficients V) : (2 ^ k : ℕ) • z = 0 := by
    ext <;> simp [four_exponent hk h4]
  obtain ⟨c, hc, hx, hy⟩ := product_crossed (by omega : 0 < k) hm σ hs t ax ay
    (p, 0, 0, 0) (interchange b (m, 0, l, 0))
  refine ⟨c, hc, ?_, ?_⟩
  · rw [hx]
    cases b <;> cases lam <;>
      simp [σ, SignedTranslation.act, ix, sx, translate, interchange, sign, Prod.mk_add_mk]
  rw [hy]
  cases b <;> cases lam <;>
    simp [σ, SignedTranslation.act, ix, sx, translate, interchange, sign, Prod.mk_sub_mk]

end B0198.RamifiedCharacters
