module

public import B0199.Moment.Local.ComplexPlaces
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.FieldTheory.Finiteness

@[expose] public section

noncomputable section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment Module

section Lagrangian

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem mem_of_orthogonal (B : LinearMap.BilinForm k V)
    (hB : ∀ x : V, (∀ v, B x v = 0) → x = 0) (X : Submodule k V)
    (iso : ∀ x ∈ X, ∀ y ∈ X, B x y = 0) (dim : finrank k V ≤ 2 * finrank k X) {v : V}
    (hv : ∀ x ∈ X, B x v = 0) : v ∈ X := by
  have hker : X ⊓ LinearMap.ker B = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨-, hx⟩
    exact (Submodule.mem_bot k).mpr (hB x fun v => by
      rw [LinearMap.mem_ker.mp hx, LinearMap.zero_apply])
  have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := B) X
  rw [hker, finrank_bot, add_zero] at h
  have hle : X ≤ B.orthogonal X := fun x hx =>
    LinearMap.BilinForm.mem_orthogonal_iff.mpr fun n hn => iso n hn x hx
  have heq := Submodule.eq_of_le_of_finrank_le hle (by omega)
  rw [heq]
  exact LinearMap.BilinForm.mem_orthogonal_iff.mpr hv

end Lagrangian

variable {p : ℕ} [Fact p.Prime] [NeZero p] {K L : Type} [Field K] [NumberField K] [Field L]
  [Algebra K L] [IsAlgClosure K L]

variable (p L) in
def localChars (v : B0198.Arithmetic.Place K) :
    Submodule (ZMod p) (decomposition L v → ZMod p) where
  carrier := {a | IsLocallyConstant a ∧ ∀ g h, a (g * h) = a g + a h}
  add_mem' := fun {a b} ha hb => ⟨ha.1.add hb.1, fun g h => by
    simp only [Pi.add_apply, ha.2, hb.2]
    ring⟩
  zero_mem' := ⟨IsLocallyConstant.const 0, fun _ _ => by simp⟩
  smul_mem' := fun c a ha => ⟨ha.1.comp fun x => c • x, fun g h => by
    simp only [Pi.smul_apply, ha.2, smul_add]⟩

variable (p) in
def pairCochain {ζ : Lˣ} (hζ : IsPrimitiveRoot ζ p) (v : B0198.Arithmetic.Place K)
    (a b : decomposition L v → ZMod p) : ((muModule p K L).restrict (decomposition L v)).Two :=
  fun g h => (a g).val • (rootLog hζ).symm (b h)

variable (p) in
def localPairing (inv : ∀ v : B0198.Arithmetic.Place K,
      ((muModule p K L).restrict (decomposition L v)).Two →+ ZMod p)
    {ζ : Lˣ} (hζ : IsPrimitiveRoot ζ p) (v : B0198.Arithmetic.Place K)
    (a b : decomposition L v → ZMod p) : ZMod p :=
  inv v (pairCochain p hζ v a b)

section Bilinear

variable {ζ : Lˣ} (hζ : IsPrimitiveRoot ζ p) (v : B0198.Arithmetic.Place K)

theorem pairCochain_add_left (a a' b : decomposition L v → ZMod p) :
    pairCochain p hζ v (a + a') b = pairCochain p hζ v a b + pairCochain p hζ v a' b := by
  funext (g : decomposition L v) (h : decomposition L v)
  exact val_nsmul_add root_nsmul_eq_zero _ _ _

theorem pairCochain_add_right (a b b' : decomposition L v → ZMod p) :
    pairCochain p hζ v a (b + b') = pairCochain p hζ v a b + pairCochain p hζ v a b' := by
  funext (g : decomposition L v) (h : decomposition L v)
  change (a g).val • (rootLog hζ).symm (b h + b' h) =
    (a g).val • (rootLog hζ).symm (b h) + (a g).val • (rootLog hζ).symm (b' h)
  rw [map_add, nsmul_add]

theorem pairCochain_smul_left (c : ZMod p) (a b : decomposition L v → ZMod p) :
    pairCochain p hζ v (c • a) b = c.val • pairCochain p hζ v a b := by
  funext (g : decomposition L v) (h : decomposition L v)
  change (c * a g).val • (rootLog hζ).symm (b h) = c.val • ((a g).val • (rootLog hζ).symm (b h))
  rw [ZMod.val_mul, nsmul_mod_eq root_nsmul_eq_zero, mul_nsmul']

theorem pairCochain_smul_right (c : ZMod p) (a b : decomposition L v → ZMod p) :
    pairCochain p hζ v a (c • b) = c.val • pairCochain p hζ v a b := by
  funext (g : decomposition L v) (h : decomposition L v)
  change (a g).val • (rootLog hζ).symm (c * b h) = c.val • ((a g).val • (rootLog hζ).symm (b h))
  conv_lhs => rw [← ZMod.natCast_zmod_val c, ← nsmul_eq_mul, map_nsmul]
  exact nsmul_left_comm _ _ _

variable (inv : ∀ v : B0198.Arithmetic.Place K,
      ((muModule p K L).restrict (decomposition L v)).Two →+ ZMod p)

theorem localPairing_add_left (a a' b : decomposition L v → ZMod p) :
    localPairing p inv hζ v (a + a') b =
      localPairing p inv hζ v a b + localPairing p inv hζ v a' b := by
  unfold localPairing
  rw [pairCochain_add_left]
  exact map_add (inv v) _ _

theorem localPairing_add_right (a b b' : decomposition L v → ZMod p) :
    localPairing p inv hζ v a (b + b') =
      localPairing p inv hζ v a b + localPairing p inv hζ v a b' := by
  unfold localPairing
  rw [pairCochain_add_right]
  exact map_add (inv v) _ _

theorem localPairing_smul_left (c : ZMod p) (a b : decomposition L v → ZMod p) :
    localPairing p inv hζ v (c • a) b = c * localPairing p inv hζ v a b := by
  unfold localPairing
  rw [pairCochain_smul_left]
  exact (map_nsmul (inv v) _ _).trans (by rw [nsmul_eq_mul, ZMod.natCast_zmod_val])

theorem localPairing_smul_right (c : ZMod p) (a b : decomposition L v → ZMod p) :
    localPairing p inv hζ v a (c • b) = c * localPairing p inv hζ v a b := by
  unfold localPairing
  rw [pairCochain_smul_right]
  exact (map_nsmul (inv v) _ _).trans (by rw [nsmul_eq_mul, ZMod.natCast_zmod_val])

end Bilinear

section Duality

variable (inv : ∀ v : B0198.Arithmetic.Place K,
      ((muModule p K L).restrict (decomposition L v)).Two →+ ZMod p)
  {ζ : Lˣ} (hζ : IsPrimitiveRoot ζ p)

def toCharacter {w : PrimeIdeal K} (a : localChars p L (.inl w)) :
    decomposition L (.inl w) →* Multiplicative (ZMod p) where
  toFun g := Multiplicative.ofAdd (a.1 g)
  map_one' := by
    have h := a.2.2 1 1
    rw [mul_one, left_eq_add] at h
    rw [h, ofAdd_zero]
  map_mul' g h := by rw [a.2.2 g h, ofAdd_add]

def ofCharacter {w : PrimeIdeal K}
    (χ : {χ : decomposition L (.inl w) →* Multiplicative (ZMod p) // IsLocallyConstant χ}) :
    localChars p L (.inl w) :=
  ⟨fun g => Multiplicative.toAdd (χ.1 g), χ.2.comp _, fun g h => by
    show Multiplicative.toAdd (χ.1 (g * h)) =
      Multiplicative.toAdd (χ.1 g) + Multiplicative.toAdd (χ.1 h)
    rw [map_mul, toAdd_mul]⟩

def charEquiv (w : PrimeIdeal K) : localChars p L (.inl w) ≃
    {χ : decomposition L (.inl w) →* Multiplicative (ZMod p) // IsLocallyConstant χ} where
  toFun a := ⟨toCharacter a, show IsLocallyConstant (fun g => Multiplicative.ofAdd (a.1 g)) from
    a.2.1.comp _⟩
  invFun χ := ofCharacter χ
  left_inv _ := rfl
  right_inv _ := rfl

def ofRootHom {w : PrimeIdeal K}
    (b : decomposition L (.inl w) →* rootsOfUnity p L) (hb : IsLocallyConstant b) :
    localChars p L (.inl w) :=
  ⟨fun g => rootLog hζ (Additive.ofMul (b g)), hb.comp _, fun g h => by
    show rootLog hζ (Additive.ofMul (b (g * h))) =
      rootLog hζ (Additive.ofMul (b g)) + rootLog hζ (Additive.ofMul (b h))
    rw [map_mul, ofMul_mul, map_add]⟩

theorem localPairing_left_nondegenerate
    (h4 : ∀ w : PrimeIdeal K, ∀ a : decomposition L (.inl w) →* Multiplicative (ZMod p),
      IsLocallyConstant a →
      (∀ b : decomposition L (.inl w) →* rootsOfUnity p L, IsLocallyConstant b →
        inv (.inl w) (fun g h => (Multiplicative.toAdd (a g)).val • Additive.ofMul (b h)) = 0) →
      a = 1)
    (w : PrimeIdeal K) (a : localChars p L (.inl w))
    (ha : ∀ b : localChars p L (.inl w), localPairing p inv hζ (.inl w) a.1 b.1 = 0) : a = 0 := by
  have e := h4 w (toCharacter a)
    (show IsLocallyConstant (fun g => Multiplicative.ofAdd (a.1 g)) from a.2.1.comp _)
    fun b hb => by
      have h := ha (ofRootHom hζ b hb)
      unfold localPairing pairCochain at h
      refine Eq.trans (congrArg (inv (.inl w)) ?_) h
      funext (g : decomposition L (.inl w)) (h' : decomposition L (.inl w))
      change (a.1 g).val • Additive.ofMul (b h') = (a.1 g).val • (rootLog hζ).symm
        (rootLog hζ (Additive.ofMul (b h')))
      rw [AddEquiv.symm_apply_apply]
  apply Subtype.ext
  funext g
  have := DFunLike.congr_fun e g
  change Multiplicative.ofAdd (a.1 g) = Multiplicative.ofAdd 0 at this
  exact Multiplicative.ofAdd.injective this

omit [NeZero p] [IsAlgClosure K L] in
open scoped Classical in
theorem localChars_card (w : PrimeIdeal K)
    (hc : Nat.card {χ : decomposition L (.inl w) →* Multiplicative (ZMod p) //
      IsLocallyConstant χ} = p ^ (2 + if (p : 𝓞 K) ∈ w.asIdeal then localDegree K w else 0)) :
    Nat.card (localChars p L (.inl w)) =
      p ^ (2 + if (p : 𝓞 K) ∈ w.asIdeal then localDegree K w else 0) := by
  rw [Nat.card_congr (charEquiv w), hc]

omit [IsAlgClosure K L] in
open scoped Classical in
theorem localChars_finrank (w : PrimeIdeal K)
    (hc : Nat.card {χ : decomposition L (.inl w) →* Multiplicative (ZMod p) //
      IsLocallyConstant χ} = p ^ (2 + if (p : 𝓞 K) ∈ w.asIdeal then localDegree K w else 0)) :
    Finite (localChars p L (.inl w)) ∧ finrank (ZMod p) (localChars p L (.inl w)) =
      2 + if (p : 𝓞 K) ∈ w.asIdeal then localDegree K w else 0 := by
  have hp : p.Prime := Fact.out
  have hcard := localChars_card w hc
  have hfin : Finite (localChars p L (.inl w)) := Nat.finite_of_card_ne_zero (by
    rw [hcard]
    exact pow_ne_zero _ hp.ne_zero)
  refine ⟨hfin, ?_⟩
  have : Fintype (localChars p L (.inl w)) := Fintype.ofFinite _
  have e := Module.card_eq_pow_finrank (K := ZMod p) (V := localChars p L (.inl w))
  rw [ZMod.card, ← Nat.card_eq_fintype_card, hcard] at e
  exact (Nat.pow_right_injective hp.two_le e).symm

end Duality

end B0199.Moment.Local
