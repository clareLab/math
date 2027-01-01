module

public import B0199.Moment.Local.LocalFormula
import Mathlib.Topology.Algebra.Group.Quotient

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment

variable {p : ℕ} [Fact p.Prime] {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
  [IsAlgClosure K L] {q : PrimeIdeal K} {ζ : Lˣ}

theorem tame_boundary (hR : Algebra.RelationErrorTame) (hp2 : p ≠ 2)
    (hζ : IsPrimitiveRoot ζ p) (hq : (p : 𝓞 K) ∉ q.asIdeal)
    (hN : Ideal.absNorm q.asIdeal ≡ 1 [MOD p]) (τ φ : Gal(L/K))
    (hτ : IsNormalisedTame p K L ζ q τ) (hφD : φ ∈ decomposition L (.inl q))
    (hφ : IsFrobenius L q (primeAbove L q) φ)
    (ω : decomposition L (.inl q) → decomposition L (.inl q) → ZMod p)
    (hlc : IsLocallyConstant (Function.uncurry ω))
    (hcoc : ∀ g h k, ω g h + ω (g * h) k = ω h k + ω g (h * k))
    (hinf : ∀ g h k k' : decomposition L (.inl q), k.1 ∈ tameKernel p K L q →
      k'.1 ∈ tameKernel p K L q → ω (g * k) (h * k') = ω g h)
    (h0 : relationError (⟨φ, hφD⟩ : decomposition L (.inl q))
      ⟨τ, Ideal.inertia_le_stabilizer _ hτ.1⟩ (Ideal.absNorm q.asIdeal) ω = 0) :
    ∃ f : decomposition L (.inl q) → ZMod p, IsLocallyConstant f ∧
      ∀ g h, ω g h = f g + f h - f (g * h) := by
  classical
  set π := QuotientGroup.mk' (tameSubgroup p K L q)
  have hτD : τ ∈ decomposition L (.inl q) := Ideal.inertia_le_stabilizer _ hτ.1
  set τD : decomposition L (.inl q) := ⟨τ, hτD⟩
  set φD : decomposition L (.inl q) := ⟨φ, hφD⟩
  set N := Ideal.absNorm q.asIdeal with hNdef
  have hN1 : (N : ZMod p) = 1 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact hN
  have hrel : π φD * π τD = π τD ^ N * π φD := tame_relation hq τD φD hτ.1 hφ
  have hcoord := tame_coordinates hq hζ τD φD hτ hφ
  have hω'inv : ∀ g h k k', k ∈ tameSubgroup p K L q → k' ∈ tameSubgroup p K L q →
      ω (g * k) (h * k') = ω g h := fun g h k k' hk hk' =>
    hinf g h k k' ((mem_tameSubgroup p K L q k).mp hk) ((mem_tameSubgroup p K L q k').mp hk')
  let cb := descendTwo (tameSubgroup p K L q) ω
  have hcb : CentralCocycle cb := descendTwo_centralCocycle hω'inv hlc hcoc
  have hcbmk : ∀ g h, cb (π g) (π h) = ω g h := descendTwo_mk hω'inv
  obtain ⟨-, -, -, hiff⟩ := (hR p hp2).1 _ (π φD) (π τD) N hN1 hrel hcoord
  have he : relationError (π φD) (π τD) N cb = 0 := by
    rw [relationError_comp π]
    refine Eq.trans ?_ h0
    congr 1
    funext g h
    exact hcbmk g h
  obtain ⟨b, hblc, hb⟩ := (hiff cb hcb).mpr he
  refine ⟨fun g => b (π g), hblc.comp_continuous QuotientGroup.continuous_mk, fun g h => ?_⟩
  show ω g h = b (π g) + b (π h) - b (π (g * h))
  rw [← hcbmk g h, map_mul]
  exact (hb (π g) (π h)).symm

end B0199.Moment.Local
