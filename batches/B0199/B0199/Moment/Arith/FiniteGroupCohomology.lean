module

public import B0199.Moment.Arith.KummerCocycles
public import B0199.Moment.Arith.LocalCocycles

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField
open scoped Classical

theorem nsmul_eq_mod_of_nsmul {A : Type} [AddCommGroup A] {p : ℕ} (hp : ∀ a : A, p • a = 0)
    (a : A) (n : ℕ) : n • a = (n % p) • a := by
  conv_lhs => rw [← Nat.mod_add_div n p]
  rw [add_nsmul, mul_nsmul, hp, nsmul_zero, add_zero]

theorem exists_coboundary_of_coprime (X : DiscreteModule) [Finite X.G] {p : ℕ} [Fact p.Prime]
    (hp : ∀ a : X.A, p • a = 0) (hm : ¬ p ∣ Nat.card X.G) (ω : X.Two) (hω : X.d₂ ω = 0) :
    ∃ b : X.One, X.d₁ b = ω := by
  classical
  let : Fintype X.G := Fintype.ofFinite _
  set m := Nat.card X.G with hmdef
  have hmf : Fintype.card X.G = m := (Nat.card_eq_fintype_card).symm
  let β : X.One := fun g => ∑ k, ω g k
  have hcoc : ∀ g h k : X.G, g • ω h k - ω (g * h) k + ω g (h * k) - ω g h = 0 := fun g h k =>
    congrFun (congrFun (congrFun hω g) h) k
  have hsum : ∀ g h : X.G, m • ω g h = β g + g • β h - β (g * h) := by
    intro g h
    have e := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => hcoc g h k
    simp only [Finset.sum_const_zero, Finset.sum_sub_distrib, Finset.sum_add_distrib] at e
    have e1 : ∑ k, ω g (h * k) = β g :=
      Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun k => rfl
    have e2 : ∑ k, g • ω h k = g • β h := (Finset.smul_sum ..).symm
    have e3 : ∑ _k : X.G, ω g h = m • ω g h := by
      rw [Finset.sum_const, Finset.card_univ, hmf]
    rw [e1, e2, e3] at e
    have e4 : ∑ k, ω (g * h) k = β (g * h) := rfl
    rw [e4, sub_eq_zero] at e
    rw [← e]
    abel
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hcop : (m : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hm
  set m' := ((m : ZMod p)⁻¹).val with hm'
  have hmm : (m' * m) % p = 1 % p := by
    rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, hm', ZMod.natCast_zmod_val,
      inv_mul_cancel₀ hcop, Nat.cast_one]
  have hone : ∀ a : X.A, (m' * m) • a = a := by
    intro a
    rw [nsmul_eq_mod_of_nsmul hp, hmm, ← nsmul_eq_mod_of_nsmul hp, one_nsmul]
  refine ⟨fun g => m' • β g, ?_⟩
  funext g h
  show m' • β g + g • (m' • β h) - m' • β (g * h) = ω g h
  rw [smul_comm, ← nsmul_add, ← nsmul_sub, ← hsum, ← mul_nsmul', hone]

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]

omit [NumberField F] in
theorem card_infiniteDecomposition_le (j : L →+* ℂ) :
    Nat.card (infiniteDecomposition (F := F) L j) ≤ 2 := by
  let t : infiniteDecomposition (F := F) L j → Bool := fun g =>
    decide (j.comp (g.1 : L →+* L) = j)
  have key : ∀ g : infiniteDecomposition (F := F) L j, j.comp (g.1 : L →+* L) = j ∨
      ComplexEmbedding.conjugate (j.comp (g.1 : L →+* L)) = j := by
    intro g
    have hg : ∀ x, ‖j (g.1 x)‖ = ‖j x‖ := g.2
    refine InfinitePlace.mk_eq_iff.mp (InfinitePlace.ext _ _ fun x => ?_)
    rw [InfinitePlace.apply, InfinitePlace.apply]
    exact hg x
  have happ : ∀ g : infiniteDecomposition (F := F) L j, ∀ x,
      (j.comp (g.1 : L →+* L)) x = j (g.1 x) := fun _ _ => rfl
  have hinj : Function.Injective t := by
    intro g₁ g₂ h
    have h' : (j.comp (g₁.1 : L →+* L) = j ↔ j.comp (g₂.1 : L →+* L) = j) :=
      decide_eq_decide.mp h
    apply Subtype.ext
    apply AlgEquiv.ext
    intro x
    apply j.injective
    rcases key g₁ with h1 | h1
    · rw [← happ, ← happ, h1, h'.mp h1]
    · rcases key g₂ with h2 | h2
      · rw [← happ, ← happ, h2, h'.mpr h2]
      · have e : starRingEnd ℂ (j (g₁.1 x)) = starRingEnd ℂ (j (g₂.1 x)) :=
          congrArg (fun φ : L →+* ℂ => φ x) (h1.trans h2.symm)
        exact (starRingEnd ℂ).injective e
  have h := Nat.card_le_card_of_injective t hinj
  simpa using h

theorem card_decomposition_inr_le [IsAlgClosure F L] (w : InfinitePlace F) :
    Nat.card (decomposition L (.inr w)) ≤ 2 := by
  obtain ⟨j, hj⟩ := exists_embeddingAbove (L := L) w
  have e : decomposition L (.inr w) = infiniteDecomposition L j := by
    show (embeddingAbove L w).elim ⊤ (infiniteDecomposition L) = _
    rw [hj]
    rfl
  rw [e]
  exact card_infiniteDecomposition_le j

theorem inv_inr_eq_zero [IsAlgClosure F L] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (w : InfinitePlace F)
    (inv : ((muModule p F L).restrict (decomposition L (.inr w))).Two →+ ZMod p)
    (hinv : ∀ b : ((muModule p F L).restrict (decomposition L (.inr w))).One,
      IsLocallyConstant b → inv (((muModule p F L).restrict (decomposition L (.inr w))).d₁ b) = 0)
    (ω : (muModule p F L).Two) (hω : (muModule p F L).d₂ ω = 0) :
    inv (fun g h => ω g.1 h.1) = 0 := by
  have hfin : Finite (decomposition L (.inr w)) := finite_decomposition_inr (L := L) w
  have hcard := card_decomposition_inr_le (L := L) w
  have hpos : 0 < Nat.card (decomposition L (.inr w)) := Nat.card_pos
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hndvd : ¬ p ∣ Nat.card (decomposition L (.inr w)) := fun h =>
    absurd (Nat.le_of_dvd hpos h) (by omega)
  have : Finite ((muModule p F L).restrict (decomposition L (.inr w))).G := hfin
  obtain ⟨b, hb⟩ := exists_coboundary_of_coprime
    ((muModule p F L).restrict (decomposition L (.inr w))) (p := p)
    (fun a => nsmul_rootsOfUnity_eq_zero p a) hndvd (fun g h => ω g.1 h.1) (by
      funext g h k
      exact congrFun (congrFun (congrFun hω g.1) h.1) k.1)
  rw [← hb]
  have : DiscreteTopology (decomposition L (.inr w)) := inferInstance
  exact hinv b (@IsLocallyConstant.of_discrete _ _ _ this b)

end B0199.Moment.Arith
