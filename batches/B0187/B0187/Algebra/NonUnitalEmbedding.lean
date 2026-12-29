module

public import B0187.Statements.Main
public import B0187.Envelope.AlgebraEnvelope
public import B0187.Rank.Unitization
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

namespace B0187

open Statements

open Submodule

variable {k A : Type*} [Field k] [NonUnitalRing A] [Module k A]
  [IsScalarTower k A A] [SMulCommClass k A A]

theorem isLinearSoficNonUnital_of_unitization (h : IsLinearSoficAlgebra k (Unitization k A)) :
    IsLinearSoficNonUnital k A := by
  let f := Unitization.inrNonUnitalAlgHom k A
  have hf : Function.Injective f := Unitization.inr_injective
  obtain ⟨ω, n, θ, hn, ha, hm, hs, _, hz⟩ := h
  refine ⟨ω, n, fun a => θ (f a), hn, fun a b => ?_, fun a b => ?_, fun c a => ?_,
    fun a h₀ => hz (f a) fun e => h₀ (hf (e.trans (map_zero f).symm))⟩
  · simpa only [map_add] using ha (f a) (f b)
  · simpa only [map_mul] using hm (f a) (f b)
  · simpa only [map_smul] using hs c (f a)

theorem growth_of_unitization (h : HasLocallySubexponentialGrowth k (Unitization k A)) :
    HasLocallySubexponentialGrowthNonUnital k A := by
  intro W hW ε hε
  let f := Unitization.inrHom k k A
  let U := 1 ⊔ W.map f
  have hU : U.FG := (fg_of_isUnit isUnit_one).sup (hW.map f)
  have h1 : 1 ≤ U := le_sup_left
  have hle (n : ℕ) : (wordSpan W n).map f ≤ U ^ n := by
    induction n with
    | zero => simp [wordSpan]
    | succ n ih =>
      rw [wordSpan, Submodule.map_sup, Submodule.map_span]
      refine sup_le ?_ (Submodule.span_le.mpr ?_)
      · exact le_trans (show W.map f ≤ U from le_sup_right)
          (by simpa using pow_le_pow_right' h1 (show 1 ≤ n + 1 by omega))
      · rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
        rw [pow_succ']
        have hxy : f (x * y) = f x * f y := Unitization.inr_mul k x y
        rw [hxy]
        exact mul_mem_mul (mem_sup_right (mem_map.mpr ⟨x, hx, rfl⟩))
          (ih (mem_map.mpr ⟨y, hy, rfl⟩))
  obtain ⟨C, hC⟩ := h (W.map f) (hW.map f) ε hε
  refine ⟨C, fun n => ?_⟩
  let : Module.Finite k ↥(U ^ n) := Module.Finite.iff_fg.mpr (hU.pow n)
  rw [(Submodule.equivMapOfInjective f Unitization.inr_injective (wordSpan W n)).finrank_eq]
  exact (Nat.cast_le.mpr (Submodule.finrank_mono (hle n))).trans (hC n)

theorem nonUnitalEmbedding : NonUnitalAlgebras := by
  intro k _ A _ _ _ _ hdim
  obtain ⟨D, rD, aD, f, hf, hinf, hg, hgen, _, _, _, _, _, _, hs, hgrowth⟩ :=
    algebraEnvelope k (Unitization k A) (hasCountableDimension_unitization hdim)
  refine ⟨D, rD, aD, f.toNonUnitalAlgHom.comp (Unitization.inrNonUnitalAlgHom k A),
    hf.comp Unitization.inr_injective, hinf inferInstance, hg,
    hs.trans ⟨isLinearSoficNonUnital_of_unitization, isLinearSoficAlgebra_unitization⟩,
    ?_, hgrowth.trans ⟨growth_of_unitization, growth_unitization⟩⟩
  intro hk
  obtain ⟨s, hs⟩ := hdim
  have ha : Countable A := Function.Surjective.countable
    (show Function.Surjective (Finsupp.linearCombination k s) from
      LinearMap.range_eq_top.mp (by rw [Finsupp.range_linearCombination, hs]))
  exact hgen (Unitization.equiv (R := k) (A := A)).injective.countable

end B0187
