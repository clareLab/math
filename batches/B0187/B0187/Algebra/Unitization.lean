module

public import B0187.Algebra.Growth
public import Mathlib.Algebra.Algebra.Unitization
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

namespace B0187

noncomputable section

open Statements Module Submodule

variable {k A : Type*} [Field k] [NonUnitalRing A] [Module k A]
  [IsScalarTower k A A] [SMulCommClass k A A]

theorem hasCountableDimension_unitization (h : HasCountableDimension k A) :
    HasCountableDimension k (Unitization k A) := by
  obtain ⟨s, hs⟩ := h
  let f := Unitization.inrHom k k A
  let b : ℕ → Unitization k A := fun i =>
    Nat.casesOn (motive := fun _ => Unitization k A) i 1 (fun j => f (s j))
  refine ⟨b, top_unique fun x _ => ?_⟩
  have h1 : (1 : Unitization k A) ∈ span k (Set.range b) := subset_span ⟨0, rfl⟩
  have hf : (span k (Set.range s)).map f ≤ span k (Set.range b) := by
    rw [Submodule.map_span]
    refine span_mono ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i + 1, rfl⟩
  rw [hs] at hf
  rw [← Unitization.inl_fst_add_inr_snd_eq x]
  refine add_mem ?_ (hf (mem_map.mpr ⟨x.snd, Submodule.mem_top, rfl⟩))
  change algebraMap k (Unitization k A) x.fst ∈ _
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ h1

theorem wordSpan_fg {W : Submodule k A} (h : W.FG) (n : ℕ) : (wordSpan W n).FG := by
  induction n with
  | zero => exact fg_bot
  | succ n ih =>
    have hp := h.map₂ (LinearMap.mul k A) ih
    rw [map₂_eq_span_image2] at hp
    exact h.sup hp

omit [IsScalarTower k A A] [SMulCommClass k A A] in
theorem wordSpan_le_succ (W : Submodule k A) (n : ℕ) : wordSpan W n ≤ wordSpan W (n + 1) := by
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    conv_lhs => rw [wordSpan]
    conv_rhs => rw [wordSpan]
    exact sup_le_sup_left (span_mono (Set.image2_subset le_rfl ih)) _

theorem snd_mem_wordSpan (U : Submodule k (Unitization k A)) (n : ℕ)
    (x : Unitization k A) (hx : x ∈ U ^ n) :
    x.snd ∈ wordSpan (U.map (Unitization.sndHom k k A)) n := by
  let W := U.map (Unitization.sndHom k k A)
  induction n generalizing x with
  | zero =>
    rw [pow_zero, one_eq_span, mem_span_singleton] at hx
    obtain ⟨a, rfl⟩ := hx
    simp [wordSpan]
  | succ n ih =>
    rw [pow_succ'] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      have h₁ : a.snd ∈ W := mem_map.mpr ⟨a, ha, rfl⟩
      have h₂ := ih b hb
      rw [Unitization.snd_mul]
      refine add_mem (add_mem (smul_mem _ _ (wordSpan_le_succ W n h₂)) ?_) ?_
      · exact mem_sup_left (smul_mem W _ h₁)
      · exact mem_sup_right (subset_span ⟨_, h₁, _, h₂, rfl⟩)
    · intro a b ha hb
      rw [Unitization.snd_add]
      exact add_mem ha hb

theorem finrank_unitization_pow_le {U : Submodule k (Unitization k A)} (hU : U.FG) (n : ℕ) :
    finrank k ↥(U ^ n) ≤ 1 + finrank k ↥(wordSpan (U.map (Unitization.sndHom k k A)) n) := by
  let W := wordSpan (U.map (Unitization.sndHom k k A)) n
  let : Module.Finite k W := Module.Finite.iff_fg.mpr (wordSpan_fg (hU.map _) n)
  let f : ↥(U ^ n) →ₗ[k] k × W :=
    ((Unitization.fstHom k A).toLinearMap.comp (U ^ n).subtype).prod
      (((Unitization.sndHom k k A).comp (U ^ n).subtype).codRestrict W
        fun x => snd_mem_wordSpan U n _ x.property)
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply Unitization.ext
    · exact (congrArg Prod.fst he : (f x).1 = (f y).1)
    · exact congrArg (fun p => p.2.val) he
  simpa [Module.finrank_prod, W] using LinearMap.finrank_le_finrank_of_injective hf

theorem growth_unitization (h : HasLocallySubexponentialGrowthNonUnital k A) :
    HasLocallySubexponentialGrowth k (Unitization k A) := by
  intro U hu ε hε
  have hu' : (1 ⊔ U).FG := (fg_of_isUnit isUnit_one).sup hu
  obtain ⟨C, hC⟩ := h _ (hu'.map (Unitization.sndHom k k A)) ε hε
  refine ⟨1 + C, fun n => ?_⟩
  refine (Nat.cast_le.mpr (finrank_unitization_pow_le hu' n)).trans ?_
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  exact add_le_add (Real.one_le_exp (by positivity)) (hC n)

end

end B0187
