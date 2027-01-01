module

public import B0198.Cohomology.Maps
public import Mathlib.RingTheory.AlgebraTower
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

noncomputable section

namespace B0198.Twists

open B0198.Arithmetic NumberField

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
  (A : AbelianRealization F L)

theorem endAction_algebraMap (q : ℚ) :
    A.endAction (algebraMap ℚ A.Endomorphisms q) =
      algebraMap ℚ_[2] (Module.End ℚ_[2] (Space (2 * A.dimension))) (q : ℚ_[2]) := by
  have h1 : algebraMap ℚ A.Endomorphisms q * (q.den : A.Endomorphisms) =
      (q.num : A.Endomorphisms) := by
    rw [← map_natCast (algebraMap ℚ A.Endomorphisms), ← map_mul, Rat.mul_den_eq_num,
      map_intCast]
  have h2 := congrArg A.endAction h1
  rw [map_mul, map_natCast, map_intCast] at h2
  have hd : (q.den : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  set y := A.endAction (algebraMap ℚ A.Endomorphisms q)
  calc y = y * ((q.den : Module.End ℚ_[2] (Space (2 * A.dimension))) *
        algebraMap ℚ_[2] _ (q.den : ℚ_[2])⁻¹) := by
        rw [← map_natCast (algebraMap ℚ_[2] (Module.End ℚ_[2] (Space (2 * A.dimension)))),
          ← map_mul, mul_inv_cancel₀ hd, map_one, mul_one]
    _ = algebraMap ℚ_[2] _ (q : ℚ_[2]) := by
        rw [← mul_assoc, h2,
          ← map_intCast (algebraMap ℚ_[2] (Module.End ℚ_[2] (Space (2 * A.dimension)))),
          ← map_mul, Rat.cast_def, div_eq_mul_inv]

theorem endAction_smul (q : ℚ) (x : A.Endomorphisms) :
    A.endAction (q • x) = (q : ℚ_[2]) • A.endAction x := by
  rw [Algebra.smul_def, map_mul, endAction_algebraMap, Algebra.smul_def]

abbrev endSpan : Submodule ℚ_[2] (Module.End ℚ_[2] (Space (2 * A.dimension))) :=
  Submodule.span ℚ_[2] (Set.range A.endAction)

theorem endSpan_commute (hA : Equivariance A) {f : Module.End ℚ_[2] (Space (2 * A.dimension))}
    (hf : f ∈ endSpan A) (g : Gal(L/F)) (x : Space (2 * A.dimension)) :
    f (A.rep g x) = A.rep g (f x) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u, rfl⟩ := hf
    exact LinearMap.congr_fun (hA u g) x
  | zero => simp
  | add f f' _ _ h h' => simp [h, h']
  | smul c f _ h => simp [h]

theorem mem_endSpan_of_commute (hF : Faltings A) (e : Space (2 * A.dimension) →ₗ[ℚ_[2]]
    Space (2 * A.dimension)) (he : ∀ g x, e (A.rep g x) = A.rep g (e x)) : e ∈ endSpan A :=
  hF.2.1 e fun g => LinearMap.ext fun x => he g x

theorem localKummer_endSpan (hA : Equivariance A) (hK : KummerDescent A)
    {f : Module.End ℚ_[2] (Space (2 * A.dimension))} (hf : f ∈ endSpan A) (v : Place F)
    (ψ : decomposition L v →* ℤˣ) (u w : cocycles (localTwist L A.rep v ψ))
    (huw : ∀ d, w.1 d = f (u.1 d)) (hu : Submodule.Quotient.mk u ∈ A.localKummer v ψ) :
    Submodule.Quotient.mk w ∈ A.localKummer v ψ := by
  induction hf using Submodule.span_induction generalizing w with
  | mem f hf =>
    obtain ⟨e, rfl⟩ := hf
    exact hK.2.2.2 e v ψ u w huw hu
  | zero =>
    have : w = 0 := Subtype.ext (funext fun d => by simp [huw d])
    rw [this, Submodule.Quotient.mk_zero]
    exact zero_mem _
  | add f f' hf hf' h h' =>
    let w1 := cocycleMap (localTwist L A.rep v ψ) (localTwist L A.rep v ψ) f (continuous_space f)
      (twist_intertwine (fun d x => endSpan_commute A hA hf d.1 x) ψ) u
    let w2 := cocycleMap (localTwist L A.rep v ψ) (localTwist L A.rep v ψ) f'
      (continuous_space f') (twist_intertwine (fun d x => endSpan_commute A hA hf' d.1 x) ψ) u
    have : w = w1 + w2 := Subtype.ext (funext fun d => by
      rw [huw d]
      rfl)
    rw [this, Submodule.Quotient.mk_add]
    exact add_mem (h w1 fun _ => rfl) (h' w2 fun _ => rfl)
  | smul c f hf h =>
    let w1 := cocycleMap (localTwist L A.rep v ψ) (localTwist L A.rep v ψ) f (continuous_space f)
      (twist_intertwine (fun d x => endSpan_commute A hA hf d.1 x) ψ) u
    have : w = c • w1 := Subtype.ext (funext fun d => by
      rw [huw d]
      rfl)
    rw [this, Submodule.Quotient.mk_smul]
    exact Submodule.smul_mem _ c (h w1 fun _ => rfl)

theorem endSpan_eq_sum {ι : Type} [Fintype ι] (b : Module.Basis ι ℚ A.Endomorphisms)
    {f : Module.End ℚ_[2] (Space (2 * A.dimension))} (hf : f ∈ endSpan A) :
    ∃ c : ι → ℚ_[2], f = ∑ i, c i • A.endAction (b i) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨x, rfl⟩ := hf
    refine ⟨fun i => (b.repr x i : ℚ_[2]), ?_⟩
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => endAction_smul A _ _
  | zero => exact ⟨0, by simp⟩
  | add f f' _ _ h h' =>
    obtain ⟨c, rfl⟩ := h
    obtain ⟨c', rfl⟩ := h'
    exact ⟨c + c', by simp [add_smul, Finset.sum_add_distrib]⟩
  | smul r f _ h =>
    obtain ⟨c, rfl⟩ := h
    exact ⟨r • c, by simp [Finset.smul_sum, smul_smul]⟩

theorem kummer_sum (hA : Equivariance A) (hK : KummerDescent A) {ι : Type} [Fintype ι]
    (b : ι → A.Endomorphisms) (c : ι → ℚ_[2]) (a : SquareClass F) (P : A.Points a)
    (z w : cocycles (twist A.rep (quadraticCharacter L a)))
    (hz : Submodule.Quotient.mk z = A.kummer a P)
    (hw : ∀ g, w.1 g = (∑ i, c i • A.endAction (b i)) (z.1 g)) :
    (Submodule.Quotient.mk w : H1 (twist A.rep (quadraticCharacter L a))) =
      ∑ i, c i • A.kummer a (b i • P) := by
  have hc : ∀ i, ∀ g x, A.endAction (b i) (twist A.rep (quadraticCharacter L a) g x) =
      twist A.rep (quadraticCharacter L a) g (A.endAction (b i) x) := fun i =>
    twist_intertwine (fun g x => LinearMap.congr_fun (hA (b i) g) x) _
  let wi := fun i => cocycleMap _ _ (A.endAction (b i)) (continuous_space _) (hc i) z
  have hwi : ∀ i, (Submodule.Quotient.mk (wi i) : H1 (twist A.rep (quadraticCharacter L a))) =
      A.kummer a (b i • P) := fun i => hK.2.2.1 a (b i) P z (wi i) hz fun _ => rfl
  have : w = ∑ i, c i • wi i := Subtype.ext (funext fun g => by
    rw [hw g, Submodule.coe_sum, Finset.sum_apply, LinearMap.sum_apply]
    rfl)
  rw [this, ← Submodule.mkQ_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, Submodule.mkQ_apply, hwi]

theorem coefficients_eq_zero (hK : KummerDescent A) {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : Module.Basis ι ℚ A.Endomorphisms) (a : SquareClass F) (P : κ → A.Points a)
    (hP : LinearIndependent A.Endomorphisms P) (c : κ → ι → ℚ_[2])
    (h : ∑ j, ∑ i, c j i • A.kummer a (b i • P j) = 0) : ∀ j i, c j i = 0 := by
  have hQ : LinearIndependent ℚ fun p : ι × κ => b p.1 • P p.2 :=
    linearIndependent_smul b.linearIndependent hP
  let e := Fintype.equivFin (ι × κ)
  have hQ' := hK.2.1 a _ _ (hQ.comp e.symm e.symm.injective)
  have hl : LinearIndependent ℚ_[2] fun p : ι × κ => A.kummer a (b p.1 • P p.2) := by
    have := hQ'.comp e e.injective
    simpa [Function.comp_def] using this
  intro j i
  have := Fintype.linearIndependent_iff.mp hl (fun p => c p.2 p.1) (by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    exact h)
  exact this (i, j)

theorem endSpan_eq_zero (hA : Equivariance A) (hK : KummerDescent A)
    [FiniteDimensional ℚ A.Endomorphisms] {κ : Type} [Fintype κ] (a : SquareClass F)
    (P : κ → A.Points a) (hP : LinearIndependent A.Endomorphisms P)
    (z w : κ → cocycles (twist A.rep (quadraticCharacter L a)))
    (hz : ∀ j, Submodule.Quotient.mk (z j) = A.kummer a (P j))
    (f : κ → Module.End ℚ_[2] (Space (2 * A.dimension))) (hf : ∀ j, f j ∈ endSpan A)
    (hw : ∀ j g, (w j).1 g = f j ((z j).1 g))
    (h0 : ∑ j, (Submodule.Quotient.mk (w j) : H1 (twist A.rep (quadraticCharacter L a))) = 0) :
    ∀ j, f j = 0 := by
  let b := Module.finBasis ℚ A.Endomorphisms
  choose c hc using fun j => endSpan_eq_sum A b (hf j)
  have hk : ∀ j, (Submodule.Quotient.mk (w j) : H1 (twist A.rep (quadraticCharacter L a))) =
      ∑ i, c j i • A.kummer a (b i • P j) := fun j =>
    kummer_sum A hA hK b (c j) a (P j) (z j) (w j) (hz j) fun g => by rw [hw, hc j]
  have h1 := coefficients_eq_zero A hK b a P hP c (by simpa only [hk] using h0)
  intro j
  rw [hc j]
  simp [h1 j]

theorem isGenerating_of_point (hA : Equivariance A) (hF : Faltings A) (hK : KummerDescent A)
    [FiniteDimensional ℚ A.Endomorphisms] (a : SquareClass F) (P : A.Points a) (hP : P ≠ 0) :
    IsGenerating L A.rep A.badPrimes A.localKummer a := by
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (A.kummer a P)
  refine ⟨z, hz ▸ hK.1 a P, fun e he _ he0 hx => he0 ?_⟩
  obtain ⟨x, hx⟩ := hx
  have hc : ∀ g y, e (twist A.rep (quadraticCharacter L a) g y) =
      twist A.rep (quadraticCharacter L a) g (e y) := twist_intertwine he _
  let w := cocycleMap _ _ e (continuous_space e) hc z
  have hw0 : (Submodule.Quotient.mk w : H1 (twist A.rep (quadraticCharacter L a))) = 0 :=
    (mk_eq_zero_iff _ w).mpr ⟨x, hx⟩
  exact endSpan_eq_zero A hA hK a (fun _ : Unit => P) (linearIndependent_unique_iff.mpr hP)
    (fun _ => z) (fun _ => w) (fun _ => hz) (fun _ => e)
    (fun _ => mem_endSpan_of_commute A hF e he) (fun _ _ => rfl) (by simpa using hw0) ()

theorem finrank_points_le (hK : KummerDescent A) (hM : MordellWeil A) (a : SquareClass F)
    [FiniteDimensional ℚ_[2] (selmer L A.rep A.badPrimes A.localKummer a)] :
    Module.finrank ℚ (A.Points a) ≤ A.selmerCorank a := by
  have := hM a
  let B := Module.finBasis ℚ (A.Points a)
  let v : Fin (Module.finrank ℚ (A.Points a)) →
      selmer L A.rep A.badPrimes A.localKummer a := fun t => ⟨A.kummer a (B t), hK.1 a (B t)⟩
  have hv : LinearIndependent ℚ_[2] v :=
    LinearIndependent.of_comp (selmer L A.rep A.badPrimes A.localKummer a).subtype
      (hK.2.1 a _ B B.linearIndependent)
  simpa [AbelianRealization.selmerCorank, selmerRank] using hv.fintype_card_le_finrank

end B0198.Twists
