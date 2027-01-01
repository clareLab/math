module

public import B0204.Components
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.LinearAlgebra.Projection

@[expose] public section

noncomputable section

namespace B0204

open B0198.Arithmetic B0198.Twists NumberField

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
  (A : AbelianRealization F L)

theorem endAction_mem (u : A.Endomorphisms) : A.endAction u ∈ endSpan A :=
  Submodule.subset_span ⟨u, rfl⟩

theorem one_mem_endSpan : (1 : Module.End ℚ_[2] (Space (2 * A.dimension))) ∈ endSpan A := by
  rw [← map_one A.endAction]
  exact endAction_mem A 1

theorem mul_mem_endSpan {f f' : Module.End ℚ_[2] (Space (2 * A.dimension))}
    (hf : f ∈ endSpan A) (hf' : f' ∈ endSpan A) : f * f' ∈ endSpan A := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u, rfl⟩ := hf
    induction hf' using Submodule.span_induction with
    | mem f' hf' =>
      obtain ⟨v, rfl⟩ := hf'
      rw [← map_mul]
      exact endAction_mem A _
    | zero =>
      rw [mul_zero]
      exact zero_mem _
    | add x y _ _ hx hy =>
      rw [mul_add]
      exact add_mem hx hy
    | smul c x _ hx =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c hx
  | zero =>
    rw [zero_mul]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [add_mul]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c hx

theorem mul_comm_endSpan (hc : ∀ x y : A.Endomorphisms, x * y = y * x)
    {f f' : Module.End ℚ_[2] (Space (2 * A.dimension))}
    (hf : f ∈ endSpan A) (hf' : f' ∈ endSpan A) : f * f' = f' * f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u, rfl⟩ := hf
    induction hf' using Submodule.span_induction with
    | mem f' hf' =>
      obtain ⟨v, rfl⟩ := hf'
      rw [← map_mul, ← map_mul, hc]
    | zero => rw [mul_zero, zero_mul]
    | add x y _ _ hx hy => rw [mul_add, add_mul, hx, hy]
    | smul c x _ hx => rw [mul_smul_comm, smul_mul_assoc, hx]
  | zero => rw [mul_zero, zero_mul]
  | add x y _ _ hx hy => rw [mul_add, add_mul, hx, hy]
  | smul c x _ hx => rw [mul_smul_comm, smul_mul_assoc, hx]

def endAlgebra : Subalgebra ℚ_[2] (Module.End ℚ_[2] (Space (2 * A.dimension))) where
  carrier := endSpan A
  mul_mem' := mul_mem_endSpan A
  one_mem' := one_mem_endSpan A
  add_mem' := add_mem
  zero_mem' := zero_mem _
  algebraMap_mem' q := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ q (one_mem_endSpan A)

theorem eq_zero_of_mul_self (hA : Equivariance A) (hF : Faltings A)
    (hc : ∀ x y : A.Endomorphisms, x * y = y * x)
    {n : Module.End ℚ_[2] (Space (2 * A.dimension))} (hn : n ∈ endSpan A) (h2 : n * n = 0) :
    n = 0 := by
  let K := LinearMap.ker n
  have hK : ∀ g, ∀ x ∈ K, A.rep g x ∈ K := fun g x hx => by
    rw [LinearMap.mem_ker, endSpan_commute A hA hn, LinearMap.mem_ker.mp hx, map_zero]
  obtain ⟨W, hKW, hW⟩ := hF.1 K hK
  let p : Module.End ℚ_[2] (Space (2 * A.dimension)) :=
    W.subtype ∘ₗ W.projectionOnto K hKW.symm
  have hp : ∀ w ∈ W, ∀ k ∈ K, p (w + k) = w := fun w hw k hk => by
    simp only [p, LinearMap.comp_apply, map_add]
    rw [show w = ((⟨w, hw⟩ : W) : Space (2 * A.dimension)) from rfl,
      Submodule.projectionOnto_apply_left,
      show k = ((⟨k, hk⟩ : K) : Space (2 * A.dimension)) from rfl,
      Submodule.projectionOnto_apply_right, map_zero, add_zero, Submodule.subtype_apply]
  have hdec : ∀ x, ∃ w ∈ W, ∃ k ∈ K, w + k = x := fun x => by
    have hx : x ∈ W ⊔ K := by
      rw [hKW.symm.sup_eq_top]
      exact Submodule.mem_top
    exact Submodule.mem_sup.mp hx
  have hpc : ∀ g x, p (A.rep g x) = A.rep g (p x) := fun g x => by
    obtain ⟨w, hw, k, hk, rfl⟩ := hdec x
    rw [map_add, hp _ (hW g w hw) _ (hK g k hk), hp w hw k hk]
  have hpR := mem_endSpan_of_commute A hF p hpc
  have hnp := mul_comm_endSpan A hc hn hpR
  refine LinearMap.ext fun x => ?_
  obtain ⟨w, hw, k, hk, rfl⟩ := hdec x
  have hnx : n (w + k) = p (n (w + k)) := by
    rw [← mul_apply_eq_comp, ← hnp, mul_apply_eq_comp, hp w hw k hk, map_add,
      LinearMap.mem_ker.mp hk, add_zero]
  have h1 : n (w + k) ∈ W := by
    rw [hnx]
    exact (W.projectionOnto K hKW.symm (n (w + k))).2
  have h2' : n (w + k) ∈ K := by
    rw [LinearMap.mem_ker, ← mul_apply_eq_comp, h2, LinearMap.zero_apply]
  exact Submodule.disjoint_def.mp hKW.1 _ h2' h1

set_option maxHeartbeats 1600000 in
theorem exists_decomposition (hA : Equivariance A) (hF : Faltings A)
    (hc : ∀ x y : A.Endomorphisms, x * y = y * x) :
    ∃ (J : Type) (_ : Fintype J) (e : J → Module.End ℚ_[2] (Space (2 * A.dimension))),
      (∀ j, e j ∈ endSpan A) ∧ (∀ j, e j * e j = e j) ∧ (∀ j k, j ≠ k → e j * e k = 0) ∧
      ∑ j, e j = 1 ∧
      ∀ j, ∀ f ∈ endSpan A, e j * f ≠ 0 → ∃ g ∈ endSpan A, g * f * e j = e j := by
  let S := endAlgebra A
  classical
  let _ : CommRing S :=
    { (inferInstance : Ring S) with
      mul_comm := fun x y => Subtype.ext (mul_comm_endSpan A hc x.2 y.2) }
  have : Module.Finite ℚ_[2] S :=
    Module.Finite.of_injective S.val.toLinearMap fun x y h => Subtype.ext h
  have : IsArtinianRing S := IsArtinianRing.of_finite ℚ_[2] S
  have : IsReduced S := (isReduced_iff_pow_one_lt 2 one_lt_two).mpr fun x hx =>
    Subtype.ext (eq_zero_of_mul_self A hA hF hc x.2 (by
      have := congrArg Subtype.val hx
      rwa [pow_two] at this))
  let φ := IsArtinianRing.equivPi S
  have : Fintype (MaximalSpectrum S) := Fintype.ofFinite _
  let e : MaximalSpectrum S → S := fun I => φ.symm (Pi.single I 1)
  have he : ∀ I, φ (e I) = Pi.single I 1 := fun I => φ.apply_symm_apply _
  have hmul : ∀ I, e I * e I = e I := fun I => φ.injective (by
    rw [map_mul, he]
    funext k
    by_cases hk : k = I
    · subst hk
      simp
    · simp [hk])
  have horth' : ∀ I I', I ≠ I' → e I * e I' = 0 := fun I I' hII => φ.injective (by
    rw [map_mul, he, he, map_zero]
    funext k
    by_cases hk : k = I
    · subst hk
      simp [Ne.symm hII]
    · simp [hk])
  have hsum' : ∑ I, e I = 1 := φ.injective (by
    rw [map_sum, map_one]
    simp only [he]
    exact Finset.univ_sum_single (1 : ∀ I : MaximalSpectrum S, S ⧸ I.asIdeal))
  refine ⟨MaximalSpectrum S, inferInstance, fun I => (e I : Module.End ℚ_[2] _),
    fun I => show ((e I : S) : Module.End ℚ_[2] _) ∈ endSpan A from (e I).2,
    fun I => congrArg Subtype.val (hmul I),
    fun I I' hII => congrArg Subtype.val (horth' I I' hII), ?_, fun I f hf hfe => ?_⟩
  · have := congrArg S.val hsum'
    rwa [map_sum, map_one] at this
  · obtain ⟨x, rfl⟩ : ∃ x : S, (x : Module.End ℚ_[2] _) = f := ⟨⟨f, hf⟩, rfl⟩
    have ha : φ x I ≠ 0 := by
      intro h0
      apply hfe
      have : e I * x = 0 := by
        apply φ.injective
        rw [map_mul, he, map_zero]
        funext k
        by_cases hk : k = I
        · subst hk
          simp [h0]
        · simp [hk]
      exact congrArg Subtype.val this
    obtain ⟨b, hb⟩ := Ideal.Quotient.exists_inv (hI := I.isMaximal) ha
    let g : S := φ.symm (Pi.single I b)
    have hg : g * x * e I = e I := by
      apply φ.injective
      rw [map_mul, map_mul, he, φ.apply_symm_apply]
      funext k
      by_cases hk : k = I
      · subst hk
        simp [mul_comm b, hb]
      · simp [hk]
    exact ⟨g, g.2, congrArg Subtype.val hg⟩

end B0204
