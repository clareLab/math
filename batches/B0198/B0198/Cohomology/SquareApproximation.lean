module

public import B0198.Cohomology.Defs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

public section

namespace B0198.Cohomology

open NumberField IsDedekindDomain Filter Set
open scoped Topology Valued

variable {K : Type} [Field K] [NumberField K]

theorem square_neighborhood {L : Type} [NontriviallyNormedField L] [CompleteSpace L]
    (h : (2 : L) ≠ 0) (a : Lˣ) :
    {x : L | x ≠ 0 ∧ ∃ t : L, x = a.val * t ^ 2} ∈ 𝓝 a.val := by
  have inv := (hasStrictDerivAt_pow 2 (1 : L)).eventually_right_inverse (by simpa using h)
  have he : ∀ᶠ x : L in 𝓝 ((1 : L) ^ 2), ∃ y : L, y ^ 2 = x :=
    inv.mono fun _ hx => ⟨_, hx⟩
  rw [one_pow] at he
  have ht : Tendsto (fun x : L => a.val⁻¹ * x) (𝓝 a.val) (𝓝 1) := by
    simpa using (tendsto_id (x := 𝓝 a.val)).const_mul a.val⁻¹
  filter_upwards [isOpen_ne.mem_nhds a.ne_zero, ht.eventually he] with x hx hx'
  obtain ⟨y, hy⟩ := hx'
  exact ⟨hx, y, by rw [hy, mul_inv_cancel_left₀ a.ne_zero]⟩

theorem finite_square_open (p : HeightOneSpectrum (𝓞 K)) (a : (p.adicCompletion K)ˣ) :
    ∃ U : Set (WithAbs (FinitePlace.mk p).val), IsOpen U ∧ U.Nonempty ∧
      ∀ x : K, (WithAbs.equiv _).symm x ∈ U →
        x ≠ 0 ∧ ∃ t : p.adicCompletion K, algebraMap K (p.adicCompletion K) x = a.val * t ^ 2 := by
  let i := algebraMap K (p.adicCompletion K)
  let f := i.comp (WithAbs.equiv (FinitePlace.mk p).val).toRingHom
  have hc : Continuous f := by
    apply Isometry.continuous
    exact AddMonoidHomClass.isometry_of_norm f fun _ => rfl
  let B := {x : p.adicCompletion K | x ≠ 0 ∧ ∃ t, x = a.val * t ^ 2}
  have hb : B ∈ 𝓝 a.val := square_neighborhood
    (by simpa only [map_ofNat] using (map_ne_zero i).mpr (two_ne_zero : (2 : K) ≠ 0)) a
  obtain ⟨x, hx⟩ := (p.denseRange_algebraMap K).mem_nhds (interior_mem_nhds.mpr hb)
  refine ⟨f ⁻¹' interior B, isOpen_interior.preimage hc, ⟨(WithAbs.equiv _).symm x, ?_⟩, ?_⟩
  · simpa [f, i] using hx
  intro y hy
  have e : i y ∈ B := interior_subset (show i y ∈ interior B by simpa [f] using hy)
  exact ⟨(map_ne_zero i).mp e.1, e.2⟩

theorem simultaneousSquareclasses : Statements.SimultaneousSquareclasses := by
  intro K _ _ S hs a
  by_cases hn : S.Nonempty
  · let := hs.fintype
    let v (p : S) := (FinitePlace.mk p.val).val
    have hd : DenseRange (algebraMap K ((p : S) → WithAbs (v p))) := by
      apply AbsoluteValue.denseRange_algebraMap_pi
      · intro p
        obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot p.val.ne_bot
        exact ⟨algebraMap (𝓞 K) K x, by simpa using hx0,
          ((FinitePlace.norm_lt_one_iff_mem K p.val x).mpr hx).ne⟩
      · intro p q hpq h
        apply hpq
        apply Subtype.ext
        apply HeightOneSpectrum.ext
        ext x
        rw [← FinitePlace.norm_lt_one_iff_mem K, ← FinitePlace.norm_lt_one_iff_mem K]
        exact h.lt_one_iff (x := algebraMap (𝓞 K) K x)
    choose U ho hu he using fun p : S => finite_square_open p.val (a p)
    obtain ⟨x, hx⟩ := hd.exists_mem_open (isOpen_set_pi finite_univ (fun i _ => ho i))
      ⟨fun i => (hu i).choose, fun i _ => (hu i).choose_spec⟩
    have h (p : S) := he p x (hx p (mem_univ _))
    exact ⟨Units.mk0 x (h ⟨_, hn.choose_spec⟩).1, fun p => (h p).2⟩
  · exact ⟨1, fun p => (hn ⟨_, p.property⟩).elim⟩

end B0198.Cohomology
