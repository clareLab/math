module

public import B0187.Groups.RegularSubring
public import B0187.Envelope.RingEnvelope

@[expose] public section

namespace B0187

noncomputable section

open Statements

universe u v

theorem countable_of_isGeneratedAsRing {D : Type*} [Ring D] {m : ℕ}
    (h : IsGeneratedAsRing m D) : Countable D := by
  obtain ⟨g, hg⟩ := h
  have hc := countable_subring_closure (Set.countable_range g)
  rw [hg] at hc
  let f : D → ↥(⊤ : Subring D) := fun x => ⟨x, Subring.mem_top _⟩
  have hf : Function.Injective f := fun _ _ h => congrArg Subtype.val h
  exact hf.countable

theorem isometricCommutatorEmbedding : IsometricCommutatorEmbedding.{u,v} := by
  intro k _ G _ d hc h
  obtain ⟨ω, n, B, f, hn, hB, hv, hs, hcmp, _, hf, hd, b, hcom⟩ :=
    exists_regular_subring_embedding hc h
  have hρ := isSylvesterRank_comap B.subtype (isSylvesterRank_quotientRank hn)
  have hu := isUnique_of_strictRankComparison hρ hcmp
  have hfaith := faithful_comap_of_injective (isFaithful_quotientRank hn) B.subtype
    Subtype.val_injective
  have hreal := isMatrixRealizable_comap B.subtype
    (isMatrixRealizable_of_isAlgebraRealizable
      (isAlgebraRealizable_quotientRank (k := k) (ω := ω) hn))
  obtain ⟨D, rD, j, hj, hinf, hg, hh, hp, _, _, _, hsimple⟩ := ringEnvelope.{v,v} B hB
  obtain ⟨r, hr, hrj⟩ := unique_extension_of_homeomorphism hu j hh
  let φ : Bˣ →* Dˣ := Units.map j.toMonoidHom
  have hφ : Function.Injective φ := fun _ _ he => Units.ext (hj (congrArg Units.val he))
  refine ⟨D, rD, r, φ.comp f, countable_of_isGeneratedAsRing hg,
    hinf (@IsSimpleRing.instNontrivial B _ hs), hsimple.mpr hs, hg, hr,
    (hp r hr.1).1.mpr ?_, ((hp r hr.1).2 k).mpr ?_, hφ.comp hf, ?_,
    B, inferInstance, j, b, ⟨hj, hB, hs, hv, ?_, ?_⟩, ?_⟩
  · rw [hrj]
    exact hfaith
  · rw [hrj]
    exact hreal
  · intro g g'
    have he := hd g g'
    rw [← hrj] at he
    change r 1 1 (Matrix.of fun _ _ => j (f g).val - j (f g').val) = _
    have hmap := j.map_sub (f g).val (f g').val
    rw [← hmap]
    exact he
  · rw [hrj]
    exact hu
  · rw [hrj]
    exact hcmp
  · intro g
    obtain ⟨a, hab⟩ := hcom g
    refine ⟨a, ?_⟩
    change φ (a * b * a⁻¹ * b⁻¹) = _
    rw [map_mul, map_mul, map_mul, map_inv, map_inv]
    rw [MonoidHom.comp_apply, ← hab, commutatorElement_def, map_mul, map_mul, map_mul,
      map_inv, map_inv]

end

end B0187
