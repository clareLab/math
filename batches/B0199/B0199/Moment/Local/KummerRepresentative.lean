module

public import B0199.Moment.Local.KummerBoundary

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment

variable (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
  [IsAlgClosure F L]

@[expose] noncomputable def rootInclTwo (v : B0198.Arithmetic.Place F)
    (ω : ((muModule p F L).restrict (decomposition L v)).Two) :
    ((unitsModule F L).restrict (decomposition L v)).Two :=
  fun g h => rootIncl p L (ω g h)

@[expose] def HasKummerRepresentative (v : B0198.Arithmetic.Place F)
    (x : ((unitsModule F L).restrict (decomposition L v)).Two)
    (ω : ((muModule p F L).restrict (decomposition L v)).Two) : Prop :=
  ((muModule p F L).restrict (decomposition L v)).Continuous₂ ω ∧
    ((muModule p F L).restrict (decomposition L v)).d₂ ω = 0 ∧
    IsBoundary (x - rootInclTwo p F L v ω)

variable {p F L}

theorem invariant_eq_zero_of_boundary
    (inv : ∀ v : B0198.Arithmetic.Place F,
      ((muModule p F L).restrict (decomposition L v)).Two →+ ZMod p)
    (hinv : ∀ v (b : ((muModule p F L).restrict (decomposition L v)).One),
      IsLocallyConstant b → inv v (((muModule p F L).restrict (decomposition L v)).d₁ b) = 0)
    (v : B0198.Arithmetic.Place F) (δ : ((muModule p F L).restrict (decomposition L v)).Two)
    (hδ : IsBoundary (rootInclTwo p F L v δ)) : inv v δ = 0 := by
  obtain ⟨β, hβ, e⟩ := kummer_boundary v δ hδ
  exact e ▸ hinv v β hβ

theorem invariant_eq_of_representatives
    (inv : ∀ v : B0198.Arithmetic.Place F,
      ((muModule p F L).restrict (decomposition L v)).Two →+ ZMod p)
    (hinv : ∀ v (b : ((muModule p F L).restrict (decomposition L v)).One),
      IsLocallyConstant b → inv v (((muModule p F L).restrict (decomposition L v)).d₁ b) = 0)
    (v : B0198.Arithmetic.Place F) (x : ((unitsModule F L).restrict (decomposition L v)).Two)
    (ω₁ ω₂ : ((muModule p F L).restrict (decomposition L v)).Two)
    (h₁ : HasKummerRepresentative p F L v x ω₁) (h₂ : HasKummerRepresentative p F L v x ω₂) :
    inv v ω₁ = inv v ω₂ := by
  have hδ : IsBoundary (rootInclTwo p F L v (ω₁ - ω₂)) := by
    have hs := isBoundary_sub h₂.2.2 h₁.2.2
    convert hs using 1
    funext g h
    have e : rootInclTwo p F L v (ω₁ - ω₂) g h =
        rootInclTwo p F L v ω₁ g h - rootInclTwo p F L v ω₂ g h :=
      map_sub (rootIncl p L) (ω₁ g h) (ω₂ g h)
    rw [e]
    simp only [Pi.sub_apply]
    abel
  have h0 := invariant_eq_zero_of_boundary inv hinv v (ω₁ - ω₂) hδ
  rwa [map_sub, sub_eq_zero] at h0

end B0199.Moment.Local
