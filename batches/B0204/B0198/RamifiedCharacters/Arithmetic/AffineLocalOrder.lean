module

public import B0198.RamifiedCharacters.Algebra.AffineExponent
public import B0198.RamifiedCharacters.Arithmetic.DecompositionAutomaticContinuity
public import B0198.RamifiedCharacters.Arithmetic.QuadraticInertiaOrder

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField Multiplicative

theorem affine_local_order : Statements.AffineLocalOrder := by
  intro F L _ _ _ _ _ p P odd prime lies d card K D x y hx mx hy M _ _ _
    j σ base cs act n _ Q V _ _ _ hq hv ρ dx c hc cx z hz fibers ζ hζ
  obtain ⟨f, hf⟩ := affine_hom ρ c hc
  have he := affine_exponent hq hv
  have cf := decomposition_automatic_continuity F L p P odd prime lies (n + n) he f
  have fx : f x ^ 2 = 1 := by rw [hf]; exact affine_involution dx cx
  refine quadratic_inertia_order F L p P odd prime lies d card x y hx mx hy M j σ
    base cs act (n + n) he f cf fx z hz ?_ ζ hζ
  intro g h a b eg eh
  rw [hf, hf] at eg eh
  exact fibers g h a b (congrArg (fun w => w.left.toAdd) eg)
    (congrArg SemidirectProduct.right eg) (congrArg (fun w => w.left.toAdd) eh)
    (congrArg SemidirectProduct.right eh)

end B0198.RamifiedCharacters
