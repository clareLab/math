module

public import B0198.RamifiedCharacters.Arithmetic.QuadraticInertiaProduct
public import B0198.RamifiedCharacters.Arithmetic.DecompositionAutomaticContinuity
public import B0198.RamifiedCharacters.Arithmetic.QuadraticInertiaImage

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField
open scoped Pointwise

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
  {p : PrimeIdeal F} {P : Ideal (𝓞 L)}

local notation "D" => MulAction.stabilizer Gal(L/F) P

theorem decomposition_hom_ext (odd : (2 : 𝓞 F) ∉ p.asIdeal) (prime : P.IsPrime)
    (lies : P.LiesOver p.asIdeal) (x y : D) (hx : x.val ∈ P.inertia Gal(L/F))
    (mx : ∃ a : F, ∃ z : L, z ^ 2 = algebraMap F L a ∧ x.val z ≠ z)
    (hy : ∀ a : 𝓞 L, y.val • a - a ^ Nat.card (𝓞 F ⧸ p.asIdeal) ∈ P)
    {Q : Type} [Group Q] (n : ℕ) (e : ∀ z : Q, z ^ (2 ^ n : ℕ) = 1)
    (f g : D →* Q) (cf : IsLocallyConstant f) (cg : IsLocallyConstant g)
    (ex : f x = g x) (ey : f y = g y) : f = g := by
  have ep (z : Q × Q) : z ^ (2 ^ n : ℕ) = 1 := Prod.ext (e z.1) (e z.2)
  apply MonoidHom.ext
  intro t
  obtain ⟨i, j, h⟩ :=
    (decomposition_image F L p P odd prime lies x y hx mx hy n ep (f.prod g)
      (cf.prodMk cg)).2 t
  have a : f t = f x ^ i * f y ^ j := congrArg Prod.fst h
  have b : g t = g x ^ i * g y ^ j := congrArg Prod.snd h
  rw [a, b, ex, ey]

theorem abstract_inertia_factorization : Statements.AbstractInertiaFactorization := by
  intro F L _ _ _ _ _ p P odd prime lies Γ x y hx mx hy n hn π px py Q _ hQ ρ
  have cp := decomposition_automatic_continuity F L p P odd prime lies n
    (inertia_product_exponent hn) π
  have cr := decomposition_automatic_continuity F L p P odd prime lies n hQ ρ
  constructor
  · rintro ⟨f, rfl, _⟩
    rw [MonoidHom.comp_apply, px, ← map_pow, inertia_basis_sq, map_one]
  intro dx
  have hc := (quadratic_inertia_image F L p P odd prime lies x y hx mx hy n hQ ρ cr dx).1
  obtain ⟨f, fx, fy⟩ := inertia_product_hom _ _ dx (hQ (ρ y)) (hc x y)
  have he : f.comp π = ρ := by
    apply decomposition_hom_ext odd prime lies x y hx mx hy n hQ _ _ (cp.comp f) cr
    · rw [MonoidHom.comp_apply, px, fx]
    rw [MonoidHom.comp_apply, py, fy]
  refine ⟨f, he, fun g hg => ?_⟩
  apply MonoidHom.ext
  intro z
  obtain ⟨d, rfl⟩ := inertia_product_surjective π px py z
  exact DFunLike.congr_fun (hg.trans he.symm) d

theorem quadratic_inertia_factorization : Statements.QuadraticInertiaFactorization := by
  intro F L _ _ _ _ _ p P odd prime lies Γ x y hx mx hy n hn π _ px py Q _ hQ ρ
  have cr := decomposition_automatic_continuity F L p P odd prime lies n hQ ρ
  rw [imp_iff_right cr]
  exact abstract_inertia_factorization F L p P odd prime lies x y hx mx hy n hn π px py hQ ρ

end B0198.RamifiedCharacters
