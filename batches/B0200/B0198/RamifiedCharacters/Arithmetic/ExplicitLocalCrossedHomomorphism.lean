module

public import B0198.RamifiedCharacters.Algebra.CyclicCrossedValues
public import B0198.RamifiedCharacters.Arithmetic.PrescribedCrossedHomomorphism

public section

namespace B0198.RamifiedCharacters

open Multiplicative

theorem explicit_local_crossed_homomorphism :
    Statements.ExplicitLocalCrossedHomomorphism := by
  intro F L _ _ _ _ _ p P odd prime lies D x y hx mx hy n hn π cp px py Q M _ _ _
    hq hm ρ cr dx σ hs t ax ay u v c
  obtain ⟨f, cf, hf, fx, fy, unique, factor⟩ :=
    prescribed_crossed_homomorphism F L p P odd prime lies x y hx mx hy n hn
      hq hm ρ cr dx σ hs t ax ay u v
  let a (g : D) : M →+ M :=
    { toFun := fun z => ρ g • z
      map_zero' := smul_zero _
      map_add' := smul_add _ }
  have zero : f 1 = 0 := by simpa using (hf 1 1).symm
  have fix : a x (f y) = f y := by
    change ρ x • f y = f y
    rw [fy, ax, map_sub, hs v, neg_sub]
  have act : a y (f y) = sign t (f y) := by
    change ρ y • f y = sign t (f y)
    cases t <;> simp [fy, ay, sign, hs v]
  have eq : f = c := by
    funext g
    rw [cyclic_crossed_values π x y px py a f t hf zero (factor π cp px py) fix act g,
      fx, fy]
    rfl
  rw [← eq]
  refine ⟨cf, hf, fx, fy, ?_⟩
  intro d hd ex ey
  obtain ⟨w, hw⟩ := affine_hom ρ d hd
  have cw := decomposition_automatic_continuity F L p P odd prime lies (n + n)
    (affine_exponent hq hm) w
  have cd : IsLocallyConstant d := by
    have e : d = (fun z : Multiplicative M ⋊[multiplicativeAction Q M] Q =>
        z.left.toAdd) ∘ w := by
      funext g
      rw [Function.comp_apply, hw]
      rfl
    rw [e]
    exact cw.comp _
  exact unique d cd hd ex ey

end B0198.RamifiedCharacters
