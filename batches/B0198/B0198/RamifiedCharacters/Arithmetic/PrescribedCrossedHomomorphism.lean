module

public import B0198.RamifiedCharacters.Algebra.AffineExponent
public import B0198.RamifiedCharacters.Arithmetic.QuadraticInertiaFactorization

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField Multiplicative

theorem prescribed_crossed_homomorphism : Statements.PrescribedCrossedHomomorphism := by
  intro F L _ _ _ _ _ p P odd prime lies D x y hx mx hy n hn Q M _ _ _
    hq hm ρ cr dx σ hs t ax ay a b
  let A := Multiplicative M ⋊[multiplicativeAction Q M] Q
  let X : A := ⟨ofAdd (a + σ a), ρ x⟩
  let Y : A := ⟨ofAdd (b - σ b), ρ y⟩
  have hc := (quadratic_inertia_image F L p P odd prime lies x y hx mx hy n hq ρ cr dx).1
  obtain ⟨xx, yy, xy⟩ :=
    affine_generators (ρ x) (ρ y) dx (hq (ρ y)) (hc x y) hn hm σ hs t ax ay a b
  obtain ⟨f, fx, fy⟩ := inertia_product_hom X Y xx yy xy
  obtain ⟨π, cp, _, px, py, _⟩ :=
    quadratic_inertia_product F L p P odd prime lies x y hx mx hy n hn
  let u := f.comp π
  have cu : IsLocallyConstant u := cp.comp f
  have ux : u x = X := by rw [MonoidHom.comp_apply, px, fx]
  have uy : u y = Y := by rw [MonoidHom.comp_apply, py, fy]
  let r : A →* Q := SemidirectProduct.rightHom
  have hr : r.comp u = ρ := by
    apply decomposition_hom_ext odd prime lies x y hx mx hy n hq _ _ (cu.comp r) cr
    · rw [MonoidHom.comp_apply, ux]; rfl
    rw [MonoidHom.comp_apply, uy]; rfl
  have right (g : D) : (u g).right = ρ g := DFunLike.congr_fun hr g
  let c (g : D) := (u g).left.toAdd
  have he := affine_exponent hq hm
  refine ⟨c, cu.comp (fun z => z.left.toAdd), ?_, ?_, ?_, ?_, ?_⟩
  · intro g h
    unfold c
    rw [map_mul, affine_mul, right]
  · unfold c
    rw [ux]; rfl
  · unfold c
    rw [uy]; rfl
  · intro d _ hd tx ty
    obtain ⟨v, hv⟩ := affine_hom ρ d hd
    have cv := decomposition_automatic_continuity F L p P odd prime lies (n + n) he v
    have eq : v = u := by
      apply decomposition_hom_ext odd prime lies x y hx mx hy (n + n) he v u cv cu
      · rw [hv, tx, ux]
      rw [hv, ty, uy]
    funext g
    unfold c
    rw [← eq, hv]; rfl
  intro ψ cq qx qy g h e
  have eq : f.comp ψ = u := by
    apply decomposition_hom_ext odd prime lies x y hx mx hy (n + n) he _ _ (cq.comp f) cu
    · rw [MonoidHom.comp_apply, qx, fx, ux]
    rw [MonoidHom.comp_apply, qy, fy, uy]
  unfold c
  rw [← eq, MonoidHom.comp_apply, MonoidHom.comp_apply, e]

end B0198.RamifiedCharacters
