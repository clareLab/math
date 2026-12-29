module

public import B0182.Nilspace.CyclicPolynomial
public import B0182.Nilspace.CompactModel

@[expose] public section

namespace B0182

open B0058 Function Finset

theorem exists_phase_order {d : ℕ} (hd : 0 < d) :
    ∃ a : UnitAddCircle, ∀ n : ℕ, n • a = 0 ↔ d ∣ n := by
  refine ⟨B0057.circleDiv d 1 1, fun n => ?_⟩
  rw [← map_nsmul, B0057.circleDiv_eq_zero_iff hd, nsmul_eq_mul, mul_one, pow_one,
    Int.natCast_dvd_natCast]

variable {Γ Z : Type} [AddCommGroup Γ] [AddAction Γ Z] [TopologicalSpace Z]
  [CompactSpace Z] [T2Space Z] {N : Nilspace Z} {k m p r : ℕ}
  (hc : ∀ γ : Γ, Continuous fun x : Z => γ +ᵥ x)
  (he : ∀ n, N.cube n = dynamicalCubes Γ n) (hk : N.IsStep k)
  (H : AddSubgroup Γ) {z : Z} (hd : DenseRange (fun γ : Γ => γ +ᵥ z)) (t : Γ)
  (ht : m • t = 0) (hm : 0 < m) (hg : ∀ x : Γ, ∃ n : ℕ, x - n • t ∈ H)

include hc he hk in
theorem separates_orbitClosure [hp : Fact p.Prime] (hpH : ∀ a ∈ H, p • a = 0)
    (hkp : k ≤ p + 2) (z : Z) :
    let _ := orbitClosureAction H z hc
    ∀ x y : orbitClosure H z, x ≠ y → ∃ Q, IsOrbitPolynomial H k Q ∧ Q x ≠ Q y := by
  intro act x y hxy
  obtain ⟨M, hm, hM⟩ := exists_nilspace_orbitClosure hc he hk H z
  have ht' : ∀ a : H, p • a = 0 := fun a => Subtype.ext (hpH a a.property)
  have hc' := hasClosedCubes_of_dynamicalCubes hM
  have := totallyDisconnectedSpace_of_isWeaklyHomogeneous k _ M hc' hm
    (isWeaklyHomogeneous_of_dynamicalCubes ht' hM)
  obtain ⟨Y, L, ψ, hY, hψ, hstep, hhom, hmor, hne⟩ :=
    exists_separating_of_isHomogeneous hp.out hc' hm
      (isHomogeneous_of_dynamicalCubes hp.out ht' hM) hxy
  have : Finite Y := hY
  obtain ⟨A, _, f, hf, hfm⟩ := B0063.subabelianHomogeneousNilspaces p hp.out k hkp Y L hstep hhom
  obtain ⟨χ, hχ⟩ := exists_addMonoidHom_unitAddCircle_ne (hf.ne hne)
  have hl : IsLocallyConstant fun z => χ (f (ψ z)) := hψ.comp fun y => χ (f y)
  have htrans := fun γ =>
    isTranslationOfHeight_of_dynamicalCubes hM γ (continuous_vadd_orbitClosure H z hc γ)
  have hP := mem_continuousPolynomialMaps (fun γ x => vadd_sum_mem_cube htrans γ x)
    (f := fun z => f (ψ z)) (fun n c hc => hfm n _ (hmor n c hc)) χ hl.continuous
  exact ⟨_, IsOrbitPolynomial.of_continuousPolynomialMaps hl hP, hχ⟩

include hc he hk hd hg in
theorem exists_separating_pair [hp : Fact p.Prime] (hpH : ∀ a ∈ H, p • a = 0)
    (hkp : k ≤ p + 2) (hk1 : 1 ≤ k) (ht : p ^ r • t = 0) :
    ∃ P Q, IsOrbitPolynomial Γ k P ∧ IsOrbitPolynomial Γ k Q ∧
      ∀ (n : ℕ) (x : Z), P (n • t +ᵥ x) = P x → Q (n • t +ᵥ x) = Q x → n • t +ᵥ x = x := by
  let : AddAction H (orbitClosure H z) := orbitClosureAction H z hc
  have hm := pow_pos hp.out.pos r
  have hcov := exists_vadd_mem_orbitClosure hc H hd t ht hm hg
  obtain ⟨d, hd', h, hr⟩ := exists_first_return hc he hk H t ht hm z
  let T := returnMap t h
  have hT : Continuous T := ((hc (d • t)).comp continuous_subtype_val).subtype_mk _
  have hv : ∀ (v : H) x, T (v +ᵥ x) = v +ᵥ T x := fun v x =>
    Subtype.ext (vadd_comm (d • t) v.val x.val)
  have hper (x) : T^[p ^ r] x = x := by
    apply Subtype.ext
    unfold T
    rw [returnMap_iterate, mul_smul, ht, smul_zero, zero_vadd]
  obtain ⟨R, b, hR, hRT, hb⟩ := exists_eigenphase (continuous_vadd_orbitClosure H z hc)
    (denseRange_orbitClosure H z hc) (fun v => Subtype.ext (hpH v v.property))
    (separates_orbitClosure hc he hk H hpH hkp z) hkp r T hT hv hper
  obtain ⟨a, ha⟩ := exists_phase_root hd' b
  obtain ⟨P, hlP, heP⟩ := exists_locallyConstant_extension t hc hcov h hr hR.1 (a := a)
    (fun x => by rw [ha]; exact hRT x)
  obtain ⟨c, hcd⟩ := exists_phase_order hd'
  obtain ⟨Q, hlQ, heQ⟩ := exists_locallyConstant_extension t hc hcov h hr
    (IsLocallyConstant.const (0 : UnitAddCircle)) (a := c)
    (fun x => by rw [(hcd d).2 dvd_rfl, add_zero]; rfl)
  refine ⟨P, Q, isOrbitPolynomial_extension hc H hd t ht hm hg hk1 R hR hlP heP,
    isOrbitPolynomial_extension hc H hd t ht hm hg hk1 _ (IsOrbitPolynomial.const H k 0)
      hlQ heQ, ?_⟩
  intro n x hP hQ
  obtain ⟨i, y, rfl⟩ := hcov x
  rw [← add_vadd, ← add_smul, heP, heP, add_left_cancel_iff, add_smul,
    add_eq_right] at hP
  rw [← add_vadd, ← add_smul, heQ, heQ, add_left_cancel_iff, add_smul,
    add_eq_right] at hQ
  obtain ⟨l, rfl⟩ := (hcd n).1 hQ
  have e : l • b = 0 := by rw [← ha, ← mul_smul, mul_comm, hP]
  have e' := congrArg Subtype.val (hb l e y)
  unfold T at e'
  rw [returnMap_iterate] at e'
  rw [vadd_comm, e']

end B0182
