module

public import B0192.CrossedProduct.HomogeneousRepresentation
public import B0192.Descent.ConjugateRepresentation

public section

namespace B0192.CrossedProduct

universe u

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {N : Subgroup G} [N.Normal] {B : DivRep (X.sub N)}
  {s : G ⧸ N → G} (hs : ∀ a, (s a : G ⧸ N) = a)

include hs

theorem exists_induced_representation (hb : X.IsHughesFree N B) :
    ∃ (p : B.D →+* AddMonoid.End (G ⧸ N → B.D))
      (f : X.R →+* AddMonoid.End (G ⧸ N → B.D)),
      (∀ x : X.sub N, p (B.map x) = f x.val) ∧
      Function.Injective fun z : G ⧸ N →₀ B.D =>
        z.sum fun a d => p d * f (X.unit (s a)) := by
  classical
  choose θ hθ using X.exists_conjugation hb
  let p : B.D →+* AddMonoid.End (G ⧸ N → B.D) :=
    { toFun := fun d => AddMonoidHom.mk' (fun y a => θ (s a) d * y a)
        (fun y z => funext fun a => mul_add _ _ _)
      map_one' := AddMonoidHom.ext fun y => funext fun a =>
        show θ (s a) 1 * y a = y a by rw [map_one, one_mul]
      map_zero' := AddMonoidHom.ext fun y => funext fun a =>
        show θ (s a) 0 * y a = 0 by rw [map_zero, zero_mul]
      map_add' := fun d e => AddMonoidHom.ext fun y => funext fun a =>
        show θ (s a) (d + e) * y a = θ (s a) d * y a + θ (s a) e * y a by
          rw [map_add, add_mul]
      map_mul' := fun d e => AddMonoidHom.ext fun y => funext fun a =>
        show θ (s a) (d * e) * y a = θ (s a) d * (θ (s a) e * y a) by
          rw [map_mul, mul_assoc] }
  let δ := (QuotientGroup.mk' N).comp ((⊤ : Subgroup G).subtype.comp (X.degree ⊤))
  let v (a : G ⧸ N) := X.lift ⊤ ⟨s a, Subgroup.mem_top _⟩
  have hd (a) : δ (v a) = a := by
    change ((X.degree ⊤ (X.lift ⊤ _) : G) : G ⧸ N) = a
    rw [X.degree_lift]
    exact hs _
  let r (a : G ⧸ N) (u : X.homogeneousUnits ⊤) := v a * u * (v (a * δ u))⁻¹
  have hr (a u) : X.homogeneousValue (r a u) ∈ X.sub N := by
    rw [X.homogeneousValue_eq]
    refine mul_mem (X.coeff_mem_sub N _) (X.unit_mem_sub ((QuotientGroup.eq_one_iff _).mp ?_))
    change δ (r a u) = 1
    unfold r
    rw [map_mul, map_inv, map_mul, hd, hd, mul_inv_cancel]
  let c (a u) : X.sub N := ⟨_, hr a u⟩
  have hc (a u w) : c a (u * w) = c a u * c (a * δ u) w := by
    have e : r a (u * w) = r a u * r (a * δ u) w := by
      unfold r
      rw [map_mul]
      simp only [mul_assoc, inv_mul_cancel_left]
    exact Subtype.ext ((congrArg X.homogeneousValue e).trans (X.homogeneousValue_mul _ _))
  have h1 (a) : c a 1 = 1 := by
    have e : r a 1 = 1 := by simp [r]
    exact Subtype.ext ((congrArg X.homogeneousValue e).trans X.homogeneousValue_one)
  let F : X.homogeneousUnits ⊤ →* AddMonoid.End (G ⧸ N → B.D) :=
    { toFun := fun u => AddMonoidHom.mk' (fun y a => B.map (c a u) * y (a * δ u))
        (fun y z => funext fun a => mul_add _ _ _)
      map_one' := AddMonoidHom.ext fun y => funext fun a =>
        show B.map (c a 1) * y (a * δ 1) = y a by rw [h1, map_one, map_one, mul_one, one_mul]
      map_mul' := fun u w => AddMonoidHom.ext fun y => funext fun a =>
        show B.map (c a (u * w)) * y (a * δ (u * w)) =
          B.map (c a u) * (B.map (c (a * δ u) w) * y (a * δ u * δ w)) by
          rw [hc, map_mul, map_mul, mul_assoc, mul_assoc] }
  have he (u) (hu : δ u = 1) (x : X.sub N) (hx : x.val = X.homogeneousValue u) :
      p (B.map x) = F u := by
    refine AddMonoidHom.ext fun y => funext fun a => ?_
    have h : c a u = X.conjugation N (s a) x := by
      apply Subtype.ext
      change X.homogeneousValue (r a u) = _
      unfold r
      rw [hu, mul_one, X.homogeneousValue_mul, X.homogeneousValue_mul,
        X.conjugation_apply, hx]
      rfl
    change θ (s a) (B.map x) * y a = B.map (c a u) * y (a * δ u)
    rw [hθ, h, hu, mul_one]
  obtain ⟨f, hf, -⟩ := X.exists_ringHom_of_homogeneous F
    (p.comp (B.map.comp (X.restrictCoeff N))) (by
      intro u d h
      have hu : δ u = 1 := by
        obtain ⟨b, hb0, hb'⟩ := X.exists_unit_one
        have hdeg := X.degreeFun_eq (u := u) (a := d * b⁻¹) (g := 1) (by
          rw [h, hb', ← map_mul, inv_mul_cancel_right₀ hb0])
        change (X.degreeFun u : G ⧸ N) = 1
        rw [hdeg, QuotientGroup.mk_one]
      exact (he u hu (X.restrictCoeff N d) h.symm).symm)
  refine ⟨p, f, X.eq_on_sub_of_homogeneous (p.comp B.map) f ?_, ?_⟩
  · intro u hu x hx
    exact (he u ((QuotientGroup.eq_one_iff _).mpr hu) x hx).trans
      ((hf u).symm.trans (congrArg f hx.symm))
  have ht (a) : f (X.unit (s a)) = F (v a) := hf (v a)
  let l : (G ⧸ N →₀ B.D) →+ AddMonoid.End (G ⧸ N → B.D) :=
    AddMonoidHom.mk' (fun z => z.sum fun a d => p d * f (X.unit (s a)))
      fun _ _ => Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul])
  refine (injective_iff_map_eq_zero l).2 fun z hz => ?_
  ext a
  by_cases ha : a ∈ z.support
  · let y : G ⧸ N → B.D := fun b => if b = a then 1 else 0
    let eval : AddMonoid.End (G ⧸ N → B.D) →+ B.D :=
      AddMonoidHom.mk' (fun t => t y 1) fun _ _ => rfl
    have hv (b) : eval (p (z b) * f (X.unit (s b))) =
        θ (s 1) (z b) * (B.map (c 1 (v b)) * y b) := by
      rw [ht]
      change θ (s 1) (z b) * (B.map (c 1 (v b)) * y (1 * δ (v b))) = _
      rw [hd, one_mul]
    have hz' : eval (z.sum fun b d => p d * f (X.unit (s b))) = 0 :=
      (congrArg eval hz).trans (map_zero eval)
    rw [map_finsuppSum, Finsupp.sum, Finset.sum_eq_single_of_mem a ha] at hz'
    · rw [hv, show y a = 1 from ite_eq_left rfl, mul_one] at hz'
      have hn : c 1 (v a) ≠ 0 := fun h =>
        X.val_ne_zero (r 1 (v a)).val (congrArg Subtype.val h)
      exact (map_eq_zero_iff _ (θ (s 1)).injective).mp
        ((mul_eq_zero.mp hz').resolve_right ((map_ne_zero_iff _ hb.2.1).mpr hn))
    · intro b _ hba
      rw [hv, show y b = 0 from ite_eq_right hba, mul_zero, mul_zero]
  · exact Finsupp.notMem_support_iff.mp ha

end B0192.CrossedProduct
