module

public import B0192.CrossedProduct.InducedRepresentation
public import B0192.CrossedProduct.Realization

public section

namespace B0192.CrossedProduct

universe u

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {N : Subgroup G} [N.Normal] {B : DivRep (X.sub N)}
  {s : G ⧸ N → G} (hs : ∀ a, (s a : G ⧸ N) = a)

theorem exists_mul_section (N : Subgroup G) [N.Normal] {g h r : G}
    (he : (↑(g * h) : G ⧸ N) = r) :
    ∃ x : X.sub N, (X.unit g : X.R) * X.unit h = x.val * X.unit r := by
  obtain ⟨a, ha⟩ := X.mul g h
  obtain ⟨b, hb⟩ := X.exists_unit_inv r
  obtain ⟨d, hd⟩ := X.exists_term_mul_term a b (g * h) r⁻¹
  have hm : g * h * r⁻¹ ∈ N := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, he,
      mul_inv_cancel]
  refine ⟨⟨_, mul_mem (X.coeff_mem_sub N d) (X.unit_mem_sub hm)⟩, ?_⟩
  dsimp only
  rw [← hd, ← hb, Units.inv_mul_cancel_right, ha]

include hs

theorem exists_unit_mul_section (g : G) :
    ∃ x : X.sub N, (X.unit g : X.R) = x.val * X.unit (s g) := by
  obtain ⟨b, hb⟩ := X.exists_unit_inv (s g)
  obtain ⟨d, hd⟩ := X.exists_term_mul_term 1 b g (s g)⁻¹
  have hm : g * (s g)⁻¹ ∈ N := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hs,
      mul_inv_cancel]
  refine ⟨⟨_, mul_mem (X.coeff_mem_sub N d) (X.unit_mem_sub hm)⟩, ?_⟩
  dsimp only
  rw [← hd, ← hb, Units.inv_mul_cancel_right, map_one, one_mul]

theorem exists_quotient_representation (hb : X.IsHughesFree N B) :
    ∃ (Y : CrossedProduct B.D (G ⧸ N)) (q : X.R →+* Y.R),
      (∀ x : X.sub N, q x.val = Y.coeff (B.map x)) ∧ ∀ a, q (X.unit (s a)) = Y.unit a := by
  classical
  obtain ⟨p, f, hp, hi⟩ := X.exists_induced_representation hs hb
  let S := AddMonoid.End (G ⧸ N → B.D)
  let v (a : G ⧸ N) : Sˣ := Units.map f.toMonoidHom (X.unit (s a))
  have hv (a) : (v a : S) = f (X.unit (s a)) := rfl
  have hc (a d) : ∃ e, (v a : S) * p d = p e * v a := by
    obtain ⟨θ, hθ⟩ := X.exists_conjugation hb (s a)
    let t : B.D →+* S :=
      { toFun := fun x => (v a : S) * p x * ((v a)⁻¹ : Sˣ)
        map_zero' := by rw [map_zero, mul_zero, zero_mul]
        map_one' := by rw [map_one, mul_one, Units.mul_inv]
        map_add' := fun x y => by rw [map_add, mul_add, add_mul]
        map_mul' := fun x y => by simp [mul_assoc] }
    have ht : t = p.comp θ := by
      refine hb.2.2.1.ringHom_ext fun x => ?_
      change f (X.unit (s a)) * p (B.map x) * f ((X.unit (s a))⁻¹ : X.Rˣ) = p (θ (B.map x))
      rw [hθ, hp, hp, X.conjugation_apply, map_mul, map_mul]
    refine ⟨θ d, ?_⟩
    have hh : (v a : S) * p d * ((v a)⁻¹ : Sˣ) = p (θ d) := DFunLike.congr_fun ht d
    rw [← hh, Units.inv_mul_cancel_right]
  have hm (a b) : ∃ e, (v a : S) * v b = p e * v (a * b) := by
    obtain ⟨x, hx⟩ := X.exists_mul_section N (g := s a) (h := s b) (r := s (a * b))
      (by rw [QuotientGroup.mk_mul, hs, hs, hs])
    refine ⟨B.map x, ?_⟩
    rw [hv, hv, hv, ← map_mul, hx, map_mul, hp]
  have : Nontrivial S :=
    ⟨1, 0, fun h => one_ne_zero (show (1 : B.D) = 0 from
      congrArg (fun t : S => t (fun _ => 1) 1) h)⟩
  obtain ⟨Y, j, hj, hjp, hjv⟩ := exists_of_independent_units p v hc hm hi
  have hr (x : X.R) : f x ∈ j.range := by
    obtain ⟨z, rfl⟩ := X.bijective.2 x
    rw [map_finsuppSum]
    refine sum_mem fun g _ => ?_
    obtain ⟨x, hx⟩ := X.exists_unit_mul_section hs g
    refine ⟨Y.coeff (B.map (X.restrictCoeff N (z g))) *
      (Y.coeff (B.map x) * Y.unit g), ?_⟩
    dsimp only
    rw [map_mul, map_mul, hjp, hjp, hjv, hv, hp, hp, hx, map_mul, map_mul]
    rfl
  choose q hq using fun x => show ∃ y, j y = f x from hr x
  let φ : X.R →+* Y.R :=
    { toFun := q
      map_one' := hj (by rw [hq, map_one, map_one])
      map_zero' := hj (by rw [hq, map_zero, map_zero])
      map_add' := fun x y => hj (by rw [hq, map_add, map_add, hq, hq])
      map_mul' := fun x y => hj (by rw [hq, map_mul, map_mul, hq, hq]) }
  exact ⟨Y, φ, fun x => hj ((hq _).trans ((hp x).symm.trans (hjp _).symm)),
    fun a => hj ((hq _).trans (hjv a).symm)⟩

end B0192.CrossedProduct
