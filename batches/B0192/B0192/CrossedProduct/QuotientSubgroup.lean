module

public import B0192.CrossedProduct.QuotientComparison

public section

namespace B0192.CrossedProduct

universe u

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
    {N L : Subgroup G} [N.Normal] {B : DivRep (X.sub N)}
    {s : G ⧸ N → G} {Y : CrossedProduct B.D (G ⧸ N)}
    (hb : X.IsHughesFree N B) (hs : ∀ a, (s a : G ⧸ N) = a)

include hb in
theorem coefficient_conjugation (h : N ≤ L) {i : DivRep (X.sub L)}
    (p : B.D →+* i.D) (hp : ∀ x : X.sub N, i.map (Subring.inclusion (X.sub_mono h) x) =
      p (B.map x)) (g : L) (θ : B.D →+* B.D)
    (hθ : ∀ x, θ (B.map x) = B.map (X.conjugation N g x)) (b : B.D) :
    i.map (X.subUnit L g) * p b = p (θ b) * i.map (X.subUnit L g) := by
  let v : i.Dˣ := Units.map i.map.toMonoidHom (X.restrictUnit L g)
  let t : B.D →+* i.D :=
    { toFun := fun x => (v : i.D) * p x * (v⁻¹ : i.Dˣ)
      map_zero' := by rw [map_zero, mul_zero, zero_mul]
      map_one' := by rw [map_one, mul_one, Units.mul_inv]
      map_add' := fun x y => by rw [map_add, mul_add, add_mul]
      map_mul' := fun x y => by simp [mul_assoc] }
  have ht : t = p.comp θ := by
    refine hb.2.2.1.ringHom_ext fun x => ?_
    change i.map (X.subUnit L g) * p (B.map x) * i.map ((X.restrictUnit L g)⁻¹ :
      (X.sub L)ˣ) = p (θ (B.map x))
    rw [hθ, ← hp, ← hp, ← map_mul, ← map_mul]
    rfl
  have he : (v : i.D) * p b * (v⁻¹ : i.Dˣ) = p (θ b) := DFunLike.congr_fun ht b
  rw [← he, show i.map (X.subUnit L g) = (v : i.D) from rfl, Units.inv_mul_cancel_right]

variable (q : X.R →+* Y.R) (hq : ∀ x : X.sub N, q x.val = Y.coeff (B.map x))
    (hu : ∀ a, q (X.unit (s a)) = Y.unit a) {P : Subgroup (G ⧸ N)}

include hb hs hq hu in
theorem quotient_subgroup_lift (h : N ≤ L) (r : P → L) (hr : ∀ a, (r a : G) = s a.val)
    {i : DivRep (X.sub L)} (p : B.D →+* i.D) (hp : ∀ x : X.sub N,
      i.map (Subring.inclusion (X.sub_mono h) x) = p (B.map x)) :
    ∃ j : Y.sub P →+* i.D, ∀ a d,
      j (Y.restrictCoeff P d * Y.restrictUnit P a) = p d * i.map (X.subUnit L (r a)) := by
  let _ := Y.nontrivial
  let t (a : P) (d : B.D) := p d * i.map (X.subUnit L (r a))
  have ho (d) (hd : Y.restrictCoeff P d * Y.restrictUnit P 1 = 1) : t 1 d = 1 := by
    let x : X.sub N := ⟨_, X.unit_mem_sub ((QuotientGroup.eq_one_iff _).mp (hs 1))⟩
    have hh : Y.coeff (d * B.map x) = Y.coeff 1 := by
      rw [map_mul, ← hq, map_one]
      change Y.coeff d * q (X.unit (s 1)) = 1
      rw [hu]
      exact congrArg Subtype.val hd
    have he : X.subUnit L (r 1) = Subring.inclusion (X.sub_mono h) x :=
      Subtype.ext (congrArg (fun g => (X.unit g : X.R)) (hr 1))
    unfold t
    rw [he, hp, ← map_mul, Y.coeff.injective hh, map_one]
  have hm (a b : P) (d e c : B.D)
      (hm' : Y.restrictCoeff P d * Y.restrictUnit P a *
        (Y.restrictCoeff P e * Y.restrictUnit P b) =
        Y.restrictCoeff P c * Y.restrictUnit P (a * b)) :
      t a d * t b e = t (a * b) c := by
    obtain ⟨θ, hθ⟩ := X.exists_conjugation hb (r a)
    obtain ⟨x, hx⟩ := X.exists_mul_section N (g := r a) (h := r b) (r := r (a * b))
      (by rw [hr, hr, hr, QuotientGroup.mk_mul, hs, hs, hs]; rfl)
    have hc : d * θ e * B.map x = c := by
      have hy : Y.coeff d * q (X.unit (r a)) * (Y.coeff e * q (X.unit (r b))) =
          Y.coeff c * q (X.unit (r (a * b))) := by
        rw [hr, hr, hr, hu, hu, hu]
        exact congrArg Subtype.val hm'
      have hq' := X.quotient_conjugation hb Y.coeff q hq (r a) θ hθ e
      rw [← mul_assoc, mul_assoc (Y.coeff d) _ (Y.coeff e), hq', mul_assoc (Y.coeff d),
        mul_assoc, ← map_mul q, hx, map_mul q, hq] at hy
      apply Y.coeff.injective
      apply (Units.mul_left_inj (Units.map q.toMonoidHom (X.unit (r (a * b))))).mp
      change Y.coeff (d * θ e * B.map x) * q (X.unit (r (a * b))) =
        Y.coeff c * q (X.unit (r (a * b)))
      rw [map_mul, map_mul]
      simpa only [mul_assoc] using hy
    have hh : X.subUnit L (r a) * X.subUnit L (r b) =
        Subring.inclusion (X.sub_mono h) x * X.subUnit L (r (a * b)) := Subtype.ext hx
    have he := X.coefficient_conjugation hb h (i := i) p hp (r a) θ hθ e
    unfold t
    rw [← hc, ← mul_assoc, mul_assoc (p d) _ (p e), he, mul_assoc (p d), mul_assoc,
      ← map_mul i.map, hh, map_mul i.map, hp, map_mul p, map_mul p]
    simp only [mul_assoc]
  exact (Y.restrict P).exists_ringHom_of_terms t (by simp [t])
    (fun a b c => by simp [t, add_mul]) ho hm

end B0192.CrossedProduct
