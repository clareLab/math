module

public import B0192.CrossedProduct.QuotientDivision
public import B0192.CrossedProduct.PartialSection

public section

namespace B0192.CrossedProduct

universe u

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
    {N : Subgroup G} [N.Normal] {B : DivRep (X.sub N)}
    {s : G ⧸ N → G} {Y : CrossedProduct B.D (G ⧸ N)}
    (hb : X.IsHughesFree N B) (hs : ∀ a, (s a : G ⧸ N) = a)

include hb in
theorem quotient_conjugation {S : Type u} [Ring S] (p : B.D →+* S) (f : X.R →+* S)
    (hp : ∀ x : X.sub N, f x.val = p (B.map x)) (g : G) (θ : B.D →+* B.D)
    (hθ : ∀ x, θ (B.map x) = B.map (X.conjugation N g x)) (b : B.D) :
    f (X.unit g) * p b = p (θ b) * f (X.unit g) := by
  let v : Sˣ := Units.map f.toMonoidHom (X.unit g)
  let t : B.D →+* S :=
    { toFun := fun x => (v : S) * p x * (v⁻¹ : Sˣ)
      map_zero' := by rw [map_zero, mul_zero, zero_mul]
      map_one' := by rw [map_one, mul_one, Units.mul_inv]
      map_add' := fun x y => by rw [map_add, mul_add, add_mul]
      map_mul' := fun x y => by simp [mul_assoc] }
  have ht : t = p.comp θ := by
    refine hb.2.2.1.ringHom_ext fun x => ?_
    change f (X.unit g) * p (B.map x) * f ((X.unit g)⁻¹ : X.Rˣ) = p (θ (B.map x))
    rw [hθ, ← hp, ← hp, X.conjugation_apply, map_mul, map_mul]
  have he : (v : S) * p b * (v⁻¹ : Sˣ) = p (θ b) := DFunLike.congr_fun ht b
  rw [← he, show f (X.unit g) = (v : S) from rfl, Units.inv_mul_cancel_right]

include hb hs in
theorem quotient_term_product (a b : G ⧸ N) (d e : B.D) :
    ∃ c : B.D, ∀ (S : Type u) [Ring S] (p : B.D →+* S) (f : X.R →+* S),
      (∀ x : X.sub N, f x.val = p (B.map x)) →
        p d * f (X.unit (s a)) * (p e * f (X.unit (s b))) =
          p c * f (X.unit (s (a * b))) := by
  obtain ⟨θ, hθ⟩ := X.exists_conjugation hb (s a)
  obtain ⟨x, hx⟩ := X.exists_mul_section N (g := s a) (h := s b) (r := s (a * b))
    (by rw [QuotientGroup.mk_mul, hs, hs, hs])
  refine ⟨d * θ e * B.map x, fun S _ p f hp => ?_⟩
  have he := X.quotient_conjugation hb p f hp (s a) θ hθ e
  rw [← mul_assoc, mul_assoc (p d) _ (p e), he, mul_assoc (p d), mul_assoc,
    ← map_mul f, hx, map_mul f, hp, map_mul p, map_mul p]
  simp only [mul_assoc]

variable (q : X.R →+* Y.R) (hq : ∀ x : X.sub N, q x.val = Y.coeff (B.map x))
    (hu : ∀ a, q (X.unit (s a)) = Y.unit a)

include hb hs hq hu in
theorem exists_quotient_lift {S : Type u} [Ring S] (p : B.D →+* S) (f : X.R →+* S)
    (hp : ∀ x : X.sub N, f x.val = p (B.map x)) :
    ∃ j : Y.R →+* S, (∀ a d, j (Y.coeff d * Y.unit a) = p d * f (X.unit (s a))) ∧
      ∀ x, j (q x) = f x := by
  let _ := Y.nontrivial
  let t (a : G ⧸ N) (d : B.D) := p d * f (X.unit (s a))
  have ho (d) (hd : Y.coeff d * Y.unit 1 = 1) : t 1 d = 1 := by
    let x : X.sub N := ⟨_, X.unit_mem_sub ((QuotientGroup.eq_one_iff _).mp (hs 1))⟩
    have hh : Y.coeff (d * B.map x) = Y.coeff 1 := by
      rw [map_mul, ← hq, map_one]
      change Y.coeff d * q (X.unit (s 1)) = 1
      rw [hu, hd]
    change p d * f x.val = 1
    rw [hp, ← map_mul, Y.coeff.injective hh, map_one]
  have hm (a b d e c) (h : Y.coeff d * Y.unit a * (Y.coeff e * Y.unit b) =
      Y.coeff c * Y.unit (a * b)) : t a d * t b e = t (a * b) c := by
    obtain ⟨z, hz⟩ := X.quotient_term_product hb hs a b d e
    have he := hz Y.R Y.coeff q hq
    rw [hu, hu, hu, h, Units.mul_left_inj] at he
    rw [Y.coeff.injective he]
    exact hz S p f hp
  obtain ⟨j, hj⟩ := Y.exists_ringHom_of_terms t (by simp [t])
    (fun a b c => by simp [t, add_mul]) ho hm
  refine ⟨j, hj, fun x => ?_⟩
  obtain ⟨z, rfl⟩ := X.exists_section_expansion hs x
  rw [map_finsuppSum, map_finsuppSum, map_finsuppSum]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only
  rw [map_mul q, hq, hu, hj, map_mul f, hp]

end B0192.CrossedProduct
