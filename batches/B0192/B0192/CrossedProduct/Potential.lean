module

public import B0192.Descent.Projection
public import Mathlib.Algebra.TrivSqZeroExt.Basic

@[expose] public section

namespace B0192.CrossedProduct

universe u

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {S V : Type*} [Ring S] [MulAction G V] (f : X.R →+* S) (p : V → S)

noncomputable def potentialSum (v : V) : X.R →+ S := by
  let t (g : G) (a : K) := p (g • v) * f (X.coeff a * X.unit g) -
    f (X.coeff a * X.unit g) * p v
  let l : (G →₀ K) →+ S := AddMonoidHom.mk' (fun s => s.sum t)
    fun _ _ => Finsupp.sum_add_index' (fun g => by simp [t])
      (fun g a b => by
        simp only [t, map_add, add_mul, mul_add]
        abel)
  exact l.comp X.coordinates.symm.toAddMonoidHom

theorem potentialSum_term (v : V) (g : G) (a : K) :
    X.potentialSum f p v (X.coeff a * X.unit g) =
      p (g • v) * f (X.coeff a * X.unit g) - f (X.coeff a * X.unit g) * p v := by
  have hh : X.coordinates (Finsupp.single g a) = X.coeff a * X.unit g :=
    X.basisMap_single g a
  unfold potentialSum
  rw [← hh, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply, hh]
  change ((Finsupp.single g a).sum fun k b =>
    p (k • v) * f (X.coeff b * X.unit k) - f (X.coeff b * X.unit k) * p v) = _
  exact Finsupp.sum_single_index (by simp)

theorem potentialSum_stabilizer (v : V) (s : X.sub (MulAction.stabilizer G v)) :
    X.potentialSum f p v s = p v * f s - f s * p v := by
  obtain ⟨b, hb⟩ := X.sub_subset_termSet _ s.2
  rw [← hb, map_finsuppSum, map_finsuppSum, Finsupp.mul_sum, Finsupp.sum_mul]
  unfold Finsupp.sum
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun g _ => by
    dsimp only
    rw [potentialSum_term, show (g : G) • v = v from g.2]

theorem exists_potential_hom [Nonempty V]
    (hp : ∀ (u : X.homogeneousUnits ⊤) (x y : V),
      p ((X.degree ⊤ u : G) • x) * f (X.homogeneousValue u) - f (X.homogeneousValue u) * p x =
      p ((X.degree ⊤ u : G) • y) * f (X.homogeneousValue u) - f (X.homogeneousValue u) * p y) :
    ∃ l : X.R →+* TrivSqZeroExt S S, (∀ a, (l a).fst = f a) ∧
      (∀ a v, (l a).snd = X.potentialSum f p v a) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  let δ := X.potentialSum f p v
  have he (g : G) (a : K) (y : V) : δ (X.coeff a * X.unit g) =
      p (g • y) * f (X.coeff a * X.unit g) - f (X.coeff a * X.unit g) * p y := by
    unfold δ
    rw [potentialSum_term]
    by_cases h : a = 0
    · simp [h]
    have hh := hp (X.termUnit ⊤ a h (Subgroup.mem_top g)) v y
    rwa [X.degree_termUnit, X.homogeneousValue_termUnit] at hh
  have hδ (a b : X.R) : δ (a * b) = f a * δ b + δ a * f b := by
    obtain ⟨s, rfl⟩ := X.bijective.2 a
    rw [Finsupp.sum_mul, map_finsuppSum, map_finsuppSum, map_finsuppSum, Finsupp.sum_mul,
      Finsupp.sum_mul]
    unfold Finsupp.sum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    obtain ⟨t, rfl⟩ := X.bijective.2 b
    dsimp only
    rw [Finsupp.mul_sum, map_finsuppSum, map_finsuppSum, map_finsuppSum, Finsupp.mul_sum,
      Finsupp.mul_sum]
    unfold Finsupp.sum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    obtain ⟨c, hc⟩ := X.exists_term_mul_term (s g) (t h) g h
    dsimp only
    rw [hc, he _ _ v, he h _ v, he g _ (h • v), ← hc, map_mul, mul_smul,
      mul_sub, sub_mul, mul_assoc, mul_assoc, mul_assoc]
    abel
  have h1 : δ 1 = 0 := by
    have hh := hδ 1 1
    rw [one_mul, map_one f, one_mul, mul_one] at hh
    exact (add_left_cancel (show δ 1 + δ 1 = δ 1 + 0 from hh.symm.trans (add_zero _).symm))
  let l : X.R →+* TrivSqZeroExt S S :=
    { toFun := fun a => (f a, δ a)
      map_zero' := TrivSqZeroExt.ext (map_zero f) (map_zero δ)
      map_one' := TrivSqZeroExt.ext (map_one f) h1
      map_add' := fun a b => TrivSqZeroExt.ext (map_add f a b) (map_add δ a b)
      map_mul' := fun a b => TrivSqZeroExt.ext (map_mul f a b) (hδ a b) }
  refine ⟨l, fun _ => rfl, fun a y => ?_⟩
  change δ a = _
  obtain ⟨s, rfl⟩ := X.bijective.2 a
  rw [map_finsuppSum, map_finsuppSum]
  exact Finset.sum_congr rfl fun g _ => (he _ _ y).trans (X.potentialSum_term f p y _ _).symm

end B0192.CrossedProduct
