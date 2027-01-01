module

public import B0199.Moment.Cube.GlobalLiftLaw

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset
open B0199.Moment.Algebra (Cube cornerSet mobius)

variable {D : Datum}

theorem toResidue_inverse_of_label {T : Set (SpaceP D.p D.n)} {x : SpaceP D.p D.n}
    (hx : x ∈ Lat D T) (a : ℕ) (y z : Lat D T)
    (hz : (z : SpaceP D.p D.n) = (D.Z ^ a - 1) (y : SpaceP D.p D.n))
    (h2 : toResidue D T 2 x = Submodule.Quotient.mk z) :
    toResidue D T 1 (Ring.inverse (lam D) x) = a • Submodule.Quotient.mk y := by
  obtain ⟨u, hu, hue⟩ := (toResidue_eq_iff hx z.2).mp (h2.trans (toResidue_of_mem z.2).symm)
  have hc : ∀ b : ℕ, (∑ i ∈ range b, D.Z ^ i) * lam D = lam D * ∑ i ∈ range b, D.Z ^ i := by
    intro b
    have h := (lam_pow_commute_Z_sum (D := D) 1 b).eq
    rw [pow_one] at h
    exact h.symm
  set s := (∑ i ∈ range a, D.Z ^ i) (y : SpaceP D.p D.n) with hs_def
  have hs : s ∈ Lat D T := sum_Z_pow_mem D T a _ y.2
  have hzs : (z : SpaceP D.p D.n) = lam D s := by
    rw [hz, Z_pow_sub_one_eq, hc, mul_apply_eq_comp]
  have hx' : x = lam D (s + lam D u) := by
    have e : x = z + (lam D ^ 2) u := by rw [← hue]; abel
    rw [e, hzs, map_add, pow_two, mul_apply_eq_comp]
  rw [hx', show Ring.inverse (lam D) (lam D (s + lam D u)) = s + lam D u from lamInv_lam _]
  have hlu : lam D u ∈ Lat D T := lat_lam D T u hu
  rw [toResidue_add hs hlu, (toResidue_eq_zero_iff hlu).mpr ⟨u, hu, by rw [pow_one]⟩, add_zero]
  have hay : a • (y : SpaceP D.p D.n) ∈ Lat D T := nsmul_mem y.2 a
  have hsa : InLamPow D T 1 (s - a • (y : SpaceP D.p D.n)) := by
    rw [← mem_lamPowSet_iff]
    have e : s - a • (y : SpaceP D.p D.n) =
        ∑ i ∈ range a, (D.Z ^ i - 1) (y : SpaceP D.p D.n) := by
      simp only [hs_def, LinearMap.sum_apply, LinearMap.sub_apply, one_apply_eq_self,
        sum_sub_distrib, sum_const, card_range]
    rw [e]
    refine sum_mem fun i _ => ?_
    rw [mem_lamPowSet_iff, Z_pow_sub_one_eq, hc, mul_apply_eq_comp]
    exact ⟨_, sum_Z_pow_mem D T i _ y.2, by rw [pow_one]⟩
  rw [(toResidue_eq_iff hs hay).mpr hsa, toResidue_of_mem hay]
  exact map_nsmul (Submodule.mkQ (lamLat D T 1)) a y

theorem cornerSet_update {S : Type} [Fintype S] [DecidableEq S] (s : S) :
    cornerSet (Function.update (fun _ => false) s true) = {s} := by
  ext i
  by_cases h : i = s
  · subst h
    simp [cornerSet]
  · simp [cornerSet, h]

theorem mobius_singleton {S M : Type} [Fintype S] [DecidableEq S] [AddCommGroup M]
    (X : Cube S → M) (s : S) :
    mobius X {s} = X (Function.update (fun _ => false) s true) - X fun _ => false := by
  have e := Algebra.cube_eq_sum_mobius X (Function.update (fun _ => false) s true)
  rw [cornerSet_update, ← insert_empty, sum_powerset_insert (by simp), powerset_empty,
    sum_singleton, sum_singleton, insert_empty, mobius_empty] at e
  rw [e]
  abel

variable {d : LowDatum D} {m : ℕ}

theorem selTau_mem_inertia (hT : Local.TameGeneratorP) (hS : Arith.EnlargedSetSpec)
    {q : PrimeIdeal D.F} (hq : q ∉ enlargedSet D) : selTau D q ∈ inertiaAt D q :=
  (hT D q fun h => hq ((hS D).2.1 q h)).1.1

theorem c_unselected (hT : Local.TameGeneratorP) (hS : Arith.EnlargedSetSpec)
    (Q : CubeData D d m)
    (hχI : ∀ q, q ∉ enlargedSet D → q ∉ Q.inactive → ∀ ε, (∀ s, q ≠ Q.cand s (ε s)) →
      ∀ k ∈ inertiaAt D q, (Q.χ ε).1 k = 1)
    (s : Position m) (ν : Bool) (ε : Cube (Position m)) (h : ε s ≠ ν) :
    Q.c ε (selTau D (Q.cand s ν)) = 0 := by
  have hq := Q.cand_not_enlarged s ν
  have hτ := selTau_mem_inertia hT hS hq
  have hχ : ∀ k ∈ inertiaAt D (Q.cand s ν), (Q.χ ε).1 k = 1 :=
    hχI _ hq (Q.cand_not_inactive s ν) ε fun s' e => by
      have h' := @Q.cand_injective (s, ν) (s', ε s') e
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      exact h rfl
  exact localAllowed_inertia (Q.cand_not_bad s ν) hχ ((Q.c_mem ε).2.2 (.inl (Q.cand s ν)))
    ⟨_, inertia_le_decomposition _ hτ⟩ hτ

theorem mobius_selTau (hT : Local.TameGeneratorP) (hS : Arith.EnlargedSetSpec)
    (Q : CubeData D d m)
    (hχI : ∀ q, q ∉ enlargedSet D → q ∉ Q.inactive → ∀ ε, (∀ s, q ≠ Q.cand s (ε s)) →
      ∀ k ∈ inertiaAt D q, (Q.χ ε).1 k = 1)
    (s : Position m) (ν : Bool) (J : Finset (Position m)) (hJ : J.Nonempty) :
    toResidue D d.lattice 1 ((Ring.inverse (lam D) ^ J.card)
      (mobius (fun ε => residueLift D d.lattice (Q.c ε (selTau D (Q.cand s ν)))) J)) =
      if J = {s} then (if ν then (Q.γ s).val • Q.label s else -((Q.γ s).val • Q.label s))
      else 0 := by
  classical
  have h2m : 2 ≤ m - 1 := by have := Q.three_le; omega
  set τ := selTau D (Q.cand s ν) with hτ
  have hsel : ∀ ε ε' : Cube (Position m), ε s = ν → ε' s = ν → Q.c ε τ = Q.c ε' τ := by
    intro ε ε' h h'
    have e := Q.c_tame s ε ε'
    rw [h, h'] at e
    exact e
  have hun := fun ε (h : ε s ≠ ν) => c_unselected hT hS Q hχI s ν ε h
  by_cases hJs : J = {s}
  · subst hJs
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), card_singleton, pow_one, mobius_singleton]
    obtain ⟨y, z, hyz, hz, hy⟩ := Q.label_value s (fun _ => ν)
    have hx : residueLift D d.lattice (Q.c (Function.update (fun _ => false) s true) τ) -
        residueLift D d.lattice (Q.c (fun _ => false) τ) ∈ Lat D d.lattice :=
      sub_mem (residueLift_mem _) (residueLift_mem _)
    have h2 : toResidue D d.lattice 2
        (residueLift D d.lattice (Q.c (Function.update (fun _ => false) s true) τ) -
          residueLift D d.lattice (Q.c (fun _ => false) τ)) =
        residueMap D d.lattice h2m (Q.c (Function.update (fun _ => false) s true) τ) -
          residueMap D d.lattice h2m (Q.c (fun _ => false) τ) := by
      rw [toResidue_sub (residueLift_mem _) (residueLift_mem _), toResidue_residueLift_map h2m,
        toResidue_residueLift_map h2m]
    cases ν
    · have h3 : toResidue D d.lattice 2
          (residueLift D d.lattice (Q.c (Function.update (fun _ => false) s true) τ) -
            residueLift D d.lattice (Q.c (fun _ => false) τ)) =
          Submodule.Quotient.mk (-z) := by
        rw [h2, hun _ (by simp), hsel (fun _ => false) (fun _ => false) rfl rfl, map_zero,
          zero_sub, Submodule.Quotient.mk_neg]
        exact congrArg Neg.neg hz
      rw [toResidue_inverse_of_label hx (Q.γ s).val (-y) (-z)
        (by simp only [NegMemClass.coe_neg, hyz, map_neg]) h3, hy]
      simp only [Bool.false_eq_true, ↓reduceIte, Submodule.Quotient.mk_neg, smul_neg]
    · have h3 : toResidue D d.lattice 2
          (residueLift D d.lattice (Q.c (Function.update (fun _ => false) s true) τ) -
            residueLift D d.lattice (Q.c (fun _ => false) τ)) =
          Submodule.Quotient.mk z := by
        rw [h2, hun (fun _ => false) (by simp), hsel _ (fun _ => true) (by simp) rfl, map_zero,
          sub_zero]
        exact hz
      rw [toResidue_inverse_of_label hx (Q.γ s).val y z hyz h3, hy]
      simp only [↓reduceIte]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hJs)]
    obtain ⟨s', hs'J, hs's⟩ : ∃ s' ∈ J, s' ≠ s := by
      by_contra hcon
      simp only [not_exists, not_and, ne_eq, not_not] at hcon
      obtain ⟨t, ht⟩ := hJ
      apply hJs
      refine eq_singleton_iff_unique_mem.mpr ⟨?_, hcon⟩
      rwa [← hcon t ht]
    have hind : ∀ (ε : Cube (Position m)) (b : Bool),
        residueLift D d.lattice (Q.c (Function.update ε s' b) τ) =
          residueLift D d.lattice (Q.c ε τ) := by
      intro ε b
      have e : Function.update ε s' b s = ε s := Function.update_of_ne hs's.symm _ _
      by_cases h : ε s = ν
      · rw [hsel (Function.update ε s' b) ε (e.trans h) h]
      · rw [hun _ (by rw [e]; exact h), hun ε h]
    rw [mobius_eq_zero_of_indep _ J s' hs'J hind, map_zero, toResidue_of_mem (zero_mem _)]
    rfl

end B0199.Moment.Cube
