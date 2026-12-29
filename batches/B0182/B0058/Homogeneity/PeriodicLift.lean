module

public import B0058.Homogeneity.Obstruction

@[expose] public section

namespace B0058

open Finset Function

theorem update_unitVector_self {n : ℕ} (i : Fin n) : Function.update (unitVector i) i 0 = 0 := by
  funext l
  by_cases hl : l = i
  · subst hl
    simp
  · simp [unitVector, hl]

namespace Nilspace

variable {X : Type*} {N : Nilspace X} {m : ℕ}

section

variable {hk : N.IsStep (m + 1)} {p : ℕ} {s : ℕ}

theorem periodForm_eq_of_slab (H : PeriodDifferenceDegreeLT hk p (s + 1)) (hp : p.Prime)
    (hτ : ∀ τ : N.StructureGroup m hk, p • τ = 0) (hs : m + 2 - p ≤ s)
    (hPlanes : (N.factor m).ExtendsFromPlanes p) {f f' : (Fin (s + 1) → ℤ) → X}
    (hf : N.IsPolynomialMap f) (hf' : N.IsPolynomialMap f')
    (hfp : IsPeriodic p (fun x => N.factorMap m (f x)))
    (hf'p : IsPeriodic p (fun x => N.factorMap m (f' x))) (i : Fin (s + 1))
    (hff' : ∀ x ∈ slab [i], N.factorMap m (f x) = N.factorMap m (f' x)) :
    periodForm hk p f (fun j => unitVector j) = periodForm hk p f' (fun j => unitVector j) := by
  obtain ⟨c, hc, hcp, hc1, hc2, hc3⟩ :=
    hPlanes (s + 1) i _ _ (hf.factorMap m) (hf'.factorMap m) hfp hf'p hff'
  obtain ⟨F, hF, hFc⟩ := exists_lift hk hc
  have hFp : IsPeriodic p (fun x => N.factorMap m (F x)) := by
    rw [show (fun x => N.factorMap m (F x)) = c from funext hFc]
    exact hcp
  set L1 := snocHom (AddMonoidHom.id (Fin (s + 1) → ℤ)) 0 with hL1
  set L2 := snocHom (coordinateProjection i) (Pi.evalAddMonoidHom (fun _ => ℤ) i) with hL2
  set L3 := snocHom (AddMonoidHom.id (Fin (s + 1) → ℤ)) (Pi.evalAddMonoidHom (fun _ => ℤ) i)
    with hL3
  set M := coordinateProjection i with hM
  set e : Fin (s + 1) → Fin (s + 1) → ℤ := fun j => unitVector j with he
  have h1 : periodForm hk p f e = periodForm hk p F (fun j => L1 (e j)) := by
    rw [← periodForm_comp_affine H hF hFp L1 0]
    refine periodForm_lift hp hτ hs (hF.comp_affine L1 0) hf (fun x => ?_)
      (hFp.comp_affine L1 0) e
    show N.factorMap m (F (L1 x + 0)) = N.factorMap m (f x)
    rw [hFc, add_zero]
    exact hc1 x
  have h3 : periodForm hk p f' e = periodForm hk p F (fun j => L3 (e j)) := by
    rw [← periodForm_comp_affine H hF hFp L3 (Fin.snoc 0 (-1))]
    refine periodForm_lift hp hτ hs (hF.comp_affine L3 _) hf' (fun x => ?_)
      (hFp.comp_affine L3 _) e
    show N.factorMap m (F (L3 x + Fin.snoc 0 (-1))) = N.factorMap m (f' x)
    rw [hFc, ← snoc_sub_one_eq]
    exact hc3 x
  have h2 : periodForm hk p F (fun j => L2 (e j)) = 0 := by
    have hl : ∀ x, N.factorMap m (f (M x + 0)) = N.factorMap m (F (L2 x + 0)) := by
      intro x
      rw [hFc, add_zero, add_zero]
      exact (hc2 x).symm
    rw [← periodForm_comp_affine H hF hFp L2 0,
      periodForm_lift hp hτ hs (hf.comp_affine M 0) (hF.comp_affine L2 0) hl
        (hfp.comp_affine M 0) e,
      periodForm_comp_affine H hf hfp M 0]
    have hvM : (fun j => M (e j)) = Function.update (fun j => M (e j)) i 0 := by
      funext j
      by_cases hj : j = i
      · rw [hj, Function.update_self]
        exact update_unitVector_self i
      · rw [Function.update_of_ne hj]
    rw [hvM]
    exact periodForm_update_zero H hf hfp _ i
  have hv3 : (fun j => L3 (e j)) =
      Function.update (fun j => L1 (e j)) i (L1 (e i) + L2 (e i)) := by
    funext j
    by_cases hj : j = i
    · rw [hj, Function.update_self]
      funext l
      refine Fin.lastCases ?_ (fun l' => ?_) l
      · simp [hL1, hL2, hL3, he, snocHom_apply, unitVector]
      · by_cases hl : l' = i <;>
          simp [hL1, hL2, hL3, hM, he, snocHom_apply, coordinateProjection_apply, unitVector, hl]
    · rw [Function.update_of_ne hj]
      simp [hL1, hL3, he, snocHom_apply, unitVector_apply_of_ne (Ne.symm hj)]
  have hv2 : (fun j => L2 (e j)) = Function.update (fun j => L1 (e j)) i (L2 (e i)) := by
    funext j
    by_cases hj : j = i
    · rw [hj, Function.update_self]
    · rw [Function.update_of_ne hj]
      simp [hL1, hL2, hM, he, snocHom_apply, coordinateProjection_apply,
        update_zero_of_eq_zero (unitVector_apply_of_ne (Ne.symm hj)),
        unitVector_apply_of_ne (Ne.symm hj)]
  have hv1 : (fun j => L1 (e j)) = Function.update (fun j => L1 (e j)) i (L1 (e i)) :=
    (Function.update_eq_self i _).symm
  rw [h3, hv3, periodForm_update_add H hF hFp, ← hv1, ← hv2, h2, add_zero, h1]

theorem periodForm_eq_of_slab_list (H : PeriodDifferenceDegreeLT hk p (s + 1)) (hp : p.Prime)
    (hτ : ∀ τ : N.StructureGroup m hk, p • τ = 0) (hs : m + 2 - p ≤ s)
    (hPlanes : (N.factor m).ExtendsFromPlanes p) (hSlabs : (N.factor m).ExtendsFromSlabs p) :
    ∀ (l : List (Fin (s + 1))) (i : Fin (s + 1)) (f f' : (Fin (s + 1) → ℤ) → X),
      N.IsPolynomialMap f → N.IsPolynomialMap f' →
      IsPeriodic p (fun x => N.factorMap m (f x)) →
      IsPeriodic p (fun x => N.factorMap m (f' x)) →
      (∀ x ∈ slab (i :: l), N.factorMap m (f x) = N.factorMap m (f' x)) →
      periodForm hk p f (fun j => unitVector j) = periodForm hk p f' (fun j => unitVector j)
  | [], i, _, _, hf, hf', hfp, hf'p, hff' =>
    periodForm_eq_of_slab H hp hτ hs hPlanes hf hf' hfp hf'p i hff'
  | j :: l, i, f, f', hf, hf', hfp, hf'p, hff' => by
    obtain ⟨c, hc, hcp, hc1, hc2⟩ :=
      hSlabs (s + 1) i (j :: l) _ _ (hf.factorMap m) (hf'.factorMap m) hfp hf'p hff'
    obtain ⟨F, hF, hFc⟩ := exists_lift hk hc
    have hFp : IsPeriodic p (fun x => N.factorMap m (F x)) := by
      rw [show (fun x => N.factorMap m (F x)) = c from funext hFc]
      exact hcp
    rw [periodForm_eq_of_slab H hp hτ hs hPlanes hf hF hfp hFp i (fun x hx => by
        rw [hFc]
        exact (hc1 x hx).symm),
      periodForm_eq_of_slab_list H hp hτ hs hPlanes hSlabs l j F f' hF hf' hFp hf'p
        (fun x hx => by
          rw [hFc]
          exact hc2 x hx)]

theorem periodForm_eq_zero (H : PeriodDifferenceDegreeLT hk p (s + 1)) (hp : p.Prime)
    (hτ : ∀ τ : N.StructureGroup m hk, p • τ = 0) (hs : m + 2 - p ≤ s) (hsm : s ≤ m)
    (hw : N.IsWeaklyHomogeneousInDimension p (m + 1))
    (hPlanes : (N.factor m).ExtendsFromPlanes p) (hSlabs : (N.factor m).ExtendsFromSlabs p)
    {f : (Fin (s + 1) → ℤ) → X} (hf : N.IsPolynomialMap f)
    (hfp : IsPeriodic p (fun x => N.factorMap m (f x))) :
    periodForm hk p f (fun j => unitVector j) = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcube : (fun v : Fin (s + 1) → Fin 2 => f (fun i => ((v i : ℕ) : ℤ))) ∈ N.cube (s + 1) := by
    have heq : (fun v : Fin (s + 1) → Fin 2 => f (fun i => ((v i : ℕ) : ℤ))) =
        fun v => f (parallelepiped 0 (fun j => unitVector j) v) :=
      funext fun v => by rw [cast_vertex_eq_parallelepiped]
    rw [heq]
    exact hf (s + 1) 0 _
  obtain ⟨φ, hφ, hφc⟩ := (hw.mono (by omega : s + 1 ≤ m + 1)) _ hcube
  have hβ : N.IsPolynomialMap (fun x : Fin (s + 1) → ℤ => φ (fun i => (x i : ZMod p))) :=
    isPolynomialMap_zmod_iff.1 (isMorphism_degree_one_iff.1 hφ)
  have hβp : IsPeriodic p (fun x : Fin (s + 1) → ℤ => φ (fun i => (x i : ZMod p))) := by
    intro x j
    show φ (fun l => (((x + (p : ℤ) • unitVector j) l : ℤ) : ZMod p)) =
      φ (fun l => ((x l : ℤ) : ZMod p))
    congr 1
    funext l
    simp [unitVector]
  have hagree : ∀ x ∈ slab (0 :: List.finRange (s + 1)),
      N.factorMap m (f x) = N.factorMap m (φ (fun i => ((x i : ℤ) : ZMod p))) := by
    intro x hx
    set v : Fin (s + 1) → Fin 2 := fun i => if x i = 0 then 0 else 1
    have hxv : (fun i => ((v i : ℕ) : ℤ)) = x := by
      funext i
      rcases hx i (List.mem_cons.2 (Or.inr (List.mem_finRange i))) with h | h <;> simp [v, h]
    have hβx : φ (fun i => ((x i : ℤ) : ZMod p)) = f x := by
      rw [← hxv]
      simp only [Int.cast_natCast]
      rw [hφc v]
    rw [hβx]
  rw [periodForm_eq_of_slab_list H hp hτ hs hPlanes hSlabs (List.finRange (s + 1)) 0 f _ hf hβ
    hfp (hβp.factorMap m) hagree]
  exact periodForm_of_isPeriodic hβp _

theorem periodDifferenceDegreeLT_of_succ (hp : p.Prime)
    (hτ : ∀ τ : N.StructureGroup m hk, p • τ = 0)
    (hw : N.IsWeaklyHomogeneousInDimension p (m + 1))
    (hPlanes : (N.factor m).ExtendsFromPlanes p) (hSlabs : (N.factor m).ExtendsFromSlabs p)
    (hs : m + 2 - p ≤ s) (hsm : s ≤ m) (H : PeriodDifferenceDegreeLT hk p (s + 1)) :
    PeriodDifferenceDegreeLT hk p s := by
  intro n f hf hfp u
  rw [isPolynomialLT_iff]
  intro v x
  rw [iteratedDiff_periodDifference_eq H hf hfp v u x]
  set w : Fin (s + 1) → Fin n → ℤ := Fin.snoc v u with hw'
  let L : (Fin (s + 1) → ℤ) →+ (Fin n → ℤ) := AddMonoidHom.mk' (fun t => ∑ j, t j • w j)
    (fun t t' => by simp [add_smul, Finset.sum_add_distrib])
  have hL : ∀ j, L (unitVector j) = w j := by
    intro j
    show ∑ k, unitVector j k • w k = w j
    rw [Finset.sum_eq_single j]
    · simp [unitVector]
    · intro k _ hkj
      simp [unitVector, hkj]
    · simp
  have h0 := periodForm_eq_zero H hp hτ hs hsm hw hPlanes hSlabs (hf.comp_affine L 0)
    (hfp.comp_affine L 0)
  rw [periodForm_comp_affine H hf hfp L 0, show (fun j => L (unitVector j)) = w from funext hL]
    at h0
  unfold periodForm at h0
  simpa [hw'] using h0

end

theorem periodDifferenceDegreeLT_prime (hk : N.IsStep (m + 1)) {p : ℕ} (hp : p.Prime)
    (hτ : ∀ τ : N.StructureGroup m hk, p • τ = 0)
    (hw : N.IsWeaklyHomogeneousInDimension p (m + 1))
    (hPlanes : (N.factor m).ExtendsFromPlanes p) (hSlabs : (N.factor m).ExtendsFromSlabs p) :
    PeriodDifferenceDegreeLT hk p (m + 2 - p) := by
  have hp2 := hp.two_le
  have base : PeriodDifferenceDegreeLT hk p (m + 1) := fun n f hf hfp u =>
    isPolynomialLT_periodDifference hk hf hfp u
  have key : ∀ t, t ≤ m + 1 → m + 2 - p ≤ m + 1 - t →
      PeriodDifferenceDegreeLT hk p (m + 1 - t) := by
    intro t
    induction t with
    | zero =>
      intro _ _
      simpa using base
    | succ t ih =>
      intro ht hpt
      have h' := ih (by omega) (by omega)
      rw [show m + 1 - t = m + 1 - (t + 1) + 1 by omega] at h'
      exact periodDifferenceDegreeLT_of_succ hp hτ hw hPlanes hSlabs (by omega) (by omega) h'
  have := key (m + 1 - (m + 2 - p)) (by omega) (by omega)
  rwa [show m + 1 - (m + 1 - (m + 2 - p)) = m + 2 - p by omega] at this

theorem hasPeriodicLifts (hk : N.IsStep (m + 1)) {p : ℕ} (hp : p.Prime)
    (hτ : ∀ τ : N.StructureGroup m hk, p • τ = 0)
    (hw : N.IsWeaklyHomogeneousInDimension p (m + 1))
    (hPlanes : (N.factor m).ExtendsFromPlanes p) (hSlabs : (N.factor m).ExtendsFromSlabs p) :
    N.HasPeriodicLifts p m := by
  intro n b hb hbp
  obtain ⟨f, hf, hfb⟩ := exists_lift hk hb
  have hfp : IsPeriodic p (fun x => N.factorMap m (f x)) := by
    rw [show (fun x => N.factorMap m (f x)) = b from funext hfb]
    exact hbp
  have hR := periodDifferenceDegreeLT_prime hk hp hτ hw hPlanes hSlabs n f hf hfp
  have hc : ∀ i j : Fin n,
      fwdDiff ((p : ℤ) • unitVector j) (periodDifference hk p f (unitVector i)) =
      fwdDiff ((p : ℤ) • unitVector i) (periodDifference hk p f (unitVector j)) := by
    intro i j
    funext x
    have c1 := periodDifference_add (hk := hk) hfp (unitVector i) (unitVector j) x
    have c2 := periodDifference_add (hk := hk) hfp (unitVector j) (unitVector i) x
    rw [add_comm (unitVector j)] at c2
    have c3 := c1.symm.trans c2
    show periodDifference hk p f (unitVector i) (x + (p : ℤ) • unitVector j) -
        periodDifference hk p f (unitVector i) x =
      periodDifference hk p f (unitVector j) (x + (p : ℤ) • unitVector i) -
        periodDifference hk p f (unitVector j) x
    calc _ = (periodDifference hk p f (unitVector i) (x + (p : ℤ) • unitVector j) +
          periodDifference hk p f (unitVector j) x) -
          periodDifference hk p f (unitVector i) x - periodDifference hk p f (unitVector j) x := by
          abel
      _ = (periodDifference hk p f (unitVector j) (x + (p : ℤ) • unitVector i) +
          periodDifference hk p f (unitVector i) x) -
          periodDifference hk p f (unitVector i) x - periodDifference hk p f (unitVector j) x := by
          rw [c3]
      _ = _ := by abel
  obtain ⟨P, hP, hPd⟩ := exists_fwdDiff_prime_smul_eq hp hτ (r := m + 2)
    (fun i => periodDifference hk p f (unitVector i)) (fun i => hR _) hc
  refine ⟨fun x => (-P x) +ᵥ f x, isPolynomialMap_vadd hP.neg hf, fun x i => ?_, fun x => ?_⟩
  · have h1 : f (x + (p : ℤ) • unitVector i) =
        periodDifference hk p f (unitVector i) x +ᵥ f x :=
      (difference_vadd (rel_add_prime_smul hfp x _)).symm
    have h2 : P (x + (p : ℤ) • unitVector i) = P x + periodDifference hk p f (unitVector i) x := by
      have := congrFun (hPd i) x
      simp only [fwdDiff] at this
      rw [← this]
      abel
    show (-P (x + (p : ℤ) • unitVector i)) +ᵥ f (x + (p : ℤ) • unitVector i) = (-P x) +ᵥ f x
    rw [h1, h2, vadd_vadd]
    congr 1
    abel
  · show N.factorMap m ((-P x) +ᵥ f x) = b x
    rw [← hfb x]
    exact (factorMap_eq_iff.2 (StructureGroup.rel_vadd _ _)).symm

end Nilspace

end B0058
