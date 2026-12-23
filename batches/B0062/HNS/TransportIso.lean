module

public import HNS.ClusterSystem

/-!
# Transport of cluster groups, algebraic part

`TransportData X X'` lists what a transport `tr` of permutations between two
cluster systems, with a transport `tr'` back, has to satisfy.  Every property is
stated in the form in which the cluster groups see it: a bound on a defect, or
`5 * pdist _ _ ≤ card`, which is equality of classes.

`TransportData.exists_iso` then gives an isomorphism `ψ : X.H ≃* X'.H` with
`ψ (cls p) = cls p'` whenever `p` has defect at most `T₀` and `tr p` is close to
`p'`.  No estimate is used in this file.
-/

@[expose] public section

namespace HNS

variable {V V' ι : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
  [Fintype ι]

/-- What a transport between two cluster systems has to satisfy. -/
structure TransportData (X : ClusterSystem V ι) (X' : ClusterSystem V' ι) where
  /-- the transport -/
  tr : Equiv.Perm V → Equiv.Perm V'
  /-- the transport back -/
  tr' : Equiv.Perm V' → Equiv.Perm V
  /-- the small tolerance on the source -/
  T₀ : ℕ
  /-- the small tolerance on the target -/
  T₀' : ℕ
  hT : 2 * T₀ ≤ X.tol
  hT' : 2 * T₀' ≤ X'.tol
  rep : ∀ p, defect X.ρ p ≤ X.tol →
    ∃ q, defect X.ρ q ≤ T₀ ∧ 5 * pdist p q ≤ Fintype.card V
  rep' : ∀ p', defect X'.ρ p' ≤ X'.tol →
    ∃ q', defect X'.ρ q' ≤ T₀' ∧ 5 * pdist p' q' ≤ Fintype.card V'
  tr_defect : ∀ p, defect X.ρ p ≤ 2 * T₀ → 2 * defect X'.ρ (tr p) ≤ X'.tol
  tr'_defect : ∀ p', defect X'.ρ p' ≤ 2 * T₀' → 2 * defect X.ρ (tr' p') ≤ X.tol
  tr_close : ∀ p q, defect X.ρ p ≤ 2 * T₀ → defect X.ρ q ≤ 2 * T₀ →
    5 * pdist p q ≤ Fintype.card V → 5 * pdist (tr p) (tr q) ≤ Fintype.card V'
  tr_mul : ∀ p q, defect X.ρ p ≤ T₀ → defect X.ρ q ≤ T₀ →
    5 * pdist (tr (p * q)) (tr p * tr q) ≤ Fintype.card V'
  round : ∀ p q', defect X.ρ p ≤ T₀ → defect X'.ρ q' ≤ T₀' →
    5 * pdist (tr p) q' ≤ Fintype.card V' → 5 * pdist (tr' q') p ≤ Fintype.card V
  round' : ∀ p' q, defect X'.ρ p' ≤ T₀' → defect X.ρ q ≤ T₀ →
    5 * pdist (tr' p') q ≤ Fintype.card V → 5 * pdist (tr q) p' ≤ Fintype.card V'

namespace TransportData

variable {X : ClusterSystem V ι} {X' : ClusterSystem V' ι} (Tr : TransportData X X')

theorem le_tol {p : Equiv.Perm V} (hp : defect X.ρ p ≤ Tr.T₀) : defect X.ρ p ≤ X.tol :=
  le_trans hp (le_trans (Nat.le_mul_of_pos_left _ (by norm_num)) Tr.hT)

theorem le_two {p : Equiv.Perm V} (hp : defect X.ρ p ≤ Tr.T₀) : defect X.ρ p ≤ 2 * Tr.T₀ :=
  le_trans hp (Nat.le_mul_of_pos_left _ (by norm_num))

theorem le_tol' {p' : Equiv.Perm V'} (hp : defect X'.ρ p' ≤ Tr.T₀') :
    defect X'.ρ p' ≤ X'.tol :=
  le_trans hp (le_trans (Nat.le_mul_of_pos_left _ (by norm_num)) Tr.hT')

theorem le_two' {p' : Equiv.Perm V'} (hp : defect X'.ρ p' ≤ Tr.T₀') :
    defect X'.ρ p' ≤ 2 * Tr.T₀' :=
  le_trans hp (Nat.le_mul_of_pos_left _ (by norm_num))

theorem tr_tol {p : Equiv.Perm V} (hp : defect X.ρ p ≤ 2 * Tr.T₀) :
    defect X'.ρ (Tr.tr p) ≤ X'.tol := by
  have := Tr.tr_defect p hp
  omega

theorem tr'_tol {p' : Equiv.Perm V'} (hp : defect X'.ρ p' ≤ 2 * Tr.T₀') :
    defect X.ρ (Tr.tr' p') ≤ X.tol := by
  have := Tr.tr'_defect p' hp
  omega

/-- Every class has a representative of small defect. -/
theorem exists_smallRep (x : X.H) :
    ∃ q : Equiv.Perm V, ∃ hq : defect X.ρ q ≤ Tr.T₀, X.cls q (Tr.le_tol hq) = x := by
  obtain ⟨p, hp, rfl⟩ := X.exists_rep x
  obtain ⟨q, hq, hclose⟩ := Tr.rep p hp
  refine ⟨q, hq, ?_⟩
  rw [X.cls_eq_iff, pdist_comm]
  exact hclose

theorem exists_smallRep' (y : X'.H) :
    ∃ q' : Equiv.Perm V', ∃ hq : defect X'.ρ q' ≤ Tr.T₀', X'.cls q' (Tr.le_tol' hq) = y := by
  obtain ⟨p, hp, rfl⟩ := X'.exists_rep y
  obtain ⟨q, hq, hclose⟩ := Tr.rep' p hp
  refine ⟨q, hq, ?_⟩
  rw [X'.cls_eq_iff, pdist_comm]
  exact hclose

/-- A chosen representative of small defect. -/
noncomputable def smallRep (x : X.H) : Equiv.Perm V := (Tr.exists_smallRep x).choose

theorem smallRep_defect (x : X.H) : defect X.ρ (Tr.smallRep x) ≤ Tr.T₀ :=
  (Tr.exists_smallRep x).choose_spec.choose

theorem cls_smallRep (x : X.H) :
    X.cls (Tr.smallRep x) (Tr.le_tol (Tr.smallRep_defect x)) = x :=
  (Tr.exists_smallRep x).choose_spec.choose_spec

/-- A chosen representative of small defect on the target. -/
noncomputable def smallRep' (y : X'.H) : Equiv.Perm V' := (Tr.exists_smallRep' y).choose

theorem smallRep'_defect (y : X'.H) : defect X'.ρ (Tr.smallRep' y) ≤ Tr.T₀' :=
  (Tr.exists_smallRep' y).choose_spec.choose

theorem cls_smallRep' (y : X'.H) :
    X'.cls (Tr.smallRep' y) (Tr.le_tol' (Tr.smallRep'_defect y)) = y :=
  (Tr.exists_smallRep' y).choose_spec.choose_spec

/-- The transport respects classes of permutations of defect at most `2 T₀`. -/
theorem cls_tr_congr {p q : Equiv.Perm V} (hp : defect X.ρ p ≤ 2 * Tr.T₀)
    (hq : defect X.ρ q ≤ 2 * Tr.T₀)
    (h : X.cls p (le_trans hp Tr.hT) = X.cls q (le_trans hq Tr.hT)) :
    X'.cls (Tr.tr p) (Tr.tr_tol hp) = X'.cls (Tr.tr q) (Tr.tr_tol hq) := by
  rw [X.cls_eq_iff] at h
  rw [X'.cls_eq_iff]
  exact Tr.tr_close p q hp hq h

/-- The map on classes. -/
noncomputable def toFun (x : X.H) : X'.H :=
  X'.cls (Tr.tr (Tr.smallRep x)) (Tr.tr_tol (Tr.le_two (Tr.smallRep_defect x)))

/-- The map back. -/
noncomputable def invFun (y : X'.H) : X.H :=
  X.cls (Tr.tr' (Tr.smallRep' y)) (Tr.tr'_tol (Tr.le_two' (Tr.smallRep'_defect y)))

/-- The value of the map on the class of any permutation of small defect. -/
theorem toFun_cls {p : Equiv.Perm V} (hp : defect X.ρ p ≤ Tr.T₀) :
    Tr.toFun (X.cls p (Tr.le_tol hp)) =
      X'.cls (Tr.tr p) (Tr.tr_tol (Tr.le_two hp)) := by
  unfold toFun
  apply Tr.cls_tr_congr (Tr.le_two (Tr.smallRep_defect _)) (Tr.le_two hp)
  exact Tr.cls_smallRep _

theorem toFun_mul (x y : X.H) : Tr.toFun (x * y) = Tr.toFun x * Tr.toFun y := by
  have hx := Tr.smallRep_defect x
  have hy := Tr.smallRep_defect y
  have hxy : defect X.ρ (Tr.smallRep x * Tr.smallRep y) ≤ 2 * Tr.T₀ := by
    have := SoficGroups.permutationCommutationDefect_mul_le X.ρ (Tr.smallRep x) (Tr.smallRep y)
    have h1 : defect X.ρ (Tr.smallRep x) ≤ Tr.T₀ := hx
    have h2 : defect X.ρ (Tr.smallRep y) ≤ Tr.T₀ := hy
    unfold defect at *
    omega
  -- the class of the product of the representatives is `x * y`
  have hprod : X.cls (Tr.smallRep x * Tr.smallRep y) (le_trans hxy Tr.hT) = x * y := by
    rw [← X.cls_mul _ _ (Tr.le_tol hx) (Tr.le_tol hy), Tr.cls_smallRep, Tr.cls_smallRep]
  -- so the transports of the two representatives of `x * y` are in one class
  have h1 : Tr.toFun (x * y) =
      X'.cls (Tr.tr (Tr.smallRep x * Tr.smallRep y)) (Tr.tr_tol hxy) := by
    unfold toFun
    apply Tr.cls_tr_congr (Tr.le_two (Tr.smallRep_defect _)) hxy
    rw [Tr.cls_smallRep, hprod]
  -- the transport of the product is close to the product of the transports
  have hdx := Tr.tr_defect _ (Tr.le_two hx)
  have hdy := Tr.tr_defect _ (Tr.le_two hy)
  have hmuldef : defect X'.ρ (Tr.tr (Tr.smallRep x) * Tr.tr (Tr.smallRep y)) ≤ X'.tol := by
    have := SoficGroups.permutationCommutationDefect_mul_le X'.ρ
      (Tr.tr (Tr.smallRep x)) (Tr.tr (Tr.smallRep y))
    unfold defect at *
    omega
  have h2 : X'.cls (Tr.tr (Tr.smallRep x * Tr.smallRep y)) (Tr.tr_tol hxy) =
      X'.cls (Tr.tr (Tr.smallRep x) * Tr.tr (Tr.smallRep y)) hmuldef := by
    rw [X'.cls_eq_iff]
    exact Tr.tr_mul _ _ hx hy
  rw [h1, h2, ← X'.cls_mul _ _ (Tr.tr_tol (Tr.le_two hx)) (Tr.tr_tol (Tr.le_two hy))]
  rfl

theorem invFun_toFun (x : X.H) : Tr.invFun (Tr.toFun x) = x := by
  have hx := Tr.smallRep_defect x
  have hq := Tr.smallRep'_defect (Tr.toFun x)
  -- the small representative of `toFun x` is close to the transport of `smallRep x`
  have hc := Tr.cls_smallRep' (Tr.toFun x)
  unfold toFun at hc
  rw [X'.cls_eq_iff, pdist_comm] at hc
  have hr := Tr.round (Tr.smallRep x) _ hx hq hc
  have hmain : Tr.invFun (Tr.toFun x) = X.cls (Tr.smallRep x) (Tr.le_tol hx) := by
    unfold invFun
    rw [X.cls_eq_iff]
    exact hr
  rw [hmain, Tr.cls_smallRep]

theorem toFun_invFun (y : X'.H) : Tr.toFun (Tr.invFun y) = y := by
  have hy := Tr.smallRep'_defect y
  have hq := Tr.smallRep_defect (Tr.invFun y)
  have hc := Tr.cls_smallRep (Tr.invFun y)
  unfold invFun at hc
  rw [X.cls_eq_iff, pdist_comm] at hc
  have hr := Tr.round' (Tr.smallRep' y) _ hy hq hc
  have hmain : Tr.toFun (Tr.invFun y) = X'.cls (Tr.smallRep' y) (Tr.le_tol' hy) := by
    unfold toFun
    rw [X'.cls_eq_iff]
    exact hr
  rw [hmain, Tr.cls_smallRep']

/-- **The transport isomorphism.** -/
theorem exists_iso : ∃ ψ : X.H ≃* X'.H,
    ∀ (p : Equiv.Perm V) (hp : defect X.ρ p ≤ Tr.T₀) (p' : Equiv.Perm V')
      (hp' : defect X'.ρ p' ≤ X'.tol),
      5 * pdist (Tr.tr p) p' ≤ Fintype.card V' →
        ψ (X.cls p (Tr.le_tol hp)) = X'.cls p' hp' := by
  refine ⟨{ toFun := Tr.toFun
            invFun := Tr.invFun
            left_inv := Tr.invFun_toFun
            right_inv := Tr.toFun_invFun
            map_mul' := Tr.toFun_mul }, ?_⟩
  intro p hp p' hp' hclose
  change Tr.toFun (X.cls p (Tr.le_tol hp)) = X'.cls p' hp'
  rw [Tr.toFun_cls hp, X'.cls_eq_iff]
  exact hclose

end TransportData

end HNS
