module

public import B0192.Hughes.Independence

@[expose] public section

namespace B0192

noncomputable section

theorem exists_divisor_hom {G : Type*} [Group G] {G₀ P : Subgroup G} (hP : P ≤ G₀)
    (α : G₀ →* Multiplicative ℤ) (h : ∃ g, ∃ hg : g ∈ P, α ⟨g, hP hg⟩ ≠ 1) :
    ∃ (m : ℕ) (s : G) (hs : s ∈ P) (β : P →* Multiplicative ℤ), 0 < m ∧
      β ⟨s, hs⟩ = Multiplicative.ofAdd 1 ∧ ∀ g (hg : g ∈ P),
        Multiplicative.toAdd (α ⟨g, hP hg⟩) = m * Multiplicative.toAdd (β ⟨g, hg⟩) := by
  classical
  let a : P →* Multiplicative ℤ := α.comp (Subgroup.inclusion hP)
  have ha : ∀ g (hg : g ∈ P), a ⟨g, hg⟩ = α ⟨g, hP hg⟩ := fun _ _ => rfl
  have hpos : ∃ n : ℕ, 0 < n ∧ ∃ g : P, Multiplicative.toAdd (a g) = n := by
    obtain ⟨g, hg, hne⟩ := h
    have hne' : Multiplicative.toAdd (a ⟨g, hg⟩) ≠ 0 := fun h0 => hne (by
      rw [← ha g hg, ← ofAdd_toAdd (a ⟨g, hg⟩), h0, ofAdd_zero])
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · refine ⟨(-Multiplicative.toAdd (a ⟨g, hg⟩)).toNat, by omega, ⟨g, hg⟩⁻¹, ?_⟩
      rw [map_inv, toAdd_inv]
      omega
    · exact ⟨(Multiplicative.toAdd (a ⟨g, hg⟩)).toNat, by omega, ⟨g, hg⟩, by omega⟩
  set m := Nat.find hpos with hm
  obtain ⟨hm0, s₀, hs₀⟩ := Nat.find_spec hpos
  have hdvd : ∀ g : P, (m : ℤ) ∣ Multiplicative.toAdd (a g) := fun g => by
    have hm0' : (0 : ℤ) < m := by exact_mod_cast hm0
    have hval : Multiplicative.toAdd (a (g * s₀ ^ (-(Multiplicative.toAdd (a g) / m)))) =
        Multiplicative.toAdd (a g) % m := by
      rw [map_mul, map_zpow, toAdd_mul, toAdd_zpow, hs₀, smul_eq_mul, Int.emod_def]
      ring
    by_contra hnd
    have hr0 : 0 ≤ Multiplicative.toAdd (a g) % m := Int.emod_nonneg _ hm0'.ne'
    have hrm : Multiplicative.toAdd (a g) % m < m := Int.emod_lt_of_pos _ hm0'
    have hr : 0 < Multiplicative.toAdd (a g) % m :=
      lt_of_le_of_ne hr0 (fun h => hnd (Int.dvd_of_emod_eq_zero h.symm))
    exact Nat.find_min hpos (m := (Multiplicative.toAdd (a g) % m).toNat) (by omega)
      ⟨by omega, _, by rw [hval]; omega⟩
  let β : P →* Multiplicative ℤ :=
    { toFun := fun g => Multiplicative.ofAdd (Multiplicative.toAdd (a g) / m)
      map_one' := by rw [map_one, toAdd_one, Int.zero_ediv, ofAdd_zero]
      map_mul' := fun g g' => by
        rw [map_mul, toAdd_mul, Int.add_ediv_of_dvd_left (hdvd g), ofAdd_add] }
  refine ⟨m, s₀, s₀.2, β, hm0, ?_, fun g hg => ?_⟩
  · show Multiplicative.ofAdd (Multiplicative.toAdd (a s₀) / m) = _
    rw [hs₀, Int.ediv_self (by exact_mod_cast hm0.ne')]
  · show _ = m * (Multiplicative.toAdd (a ⟨g, hg⟩) / m)
    rw [Int.mul_ediv_cancel' (hdvd _)]
    rfl

variable {U G : Type*} [Group U] [Group G] (deg : U →* G) {D : Type*} [DivisionRing D]
  (φ : U →* Dˣ)

def unitClosureHom (N : Subgroup G) : N.comap deg →* (unitClosure deg φ N)ˣ where
  toFun u := Units.mk0 ⟨φ u, unit_mem_unitClosure deg φ u.2⟩
    (fun h => (φ u).ne_zero (congrArg Subtype.val h))
  map_one' := Units.ext (Subtype.ext (by
    show (φ ((1 : N.comap deg) : U) : D) = 1
    rw [OneMemClass.coe_one, map_one, Units.val_one]))
  map_mul' u w := Units.ext (Subtype.ext (by
    show (φ ((u * w : N.comap deg) : U) : D) = (φ (u : U) : D) * (φ (w : U) : D)
    rw [MulMemClass.coe_mul, map_mul, Units.val_mul]))

theorem coe_unitClosureHom (N : Subgroup G) (u : N.comap deg) :
    ((unitClosureHom deg φ N u : unitClosure deg φ N) : D) = φ u :=
  rfl

variable {M₁ : Subgroup G} {t : U} (hsM : ∀ h, h ∈ M₁ ↔ deg t * h * (deg t)⁻¹ ∈ M₁)

def unitConj : MulAut (M₁.comap deg) where
  toFun v := ⟨t * v * t⁻¹, by
    show deg (t * v * t⁻¹) ∈ M₁
    rw [map_mul, map_mul, map_inv]
    exact (hsM _).1 v.2⟩
  invFun v := ⟨t⁻¹ * v * t, by
    show deg (t⁻¹ * v * t) ∈ M₁
    rw [map_mul, map_mul, map_inv]
    refine (hsM _).2 ?_
    rw [show deg t * ((deg t)⁻¹ * deg (v : U) * deg t) * (deg t)⁻¹ = deg (v : U) by group]
    exact v.2⟩
  left_inv v := Subtype.ext (by
    show t⁻¹ * (t * (v : U) * t⁻¹) * t = v
    group)
  right_inv v := Subtype.ext (by
    show t * (t⁻¹ * (v : U) * t) * t⁻¹ = v
    group)
  map_mul' v w := Subtype.ext (by
    show t * ((v : U) * w) * t⁻¹ = t * v * t⁻¹ * (t * w * t⁻¹)
    group)

theorem coe_unitConj_zpow (k : ℤ) (v : M₁.comap deg) :
    (((unitConj deg hsM ^ k) v : M₁.comap deg) : U) = t ^ k * v * (t ^ k)⁻¹ := by
  induction k using Int.induction_on generalizing v with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, MulAut.mul_apply, ih, zpow_add_one]
    show t ^ (k : ℤ) * (t * (v : U) * t⁻¹) * (t ^ (k : ℤ))⁻¹ = _
    group
  | pred k ih =>
    rw [zpow_sub_one, MulAut.mul_apply, ih, zpow_sub_one]
    show t ^ (-(k : ℤ)) * (t⁻¹ * (v : U) * t) * (t ^ (-(k : ℤ)))⁻¹ = _
    group

theorem coe_unitClosureHom_conj (k : ℤ) (v : M₁.comap deg) :
    ((unitClosureHom deg φ M₁ ((unitConj deg hsM ^ k) v) : unitClosure deg φ M₁) : D) =
      ((conjugationAut deg φ hsM ^ k) (unitClosureHom deg φ M₁ v) : D) := by
  rw [coe_unitClosureHom, coe_unitConj_zpow, coe_conjugationAut_zpow, coe_unitClosureHom,
    unitConjugation_unit]

theorem unitClosureHom_conj (k : ℤ) (v : M₁.comap deg) :
    (unitClosureHom deg φ M₁ ((unitConj deg hsM ^ k) v) : unitClosure deg φ M₁) =
      (conjugationAut deg φ hsM ^ k) (unitClosureHom deg φ M₁ v) :=
  Subtype.ext (coe_unitClosureHom_conj deg φ hsM k v)

variable {M₀ : Subgroup G} (β : M₀ →* Multiplicative ℤ) (hs : deg t ∈ M₀)
  (hβ : β ⟨deg t, hs⟩ = Multiplicative.ofAdd 1)

include hβ in
theorem mul_zpow_mem_kernelSubgroup (g : G) (hg : g ∈ M₀) :
    g * deg t ^ (-Multiplicative.toAdd (β ⟨g, hg⟩)) ∈ kernelSubgroup β := by
  refine mem_kernelSubgroup.2 ⟨M₀.mul_mem hg (M₀.zpow_mem hs _), ?_⟩
  have e : (⟨g * deg t ^ (-Multiplicative.toAdd (β ⟨g, hg⟩)),
      M₀.mul_mem hg (M₀.zpow_mem hs _)⟩ : M₀) =
      ⟨g, hg⟩ * (⟨deg t, hs⟩ : M₀) ^ (-Multiplicative.toAdd (β ⟨g, hg⟩)) := rfl
  rw [e, map_mul, map_zpow, hβ, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_neg, ofAdd_toAdd,
    mul_inv_cancel]

theorem unitConj_lift_cond (g : Multiplicative ℤ) :
    ((kernelSubgroup β).comap deg).subtype.comp
      (zpowersHom _ (unitConj deg (mem_kernelSubgroup_iff_conj β hs)) g).toMonoidHom =
    (MulAut.conj (zpowersHom U t g)).toMonoidHom.comp ((kernelSubgroup β).comap deg).subtype :=
  MonoidHom.ext fun v => coe_unitConj_zpow deg (mem_kernelSubgroup_iff_conj β hs) _ v

abbrev KernelProduct :=
  (kernelSubgroup β).comap deg ⋊[zpowersHom _
    (unitConj deg (mem_kernelSubgroup_iff_conj β hs))] Multiplicative ℤ

def semidirectProjection : KernelProduct deg β hs →* U :=
  SemidirectProduct.lift ((kernelSubgroup β).comap deg).subtype
    (zpowersHom U t) (unitConj_lift_cond deg β hs)

theorem semidirectProjection_apply (x : KernelProduct deg β hs) :
    semidirectProjection deg β hs x = (x.left : U) * t ^ x.right.toAdd := by
  conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right x]
  rw [map_mul, semidirectProjection, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr,
    zpowersHom_apply]
  rfl

include hβ in
theorem semidirectProjection_injective :
    Function.Injective (semidirectProjection deg β hs) := by
  intro x y h
  rw [semidirectProjection_apply, semidirectProjection_apply] at h
  have h2 := congrArg deg h
  rw [map_mul, map_mul, map_zpow, map_zpow] at h2
  have hx : deg (x.left : U) ∈ kernelSubgroup β := x.left.2
  have hy : deg (y.left : U) ∈ kernelSubgroup β := y.left.2
  have hmem : deg t ^ (x.right.toAdd - y.right.toAdd) ∈ kernelSubgroup β := by
    have h3 : deg t ^ (x.right.toAdd - y.right.toAdd) =
        (deg (x.left : U))⁻¹ * deg (y.left : U) := by
      rw [zpow_sub, eq_inv_mul_iff_mul_eq, ← mul_assoc, h2, mul_inv_cancel_right]
    rw [h3]
    exact (kernelSubgroup β).mul_mem ((kernelSubgroup β).inv_mem hx) hy
  have hk : x.right = y.right := by
    have := (zpow_mem_kernelSubgroup_iff β hs hβ _).1 hmem
    exact Multiplicative.toAdd.injective (by omega)
  have hl : x.left = y.left := by
    rw [hk] at h
    exact Subtype.ext (mul_right_cancel h)
  exact SemidirectProduct.ext hl hk

def semidirectEmbeddingFun (u : M₀.comap deg) : KernelProduct deg β hs :=
  ⟨⟨(u : U) * t ^ (-(β ⟨deg (u : U), u.2⟩).toAdd), by
    show deg ((u : U) * t ^ (-(β ⟨deg (u : U), u.2⟩).toAdd)) ∈ kernelSubgroup β
    rw [map_mul, map_zpow]
    exact mul_zpow_mem_kernelSubgroup deg β hs hβ _ _⟩,
    β ⟨deg (u : U), u.2⟩⟩

theorem semidirectProjection_embeddingFun (u : M₀.comap deg) :
    semidirectProjection deg β hs (semidirectEmbeddingFun deg β hs hβ u) = u := by
  rw [semidirectProjection_apply]
  show (u : U) * t ^ (-(β ⟨deg (u : U), u.2⟩).toAdd) * t ^ (β ⟨deg (u : U), u.2⟩).toAdd = u
  rw [zpow_neg, inv_mul_cancel_right]

def semidirectEmbedding : M₀.comap deg →* KernelProduct deg β hs where
  toFun := semidirectEmbeddingFun deg β hs hβ
  map_one' := semidirectProjection_injective deg β hs hβ (by
    rw [semidirectProjection_embeddingFun, map_one]
    rfl)
  map_mul' u w := semidirectProjection_injective deg β hs hβ (by
    rw [map_mul, semidirectProjection_embeddingFun, semidirectProjection_embeddingFun,
      semidirectProjection_embeddingFun]
    rfl)

theorem semidirectEmbedding_right (u : M₀.comap deg) :
    (semidirectEmbedding deg β hs hβ u).right = β ⟨deg (u : U), u.2⟩ :=
  rfl

theorem semidirectProjection_comp_embedding :
    (semidirectProjection deg β hs).comp (semidirectEmbedding deg β hs hβ) =
      (M₀.comap deg).subtype :=
  MonoidHom.ext fun u => semidirectProjection_embeddingFun deg β hs hβ u

theorem semidirectProjection_comp_inl :
    (semidirectProjection deg β hs).comp SemidirectProduct.inl =
      ((kernelSubgroup β).comap deg).subtype :=
  MonoidHom.ext fun _ => SemidirectProduct.lift_inl _ _ (unitConj_lift_cond deg β hs) _

theorem semidirectProjection_inr (n : ℤ) :
    semidirectProjection deg β hs (SemidirectProduct.inr (Multiplicative.ofAdd n)) = t ^ n := by
  rw [semidirectProjection, SemidirectProduct.lift_inr, zpowersHom_apply, toAdd_ofAdd]

end

end B0192
