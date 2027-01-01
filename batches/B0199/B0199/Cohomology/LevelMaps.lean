module

public import B0199.Cohomology.SelmerLowerBound

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology Matrix IntegralRepresentation

namespace FiniteGaloisModule

variable {F L : Type} [Field F] [Field L] [Algebra F L] {X Y : FiniteGaloisModule F L}

def mapCocycles (φ : X.M →+ Y.M) (hφ : ∀ (g : Gal(L/F)) a, φ (g • a) = g • φ a)
    (H : Subgroup Gal(L/F)) : X.cocycles H →+ Y.cocycles H where
  toFun u := ⟨fun h => φ (u.1 h), u.2.1.comp φ, fun g h => by
    change φ (u.1 (g * h)) = φ (u.1 g) + (g : Gal(L/F)) • φ (u.1 h)
    rw [u.2.2, map_add, hφ]⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero φ)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add φ _ _)

theorem mapCocycles_apply (φ : X.M →+ Y.M) (hφ : ∀ (g : Gal(L/F)) a, φ (g • a) = g • φ a)
    (H : Subgroup Gal(L/F)) (u : X.cocycles H) (h : H) : (mapCocycles φ hφ H u).1 h = φ (u.1 h) :=
  rfl

def mapH1 (φ : X.M →+ Y.M) (hφ : ∀ (g : Gal(L/F)) a, φ (g • a) = g • φ a)
    (H : Subgroup Gal(L/F)) : X.H1 H →+ Y.H1 H :=
  QuotientAddGroup.map _ _ (mapCocycles φ hφ H) (by
    rintro u ⟨a, ha⟩
    exact ⟨φ a, fun g => by
      rw [mapCocycles_apply, ha, map_sub, hφ]⟩)

theorem mapH1_mk (φ : X.M →+ Y.M) (hφ : ∀ (g : Gal(L/F)) a, φ (g • a) = g • φ a)
    (H : Subgroup Gal(L/F)) (u : X.cocycles H) :
    mapH1 φ hφ H (QuotientAddGroup.mk u) = QuotientAddGroup.mk (mapCocycles φ hφ H u) := rfl

theorem restrict_mapCocycles (φ : X.M →+ Y.M) (hφ : ∀ (g : Gal(L/F)) a, φ (g • a) = g • φ a)
    {H K : Subgroup Gal(L/F)} (hHK : H ≤ K) (u : X.cocycles K) :
    Y.restrictCocycle hHK (mapCocycles φ hφ K u) = mapCocycles φ hφ H (X.restrictCocycle hHK u) :=
  rfl

variable [NumberField F]

theorem mapH1_mem_finiteSelmer (φ : X.M →+ Y.M) (hφ : ∀ (g : Gal(L/F)) a, φ (g • a) = g • φ a)
    (C : ∀ v : Place F, AddSubgroup (X.H1 (decomposition L v)))
    (C' : ∀ v : Place F, AddSubgroup (Y.H1 (decomposition L v)))
    (hC : ∀ v, (C v).map (mapH1 φ hφ _) ≤ C' v) {c : X.H1 ⊤}
    (hc : c ∈ X.finiteSelmer fun v => (C v : Set _)) :
    mapH1 φ hφ ⊤ c ∈ Y.finiteSelmer fun v => (C' v : Set _) := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective c
  rw [mapH1_mk]
  refine Y.mem_finiteSelmer_of_rep C' _ fun v => ?_
  rw [restrict_mapCocycles, ← mapH1_mk]
  exact hC v ⟨_, hc u rfl v, rfl⟩

def selmerSubgroup (C : ∀ v : Place F, AddSubgroup (X.H1 (decomposition L v))) :
    AddSubgroup (X.H1 ⊤) where
  carrier := X.finiteSelmer fun v => (C v : Set _)
  zero_mem' := by
    refine (QuotientAddGroup.mk_zero (X.coboundaries ⊤)) ▸
      X.mem_finiteSelmer_of_rep C 0 fun v => ?_
    have h : X.restrictCocycle (le_top : decomposition L v ≤ ⊤) (0 : X.cocycles ⊤) = 0 := rfl
    rw [h, QuotientAddGroup.mk_zero]
    exact (C v).zero_mem
  add_mem' := by
    intro c₁ c₂ h₁ h₂
    obtain ⟨u₁, rfl⟩ := QuotientAddGroup.mk_surjective c₁
    obtain ⟨u₂, rfl⟩ := QuotientAddGroup.mk_surjective c₂
    rw [← QuotientAddGroup.mk_add]
    refine X.mem_finiteSelmer_of_rep C _ fun v => ?_
    have h : X.restrictCocycle (le_top : decomposition L v ≤ ⊤) (u₁ + u₂) =
        X.restrictCocycle (le_top : decomposition L v ≤ ⊤) u₁ +
          X.restrictCocycle (le_top : decomposition L v ≤ ⊤) u₂ := rfl
    rw [h, QuotientAddGroup.mk_add]
    exact (C v).add_mem (h₁ u₁ rfl v) (h₂ u₂ rfl v)
  neg_mem' := by
    intro c h
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective c
    rw [← QuotientAddGroup.mk_neg]
    refine X.mem_finiteSelmer_of_rep C _ fun v => ?_
    have h' : X.restrictCocycle (le_top : decomposition L v ≤ ⊤) (-u) =
        -X.restrictCocycle (le_top : decomposition L v ≤ ⊤) u := rfl
    rw [h', QuotientAddGroup.mk_neg]
    exact (C v).neg_mem (h u rfl v)

end FiniteGaloisModule

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def CongruentMod (n : ℕ) (x y : SpaceP p m) : Prop :=
  ∃ t ∈ integralCube p m, x - y = (p : ℚ_[p]) ^ n • t

namespace CongruentMod

variable {n : ℕ} {x y z x' y' : SpaceP p m}

theorem refl (n : ℕ) (x : SpaceP p m) : CongruentMod n x x :=
  ⟨0, fun i => by simp, by simp⟩

theorem symm (h : CongruentMod n x y) : CongruentMod n y x := by
  obtain ⟨t, ht, e⟩ := h
  refine ⟨-t, fun i => by rw [Pi.neg_apply, norm_neg]; exact ht i, ?_⟩
  rw [smul_neg, ← e, neg_sub]

theorem trans (h : CongruentMod n x y) (h' : CongruentMod n y z) : CongruentMod n x z := by
  obtain ⟨t, ht, e⟩ := h
  obtain ⟨t', ht', e'⟩ := h'
  refine ⟨t + t', fun i => norm_add_le_one p (ht i) (ht' i), ?_⟩
  rw [smul_add, ← e, ← e']
  abel

theorem add (h : CongruentMod n x y) (h' : CongruentMod n x' y') :
    CongruentMod n (x + x') (y + y') := by
  obtain ⟨t, ht, e⟩ := h
  obtain ⟨t', ht', e'⟩ := h'
  refine ⟨t + t', fun i => norm_add_le_one p (ht i) (ht' i), ?_⟩
  rw [smul_add, ← e, ← e']
  abel

theorem sub (h : CongruentMod n x y) (h' : CongruentMod n x' y') :
    CongruentMod n (x - x') (y - y') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  refine h.add ?_
  obtain ⟨t', ht', e'⟩ := h'
  refine ⟨-t', fun i => by rw [Pi.neg_apply, norm_neg]; exact ht' i, ?_⟩
  rw [smul_neg, ← e']
  abel

theorem mono {k : ℕ} (hk : k ≤ n) (h : CongruentMod n x y) : CongruentMod k x y := by
  obtain ⟨t, ht, e⟩ := h
  refine ⟨(p : ℚ_[p]) ^ (n - k) • t, fun i => ?_, ?_⟩
  · change ‖(p : ℚ_[p]) ^ (n - k) * t i‖ ≤ 1
    exact norm_mul_le_one p (norm_p_pow_le_one p _) (ht i)
  · rw [e, smul_smul, ← pow_add, Nat.add_sub_cancel' hk]

theorem smul_pow (N : ℕ) (h : CongruentMod n x y) :
    CongruentMod (N + n) ((p : ℚ_[p]) ^ N • x) ((p : ℚ_[p]) ^ N • y) := by
  obtain ⟨t, ht, e⟩ := h
  exact ⟨t, ht, by rw [← smul_sub, e, smul_smul, ← pow_add]⟩

theorem map (f : SpaceP p m →ₗ[ℚ_[p]] SpaceP p m)
    (hf : ∀ x ∈ integralCube p m, f x ∈ integralCube p m) (h : CongruentMod n x y) :
    CongruentMod n (f x) (f y) := by
  obtain ⟨t, ht, e⟩ := h
  exact ⟨f t, hf t ht, by rw [← map_sub, e, map_smul]⟩

theorem pow_smul (hx : x ∈ integralCube p m) : CongruentMod n ((p : ℚ_[p]) ^ n • x) 0 :=
  ⟨x, hx, by rw [sub_zero]⟩

theorem reduce_eq (hy : y ∈ integralCube p m) (h : CongruentMod n x y) :
    reduce n x = reduce n y := by
  obtain ⟨t, ht, e⟩ := h
  exact reduce_eq_of_sub hy ht e

theorem of_reduce_eq (hx : x ∈ integralCube p m) (hy : y ∈ integralCube p m)
    (h : reduce n x = reduce n y) : CongruentMod n x y := by
  obtain ⟨t, ht, e⟩ := exists_eq_pow_smul_of_reduce (sub_mem_integralCube hx hy)
    (by rw [reduce_sub hx hy, h, sub_self])
  exact ⟨t, ht, e⟩

theorem lift_reduce (hx : x ∈ integralCube p m) : CongruentMod n (lift (reduce n x)) x :=
  of_reduce_eq (lift_mem _) hx (reduce_lift _)

theorem div_pow {j : ℕ} (hjn : j ≤ n)
    (h : CongruentMod n ((p : ℚ_[p]) ^ j • x) ((p : ℚ_[p]) ^ j • y)) :
    CongruentMod (n - j) x y := by
  obtain ⟨t, ht, e⟩ := h
  refine ⟨t, ht, ?_⟩
  have hpj : ((p : ℚ_[p]) ^ j) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have e' : (p : ℚ_[p]) ^ j • (x - y) = (p : ℚ_[p]) ^ j • ((p : ℚ_[p]) ^ (n - j) • t) := by
    rw [smul_sub, e, smul_smul, ← pow_add, Nat.add_sub_cancel' hjn]
  exact smul_right_injective _ hpj e'

end CongruentMod

namespace IntegralRepresentation

variable {G : Type} [Monoid G] (σ : IntegralRepresentation p G m)

theorem congruentMod_lift_apply {n : ℕ} (g : G) (a : Fin m → ZMod (p ^ n)) :
    CongruentMod n (lift (σ.levelMatrix n g *ᵥ a)) (σ.toFun g (lift a)) := by
  refine CongruentMod.of_reduce_eq (lift_mem _) (σ.integral g _ (lift_mem a)) ?_
  rw [reduce_lift, σ.reduce_apply g (lift_mem a), reduce_lift]

omit [Monoid G] in
theorem congruentMod_lift_add {n : ℕ} (a b : Fin m → ZMod (p ^ n)) :
    CongruentMod n (lift (a + b)) (lift a + lift b) := by
  refine CongruentMod.of_reduce_eq (lift_mem _)
    (fun i => norm_add_le_one p (lift_mem a i) (lift_mem b i)) ?_
  rw [reduce_lift, reduce_add (lift_mem a) (lift_mem b), reduce_lift, reduce_lift]

omit [Monoid G] in
def castVec {k n : ℕ} (hkn : k ≤ n) : (Fin m → ZMod (p ^ n)) →+ (Fin m → ZMod (p ^ k)) where
  toFun a := reduce k (lift a)
  map_zero' := by
    have : lift (0 : Fin m → ZMod (p ^ n)) = 0 := funext fun i => by simp [lift]
    rw [this, reduce_zero]
  map_add' a b := by
    rw [← reduce_add (lift_mem a) (lift_mem b)]
    exact ((congruentMod_lift_add a b).mono hkn).reduce_eq
      (fun i => norm_add_le_one p (lift_mem a i) (lift_mem b i))

omit [Monoid G] in
def mulVec {k n : ℕ} (hkn : k ≤ n) : (Fin m → ZMod (p ^ k)) →+ (Fin m → ZMod (p ^ n)) where
  toFun a := reduce n ((p : ℚ_[p]) ^ (n - k) • lift a)
  map_zero' := by
    have : lift (0 : Fin m → ZMod (p ^ k)) = 0 := funext fun i => by simp [lift]
    rw [this, smul_zero, reduce_zero]
  map_add' a b := by
    have hpa := fun x (hx : x ∈ integralCube p m) => show (p : ℚ_[p]) ^ (n - k) • x ∈
      integralCube p m from fun i => norm_mul_le_one p (norm_p_pow_le_one p _) (hx i)
    rw [← reduce_add (hpa _ (lift_mem a)) (hpa _ (lift_mem b)), ← smul_add]
    have h := (congruentMod_lift_add a b).smul_pow (n - k)
    rw [Nat.sub_add_cancel hkn] at h
    exact h.reduce_eq (hpa _ fun i => norm_add_le_one p (lift_mem a i) (lift_mem b i))

theorem castVec_apply_reduce {k n : ℕ} (hkn : k ≤ n) {x : SpaceP p m}
    (hx : x ∈ integralCube p m) : castVec hkn (reduce n x) = reduce k x :=
  ((CongruentMod.lift_reduce hx).mono hkn).reduce_eq hx

theorem castVec_levelMatrix {k n : ℕ} (hkn : k ≤ n) (g : G) (a : Fin m → ZMod (p ^ n)) :
    castVec hkn (σ.levelMatrix n g *ᵥ a) = σ.levelMatrix k g *ᵥ castVec hkn a := by
  change reduce k (lift (σ.levelMatrix n g *ᵥ a)) = σ.levelMatrix k g *ᵥ reduce k (lift a)
  rw [← σ.reduce_apply g (lift_mem a)]
  exact ((σ.congruentMod_lift_apply g a).mono hkn).reduce_eq (σ.integral g _ (lift_mem a))

theorem mulVec_levelMatrix {k n : ℕ} (hkn : k ≤ n) (g : G) (a : Fin m → ZMod (p ^ k)) :
    mulVec hkn (σ.levelMatrix k g *ᵥ a) = σ.levelMatrix n g *ᵥ mulVec hkn a := by
  change reduce n ((p : ℚ_[p]) ^ (n - k) • lift (σ.levelMatrix k g *ᵥ a)) =
    σ.levelMatrix n g *ᵥ reduce n ((p : ℚ_[p]) ^ (n - k) • lift a)
  have hpa : (p : ℚ_[p]) ^ (n - k) • lift a ∈ integralCube p m :=
    fun i => norm_mul_le_one p (norm_p_pow_le_one p _) (lift_mem a i)
  rw [← σ.reduce_apply g hpa, map_smul]
  have h := (σ.congruentMod_lift_apply g a).smul_pow (n - k)
  rw [Nat.sub_add_cancel hkn] at h
  exact h.reduce_eq (fun i => norm_mul_le_one p (norm_p_pow_le_one p _)
    (σ.integral g _ (lift_mem a) i))

theorem mulVec_apply_reduce {k n : ℕ} (hkn : k ≤ n) {x : SpaceP p m}
    (hx : x ∈ integralCube p m) :
    mulVec hkn (reduce k x) = reduce n ((p : ℚ_[p]) ^ (n - k) • x) := by
  change reduce n ((p : ℚ_[p]) ^ (n - k) • lift (reduce k x)) = _
  have h := (CongruentMod.lift_reduce (n := k) hx).smul_pow (n - k)
  rw [Nat.sub_add_cancel hkn] at h
  exact h.reduce_eq (fun i => norm_mul_le_one p (norm_p_pow_le_one p _) (hx i))

end IntegralRepresentation

end B0199.Cyclic
