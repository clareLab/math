module

public import B0199.Statements.Realizations
public import B0199.Realizations.Isotropy
public import B0199.Algebra.Lattices
public import Mathlib.Topology.MetricSpace.Ultra.Basic

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology Matrix

variable (p : ℕ) [Fact p.Prime]

structure IntegralRepresentation (G : Type) [Monoid G] (m : ℕ) where
  toFun : G → SpaceP p m →ₗ[ℚ_[p]] SpaceP p m
  map_one : toFun 1 = 1
  map_mul : ∀ g h, toFun (g * h) = toFun g * toFun h
  integral : ∀ g, ∀ x ∈ integralCube p m, toFun g x ∈ integralCube p m

namespace IntegralRepresentation

variable {p} {G : Type} [Monoid G] {m : ℕ} (σ : IntegralRepresentation p G m)

theorem single_mem (j : Fin m) : (Pi.single j 1 : SpaceP p m) ∈ integralCube p m := by
  intro i
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

def entry (g : G) (i j : Fin m) : ℤ_[p] :=
  integralOf p (σ.toFun g (Pi.single j 1) i) (σ.integral g _ (single_mem j) i)

theorem coe_entry (g : G) (i j : Fin m) :
    (σ.entry g i j : ℚ_[p]) = σ.toFun g (Pi.single j 1) i := rfl

omit [Monoid G] in
theorem coe_sum {ι : Type} (s : Finset ι) (f : ι → ℤ_[p]) :
    ((∑ k ∈ s, f k : ℤ_[p]) : ℚ_[p]) = ∑ k ∈ s, (f k : ℚ_[p]) :=
  map_sum PadicInt.Coe.ringHom f s

theorem apply_eq_sum (g : G) (x : SpaceP p m) (i : Fin m) :
    σ.toFun g x i = ∑ j, (σ.entry g i j : ℚ_[p]) * x j := by
  have h := congrFun (LinearMap.toMatrix'_mulVec (σ.toFun g) x) i
  rw [← h]
  simp only [Matrix.mulVec, dotProduct, LinearMap.toMatrix'_apply, coe_entry]

theorem entry_mul (g h : G) (i j : Fin m) :
    σ.entry (g * h) i j = ∑ k, σ.entry g i k * σ.entry h k j := by
  apply PadicInt.ext
  rw [coe_entry, σ.map_mul, mul_apply_eq_comp, apply_eq_sum]
  rw [coe_sum]
  simp only [PadicInt.coe_mul, coe_entry]

theorem entry_one (i j : Fin m) : σ.entry 1 i j = if i = j then 1 else 0 := by
  apply PadicInt.ext
  rw [coe_entry, σ.map_one, one_apply_eq_self]
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

def levelMatrix (n : ℕ) (g : G) : Matrix (Fin m) (Fin m) (ZMod (p ^ n)) :=
  Matrix.of fun i j => PadicInt.toZModPow n (σ.entry g i j)

theorem levelMatrix_mul (n : ℕ) (g h : G) :
    σ.levelMatrix n (g * h) = σ.levelMatrix n g * σ.levelMatrix n h := by
  ext i j
  simp only [levelMatrix, Matrix.of_apply, Matrix.mul_apply, entry_mul, map_sum]
  exact Finset.sum_congr rfl fun k _ => _root_.map_mul _ _ _

theorem levelMatrix_one (n : ℕ) : σ.levelMatrix n 1 = 1 := by
  ext i j
  simp only [levelMatrix, Matrix.of_apply, entry_one, Matrix.one_apply]
  split_ifs <;> simp

@[instance_reducible]
def levelAction (n : ℕ) : DistribMulAction G (Fin m → ZMod (p ^ n)) where
  smul g a := σ.levelMatrix n g *ᵥ a
  one_smul a := by
    change σ.levelMatrix n 1 *ᵥ a = a
    rw [levelMatrix_one, Matrix.one_mulVec]
  mul_smul g h a := by
    change σ.levelMatrix n (g * h) *ᵥ a = σ.levelMatrix n g *ᵥ (σ.levelMatrix n h *ᵥ a)
    rw [levelMatrix_mul, Matrix.mulVec_mulVec]
  smul_zero g := Matrix.mulVec_zero _
  smul_add g a b := Matrix.mulVec_add _ _ _

def reduce (n : ℕ) (x : SpaceP p m) : Fin m → ZMod (p ^ n) := fun i => reductionP p n (x i)

omit [Monoid G] in
theorem reduce_add {n : ℕ} {x y : SpaceP p m} (hx : x ∈ integralCube p m)
    (hy : y ∈ integralCube p m) : reduce n (x + y) = reduce n x + reduce n y :=
  funext fun i => reductionP_add p (hx i) (hy i)

omit [Monoid G] in
theorem reduce_neg {n : ℕ} {x : SpaceP p m} (hx : x ∈ integralCube p m) :
    reduce n (-x) = -reduce n x :=
  funext fun i => reductionP_neg p (hx i)

omit [Monoid G] in
theorem reduce_sub {n : ℕ} {x y : SpaceP p m} (hx : x ∈ integralCube p m)
    (hy : y ∈ integralCube p m) : reduce n (x - y) = reduce n x - reduce n y := by
  rw [sub_eq_add_neg, reduce_add hx (fun i => by rw [Pi.neg_apply, norm_neg]; exact hy i),
    reduce_neg hy, sub_eq_add_neg]

omit [Monoid G] in
theorem reduce_eq_of_sub {n : ℕ} {x y t : SpaceP p m} (hy : y ∈ integralCube p m)
    (ht : t ∈ integralCube p m) (h : x - y = (p : ℚ_[p]) ^ n • t) : reduce n x = reduce n y :=
  funext fun i => reductionP_eq_of_sub p (hy i) (ht i) (by
    have := congrFun h i
    simpa using this)

theorem reduce_apply {n : ℕ} (g : G) {x : SpaceP p m} (hx : x ∈ integralCube p m) :
    reduce n (σ.toFun g x) = σ.levelMatrix n g *ᵥ reduce n x := by
  funext i
  simp only [reduce, Matrix.mulVec, dotProduct, levelMatrix, Matrix.of_apply]
  rw [reductionP_of_norm p (σ.integral g x hx i)]
  have h : integralOf p (σ.toFun g x i) (σ.integral g x hx i) =
      ∑ j, σ.entry g i j * integralOf p (x j) (hx j) :=
    PadicInt.ext (by rw [coe_integralOf, apply_eq_sum, coe_sum]; simp only [PadicInt.coe_mul]; rfl)
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [_root_.map_mul, reductionP_of_norm p (hx j)]

end IntegralRepresentation

theorem isLocallyConstant_reductionP {X : Type} [TopologicalSpace X] (n : ℕ) {f : X → ℚ_[p]}
    (hf : Continuous f) (h1 : ∀ x, ‖f x‖ ≤ 1) :
    IsLocallyConstant fun x => reductionP p n (f x) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hr : 0 < ((p : ℝ)⁻¹) ^ n :=
    pow_pos (inv_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)) n
  have hopen : IsOpen (Metric.closedBall (f x) (((p : ℝ)⁻¹) ^ n)) :=
    IsUltrametricDist.isOpen_closedBall _ hr.ne'
  filter_upwards [hf.continuousAt.preimage_mem_nhds
    (hopen.mem_nhds (Metric.mem_closedBall_self hr.le))] with y hy
  rw [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm] at hy
  have hp0 : ((p : ℚ_[p]) ^ n) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  refine reductionP_eq_of_sub p (h1 x) (t := (f y - f x) / (p : ℚ_[p]) ^ n) ?_ ?_
  · rw [norm_div, norm_p_pow, div_le_one hr]
    exact hy
  · field_simp

variable {p}

section Galois

variable {F L : Type} [Field F] [Field L] [Algebra F L] {m : ℕ}
  (σ : IntegralRepresentation p Gal(L/F) m)

def ContinuousIntegral : Prop := Continuous fun x : Gal(L/F) × SpaceP p m => σ.toFun x.1 x.2

variable {σ}

theorem isLocallyConstant_levelMatrix (hσ : ContinuousIntegral σ) (n : ℕ) :
    IsLocallyConstant (σ.levelMatrix n) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hij : ∀ i j, ∀ᶠ h in 𝓝 g, σ.levelMatrix n h i j = σ.levelMatrix n g i j := by
    intro i j
    have hc : Continuous fun h : Gal(L/F) => σ.toFun h (Pi.single j 1) i :=
      (continuous_apply i).comp (hσ.comp (Continuous.prodMk_left (Pi.single j 1)))
    have hl := isLocallyConstant_reductionP p n hc fun h =>
      σ.integral h _ (IntegralRepresentation.single_mem j) i
    have := (IsLocallyConstant.iff_eventually_eq _).mp hl g
    filter_upwards [this] with h hh
    simp only [IntegralRepresentation.levelMatrix, Matrix.of_apply, IntegralRepresentation.entry]
    rw [← reductionP_of_norm, ← reductionP_of_norm]
    exact hh
  have hall : ∀ᶠ h in 𝓝 g, ∀ i j, σ.levelMatrix n h i j = σ.levelMatrix n g i j := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    exact hij i
  filter_upwards [hall] with h hh
  ext i j
  exact hh i j

variable (σ) in
def levelModule (hσ : ContinuousIntegral σ) (n : ℕ) : FiniteGaloisModule F L where
  M := Fin m → ZMod (p ^ n)
  finite := by
    have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
    infer_instance
  action := σ.levelAction n
  orbit a := (isLocallyConstant_levelMatrix hσ n).comp fun M => M *ᵥ a

theorem levelModule_smul (hσ : ContinuousIntegral σ) (n : ℕ) (g : Gal(L/F))
    (a : (levelModule σ hσ n).M) :
    g • a = σ.levelMatrix n g *ᵥ (a : Fin m → ZMod (p ^ n)) := rfl

def reduceCocycle (hσ : ContinuousIntegral σ) (n : ℕ) (H : Subgroup Gal(L/F))
    (u : H → SpaceP p m) (hu : Continuous u) (hint : ∀ h, u h ∈ integralCube p m)
    (hcoc : ∀ g h, u (g * h) = u g + σ.toFun g (u h)) : (levelModule σ hσ n).cocycles H :=
  ⟨fun h => IntegralRepresentation.reduce n (u h), by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g => ?_
    have hall : ∀ᶠ h in 𝓝 g, ∀ i, reductionP p n (u h i) = reductionP p n (u g i) := by
      rw [eventually_all]
      intro i
      exact (IsLocallyConstant.iff_eventually_eq _).mp
        (isLocallyConstant_reductionP p n ((continuous_apply i).comp hu) fun h => hint h i) g
    filter_upwards [hall] with h hh
    exact funext hh,
    fun g h => by
      change IntegralRepresentation.reduce n (u (g * h)) = IntegralRepresentation.reduce n (u g) +
        σ.levelMatrix n g *ᵥ IntegralRepresentation.reduce n (u h)
      rw [hcoc, IntegralRepresentation.reduce_add (hint g) (σ.integral _ _ (hint h)),
        σ.reduce_apply _ (hint h)]⟩

theorem reduceCocycle_apply (hσ : ContinuousIntegral σ) (n : ℕ) (H : Subgroup Gal(L/F))
    (u : H → SpaceP p m) (hu : Continuous u) (hint : ∀ h, u h ∈ integralCube p m)
    (hcoc : ∀ g h, u (g * h) = u g + σ.toFun g (u h)) (h : H) :
    (reduceCocycle hσ n H u hu hint hcoc).1 h = IntegralRepresentation.reduce n (u h) := rfl

end Galois

end B0199.Cyclic
