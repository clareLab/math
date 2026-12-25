module

public import B0116.SpecialLinear.Lower
public import B0116.Embedding.Theorem
public import B0039.Hadamard.Realizable

@[expose] public section

namespace B0116

open MeasureTheory Finset

noncomputable section

instance fact_one_pos_bool : Fact (∀ _ : Bool, (0 : ℝ) < 1) := ⟨fun _ => one_pos⟩

section Pair

variable (X Y : B0039.HadamardSpace)

abbrev PairCarrier : Type :=
  B0039.WProd (fun _ : Bool => (1 : ℝ)) fun b => ((cond b X Y : B0039.HadamardSpace) : Type)

abbrev pairSpace : B0039.HadamardSpace := ⟨PairCarrier X Y⟩

variable {X Y}

def pairPoint (x : X) (y : Y) : PairCarrier X Y :=
  ⟨fun b => Bool.rec (motive := fun b => ((cond b X Y : B0039.HadamardSpace) : Type)) y x b⟩

theorem eq_pairPoint (F : PairCarrier X Y) : F = pairPoint (F.val true) (F.val false) :=
  B0039.WProd.ext (funext fun b => by cases b <;> rfl)

theorem dist_pairPoint_sq (x x' : X) (y y' : Y) :
    dist (pairPoint x y) (pairPoint x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  rw [B0039.WProd.dist_sq, Fintype.sum_bool, one_mul, one_mul]
  rfl

def pairIso (e : X ≃ᵢ X) (e' : Y ≃ᵢ Y) : PairCarrier X Y ≃ᵢ PairCarrier X Y where
  toFun F := pairPoint (e (F.val true)) (e' (F.val false))
  invFun F := pairPoint (e.symm (F.val true)) (e'.symm (F.val false))
  left_inv F := by
    show pairPoint (e.symm (e (F.val true))) (e'.symm (e' (F.val false))) = F
    rw [e.symm_apply_apply, e'.symm_apply_apply]
    exact (eq_pairPoint F).symm
  right_inv F := by
    show pairPoint (e (e.symm (F.val true))) (e' (e'.symm (F.val false))) = F
    rw [e.apply_symm_apply, e'.apply_symm_apply]
    exact (eq_pairPoint F).symm
  isometry_toFun := Isometry.of_dist_eq fun F G => by
    have h1 := dist_pairPoint_sq (e (F.val true)) (e (G.val true)) (e' (F.val false))
      (e' (G.val false))
    rw [e.dist_eq, e'.dist_eq] at h1
    have h2 := dist_pairPoint_sq (F.val true) (G.val true) (F.val false) (G.val false)
    rw [← eq_pairPoint, ← eq_pairPoint] at h2
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (h1.trans h2.symm)

def pairHom {Γ : Type*} [Group Γ] (ρ : Γ →* (X ≃ᵢ X)) (ρ' : Γ →* (Y ≃ᵢ Y)) :
    Γ →* (PairCarrier X Y ≃ᵢ PairCarrier X Y) where
  toFun g := pairIso (ρ g) (ρ' g)
  map_one' := by
    refine IsometryEquiv.ext fun F => ?_
    show pairPoint (ρ 1 (F.val true)) (ρ' 1 (F.val false)) = F
    rw [map_one, map_one]
    exact (eq_pairPoint F).symm
  map_mul' g h := by
    refine IsometryEquiv.ext fun F => ?_
    show pairPoint (ρ (g * h) (F.val true)) (ρ' (g * h) (F.val false)) =
      pairPoint (ρ g (ρ h (F.val true))) (ρ' g (ρ' h (F.val false)))
    rw [map_mul, map_mul]
    rfl

end Pair

section Regular

variable (G : Type) [Group G] [Fintype G] [DecidableEq G]

abbrev l2Space : B0039.HadamardSpace := ⟨B0039.L2Fin G ℝ⟩

variable {G}

def leftIso (g : G) : B0039.L2Fin G ℝ ≃ᵢ B0039.L2Fin G ℝ where
  toFun φ := ⟨fun v => φ.val (g⁻¹ * v)⟩
  invFun φ := ⟨fun v => φ.val (g * v)⟩
  left_inv φ := B0039.WProd.ext (funext fun v => by
    show φ.val (g⁻¹ * (g * v)) = φ.val v
    rw [inv_mul_cancel_left])
  right_inv φ := B0039.WProd.ext (funext fun v => by
    show φ.val (g * (g⁻¹ * v)) = φ.val v
    rw [mul_inv_cancel_left])
  isometry_toFun := Isometry.of_dist_eq fun φ ψ => by
    rw [B0039.WProd.dist_def, B0039.WProd.dist_def]
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft g⁻¹)
      (fun v => (1 : ℝ) / Fintype.card G * dist (φ.val v) (ψ.val v) ^ 2)

def leftHom : G →* (B0039.L2Fin G ℝ ≃ᵢ B0039.L2Fin G ℝ) where
  toFun := leftIso
  map_one' := IsometryEquiv.ext fun φ => B0039.WProd.ext (funext fun v => by
    show φ.val (1⁻¹ * v) = φ.val v
    rw [inv_one, one_mul])
  map_mul' g h := IsometryEquiv.ext fun φ => B0039.WProd.ext (funext fun v => by
    show φ.val ((g * h)⁻¹ * v) = φ.val (h⁻¹ * (g⁻¹ * v))
    rw [mul_inv_rev, mul_assoc])

variable (G)

def diracOne : B0039.L2Fin G ℝ := ⟨fun v => if v = 1 then 1 else 0⟩

variable {G}

theorem dist_diracOne_sq_le (g : G) : dist (diracOne G) (leftHom g (diracOne G)) ^ 2 ≤ 1 := by
  rw [B0039.L2Fin.dist_sq]
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [div_le_one hG]
  have h : ∀ v, dist ((diracOne G).val v) ((leftHom g (diracOne G)).val v) ^ 2 ≤ 1 := by
    intro v
    show dist (if v = 1 then (1 : ℝ) else 0) (if g⁻¹ * v = 1 then (1 : ℝ) else 0) ^ 2 ≤ 1
    split_ifs <;> norm_num [Real.dist_eq]
  calc ∑ v, dist ((diracOne G).val v) ((leftHom g (diracOne G)).val v) ^ 2
      ≤ ∑ _v : G, (1 : ℝ) := sum_le_sum fun v _ => h v
    _ = Fintype.card G := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one]

theorem leftHom_diracOne_injective :
    Function.Injective fun g : G => leftHom g (diracOne G) := by
  intro g g' h
  have h1 := congrArg (fun φ : B0039.L2Fin G ℝ => φ.val g) h
  change (if g⁻¹ * g = 1 then (1 : ℝ) else 0) = if g'⁻¹ * g = 1 then 1 else 0 at h1
  rw [inv_mul_cancel, ite_eq_left rfl] at h1
  by_contra hne
  rw [ite_eq_right fun h' => hne (inv_mul_eq_one.1 h').symm] at h1
  norm_num at h1

end Regular

theorem finiteEntropy_of_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (P : Ω → ℕ) (n : ℕ) (h : ∀ ω, P ω ≤ n) : FiniteEntropy μ P := by
  have e : (fun ω => min (P ω) n) = P := funext fun ω => min_eq_left (h ω)
  have := finiteEntropy_min μ P n
  rwa [e] at this

theorem displacement_sq_bounds {K h D1 D2 A C C' ℓ e : ℝ} (hK1 : 1 ≤ K) (hℓ : 0 ≤ ℓ) (he : 0 < e)
    (he1 : e < 1) (h1 : K⁻¹ * h ≤ D1) (h2 : D1 ≤ h) (h3 : ℓ / e - 6 ≤ h)
    (h4 : h ≤ A + C' * (ℓ / e)) (h5 : 0 ≤ D2) (h6 : D2 ≤ 1) (hC6 : 6 ≤ C) (hCA : |A| + 1 ≤ C)
    (hCd : C' / e ≤ C) : K⁻¹ * ℓ - C ≤ D1 + D2 ∧ D1 + D2 ≤ C * (1 + ℓ) := by
  have hK0 : 0 ≤ K⁻¹ := inv_nonneg.2 (by linarith)
  have hK1' : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK1
  have hℓe : ℓ ≤ ℓ / e := by
    rw [le_div_iff₀ he]
    nlinarith
  constructor
  · have t1 : K⁻¹ * (ℓ - 6) ≤ K⁻¹ * h := mul_le_mul_of_nonneg_left (by linarith) hK0
    have t2 : K⁻¹ * 6 ≤ 6 := by nlinarith
    nlinarith
  · have t1 : C' * (ℓ / e) = C' / e * ℓ := by ring
    have t2 : C' / e * ℓ ≤ C * ℓ := mul_le_mul_of_nonneg_right hCd hℓ
    have t3 : A ≤ |A| := le_abs_self A
    nlinarith

variable {p : ℕ} [hp : Fact p.Prime] {d : ℕ}

local notation "SL" => Matrix.SpecialLinearGroup (Fin d) (ZMod p)

local notation "mat" g => ((g : Matrix.SpecialLinearGroup (Fin d) (ZMod p)) :
  Matrix (Fin d) (Fin d) (ZMod p))

@[instance_reducible]
def specialLinearAction : MulAction SL (Fin d → ZMod p) where
  smul g U := (mat g).mulVec U
  one_smul U := by
    show (mat (1 : SL)).mulVec U = U
    rw [Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
  mul_smul g h U := by
    show (mat (g * h)).mulVec U = (mat g).mulVec ((mat h).mulVec U)
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec]

theorem specialLinearHeightAction : B0039.NoHadamardExpanders → ∀ d : ℕ, 1 ≤ d →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime], ∃ (X : B0039.HadamardSpace)
      (ρ : Matrix.SpecialLinearGroup (Fin d) (ZMod p) →* (X ≃ᵢ X)) (o : X),
      Function.Injective (fun g => ρ g o) ∧
      ∀ g, c * Real.log (matrixHeight p d g) - C ≤ dist o (ρ g o) ^ 2 ∧
        dist o (ρ g o) ^ 2 ≤ C * (1 + Real.log (matrixHeight p d g)) := by
  intro hH d hd
  have hd1 : 1 ≤ d := by omega
  obtain ⟨K, hK1, δ, hA⟩ := conditionalEntropyHadamardEmbedding hH
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  refine ⟨K⁻¹, max (max (|boxEntropyConstant d| + 1) (d * (d + 1) / Real.log 2)) 6,
    inv_pos.2 (by linarith), lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun p _ => ?_⟩
  have : IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set (Fin d → ZMod p))) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  obtain ⟨X, x, hb, -, hact⟩ :=
    hA (Fin d → ZMod p) (ProbabilityTheory.uniformOn (Set.univ : Set (Fin d → ZMod p)))
  let : MulAction (Matrix.SpecialLinearGroup (Fin d) (ZMod p)) (Fin d → ZMod p) :=
    specialLinearAction
  obtain ⟨ρ, hρ⟩ := hact (Matrix.SpecialLinearGroup (Fin d) (ZMod p))
    fun γ => ⟨measurable_of_countable _, uniformOn_map_equiv (mulVecEquiv γ)⟩
  have hfin : ∀ g : Matrix.SpecialLinearGroup (Fin d) (ZMod p),
      FiniteEntropy (ProbabilityTheory.uniformOn (Set.univ : Set (Fin d → ZMod p)))
        fun U => Encodable.encode (boxIndex p d g U) := fun g =>
    finiteEntropy_of_le _ _ (univ.sup fun U => Encodable.encode (boxIndex p d g U))
      fun U => le_sup (f := fun U => Encodable.encode (boxIndex p d g U)) (mem_univ U)
  have hrot : ∀ g : Matrix.SpecialLinearGroup (Fin d) (ZMod p),
      ρ g (x fun U => Encodable.encode (boxIndex p d 1 U)) =
        x fun U => Encodable.encode (boxIndex p d g U) := by
    intro g
    rw [hρ g _ (measurable_of_countable _) (hfin 1)]
    congr 1
    funext U
    show Encodable.encode (boxIndex p d 1 (((g⁻¹ : Matrix.SpecialLinearGroup (Fin d) (ZMod p)) :
      Matrix (Fin d) (Fin d) (ZMod p)).mulVec U)) = Encodable.encode (boxIndex p d g U)
    rw [boxIndex_one_eq]
    rfl
  refine ⟨pairSpace X (l2Space (Matrix.SpecialLinearGroup (Fin d) (ZMod p))),
    pairHom (Y := l2Space (Matrix.SpecialLinearGroup (Fin d) (ZMod p))) ρ leftHom,
    pairPoint (x fun U => Encodable.encode (boxIndex p d 1 U)) (diracOne _), ?_, fun g => ?_⟩
  · intro g g' h
    exact leftHom_diracOne_injective
      (congrArg (fun F : PairCarrier X (l2Space (Matrix.SpecialLinearGroup (Fin d) (ZMod p))) =>
        (F.val false : B0039.L2Fin (Matrix.SpecialLinearGroup (Fin d) (ZMod p)) ℝ)) h)
  have e : dist (pairPoint (Y := l2Space (Matrix.SpecialLinearGroup (Fin d) (ZMod p)))
      (x fun U => Encodable.encode (boxIndex p d 1 U)) (diracOne _))
      (pairPoint (Y := l2Space (Matrix.SpecialLinearGroup (Fin d) (ZMod p)))
        (ρ g (x fun U => Encodable.encode (boxIndex p d 1 U))) (leftHom g (diracOne _))) ^ 2 =
      dist (x fun U => Encodable.encode (boxIndex p d 1 U))
          (x fun U => Encodable.encode (boxIndex p d g U)) ^ 2 +
        dist (diracOne _) (leftHom g (diracOne _)) ^ 2 := by
    rw [dist_pairPoint_sq, hrot g]
  have hB1 : (1 : ℝ) ≤ matrixHeight p d g := by exact_mod_cast one_le_matrixHeight g hd1
  have hbnd := hb _ _ (measurable_of_countable _) (measurable_of_countable _) (hfin 1) (hfin g)
  have hlow := logb_matrixHeight_sub_le g hd1
  have hup := (maxCondEntropy_boxIndex_le g).trans
    (logb_boxCountBound_le d _ (one_le_matrixHeight g hd1))
  unfold Real.logb at hlow hup
  have hD2 := dist_diracOne_sq_le (G := Matrix.SpecialLinearGroup (Fin d) (ZMod p)) g
  obtain ⟨l, u⟩ := displacement_sq_bounds (C' := (d : ℝ) * (d + 1)) hK1
    (Real.log_nonneg hB1) hl2 hl2' hbnd.1 hbnd.2 hlow hup
    (sq_nonneg _) hD2 (le_max_right _ _) ((le_max_left _ _).trans (le_max_left _ _))
    ((le_max_right _ _).trans (le_max_left _ _))
  exact ⟨l.trans_eq e.symm, e.le.trans u⟩

theorem specialLinearHeight : Statements.SpecialLinearHeight :=
  ⟨fun _ hd _ _ g => boxPartitionEntropyHeight hd g, specialLinearHeightAction⟩

end

end B0116
