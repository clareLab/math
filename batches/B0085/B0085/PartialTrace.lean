module

public import B0085.Entropy
public import B0085.Matrix.Monotone

@[expose] public section

namespace B0085

open Matrix Statements
open scoped ComplexOrder Kronecker

section Index

variable {κ : Type} [DecidableEq κ] {d : κ → ℕ} {S T U : Finset κ}

def restrictIdx (h : T ⊆ S) (u : IdxIn d S) : IdxIn d T := fun i => u ⟨i.1, h i.2⟩

def AgreeOff (T : Finset κ) (u u' : IdxIn d S) : Prop := ∀ i : {i // i ∈ S}, i.1 ∉ T → u i = u' i

instance (T : Finset κ) (u u' : IdxIn d S) : Decidable (AgreeOff T u u') := by
  unfold AgreeOff
  infer_instance

def glueIdx (u : IdxIn d S) (t : IdxIn d T) : IdxIn d S :=
  fun i => if hi : i.1 ∈ T then t ⟨i.1, hi⟩ else u i

theorem restrictIdx_glueIdx (h : T ⊆ S) (u : IdxIn d S) (t : IdxIn d T) :
    restrictIdx h (glueIdx u t) = t := by
  funext i
  simp [restrictIdx, glueIdx, i.2]

theorem agreeOff_glueIdx (u : IdxIn d S) (t : IdxIn d T) : AgreeOff T u (glueIdx u t) :=
  fun i hi => by simp [glueIdx, hi]

theorem glueIdx_restrictIdx (h : T ⊆ S) {u w : IdxIn d S} (hw : AgreeOff T u w) :
    glueIdx u (restrictIdx h w) = w := by
  funext i
  by_cases hi : i.1 ∈ T
  · simp [glueIdx, restrictIdx, hi]
  · simp [glueIdx, hi, hw i hi]

omit [DecidableEq κ] in
theorem AgreeOff.symm {u u' : IdxIn d S} (h : AgreeOff T u u') : AgreeOff T u' u :=
  fun i hi => (h i hi).symm

omit [DecidableEq κ] in
theorem AgreeOff.trans {u u' u'' : IdxIn d S} (h : AgreeOff T u u') (h' : AgreeOff T u' u'') :
    AgreeOff T u u'' :=
  fun i hi => (h i hi).trans (h' i hi)

omit [DecidableEq κ] in
theorem agreeOff_refl (u : IdxIn d S) : AgreeOff T u u := fun _ _ => rfl

theorem eq_of_agreeOff (h : T ⊆ S) {u u' : IdxIn d S} (ha : AgreeOff T u u')
    (hr : restrictIdx h u = restrictIdx h u') : u = u' := by
  funext i
  by_cases hi : i.1 ∈ T
  · have h1 := congrFun hr ⟨i.1, hi⟩
    simpa [restrictIdx] using h1
  · exact ha i hi

theorem agreeOff_iff (hTS : T ⊆ S) (hUT : U ⊆ T) {u u' : IdxIn d S} :
    AgreeOff U u u' ↔ AgreeOff T u u' ∧ AgreeOff U (restrictIdx hTS u) (restrictIdx hTS u') := by
  constructor
  · intro h
    exact ⟨fun i hi => h i fun hU => hi (hUT hU), fun i hi => h ⟨i.1, hTS i.2⟩ hi⟩
  · rintro ⟨h1, h2⟩ i hi
    by_cases hT : i.1 ∈ T
    · exact h2 ⟨i.1, hT⟩ hi
    · exact h1 i hT

theorem sum_agreeOff {M : Type} [AddCommMonoid M] (h : T ⊆ S) (u : IdxIn d S)
    (F : IdxIn d T → M) :
    ∑ w : IdxIn d S, (if AgreeOff T u w then F (restrictIdx h w) else 0) = ∑ t, F t := by
  rw [← Finset.sum_filter]
  exact Finset.sum_nbij' (restrictIdx h) (glueIdx u) (fun _ _ => Finset.mem_univ _)
    (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, agreeOff_glueIdx u t⟩)
    (fun w hw => glueIdx_restrictIdx h (Finset.mem_filter.mp hw).2)
    (fun t _ => restrictIdx_glueIdx h u t) (fun _ _ => rfl)

theorem sum_agreeOff_restrict {M : Type} [AddCommMonoid M] (h : T ⊆ S) (u : IdxIn d S)
    (t : IdxIn d T) (F : IdxIn d S → M) :
    ∑ w : IdxIn d S, (if restrictIdx h w = t ∧ AgreeOff T u w then F w else 0) =
      F (glueIdx u t) := by
  rw [Finset.sum_eq_single (glueIdx u t)]
  · rw [ite_eq_left ⟨restrictIdx_glueIdx h u t, agreeOff_glueIdx u t⟩]
  · intro w _ hw
    refine ite_eq_right fun hc => hw ?_
    rw [← hc.1, glueIdx_restrictIdx h hc.2]
  · intro hc
    exact absurd (Finset.mem_univ _) hc

end Index

section Operators

variable {κ : Type} [DecidableEq κ] {d : κ → ℕ} {E : Type} [Fintype E] [DecidableEq E]
  {S T U : Finset κ}

def liftOp (h : T ⊆ S) (G : Matrix (E × IdxIn d T) (E × IdxIn d T) ℂ) :
    Matrix (E × IdxIn d S) (E × IdxIn d S) ℂ :=
  Matrix.of fun x y =>
    if AgreeOff T x.2 y.2 then G (x.1, restrictIdx h x.2) (y.1, restrictIdx h y.2) else 0

def partialTrace (h : T ⊆ S) (K : Matrix (E × IdxIn d S) (E × IdxIn d S) ℂ) :
    Matrix (E × IdxIn d T) (E × IdxIn d T) ℂ :=
  Matrix.of fun x y => ∑ u : IdxIn d S, ∑ u' : IdxIn d S,
    if restrictIdx h u = x.2 ∧ restrictIdx h u' = y.2 ∧ AgreeOff T u u' then
      K (x.1, u) (y.1, u') else 0

omit [Fintype E] [DecidableEq E] in
theorem liftOp_apply (h : T ⊆ S) (G : Matrix (E × IdxIn d T) (E × IdxIn d T) ℂ)
    (x y : E × IdxIn d S) : liftOp h G x y =
      if AgreeOff T x.2 y.2 then G (x.1, restrictIdx h x.2) (y.1, restrictIdx h y.2) else 0 :=
  rfl

omit [Fintype E] [DecidableEq E] in
theorem partialTrace_apply (h : T ⊆ S) (K : Matrix (E × IdxIn d S) (E × IdxIn d S) ℂ)
    (x y : E × IdxIn d T) : partialTrace h K x y = ∑ u : IdxIn d S, ∑ u' : IdxIn d S,
      if restrictIdx h u = x.2 ∧ restrictIdx h u' = y.2 ∧ AgreeOff T u u' then
        K (x.1, u) (y.1, u') else 0 :=
  rfl

omit [Fintype E] [DecidableEq E] in
theorem partialTrace_apply' (h : T ⊆ S) (K : Matrix (E × IdxIn d S) (E × IdxIn d S) ℂ)
    (x y : E × IdxIn d T) : partialTrace h K x y =
      ∑ u : IdxIn d S, if restrictIdx h u = x.2 then K (x.1, u) (y.1, glueIdx u y.2) else 0 := by
  rw [partialTrace_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : restrictIdx h u = x.2
  · rw [ite_eq_left hu, ← sum_agreeOff_restrict h u y.2 (fun w => K (x.1, u) (y.1, w))]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : restrictIdx h w = y.2 ∧ AgreeOff T u w
    · rw [ite_eq_left ⟨hu, hw⟩, ite_eq_left hw]
    · rw [ite_eq_right fun hc => hw hc.2, ite_eq_right hw]
  · rw [ite_eq_right hu]
    exact Finset.sum_eq_zero fun w _ => ite_eq_right fun hc => hu hc.1

omit [DecidableEq E] in
theorem liftOp_mul (h : T ⊆ S) (G G' : Matrix (E × IdxIn d T) (E × IdxIn d T) ℂ) :
    liftOp h G * liftOp h G' = liftOp h (G * G') := by
  ext x z
  rw [Matrix.mul_apply, liftOp_apply, Matrix.mul_apply]
  simp only [liftOp_apply, Fintype.sum_prod_type]
  by_cases hxz : AgreeOff T x.2 z.2
  · rw [ite_eq_left hxz]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← sum_agreeOff h x.2 (fun t => G (x.1, restrictIdx h x.2) (f, t) *
      G' (f, t) (z.1, restrictIdx h z.2))]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hxw : AgreeOff T x.2 w
    · rw [ite_eq_left hxw, ite_eq_left (hxw.symm.trans hxz), ite_eq_left hxw]
    · rw [ite_eq_right hxw, ite_eq_right hxw, zero_mul]
  · rw [ite_eq_right hxz]
    refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun w _ => ?_
    by_cases hxw : AgreeOff T x.2 w
    · rw [ite_eq_right fun hwz => hxz (hxw.trans hwz), mul_zero]
    · rw [ite_eq_right hxw, zero_mul]

omit [Fintype E] [DecidableEq E] in
theorem conjTranspose_liftOp (h : T ⊆ S) (G : Matrix (E × IdxIn d T) (E × IdxIn d T) ℂ) :
    (liftOp h G)ᴴ = liftOp h Gᴴ := by
  ext x y
  rw [Matrix.conjTranspose_apply, liftOp_apply, liftOp_apply, Matrix.conjTranspose_apply]
  by_cases hxy : AgreeOff T x.2 y.2
  · rw [ite_eq_left hxy.symm, ite_eq_left hxy]
  · rw [ite_eq_right fun h' => hxy h'.symm, ite_eq_right hxy, star_zero]

omit [Fintype E] in
theorem liftOp_one (h : T ⊆ S) :
    liftOp h (1 : Matrix (E × IdxIn d T) (E × IdxIn d T) ℂ) = 1 := by
  ext x y
  rw [liftOp_apply]
  by_cases ha : AgreeOff T x.2 y.2
  · rw [ite_eq_left ha]
    by_cases hxy : x = y
    · subst hxy
      simp
    · have hne : (x.1, restrictIdx h x.2) ≠ (y.1, restrictIdx h y.2) := by
        intro he
        apply hxy
        obtain ⟨h1, h2⟩ := Prod.mk.inj he
        exact Prod.ext h1 (eq_of_agreeOff h ha h2)
      rw [Matrix.one_apply_ne hne, Matrix.one_apply_ne hxy]
  · have hxy : x ≠ y := fun hxy => ha (hxy ▸ agreeOff_refl _)
    rw [ite_eq_right ha, Matrix.one_apply_ne hxy]

omit [Fintype E] [DecidableEq E] in
theorem liftOp_sub (h : T ⊆ S) (G G' : Matrix (E × IdxIn d T) (E × IdxIn d T) ℂ) :
    liftOp h (G - G') = liftOp h G - liftOp h G' := by
  ext x y
  simp only [liftOp_apply, Matrix.sub_apply]
  split_ifs <;> simp

omit [Fintype E] [DecidableEq E] in
theorem liftOp_smul (h : T ⊆ S) (c : ℂ) (G : Matrix (E × IdxIn d T) (E × IdxIn d T) ℂ) :
    liftOp h (c • G) = c • liftOp h G := by
  ext x y
  simp only [liftOp_apply, Matrix.smul_apply]
  split_ifs <;> simp

theorem posSemidef_liftOp (h : T ⊆ S) {G : Matrix (E × IdxIn d T) (E × IdxIn d T) ℂ}
    (hG : G.PosSemidef) : (liftOp h G).PosSemidef := by
  have e : liftOp h G = liftOp h (hG.1.cfc Real.sqrt) * (liftOp h (hG.1.cfc Real.sqrt))ᴴ := by
    rw [conjTranspose_liftOp, liftOp_mul, cfc_sqrt_mul_conjTranspose hG]
  rw [e]
  exact posSemidef_self_mul_conjTranspose _

omit [Fintype E] [DecidableEq E] in
theorem liftOp_liftOp (hTS : T ⊆ S) (hUT : U ⊆ T) (G : Matrix (E × IdxIn d U) (E × IdxIn d U) ℂ) :
    liftOp hTS (liftOp hUT G) = liftOp (hUT.trans hTS) G := by
  ext x y
  simp only [liftOp_apply]
  by_cases h1 : AgreeOff T x.2 y.2
  · by_cases h2 : AgreeOff U (restrictIdx hTS x.2) (restrictIdx hTS y.2)
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ((agreeOff_iff hTS hUT).mpr ⟨h1, h2⟩)]
      rfl
    · rw [ite_eq_left h1, ite_eq_right h2,
        ite_eq_right fun h3 => h2 ((agreeOff_iff hTS hUT).mp h3).2]
  · rw [ite_eq_right h1, ite_eq_right fun h3 => h1 ((agreeOff_iff hTS hUT).mp h3).1]

omit [Fintype E] [DecidableEq E] in
theorem liftOp_kronecker_one (h : T ⊆ S) (μ : Matrix E E ℂ) :
    liftOp h (μ ⊗ₖ (1 : Matrix (IdxIn d T) (IdxIn d T) ℂ)) =
      μ ⊗ₖ (1 : Matrix (IdxIn d S) (IdxIn d S) ℂ) := by
  ext x y
  by_cases hxy : x.2 = y.2
  · obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := y
    simp only at hxy
    subst hxy
    rw [liftOp_apply, ite_eq_left (agreeOff_refl _)]
    simp
  · by_cases ha : AgreeOff T x.2 y.2
    · have hr : restrictIdx h x.2 ≠ restrictIdx h y.2 := fun hr => hxy (eq_of_agreeOff h ha hr)
      simp [liftOp_apply, ha, hxy, hr]
    · simp [liftOp_apply, ha, hxy]

omit [DecidableEq E] in
theorem trace_liftOp_mul (h : T ⊆ S) (G : Matrix (E × IdxIn d T) (E × IdxIn d T) ℂ)
    (K : Matrix (E × IdxIn d S) (E × IdxIn d S) ℂ) :
    (liftOp h G * K).trace = (G * partialTrace h K).trace := by
  have hL : ∀ b : E × IdxIn d S, ∑ a, liftOp h G a b * K b a =
      ∑ p : E × IdxIn d T, G p (b.1, restrictIdx h b.2) * K b (p.1, glueIdx b.2 p.2) := by
    intro b
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    dsimp only
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← sum_agreeOff h b.2 (fun t => G (e, t) (b.1, restrictIdx h b.2) *
      K b (e, glueIdx b.2 t))]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [liftOp_apply]
    by_cases hw : AgreeOff T w b.2
    · rw [ite_eq_left hw, ite_eq_left hw.symm, glueIdx_restrictIdx h hw.symm]
    · rw [ite_eq_right hw, ite_eq_right fun h' => hw h'.symm, zero_mul]
  have hR : ∀ p : E × IdxIn d T, ∑ q, G p q * partialTrace h K q p =
      ∑ b : E × IdxIn d S, G p (b.1, restrictIdx h b.2) * K b (p.1, glueIdx b.2 p.2) := by
    intro p
    simp only [partialTrace_apply', Finset.mul_sum]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  calc (liftOp h G * K).trace = ∑ b, ∑ a, liftOp h G a b * K b a := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        exact Finset.sum_comm
    _ = ∑ b : E × IdxIn d S, ∑ p : E × IdxIn d T,
        G p (b.1, restrictIdx h b.2) * K b (p.1, glueIdx b.2 p.2) :=
        Finset.sum_congr rfl fun b _ => hL b
    _ = ∑ p : E × IdxIn d T, ∑ b : E × IdxIn d S,
        G p (b.1, restrictIdx h b.2) * K b (p.1, glueIdx b.2 p.2) := Finset.sum_comm
    _ = ∑ p, ∑ q, G p q * partialTrace h K q p := (Finset.sum_congr rfl fun p _ => hR p).symm
    _ = (G * partialTrace h K).trace := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]

theorem eq_of_trace_mul_eq {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : Matrix ι ι ℂ}
    (h : ∀ Z : Matrix ι ι ℂ, (X * Z).trace = (Y * Z).trace) : X = Y := by
  ext i j
  set Z : Matrix ι ι ℂ := Matrix.of fun a b => if a = j ∧ b = i then 1 else 0 with hZ
  have key : ∀ M : Matrix ι ι ℂ, (M * Z).trace = M i j := by
    intro M
    have e : ∀ a, (M * Z) a a = if a = i then M i j else 0 := by
      intro a
      rw [Matrix.mul_apply]
      by_cases ha : a = i
      · subst ha
        rw [ite_eq_left rfl, Finset.sum_eq_single j]
        · simp [hZ]
        · intro b _ hb
          simp [hZ, hb]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      · rw [ite_eq_right ha]
        exact Finset.sum_eq_zero fun b _ => by simp [hZ, ha]
    simp only [Matrix.trace, Matrix.diag, e, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← key X, ← key Y]
  exact h Z

theorem partialTrace_liftOp_conj (h : T ⊆ S) (G G' : Matrix (E × IdxIn d T) (E × IdxIn d T) ℂ)
    (K : Matrix (E × IdxIn d S) (E × IdxIn d S) ℂ) :
    partialTrace h (liftOp h G * K * (liftOp h G')ᴴ) = G * partialTrace h K * G'ᴴ := by
  refine eq_of_trace_mul_eq fun Z => ?_
  calc (partialTrace h (liftOp h G * K * (liftOp h G')ᴴ) * Z).trace
      = (liftOp h Z * (liftOp h G * K * (liftOp h G')ᴴ)).trace := by
        rw [trace_mul_comm, trace_liftOp_mul]
    _ = (liftOp h (G'ᴴ * Z * G) * K).trace := by
        rw [show liftOp h Z * (liftOp h G * K * (liftOp h G')ᴴ) =
          (liftOp h Z * (liftOp h G * K)) * (liftOp h G')ᴴ by simp only [Matrix.mul_assoc],
          trace_mul_comm, conjTranspose_liftOp, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          liftOp_mul, liftOp_mul]
    _ = (G'ᴴ * Z * G * partialTrace h K).trace := trace_liftOp_mul h _ K
    _ = (G * partialTrace h K * G'ᴴ * Z).trace := by
        rw [Matrix.mul_assoc (G'ᴴ * Z), trace_mul_comm]
        simp only [Matrix.mul_assoc]

theorem partialTrace_liftOp_conj_of_subset (hTS : T ⊆ S) (hUT : U ⊆ T)
    (G G' : Matrix (E × IdxIn d U) (E × IdxIn d U) ℂ)
    (K : Matrix (E × IdxIn d S) (E × IdxIn d S) ℂ) :
    partialTrace hTS (liftOp (hUT.trans hTS) G * K * (liftOp (hUT.trans hTS) G')ᴴ) =
      liftOp hUT G * partialTrace hTS K * (liftOp hUT G')ᴴ := by
  rw [← liftOp_liftOp hTS hUT, ← liftOp_liftOp hTS hUT, partialTrace_liftOp_conj]

omit [Fintype E] [DecidableEq E] in
theorem conjTranspose_partialTrace (h : T ⊆ S) (K : Matrix (E × IdxIn d S) (E × IdxIn d S) ℂ) :
    (partialTrace h K)ᴴ = partialTrace h Kᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, partialTrace_apply, star_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
  by_cases hc : restrictIdx h u = x.2 ∧ restrictIdx h u' = y.2 ∧ AgreeOff T u u'
  · rw [ite_eq_left ⟨hc.2.1, hc.1, hc.2.2.symm⟩, ite_eq_left hc]
  · rw [ite_eq_right fun h' => hc ⟨h'.2.1, h'.1, h'.2.2.symm⟩, ite_eq_right hc, star_zero]

omit [Fintype E] [DecidableEq E] in
theorem partialTrace_sub (h : T ⊆ S) (K K' : Matrix (E × IdxIn d S) (E × IdxIn d S) ℂ) :
    partialTrace h (K - K') = partialTrace h K - partialTrace h K' := by
  ext x y
  simp only [partialTrace_apply, Matrix.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
  split_ifs <;> simp

omit [Fintype E] [DecidableEq E] in
theorem partialTrace_smul (h : T ⊆ S) (c : ℂ) (K : Matrix (E × IdxIn d S) (E × IdxIn d S) ℂ) :
    partialTrace h (c • K) = c • partialTrace h K := by
  ext x y
  simp only [partialTrace_apply, Matrix.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
  split_ifs <;> simp

theorem dotProduct_mulVec_eq_trace {ι : Type} [Fintype ι] (z : ι → ℂ) (X : Matrix ι ι ℂ) :
    star z ⬝ᵥ (X *ᵥ z) = (vecMulVec z (star z) * X).trace := by
  simp only [dotProduct, mulVec, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem posSemidef_partialTrace (h : T ⊆ S) {K : Matrix (E × IdxIn d S) (E × IdxIn d S) ℂ}
    (hK : K.PosSemidef) : (partialTrace h K).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z => ?_
  · change (partialTrace h K)ᴴ = partialTrace h K
    rw [conjTranspose_partialTrace, hK.1.eq]
  · rw [dotProduct_mulVec_eq_trace, ← trace_liftOp_mul]
    exact trace_mul_nonneg (posSemidef_liftOp h (posSemidef_vecMulVec_self_star z)) hK

theorem trace_partialTrace (h : T ⊆ S) (K : Matrix (E × IdxIn d S) (E × IdxIn d S) ℂ) :
    (partialTrace h K).trace = K.trace := by
  have h1 := trace_liftOp_mul h 1 K
  rw [liftOp_one, Matrix.one_mul, Matrix.one_mul] at h1
  exact h1.symm

end Operators

end B0085
