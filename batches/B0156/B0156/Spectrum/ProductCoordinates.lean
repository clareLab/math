module

public import B0156.Spectrum.IsometryCount
public import B0156.Spectrum.InterchangeSpectrum
public import B0156.Spectrum.ClassAverage

@[expose] public section

namespace B0156

open Matrix Finset
open scoped MatrixOrder ComplexOrder

variable {v a b : ℕ} (L : Finset (Fin v)) (ha : L.card = a) (hb : Lᶜ.card = b)

noncomputable def leftEmbedding : Fin a ↪ Fin v := (L.orderEmbOfFin ha).toEmbedding

noncomputable def rightEmbedding : Fin b ↪ Fin v := (Lᶜ.orderEmbOfFin hb).toEmbedding

lemma leftEmbedding_mem (t : Fin a) : leftEmbedding L ha t ∈ L := L.orderEmbOfFin_mem ha t

lemma rightEmbedding_notMem (t : Fin b) : rightEmbedding L hb t ∉ L :=
  mem_compl.mp (Lᶜ.orderEmbOfFin_mem hb t)

lemma exists_leftEmbedding_eq {i : Fin v} (hi : i ∈ L) : ∃ t, leftEmbedding L ha t = i := by
  have h : i ∈ Set.range (L.orderEmbOfFin ha) := by
    rw [range_orderEmbOfFin]
    exact hi
  obtain ⟨t, ht⟩ := h
  exact ⟨t, ht⟩

lemma exists_rightEmbedding_eq {i : Fin v} (hi : i ∉ L) : ∃ t, rightEmbedding L hb t = i := by
  have h : i ∈ Set.range (Lᶜ.orderEmbOfFin hb) := by
    rw [range_orderEmbOfFin]
    exact mem_compl.mpr hi
  obtain ⟨t, ht⟩ := h
  exact ⟨t, ht⟩

lemma map_leftEmbedding : univ.map (leftEmbedding L ha) = L := by
  ext i
  rw [mem_map]
  constructor
  · rintro ⟨t, -, rfl⟩
    exact leftEmbedding_mem L ha t
  · intro hi
    obtain ⟨t, ht⟩ := exists_leftEmbedding_eq L ha hi
    exact ⟨t, mem_univ t, ht⟩

lemma map_rightEmbedding : univ.map (rightEmbedding L hb) = Lᶜ := by
  ext i
  rw [mem_map]
  constructor
  · rintro ⟨t, -, rfl⟩
    exact mem_compl.mpr (rightEmbedding_notMem L hb t)
  · intro hi
    obtain ⟨t, ht⟩ := exists_rightEmbedding_eq L hb (mem_compl.mp hi)
    exact ⟨t, mem_univ t, ht⟩

lemma sum_mem_eq_sum_leftEmbedding {M : Type*} [AddCommMonoid M] (g : Fin v → M) :
    ∑ i ∈ L, g i = ∑ t, g (leftEmbedding L ha t) := by
  rw [← sum_map univ (leftEmbedding L ha) g, map_leftEmbedding]

lemma sum_compl_eq_sum_rightEmbedding {M : Type*} [AddCommMonoid M] (g : Fin v → M) :
    ∑ i ∈ Lᶜ, g i = ∑ t, g (rightEmbedding L hb t) := by
  rw [← sum_map univ (rightEmbedding L hb) g, map_rightEmbedding]

noncomputable def joinConfig (T : Config a) (V : Config b) : Config v :=
  T.map (leftEmbedding L ha) ∪ V.map (rightEmbedding L hb)

noncomputable def leftPart (U : Config v) : Config a :=
  univ.filter fun t => leftEmbedding L ha t ∈ U

noncomputable def rightPart (U : Config v) : Config b :=
  univ.filter fun t => rightEmbedding L hb t ∈ U

lemma leftEmbedding_mem_joinConfig {T : Config a} {V : Config b} {t : Fin a} :
    leftEmbedding L ha t ∈ joinConfig L ha hb T V ↔ t ∈ T := by
  unfold joinConfig
  rw [mem_union, mem_map']
  constructor
  · rintro (h | h)
    · exact h
    · obtain ⟨u, -, hu⟩ := mem_map.mp h
      have h1 := rightEmbedding_notMem L hb u
      rw [hu] at h1
      exact absurd (leftEmbedding_mem L ha t) h1
  · exact Or.inl

lemma rightEmbedding_mem_joinConfig {T : Config a} {V : Config b} {t : Fin b} :
    rightEmbedding L hb t ∈ joinConfig L ha hb T V ↔ t ∈ V := by
  unfold joinConfig
  rw [mem_union, mem_map']
  constructor
  · rintro (h | h)
    · obtain ⟨u, -, hu⟩ := mem_map.mp h
      have h1 := leftEmbedding_mem L ha u
      rw [hu] at h1
      exact absurd h1 (rightEmbedding_notMem L hb t)
    · exact h
  · exact Or.inr

lemma insert_joinConfig_left (T : Config a) (V : Config b) (t : Fin a) :
    insert (leftEmbedding L ha t) (joinConfig L ha hb T V) =
      joinConfig L ha hb (insert t T) V := by
  unfold joinConfig
  rw [map_insert, insert_union]

lemma insert_joinConfig_right (T : Config a) (V : Config b) (t : Fin b) :
    insert (rightEmbedding L hb t) (joinConfig L ha hb T V) =
      joinConfig L ha hb T (insert t V) := by
  unfold joinConfig
  rw [map_insert, union_insert]

lemma leftPart_joinConfig (T : Config a) (V : Config b) :
    leftPart L ha (joinConfig L ha hb T V) = T := by
  ext t
  rw [leftPart, mem_filter, leftEmbedding_mem_joinConfig]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ t, h⟩⟩

lemma rightPart_joinConfig (T : Config a) (V : Config b) :
    rightPart L hb (joinConfig L ha hb T V) = V := by
  ext t
  rw [rightPart, mem_filter, rightEmbedding_mem_joinConfig]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ t, h⟩⟩

lemma joinConfig_leftPart_rightPart (U : Config v) :
    joinConfig L ha hb (leftPart L ha U) (rightPart L hb U) = U := by
  ext i
  by_cases hi : i ∈ L
  · obtain ⟨t, rfl⟩ := exists_leftEmbedding_eq L ha hi
    rw [leftEmbedding_mem_joinConfig, leftPart, mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ t, h⟩⟩
  · obtain ⟨t, rfl⟩ := exists_rightEmbedding_eq L hb hi
    rw [rightEmbedding_mem_joinConfig, rightPart, mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ t, h⟩⟩

noncomputable def joinEquiv : Config a × Config b ≃ Config v where
  toFun p := joinConfig L ha hb p.1 p.2
  invFun U := (leftPart L ha U, rightPart L hb U)
  left_inv p :=
    Prod.ext (leftPart_joinConfig L ha hb p.1 p.2) (rightPart_joinConfig L ha hb p.1 p.2)
  right_inv U := joinConfig_leftPart_rightPart L ha hb U

lemma sum_config_eq_sum_joinConfig {M : Type*} [AddCommMonoid M] (f : Config v → M) :
    ∑ U, f U = ∑ T : Config a, ∑ V : Config b, f (joinConfig L ha hb T V) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (joinEquiv L ha hb) _ _ fun _ => rfl).symm

lemma inter_joinConfig (T : Config a) (V : Config b) :
    joinConfig L ha hb T V ∩ L = T.map (leftEmbedding L ha) := by
  ext i
  rw [mem_inter]
  constructor
  · rintro ⟨h, hi⟩
    obtain ⟨t, rfl⟩ := exists_leftEmbedding_eq L ha hi
    exact mem_map_of_mem _ ((leftEmbedding_mem_joinConfig L ha hb).mp h)
  · intro h
    obtain ⟨t, ht, rfl⟩ := mem_map.mp h
    exact ⟨(leftEmbedding_mem_joinConfig L ha hb).mpr ht, leftEmbedding_mem L ha t⟩

lemma sdiff_joinConfig (T : Config a) (V : Config b) :
    joinConfig L ha hb T V \ L = V.map (rightEmbedding L hb) := by
  ext i
  rw [mem_sdiff]
  constructor
  · rintro ⟨h, hi⟩
    obtain ⟨t, rfl⟩ := exists_rightEmbedding_eq L hb hi
    exact mem_map_of_mem _ ((rightEmbedding_mem_joinConfig L ha hb).mp h)
  · intro h
    obtain ⟨t, ht, rfl⟩ := mem_map.mp h
    exact ⟨(rightEmbedding_mem_joinConfig L ha hb).mpr ht, rightEmbedding_notMem L hb t⟩

lemma leftCount_joinConfig (T : Config a) (V : Config b) :
    leftCount L (joinConfig L ha hb T V) = T.card := by
  rw [leftCount, inter_joinConfig, card_map]

lemma rightCount_joinConfig (T : Config a) (V : Config b) :
    rightCount L (joinConfig L ha hb T V) = V.card := by
  rw [rightCount, sdiff_joinConfig, card_map]

include hb in
lemma card_leftPart (U : Config v) : (leftPart L ha U).card = leftCount L U := by
  conv_rhs => rw [← joinConfig_leftPart_rightPart L ha hb U]
  rw [leftCount_joinConfig]

include ha in
lemma card_rightPart (U : Config v) : (rightPart L hb U).card = rightCount L U := by
  conv_rhs => rw [← joinConfig_leftPart_rightPart L ha hb U]
  rw [rightCount_joinConfig]

noncomputable def leftSlice (f : Config v → ℂ) (V : Config b) : Config a → ℂ :=
  fun T => f (joinConfig L ha hb T V)

noncomputable def rightSlice (f : Config v → ℂ) (T : Config a) : Config b → ℂ :=
  fun V => f (joinConfig L ha hb T V)

lemma normSq_ofReal_mul_sub (α : ℝ) (x y : ℂ) :
    Complex.normSq ((α : ℂ) * x - (α : ℂ) * y) =
      α ^ 2 * Complex.normSq ((1 : ℝ) * x - ((1 : ℝ) : ℂ) * y) := by
  rw [← mul_sub, Complex.normSq_mul, Complex.normSq_ofReal, Complex.ofReal_one, one_mul,
    one_mul]
  ring

lemma exchangeEnergy_leftEmbedding (s : Fin v → ℝ) {α : ℝ} (hs : ∀ i ∈ L, s i = α)
    (f : Config v → ℂ) (t t' : Fin a) :
    exchangeEnergy s f (leftEmbedding L ha t) (leftEmbedding L ha t') =
      α ^ 2 * ∑ V, exchangeEnergy (fun _ => 1) (leftSlice L ha hb f V) t t' := by
  unfold exchangeEnergy
  rw [sum_config_eq_sum_joinConfig L ha hb, mul_sum]
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun V _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun T _ => ?_
  simp only [leftEmbedding_mem_joinConfig, insert_joinConfig_left, leftSlice,
    hs _ (leftEmbedding_mem L ha t), hs _ (leftEmbedding_mem L ha t')]
  split_ifs
  · exact normSq_ofReal_mul_sub α _ _
  · ring

lemma exchangeEnergy_rightEmbedding (s : Fin v → ℝ) {β : ℝ} (hs : ∀ i ∉ L, s i = β)
    (f : Config v → ℂ) (t t' : Fin b) :
    exchangeEnergy s f (rightEmbedding L hb t) (rightEmbedding L hb t') =
      β ^ 2 * ∑ T, exchangeEnergy (fun _ => 1) (rightSlice L ha hb f T) t t' := by
  unfold exchangeEnergy
  rw [sum_config_eq_sum_joinConfig L ha hb, mul_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun V _ => ?_
  simp only [rightEmbedding_mem_joinConfig, insert_joinConfig_right, rightSlice,
    hs _ (rightEmbedding_notMem L hb t), hs _ (rightEmbedding_notMem L hb t')]
  split_ifs
  · exact normSq_ofReal_mul_sub β _ _
  · ring

variable (Ua : Matrix (Config a) (Config a) ℂ) (Ub : Matrix (Config b) (Config b) ℂ)

noncomputable def productCoefficients : (Config v → ℂ) →ₗ[ℂ] (Config a × Config b → ℂ) where
  toFun f p := ∑ T, ∑ V, star (Ua T p.1) * star (Ub V p.2) * f (joinConfig L ha hb T V)
  map_add' f g := by
    ext p
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c f := by
    ext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun T _ => sum_congr rfl fun V _ => by ring

lemma productCoefficients_apply (f : Config v → ℂ) (p : Config a × Config b) :
    productCoefficients L ha hb Ua Ub f p =
      ∑ T, ∑ V, star (Ua T p.1) * star (Ub V p.2) * f (joinConfig L ha hb T V) := rfl

lemma productCoefficients_eq_left (f : Config v → ℂ) (p : Config a) (q : Config b) :
    productCoefficients L ha hb Ua Ub f (p, q) =
      (star Ub *ᵥ fun V => (star Ua *ᵥ leftSlice L ha hb f V) p) q := by
  simp only [productCoefficients_apply, mulVec, dotProduct, star_apply, leftSlice, mul_sum]
  conv_lhs => rw [sum_comm]
  exact sum_congr rfl fun V _ => sum_congr rfl fun T _ => by ring

lemma productCoefficients_eq_right (f : Config v → ℂ) (p : Config a) (q : Config b) :
    productCoefficients L ha hb Ua Ub f (p, q) =
      (star Ua *ᵥ fun T => (star Ub *ᵥ rightSlice L ha hb f T) q) p := by
  simp only [productCoefficients_apply, mulVec, dotProduct, star_apply, rightSlice, mul_sum]
  exact sum_congr rfl fun T _ => sum_congr rfl fun V _ => by ring

variable {Ua Ub}

lemma sum_normSq_productCoefficients_left (hUb : Ub * star Ub = 1) (f : Config v → ℂ)
    (p : Config a) :
    ∑ q, Complex.normSq (productCoefficients L ha hb Ua Ub f (p, q)) =
      ∑ V, Complex.normSq ((star Ua *ᵥ leftSlice L ha hb f V) p) := by
  simp only [productCoefficients_eq_left]
  exact sum_normSq_star_mulVec hUb _

lemma sum_normSq_productCoefficients_right (hUa : Ua * star Ua = 1) (f : Config v → ℂ)
    (q : Config b) :
    ∑ p, Complex.normSq (productCoefficients L ha hb Ua Ub f (p, q)) =
      ∑ T, Complex.normSq ((star Ub *ᵥ rightSlice L ha hb f T) q) := by
  simp only [productCoefficients_eq_right]
  exact sum_normSq_star_mulVec hUa _

theorem sum_normSq_productCoefficients (hUa : Ua * star Ua = 1) (hUb : Ub * star Ub = 1)
    (f : Config v → ℂ) :
    ∑ k, Complex.normSq (productCoefficients L ha hb Ua Ub f k) =
      ∑ U, Complex.normSq (f U) := by
  rw [Fintype.sum_prod_type]
  simp only [sum_normSq_productCoefficients_left L ha hb hUb]
  rw [sum_comm]
  simp only [sum_normSq_star_mulVec hUa]
  rw [sum_config_eq_sum_joinConfig L ha hb, sum_comm]
  rfl

lemma sum_exchangeEnergy_one_eq_eigenvalues (m : ℕ) (φ : Config m → ℂ) :
    ∑ t, ∑ t', exchangeEnergy (fun _ => 1) φ t t' =
      2 * ∑ p, (isHermitian_interchangeLaplacian m).eigenvalues p *
        Complex.normSq ((star ((isHermitian_interchangeLaplacian m).eigenvectorUnitary :
          Matrix (Config m) (Config m) ℂ) *ᵥ φ) p) := by
  rw [sum_exchangeEnergy_one, ← re_star_dotProduct_mulVec_eq_sum_eigenvalues,
    re_star_dotProduct_interchangeLaplacian]
  ring

end B0156
