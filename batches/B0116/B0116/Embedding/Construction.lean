module

public import B0116.Embedding.Stage
public import B0116.Metric.Ultralimit

@[expose] public section

namespace B0116

open MeasureTheory Finset Real Filter Topology

noncomputable section

section Zero

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem negMulLog_preimage_const (k : ℕ) :
    negMulLog (μ.real ((fun _ : Ω => (0 : ℕ)) ⁻¹' {k})) = 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · have h : (fun _ : Ω => (0 : ℕ)) ⁻¹' {k} = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      omega
    rw [h, measureReal_empty, negMulLog_zero]

theorem finiteEntropy_const : FiniteEntropy μ fun _ : Ω => (0 : ℕ) := by
  unfold FiniteEntropy
  simp only [negMulLog_preimage_const]
  exact summable_zero

theorem entropy_const : entropy μ (fun _ : Ω => (0 : ℕ)) = 0 := by
  unfold entropy
  simp only [negMulLog_preimage_const, zero_div, tsum_zero]

end Zero

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (Y : ℕ → B0039.HadamardSpace) (g : ∀ n, (Fin (wordCount n) → Fin (n + 1)) → Y n)

abbrev StageSpace (n : ℕ) : Type := SimpleL2 (Measure.pi fun _ : Fin (wordCount n) => μ) (Y n)

def wordSimpleFunc (n : ℕ) {p : Ω → ℕ} (hp : Measurable p) :
    SimpleFunc (Fin (wordCount n) → Ω) (Fin (wordCount n) → Fin (n + 1)) where
  toFun ω i := truncate n (p (ω i))
  measurableSet_fiber' x :=
    measurable_word (N := wordCount n) (measurable_truncate_comp hp n) (measurableSet_singleton x)
  finite_range' := Set.toFinite _

def stagePoint (n : ℕ) {p : Ω → ℕ} (hp : Measurable p) : StageSpace μ Y n :=
  ⟨(wordSimpleFunc n hp).map (g n)⟩

theorem dist_stagePoint_sq (n : ℕ) {p q : Ω → ℕ} (hp : Measurable p) (hq : Measurable q) :
    dist (stagePoint μ Y g n hp) (stagePoint μ Y g n hq) ^ 2 =
      stageValue Y g n (truncLaw μ p q n) := by
  rw [SimpleL2.dist_sq]
  exact integral_pi_word μ (measurable_truncPair hp hq n)
    fun z => dist (g n fun i => (z i).1) (g n fun i => (z i).2) ^ 2

def MeasurableFiniteEntropy (p : Ω → ℕ) : Prop := Measurable p ∧ FiniteEntropy μ p

theorem measurableFiniteEntropy_const : MeasurableFiniteEntropy μ fun _ : Ω => (0 : ℕ) :=
  ⟨measurable_const, finiteEntropy_const μ⟩

omit [IsProbabilityMeasure μ] in
theorem measurableFiniteEntropy_min {p : Ω → ℕ} (hp : MeasurableFiniteEntropy μ p) (k : ℕ) :
    MeasurableFiniteEntropy μ fun ω => min (p ω) k :=
  ⟨(measurable_from_nat (f := fun a => min a k)).comp hp.1, finiteEntropy_min μ p k⟩

def basePoint (n : ℕ) : StageSpace μ Y n := stagePoint μ Y g n (measurableFiniteEntropy_const μ).1

variable {K : ℝ} (hg : ∀ n x y, K⁻¹ * (typeEntropyBits x y / wordCount n) - stageError n ≤
  dist (g n x) (g n y) ^ 2 ∧ dist (g n x) (g n y) ^ 2 ≤
    typeEntropyBits x y / wordCount n + stageError n)

include hg in
theorem dist_stagePoint_base_sq (n : ℕ) {p : Ω → ℕ} (hp : MeasurableFiniteEntropy μ p) :
    dist (stagePoint μ Y g n hp.1) (basePoint μ Y g n) ^ 2 ≤ entropy μ p + 6 := by
  rw [basePoint, dist_stagePoint_sq]
  have h1 := stageValue_le Y g hg n (fun r => truncLaw_nonneg μ r)
    (sum_truncLaw μ hp.1 (measurableFiniteEntropy_const μ).1)
  have h2 := sum_weight_wordEntropyBits_le (wordCount_pos n)
    (truncLaw μ p (fun _ => 0) n) (fun r => truncLaw_nonneg μ r)
    (sum_truncLaw μ hp.1 (measurableFiniteEntropy_const μ).1)
  have h3 := condEntropy_truncLaw_add_le μ hp.1 (measurableFiniteEntropy_const μ).1 hp.2
    (finiteEntropy_const μ) n
  rw [entropy_const, add_zero] at h3
  have h4 := stageError_le n
  have h5 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  unfold expectedBits at h1
  linarith

def stageSeq {p : Ω → ℕ} (hp : MeasurableFiniteEntropy μ p) : BoundedSeq (basePoint μ Y g) where
  seq n := stagePoint μ Y g n hp.1
  bdd := ⟨√(entropy μ p + 6), fun n => by
    have h := Real.abs_le_sqrt (dist_stagePoint_base_sq μ Y g hg n hp)
    rwa [abs_of_nonneg dist_nonneg] at h⟩

open Classical in
def embedding (p : Ω → ℕ) : Ultralimit (basePoint μ Y g) :=
  if hp : MeasurableFiniteEntropy μ p then Ultralimit.mk (stageSeq μ Y g hg hp)
  else Ultralimit.mk (stageSeq μ Y g hg (measurableFiniteEntropy_const μ))

theorem embedding_eq_mk {p : Ω → ℕ} (hp : MeasurableFiniteEntropy μ p) :
    embedding μ Y g hg p = Ultralimit.mk (stageSeq μ Y g hg hp) :=
  dite_eq_left hp

theorem tendsto_stageValue {p q : Ω → ℕ} (hp : MeasurableFiniteEntropy μ p)
    (hq : MeasurableFiniteEntropy μ q) :
    Tendsto (fun n => stageValue Y g n (truncLaw μ p q n)) B0039.uf
      (𝓝 (dist (embedding μ Y g hg p) (embedding μ Y g hg q) ^ 2)) := by
  rw [embedding_eq_mk μ Y g hg hp, embedding_eq_mk μ Y g hg hq, Ultralimit.dist_mk]
  refine ((BoundedSeq.tendsto_dist _ _).pow 2).congr fun n => ?_
  exact dist_stagePoint_sq μ Y g n hp.1 hq.1

theorem bounds_of_le {p q : Ω → ℕ} (hp : Measurable p) (hq : Measurable q) (n0 : ℕ)
    (hpb : ∀ ω, p ω ≤ n0) (hqb : ∀ ω, q ω ≤ n0) :
    K⁻¹ * maxCondEntropy μ p q ≤ dist (embedding μ Y g hg p) (embedding μ Y g hg q) ^ 2 ∧
      dist (embedding μ Y g hg p) (embedding μ Y g hg q) ^ 2 ≤ maxCondEntropy μ p q := by
  have ep : (fun ω => min (p ω) n0) = p := funext fun ω => min_eq_left (hpb ω)
  have eq' : (fun ω => min (q ω) n0) = q := funext fun ω => min_eq_left (hqb ω)
  have hgp : MeasurableFiniteEntropy μ p := ⟨hp, by rw [← ep]; exact finiteEntropy_min μ p n0⟩
  have hgq : MeasurableFiniteEntropy μ q := ⟨hq, by rw [← eq']; exact finiteEntropy_min μ q n0⟩
  set S : ∀ n, Finset (Fin (n + 1) × Fin (n + 1)) := fun n =>
    (range (n0 + 1) ×ˢ range (n0 + 1)).image fun ab => (truncate n ab.1, truncate n ab.2)
  have hcard : ∀ n, #(S n) ≤ (n0 + 1) * (n0 + 1) := fun n =>
    card_image_le.trans (by rw [card_product, card_range])
  have hS : ∀ n, ∀ r ∉ S n, truncLaw μ p q n r = 0 := by
    intro n r hr
    have he : truncPair p q n ⁻¹' {r} = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro h
      apply hr
      rw [mem_image]
      refine ⟨(p ω, q ω), ?_, h⟩
      have h1 := hpb ω
      have h2 := hqb ω
      simp only [mem_product, mem_range]
      omega
    rw [truncLaw, he, measureReal_empty]
  have hL : ∀ n, n0 ≤ n → lawEntropyBits (truncLaw μ p q n) = maxCondEntropy μ p q := by
    intro n hn
    rw [← maxCondEntropy_min_eq μ hp hq n]
    have e1 : (fun ω => min (p ω) n) = p := funext fun ω => min_eq_left ((hpb ω).trans hn)
    have e2 : (fun ω => min (q ω) n) = q := funext fun ω => min_eq_left ((hqb ω).trans hn)
    rw [e1, e2]
  have hE := tendsto_expectedBits (fun n => truncLaw μ p q n) (fun n r => truncLaw_nonneg μ r)
    (fun n => sum_truncLaw μ hp hq) S hcard hS hL
  have hD := tendsto_stageValue μ Y g hg hgp hgq
  constructor
  · have h := B0039.tendsto_uf_of_tendsto ((hE.const_mul K⁻¹).sub tendsto_stageError)
    rw [sub_zero] at h
    exact le_of_tendsto_of_tendsto' h hD fun n =>
      le_stageValue Y g hg n (fun r => truncLaw_nonneg μ r) (sum_truncLaw μ hp hq)
  · have h := B0039.tendsto_uf_of_tendsto (hE.add tendsto_stageError)
    rw [add_zero] at h
    exact le_of_tendsto_of_tendsto' hD h fun n =>
      stageValue_le Y g hg n (fun r => truncLaw_nonneg μ r) (sum_truncLaw μ hp hq)

theorem dist_embedding_min_sq_le {p : Ω → ℕ} (hp : MeasurableFiniteEntropy μ p) (k : ℕ) :
    dist (embedding μ Y g hg p) (embedding μ Y g hg fun ω => min (p ω) k) ^ 2 ≤
      entropy μ p - entropy μ (fun ω => min (p ω) k) := by
  have hgk := measurableFiniteEntropy_min μ hp k
  have hD := tendsto_stageValue μ Y g hg hp hgk
  have hc : Tendsto (fun _ : ℕ => entropy μ p - entropy μ (fun ω => min (p ω) k)) atTop
      (𝓝 (entropy μ p - entropy μ (fun ω => min (p ω) k))) := tendsto_const_nhds
  have h := B0039.tendsto_uf_of_tendsto (hc.add tendsto_stageError)
  rw [add_zero] at h
  refine le_of_tendsto_of_tendsto hD h ?_
  have hev : ∀ᶠ n in (B0039.uf : Filter ℕ), k ≤ n := B0039.uf_le_atTop (eventually_ge_atTop k)
  filter_upwards [hev] with n hn
  have h1 := stageValue_le Y g hg n (fun r => truncLaw_nonneg μ r) (sum_truncLaw μ hp.1 hgk.1)
  have h2 := sum_weight_wordEntropyBits_le (wordCount_pos n)
    (truncLaw μ p (fun ω => min (p ω) k) n) (fun r => truncLaw_nonneg μ r)
    (sum_truncLaw μ hp.1 hgk.1)
  have h3 := condEntropy_truncLaw_min_le μ hp.1 hp.2 hn
  unfold expectedBits at h1
  linarith

theorem dist_embedding_min_le {p : Ω → ℕ} (hp : MeasurableFiniteEntropy μ p) (k : ℕ) :
    dist (embedding μ Y g hg p) (embedding μ Y g hg fun ω => min (p ω) k) ≤
      √(entropy μ p - entropy μ (fun ω => min (p ω) k)) := by
  have h := Real.abs_le_sqrt (dist_embedding_min_sq_le μ Y g hg hp k)
  rwa [abs_of_nonneg dist_nonneg] at h

theorem tendsto_dist_embedding_min {p : Ω → ℕ} (hp : MeasurableFiniteEntropy μ p) :
    Tendsto (fun k => dist (embedding μ Y g hg p) (embedding μ Y g hg fun ω => min (p ω) k))
      atTop (𝓝 0) := by
  have h := ((tendsto_entropy_min μ hp.1 hp.2).const_sub (entropy μ p)).sqrt
  rw [sub_self, Real.sqrt_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun k => dist_nonneg) fun k => dist_embedding_min_le μ Y g hg hp k

theorem embedding_bounds {p q : Ω → ℕ} (hp : MeasurableFiniteEntropy μ p)
    (hq : MeasurableFiniteEntropy μ q) :
    K⁻¹ * maxCondEntropy μ p q ≤ dist (embedding μ Y g hg p) (embedding μ Y g hg q) ^ 2 ∧
      dist (embedding μ Y g hg p) (embedding μ Y g hg q) ^ 2 ≤ maxCondEntropy μ p q := by
  set a : ℕ → ℝ := fun k => dist (embedding μ Y g hg fun ω => min (p ω) k)
    (embedding μ Y g hg fun ω => min (q ω) k) with ha
  have hconv : Tendsto a atTop (𝓝 (dist (embedding μ Y g hg p) (embedding μ Y g hg q))) := by
    have h := (tendsto_dist_embedding_min μ Y g hg hp).add
      (tendsto_dist_embedding_min μ Y g hg hq)
    rw [add_zero] at h
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun k => dist_nonneg)
      fun k => ?_
    have e := dist_dist_dist_le (embedding μ Y g hg fun ω => min (p ω) k)
      (embedding μ Y g hg fun ω => min (q ω) k) (embedding μ Y g hg p) (embedding μ Y g hg q)
    rw [dist_comm (embedding μ Y g hg fun ω => min (p ω) k) (embedding μ Y g hg p),
      dist_comm (embedding μ Y g hg fun ω => min (q ω) k) (embedding μ Y g hg q)] at e
    exact e
  have hh := tendsto_maxCondEntropy_min μ hp.1 hq.1 hp.2 hq.2
  have hk : ∀ k, K⁻¹ * maxCondEntropy μ (fun ω => min (p ω) k) (fun ω => min (q ω) k) ≤
      a k ^ 2 ∧ a k ^ 2 ≤ maxCondEntropy μ (fun ω => min (p ω) k) (fun ω => min (q ω) k) :=
    fun k => bounds_of_le μ Y g hg (measurableFiniteEntropy_min μ hp k).1
      (measurableFiniteEntropy_min μ hq k).1 k
      (fun ω => min_le_right _ _) fun ω => min_le_right _ _
  constructor
  · exact le_of_tendsto_of_tendsto' (hh.const_mul K⁻¹) (hconv.pow 2) fun k => (hk k).1
  · exact le_of_tendsto_of_tendsto' (hconv.pow 2) hh fun k => (hk k).2

def lawFunction (ν : Measure (ℕ × ℕ)) : ℝ :=
  B0039.ulim fun n => stageValue Y g n fun r =>
    ν.real ((fun ab : ℕ × ℕ => (truncate n ab.1, truncate n ab.2)) ⁻¹' {r})

theorem dist_sq_eq_lawFunction {p q : Ω → ℕ} (hp : MeasurableFiniteEntropy μ p)
    (hq : MeasurableFiniteEntropy μ q) :
    dist (embedding μ Y g hg p) (embedding μ Y g hg q) ^ 2 =
      lawFunction Y g (μ.map fun ω => (p ω, q ω)) := by
  unfold lawFunction
  symm
  apply B0039.ulim_eq
  have e : ∀ n, (fun r : Fin (n + 1) × Fin (n + 1) => (μ.map fun ω => (p ω, q ω)).real
      ((fun ab : ℕ × ℕ => (truncate n ab.1, truncate n ab.2)) ⁻¹' {r})) = truncLaw μ p q n := by
    intro n
    funext r
    rw [map_measureReal_apply (measurable_pair hp.1 hq.1) (Set.to_countable _).measurableSet]
    rfl
  simp only [e]
  exact tendsto_stageValue μ Y g hg hp hq

section Action

variable {Γ : Type} [Group Γ] [MulAction Γ Ω] (hmeas : ∀ γ : Γ, Measurable fun ω : Ω => γ • ω)
  (hpres : ∀ γ : Γ, MeasurePreserving (fun ω : Ω => γ • ω) μ μ)

include hmeas in
theorem measurable_smul_word (n : ℕ) (γ : Γ) :
    Measurable fun ω : Fin (wordCount n) → Ω => γ • ω :=
  measurable_pi_iff.2 fun i => (hmeas γ).comp (measurable_pi_apply i)

include hpres in
theorem measurePreserving_smul_word (n : ℕ) (γ : Γ) :
    MeasurePreserving (fun ω : Fin (wordCount n) → Ω => γ • ω)
      (Measure.pi fun _ : Fin (wordCount n) => μ) (Measure.pi fun _ : Fin (wordCount n) => μ) :=
  measurePreserving_pi (fun _ => μ) (fun _ => μ) fun _ => hpres γ

include hmeas hpres in
def stageAction (n : ℕ) : Γ →* (StageSpace μ Y n ≃ᵢ StageSpace μ Y n) :=
  SimpleL2.translateHom (measurable_smul_word hmeas n) (measurePreserving_smul_word μ hpres n)

theorem stageAction_base (n : ℕ) (γ : Γ) :
    stageAction μ Y hmeas hpres n γ (basePoint μ Y g n) = basePoint μ Y g n :=
  SimpleL2.ext_apply fun _ => rfl

theorem stageAction_stagePoint (n : ℕ) (γ : Γ) {p : Ω → ℕ} (hp : Measurable p)
    (hp' : Measurable fun ω => p (γ⁻¹ • ω)) :
    stageAction μ Y hmeas hpres n γ (stagePoint μ Y g n hp) = stagePoint μ Y g n hp' :=
  SimpleL2.ext_apply fun _ => rfl

theorem stageAction_bounded (γ : Γ) :
    ∃ C, ∀ n, dist (stageAction μ Y hmeas hpres n γ (basePoint μ Y g n)) (basePoint μ Y g n) ≤ C :=
  ⟨0, fun n => by rw [stageAction_base, dist_self]⟩

include hmeas hpres in
def embeddingAction : Γ →* (Ultralimit (basePoint μ Y g) ≃ᵢ Ultralimit (basePoint μ Y g)) :=
  Ultralimit.actHom (fun n => stageAction μ Y hmeas hpres n)
    (stageAction_bounded μ Y g hmeas hpres)

include hmeas hpres in
omit [IsProbabilityMeasure μ] in
theorem measurableFiniteEntropy_comp {p : Ω → ℕ} (hp : MeasurableFiniteEntropy μ p) (γ : Γ) :
    MeasurableFiniteEntropy μ fun ω => p (γ⁻¹ • ω) := by
  refine ⟨hp.1.comp (hmeas γ⁻¹), hp.2.congr fun k => ?_⟩
  have h := (hpres γ⁻¹).measure_preimage (s := p ⁻¹' {k})
    (hp.1 (measurableSet_singleton k)).nullMeasurableSet
  rw [measureReal_def, measureReal_def]
  exact congrArg (fun t => negMulLog (ENNReal.toReal t)) h.symm

theorem embeddingAction_apply {p : Ω → ℕ} (hp : MeasurableFiniteEntropy μ p) (γ : Γ) :
    embeddingAction μ Y g hmeas hpres γ (embedding μ Y g hg p) =
      embedding μ Y g hg fun ω => p (γ⁻¹ • ω) := by
  rw [embedding_eq_mk μ Y g hg hp,
    embedding_eq_mk μ Y g hg (measurableFiniteEntropy_comp μ hmeas hpres hp γ), embeddingAction,
    Ultralimit.actHom_mk]
  congr 1

end Action

end

end B0116
