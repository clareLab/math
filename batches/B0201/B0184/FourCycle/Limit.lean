module

public import B0184.FourCycle.Vertex

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

section General

variable {Ω α U : Type} [Fintype Ω] [Fintype α] {μ : Ω → ℝ}

theorem prob_eq_sum_ite (μ : Ω → ℝ) (s : Ω → Prop) [DecidablePred s] :
    prob μ s = ∑ i, μ i * if s i then 1 else 0 := by
  unfold prob
  rw [sum_filter]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp

theorem prob_law (hμ : IsLaw μ) (G : Ω → α) (s : α → Prop) :
    prob (law μ G) s = prob μ (fun i => s (G i)) := by
  rw [prob_eq_sum_ite, prob_eq_sum_ite,
    sum_mul_comp hμ.1 G (fun t => if s t then (1 : ℝ) else 0)]
  refine (sum_subset (subset_univ _) fun t _ ht => ?_).symm
  rw [law_eq_zero_of_notMem hμ.1 ht, zero_mul]

theorem sum_posterior (hμ : IsLaw μ) (X : Ω → α) (F : Ω → U) (Ψ : U → α → ℝ) :
    ∑ i, μ i * Ψ (F i) (X i) = ∑ i, μ i * ∑ x, posterior μ X F i x * Ψ (F i) x := by
  have h1 := sum_mul_comp hμ.1 (fun i => (F i, X i)) (fun p => Ψ p.1 p.2)
  have h2 := sum_mul_comp hμ.1 F (fun c => ∑ x, law (given μ F c) X x * Ψ c x)
  simp only at h1 h2
  rw [h1]
  unfold posterior
  rw [h2]
  have h3 : ∀ c ∈ supportImage μ F, law μ F c * ∑ x, law (given μ F c) X x * Ψ c x =
      ∑ x, law μ (fun i => (F i, X i)) (c, x) * Ψ c x := by
    intro c hc
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [law_given]
    field_simp [(law_pos_of_mem hμ.1 hc).ne']
  rw [sum_congr rfl h3, ← sum_product']
  refine sum_subset (fun p hp => ?_) fun p _ hp => ?_
  · obtain ⟨i, hi, rfl⟩ := mem_supportImage.mp hp
    exact mem_product.mpr ⟨mem_supportImage.mpr ⟨i, hi, rfl⟩, mem_univ _⟩
  · rw [law_eq_zero_of_notMem hμ.1 hp, zero_mul]

end General

variable {A B : Type} [Fintype A] [Fintype B] [Nonempty B]

abbrev VertexTriple (A B : Type) := (A × B) × (A ⊕ B) × (A ⊕ B)

def vertexDefect (ν : VertexTriple A B → ℝ) : ℝ :=
  prob ν (fun t => ¬ InVertex t.1 t.2.1) + prob ν (fun t => ¬ InVertex t.1 t.2.2) +
    ∑ w : (A ⊕ B) × (A ⊕ B), |law ν Prod.snd w -
      law ν (fun t => t.2.1) w.1 * law ν (fun t => t.2.2) w.2|

omit [Nonempty B] in
theorem continuous_vertexDefect : Continuous (vertexDefect (A := A) (B := B)) := by
  unfold vertexDefect law prob
  fun_prop

omit [Nonempty B] in
theorem vertexDefect_nonneg {ν : VertexTriple A B → ℝ} (hν : IsLaw ν) : 0 ≤ vertexDefect ν :=
  add_nonneg (add_nonneg (sum_nonneg fun t _ => hν.1 t) (sum_nonneg fun t _ => hν.1 t))
    (sum_nonneg fun _ _ => abs_nonneg _)

def vertexLaws (P : Table A B) : Set (VertexTriple A B → ℝ) :=
  {ν | IsLaw ν} ∩ {ν | ∀ z, law ν Prod.fst z = P z}

omit [Nonempty B] in
theorem isCompact_vertexLaws (P : Table A B) : IsCompact (vertexLaws P) := by
  have h : {ν : VertexTriple A B → ℝ | ∀ z, law ν Prod.fst z = P z} =
      ⋂ z, {ν | law ν Prod.fst z = P z} := by
    ext ν
    simp
  unfold vertexLaws
  rw [h]
  refine (isCompact_laws _).inter_right (isClosed_iInter fun z => isClosed_eq ?_ continuous_const)
  unfold law prob
  fun_prop

theorem vertexDefect_small {P : Table A B} (hP : IsLaw P) (hc : NoFourCycle P) (hT : T P = 0)
    {δ : ℝ} (hδ : 0 < δ) : ∃ ν ∈ vertexLaws P, vertexDefect ν < δ := by
  choose vtx hvtx using fun Q : Table A B => exists_vertex Q
  obtain ⟨ε, hε, hv⟩ := average_vertexError hP hc (η := δ / 8) (by positivity)
  have := nonempty_extension hP
  obtain ⟨r, hr⟩ := exists_costT_lt (P := P)
    (ε := min (ε * δ / 32) (δ ^ 2 / 32)) (by positivity)
  rw [hT, zero_add] at hr
  have hc1 := condMutualInfo_nonneg r.isLaw r.X r.Y r.C
  have hc2 := condMutualInfo_nonneg r.isLaw r.X r.Y r.D
  have hc3 := mutualInfo_nonneg r.isLaw r.C r.D
  have hcost : r.costT = condMutualInfo r.μ r.X r.Y r.C + condMutualInfo r.μ r.X r.Y r.D +
      mutualInfo r.μ r.C r.D := rfl
  have hm1 := min_le_left (ε * δ / 32) (δ ^ 2 / 32)
  have hm2 := min_le_right (ε * δ / 32) (δ ^ 2 / 32)
  let Z := fun i => (r.X i, r.Y i)
  let V := fun i => vtx (posterior r.μ Z r.C i)
  let W := fun i => vtx (posterior r.μ Z r.D i)
  let G := fun i => (Z i, V i, W i)
  refine ⟨law r.μ G, ⟨isLaw_law r.isLaw G, fun z => ?_⟩, ?_⟩
  · exact (law_comp_fintype r.μ G Prod.fst z).symm.trans (congrFun r.marginal z)
  have err : ∀ F : r.Ω → ℕ, prob r.μ (fun i => ¬ InVertex (Z i)
      (vtx (posterior r.μ Z F i))) = ∑ i, r.μ i * vertexError (posterior r.μ Z F i) := by
    intro F
    rw [prob_eq_sum_ite]
    have h := sum_posterior r.isLaw Z F
      (fun c z => if ¬ InVertex z (vtx (law (given r.μ F c) Z)) then (1 : ℝ) else 0)
    refine h.trans (sum_congr rfl fun i _ => ?_)
    rw [hvtx, outMass, prob_eq_sum_ite]
    rfl
  have e1 : prob (law r.μ G) (fun t => ¬ InVertex t.1 t.2.1) =
      ∑ i, r.μ i * vertexError (posterior r.μ Z r.C i) :=
    (prob_law r.isLaw G _).trans (err r.C)
  have e2 : prob (law r.μ G) (fun t => ¬ InVertex t.1 t.2.2) =
      ∑ i, r.μ i * vertexError (posterior r.μ Z r.D i) :=
    (prob_law r.isLaw G _).trans (err r.D)
  have b1 : ∑ i, r.μ i * vertexError (posterior r.μ Z r.C i) ≤
      δ / 8 + 2 * condMutualInfo r.μ r.X r.Y r.C / ε := hv r r.C
  have b2 : ∑ i, r.μ i * vertexError (posterior r.μ Z r.D i) ≤
      δ / 8 + 2 * condMutualInfo r.μ r.X r.Y r.D / ε := hv r r.D
  have hl : ∀ w, law (law r.μ G) Prod.snd w = law r.μ (fun i => (V i, W i)) w := fun w =>
    (law_comp_fintype r.μ G Prod.snd w).symm
  have hl1 : ∀ v, law (law r.μ G) (fun t => t.2.1) v = law r.μ V v := fun v =>
    (law_comp_fintype r.μ G (fun t => t.2.1) v).symm
  have hl2 : ∀ v, law (law r.μ G) (fun t => t.2.2) v = law r.μ W v := fun v =>
    (law_comp_fintype r.μ G (fun t => t.2.2) v).symm
  have hq := isLaw_law r.isLaw (fun i => (V i, W i))
  have hpin := tv_le_product hq
  rw [M_law r.isLaw V W] at hpin
  have hproc : mutualInfo r.μ V W ≤ mutualInfo r.μ r.C r.D := by
    refine mutualInfo_process r.isLaw (fun i k _ _ e => ?_) (fun i k _ _ e => ?_)
    · simp only [V, posterior, e]
    · simp only [W, posterior, e]
  have hlv : ∀ v, law (law r.μ (fun i => (V i, W i))) Prod.fst v = law r.μ V v := fun v =>
    (law_comp_fintype r.μ (fun i => (V i, W i)) Prod.fst v).symm
  have hlw : ∀ v, law (law r.μ (fun i => (V i, W i))) Prod.snd v = law r.μ W v := fun v =>
    (law_comp_fintype r.μ (fun i => (V i, W i)) Prod.snd v).symm
  have hdep : ∑ w : (A ⊕ B) × (A ⊕ B), |law (law r.μ G) Prod.snd w -
      law (law r.μ G) (fun t => t.2.1) w.1 * law (law r.μ G) (fun t => t.2.2) w.2| =
      2 * tv (law r.μ (fun i => (V i, W i)))
        (prodWeight (law (law r.μ (fun i => (V i, W i))) Prod.fst)
          (law (law r.μ (fun i => (V i, W i))) Prod.snd)) := by
    unfold tv prodWeight
    simp only [hl, hl1, hl2, hlv, hlw]
    ring
  have hsq : (2 * tv (law r.μ (fun i => (V i, W i)))
      (prodWeight (law (law r.μ (fun i => (V i, W i))) Prod.fst)
        (law (law r.μ (fun i => (V i, W i))) Prod.snd))) ^ 2 < (δ / 4) ^ 2 := by
    nlinarith
  have hdep' := abs_lt_of_sq_lt_sq' hsq (by positivity)
  have hi1 : 2 * condMutualInfo r.μ r.X r.Y r.C / ε ≤ δ / 16 := by
    rw [div_le_iff₀ hε]
    nlinarith
  have hi2 : 2 * condMutualInfo r.μ r.X r.Y r.D / ε ≤ δ / 16 := by
    rw [div_le_iff₀ hε]
    nlinarith
  unfold vertexDefect
  rw [e1, e2, hdep]
  linarith [hdep'.2]

theorem exists_vertexLaw {P : Table A B} (hP : IsLaw P) (hc : NoFourCycle P) (hT : T P = 0) :
    ∃ ν ∈ vertexLaws P, vertexDefect ν = 0 := by
  obtain ⟨ν₀, hν₀, -⟩ := vertexDefect_small hP hc hT one_pos
  obtain ⟨ν, hν, hmin⟩ := (isCompact_vertexLaws P).exists_isMinOn ⟨ν₀, hν₀⟩
    continuous_vertexDefect.continuousOn
  refine ⟨ν, hν, le_antisymm ?_ (vertexDefect_nonneg hν.1)⟩
  by_contra hn
  obtain ⟨ν', hν', hlt⟩ := vertexDefect_small hP hc hT (not_le.mp hn)
  linarith [isMinOn_iff.mp hmin ν' hν']

end B0184
