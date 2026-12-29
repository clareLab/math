module

public import B0179.Transport.Guard

@[expose] public noncomputable section

namespace B0179

open B0177

open PPFormula Matrix

universe u

namespace PPFormula

open B0177.PPFormula

variable {R : Type u} [Ring R] {n : ℕ} (r : SylvesterRank R)

def mapSum {σ : Type*} (V : σ → PPFormula R (Fin n)) (J : σ → RM R n n) :
    List σ → PPFormula R (Fin n)
  | [] => bot (Fin n)
  | s :: l => (PPFormula.map (J s) (V s)).sup (mapSum V J l)

def kerInf : List (RM R n n) → PPFormula R (Fin n)
  | [] => top (Fin n)
  | A :: l => (ker A).inf (kerInf l)

variable {M : Type*} [AddCommGroup M] [Module R M]

theorem mem_kerInf_sol (l : List (RM R n n)) (x : Fin n → M) :
    x ∈ (kerInf l).sol M ↔ ∀ A ∈ l, smulVec A x = 0 := by
  induction l with
  | nil => simp only [kerInf, mem_top_sol, List.not_mem_nil, false_imp_iff, implies_true]
  | cons A l ih =>
    rw [kerInf, mem_inf_sol, mem_ker_sol, ih, List.forall_mem_cons]

theorem dim_le_map_add (V : PPFormula R (Fin n)) (J L : RM R n n) :
    V.dim r ≤ (PPFormula.map J V).dim r + imageDim r V (1 - L * J) := by
  rw [dim_eq_kernel_add_map r J V]
  have h : (graph J V).zeroFiber.dim r ≤ imageDim r V (1 - L * J) := by
    refine dim_le_of_implies r fun M _ _ x hx => ?_
    rw [mem_kernel_sol] at hx
    rw [mem_map_sol]
    refine ⟨x, hx.1, ?_⟩
    rw [sub_smulVec, one_smulVec, mul_smulVec, hx.2, smulVec_zero, sub_zero]
  linarith

theorem dim_map_comp_le (L J : RM R n n) (V : PPFormula R (Fin n)) :
    (PPFormula.map L (PPFormula.map J V)).dim r ≤ imageDim r V (L * J) := by
  refine dim_le_of_implies r fun M _ _ z hz => ?_
  rw [mem_map_sol] at hz ⊢
  obtain ⟨y, hy, rfl⟩ := hz
  rw [mem_map_sol] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨x, hx, mul_smulVec _ _ _⟩

theorem dim_map_sup_le (L : RM R n n) (φ ψ : PPFormula R (Fin n)) :
    (PPFormula.map L (φ.sup ψ)).dim r ≤
      (PPFormula.map L φ).dim r + (PPFormula.map L ψ).dim r := by
  refine le_trans (dim_le_of_implies r fun M _ _ z hz => ?_)
    (dim_sup_le r (PPFormula.map L φ) (PPFormula.map L ψ))
  rw [mem_map_sol] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  rw [mem_sup_sol] at hw
  obtain ⟨x, hx, y, hy, rfl⟩ := hw
  rw [mem_sup_sol]
  exact ⟨_, (mem_map_sol _ _ _).mpr ⟨x, hx, rfl⟩, _, (mem_map_sol _ _ _).mpr ⟨y, hy, rfl⟩,
    (smulVec_add _ _ _).symm⟩

theorem dim_map_bot (L : RM R n n) : (PPFormula.map L (bot (Fin n))).dim r = 0 := by
  refine le_antisymm (le_trans (dim_le_of_implies r fun M _ _ z hz => ?_) (dim_bot r).le)
    (dim_nonneg r _)
  rw [mem_map_sol] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  rw [mem_bot_sol] at hx ⊢
  rw [hx, smulVec_zero]

theorem dim_map_mapSum_le {σ : Type*} (V : σ → PPFormula R (Fin n)) (J : σ → RM R n n)
    (L : RM R n n) (l : List σ) :
    (PPFormula.map L (mapSum V J l)).dim r ≤ (l.map fun s => imageDim r (V s) (L * J s)).sum := by
  induction l with
  | nil => rw [mapSum, dim_map_bot]; simp
  | cons s l ih =>
    rw [mapSum, List.map_cons, List.sum_cons]
    exact (dim_map_sup_le r L _ _).trans (add_le_add (dim_map_comp_le r L (J s) (V s)) ih)

theorem dim_inf_map_le (V S : PPFormula R (Fin n)) (J L : RM R n n) :
    ((PPFormula.map J V).inf S).dim r ≤
      imageDim r V (1 - L * J) + (PPFormula.map L S).dim r := by
  rw [dim_eq_kernel_add_map r L]
  apply add_le_add
  · refine le_trans (dim_le_of_implies r fun M _ _ y hy => ?_) (imageDim_mul r V J _)
    rw [mem_kernel_sol, mem_inf_sol, mem_map_sol] at hy
    obtain ⟨⟨⟨x, hx, rfl⟩, -⟩, hl⟩ := hy
    rw [mem_map_sol]
    refine ⟨x, hx, ?_⟩
    rw [mul_smulVec, sub_smulVec, one_smulVec, mul_smulVec, hl, sub_zero]
  · refine dim_le_of_implies r fun M _ _ z hz => ?_
    rw [mem_map_sol] at hz ⊢
    obtain ⟨y, hy, rfl⟩ := hz
    exact ⟨y, ((mem_inf_sol _ _ _).mp hy).2, rfl⟩

theorem sum_dim_le_mapSum {σ : Type*} [Fintype σ] [DecidableEq σ]
    (V : σ → PPFormula R (Fin n)) (J L : σ → RM R n n) (l : List σ) (hl : l.Nodup) :
    (l.map fun s => (V s).dim r).sum ≤ (mapSum V J l).dim r +
      (l.map fun s => 2 * imageDim r (V s) (1 - L s * J s) +
        ∑ t ∈ Finset.univ.erase s, imageDim r (V t) (L s * J t)).sum := by
  induction l with
  | nil => simp [mapSum, dim_bot]
  | cons s l ih =>
    rw [List.nodup_cons] at hl
    have ih := ih hl.2
    simp only [List.map_cons, List.sum_cons, mapSum]
    have h₁ := dim_sup_add_dim_inf r (PPFormula.map (J s) (V s)) (mapSum V J l)
    have h₂ := dim_le_map_add r (V s) (J s) (L s)
    have h₃ := dim_inf_map_le r (V s) (mapSum V J l) (J s) (L s)
    have h₄ := dim_map_mapSum_le r V J (L s) l
    have h₅ : (l.map fun t => imageDim r (V t) (L s * J t)).sum ≤
        ∑ t ∈ Finset.univ.erase s, imageDim r (V t) (L s * J t) := by
      rw [← List.sum_toFinset _ hl.2]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_)
        (fun t _ _ => dim_nonneg r (PPFormula.map _ _))
      rw [List.mem_toFinset] at ht
      exact Finset.mem_erase.mpr ⟨fun h => hl.1 (h ▸ ht), Finset.mem_univ _⟩
    linarith

theorem dim_le_inf_ker_add (φ : PPFormula R (Fin n)) (A : RM R n n) :
    φ.dim r ≤ (φ.inf (ker A)).dim r + (PPFormula.map A φ).dim r := by
  rw [dim_eq_kernel_add_map r A φ]
  refine add_le_add (dim_le_of_implies r fun M _ _ x hx => ?_) le_rfl
  rw [mem_kernel_sol] at hx
  exact (mem_inf_sol _ _ _).mpr ⟨hx.1, (mem_ker_sol _ _).mpr hx.2⟩

theorem dim_le_inf_kerInf_add (φ : PPFormula R (Fin n)) (As : List (RM R n n)) :
    φ.dim r ≤ (φ.inf (kerInf As)).dim r + (As.map fun A => (PPFormula.map A φ).dim r).sum := by
  induction As with
  | nil =>
    simp only [List.map_nil, List.sum_nil, add_zero]
    exact dim_le_of_implies r fun M _ _ x hx =>
      (mem_inf_sol _ _ _).mpr ⟨hx, (mem_kerInf_sol _ _).mpr fun _ h => absurd h List.not_mem_nil⟩
  | cons A As ih =>
    simp only [List.map_cons, List.sum_cons]
    have h₁ := dim_le_inf_ker_add r (φ.inf (kerInf As)) A
    have h₂ : ((φ.inf (kerInf As)).inf (ker A)).dim r ≤ (φ.inf (kerInf (A :: As))).dim r := by
      refine dim_le_of_implies r fun M _ _ x hx => ?_
      simp only [mem_inf_sol, kerInf] at hx ⊢
      exact ⟨hx.1.1, hx.2, hx.1.2⟩
    have h₃ : (PPFormula.map A (φ.inf (kerInf As))).dim r ≤ (PPFormula.map A φ).dim r := by
      refine dim_le_of_implies r fun M _ _ z hz => ?_
      rw [mem_map_sol] at hz ⊢
      obtain ⟨x, hx, rfl⟩ := hz
      exact ⟨x, ((mem_inf_sol _ _ _).mp hx).1, rfl⟩
    linarith

theorem sum_dim_le {σ : Type*} [Fintype σ] [DecidableEq σ]
    (V : σ → PPFormula R (Fin n)) (J L : σ → RM R n n) (As : List (RM R n n)) :
    ∑ s, (V s).dim r ≤ (kerInf As).dim r +
      ∑ s, (2 * imageDim r (V s) (1 - L s * J s) +
        ∑ t ∈ Finset.univ.erase s, imageDim r (V t) (L s * J t)) +
      (As.map fun A => ∑ s, imageDim r (V s) (A * J s)).sum := by
  obtain ⟨l, hl, hs⟩ : ∃ l : List σ, l.Nodup ∧ ∀ f : σ → ℝ, (l.map f).sum = ∑ s, f s :=
    ⟨_, Finset.nodup_toList _, fun f => Finset.sum_map_toList _ f⟩
  have h₁ := sum_dim_le_mapSum r V J L l hl
  rw [hs, hs] at h₁
  have h₂ := dim_le_inf_kerInf_add r (mapSum V J l) As
  have h₃ : ((mapSum V J l).inf (kerInf As)).dim r ≤ (kerInf As).dim r :=
    dim_le_of_implies r (inf_implies_right _ _)
  have h₄ : (As.map fun A => (PPFormula.map A (mapSum V J l)).dim r).sum ≤
      (As.map fun A => ∑ s, imageDim r (V s) (A * J s)).sum := by
    refine List.sum_le_sum fun A _ => ?_
    have := dim_map_mapSum_le r V J A l
    rwa [hs] at this
  linarith

end PPFormula

end B0179
