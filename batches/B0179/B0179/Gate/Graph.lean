module

public import B0179.Gate.Slope

@[expose] public noncomputable section

namespace B0179

open B0177

open Matrix PPFormula

universe u

variable {U : Type u} [Ring U] {ν : Type} [Fintype ν] [DecidableEq ν]

namespace PPFormula

open B0177.PPFormula

variable (r : SylvesterRank U)

theorem one_add_smulVec {M : Type*} [AddCommGroup M] [Module U M] (T : Matrix ν ν U)
    (x : ν → M) : smulVec (1 + T) x = x + smulVec T x := by
  rw [add_smulVec, one_smulVec]

theorem dim_sub_dim_inf_comap_le (V G : PPFormula U ν) (f : Matrix ν ν U) :
    V.dim r - (V.inf (comap f G)).dim r ≤ ((map f V).sup G).dim r - G.dim r := by
  have h₁ := dim_eq_kernel_add_map r f V
  have h₂ := dim_eq_kernel_add_map r f (V.inf (comap f G))
  have e₁ : (graph f (V.inf (comap f G))).zeroFiber.dim r = (graph f V).zeroFiber.dim r := by
    refine dim_eq_of_sol_eq r fun M _ _ => ?_
    ext x
    simp only [mem_kernel_sol, mem_inf_sol, mem_comap_sol]
    constructor
    · rintro ⟨⟨h, -⟩, h'⟩
      exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩
      exact ⟨⟨h, by rw [h']; exact zero_mem_sol G⟩, h'⟩
  have e₂ : (map f (V.inf (comap f G))).dim r = ((map f V).inf G).dim r := by
    refine dim_eq_of_sol_eq r fun M _ _ => ?_
    ext y
    simp only [mem_map_sol, mem_inf_sol, mem_comap_sol]
    constructor
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hx'⟩
    · rintro ⟨⟨x, hx, rfl⟩, hx'⟩
      exact ⟨x, ⟨hx, hx'⟩, rfl⟩
  linarith [dim_sup_add_dim_inf r (map f V) G]

theorem dim_eq_zero_of_implies_bot {φ : PPFormula U ν}
    (h : ∀ (M : Type u) [AddCommGroup M] [Module U M] (x : ν → M), x ∈ φ.sol M → x = 0) :
    φ.dim r = 0 :=
  le_antisymm ((dim_le_of_implies r fun M _ _ x hx => (mem_bot_sol x).2 (h M x hx)).trans_eq
    (dim_bot r)) (dim_nonneg r φ)

theorem rankOn_one_sub {p : Matrix ν ν U} (hp : p * p = p) :
    r.rankOn (1 - p) = Fintype.card ν - r.rankOn p := by
  have hq : (1 - p) * (1 - p) = 1 - p := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hp, sub_self, sub_zero]
  have := rankOn_add_of_orthogonal r hp hq (by rw [Matrix.mul_sub, Matrix.mul_one, hp, sub_self])
    (by rw [Matrix.sub_mul, Matrix.one_mul, hp, sub_self])
  rw [add_sub_cancel, r.rankOn_one] at this
  linarith

theorem rankOn_le_of_mapsTo_range {X p : Matrix ν ν U} (hp : p * p = p) (hX : X * p = X)
    (φ ψ : PPFormula U ν) (hφ : φ.Implies (range p))
    (h : ∀ (M : Type u) [AddCommGroup M] [Module U M] (x : ν → M), x ∈ φ.sol M →
      smulVec X x ∈ ψ.sol M) :
    r.rankOn X ≤ r.rankOn p - φ.dim r + ψ.dim r := by
  have hXq : X * (1 - p) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hX, sub_self]
  have h₁ := rankOn_le_of_mapsTo r X (φ.sup (range (1 - p))) ψ fun M _ _ x hx => by
    obtain ⟨a, ha, b, hb, rfl⟩ := (mem_sup_sol _ _ _).1 hx
    obtain ⟨z, rfl⟩ := (mem_range_sol _ _).1 hb
    rw [smulVec_add, ← mul_smulVec, hXq, zero_smulVec, add_zero]
    exact h M a ha
  have h₂ := dim_sup_add_dim_inf r φ (range (1 - p))
  have h₃ : (φ.inf (range (1 - p))).dim r = 0 :=
    dim_eq_zero_of_implies_bot r fun M _ _ x hx => by
      rw [mem_inf_sol] at hx
      obtain ⟨z, rfl⟩ := (mem_range_sol _ _).1 (hφ M hx.1)
      obtain ⟨w, hw⟩ := (mem_range_sol _ _).1 hx.2
      rw [← smulVec_idempotent hp z, ← hw, ← mul_smulVec, Matrix.mul_sub, Matrix.mul_one, hp,
        sub_self, zero_smulVec]
  rw [dim_range, rankOn_one_sub r hp] at h₂
  linarith

theorem dim_sup_le_rankOn {p : Matrix ν ν U} {φ ψ : PPFormula U ν} (hφ : φ.Implies (range p))
    (hψ : ψ.Implies (range p)) : (φ.sup ψ).dim r ≤ r.rankOn p := by
  rw [← dim_range r p]
  refine dim_le_of_implies r fun M _ _ x hx => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := (mem_sup_sol _ _ _).1 hx
  exact add_mem_sol _ (hφ M ha) (hψ M hb)

end PPFormula

section Graphs

variable (r : SylvesterRank U)

theorem rankOn_sub_le_of_graphs {p q T T' : Matrix ν ν U} (hp : p * p = p)
    (hT : T * p = T) (hT' : T' * p = T') (hq : q * (T - T') = T - T')
    (W W' G G' : PPFormula U ν) (hW : W.Implies (range p)) (hW' : W'.Implies (range p))
    (hG : ∀ (M : Type u) [AddCommGroup M] [Module U M] (x : ν → M), x ∈ W.sol M →
      x + smulVec T x ∈ G.sol M)
    (hG' : ∀ (M : Type u) [AddCommGroup M] [Module U M] (x : ν → M), x ∈ W'.sol M →
      x + smulVec T' x ∈ G'.sol M) :
    r.rankOn (T - T') ≤ (r.rankOn p - W.dim r) + (r.rankOn p - W'.dim r) +
      ((G.sup G').dim r - G'.dim r) + (G'.inf (range q)).dim r := by
  have hV := dim_sub_dim_inf_comap_le r (W.inf W') G' (1 + T)
  have hmap : ((map (1 + T) (W.inf W')).sup G').dim r ≤ (G.sup G').dim r := by
    refine dim_le_of_implies r (sup_implies_sup (fun M _ _ y hy => ?_) fun _ _ _ _ h => h)
    obtain ⟨x, hx, rfl⟩ := (mem_map_sol _ _ _).1 hy
    rw [one_add_smulVec]
    exact hG M x ((mem_inf_sol _ _ _).1 hx).1
  have hWW := dim_inf_ge_sup r W W'
  have hsup := dim_sup_le_rankOn r hW hW'
  have hX : (T - T') * p = T - T' := by rw [Matrix.sub_mul, hT, hT']
  have h := rankOn_le_of_mapsTo_range r hp hX ((W.inf W').inf (comap (1 + T) G'))
    (G'.inf (range q))
    (fun M _ _ x hx => hW M ((mem_inf_sol _ _ _).1 ((mem_inf_sol _ _ _).1 hx).1).1)
    (fun M _ _ x hx => by
      rw [mem_inf_sol, mem_inf_sol, mem_comap_sol, one_add_smulVec] at hx
      obtain ⟨⟨-, hx'⟩, hx''⟩ := hx
      have e : smulVec (T - T') x = (x + smulVec T x) - (x + smulVec T' x) := by
        rw [sub_matrix_smulVec, add_sub_add_left_eq_sub]
      refine (mem_inf_sol _ _ _).2 ⟨e ▸ sub_mem_sol _ hx'' (hG' M x hx'), ?_⟩
      refine (mem_range_sol _ _).2 ⟨smulVec (T - T') x, ?_⟩
      rw [← mul_smulVec, hq])
  linarith

theorem dim_le_of_projection {ps pt : Matrix ν ν U} (hps : ps * ps = ps) (hpt : pt * pt = pt)
    (hst : ps * pt = 0) (hts : pt * ps = 0) (G : PPFormula U ν) :
    G.dim r ≤ r.rankOn ps + (G.inf (range pt)).dim r +
      ((G.sup ((range ps).sup (range pt))).dim r - ((range ps).sup (range pt)).dim r) := by
  obtain ⟨O, hOdef⟩ : ∃ O : Matrix ν ν U, O = 1 - ps - pt := ⟨_, rfl⟩
  have hO : ∀ (M : Type u) [AddCommGroup M] [Module U M] (x : ν → M),
      x ∈ ((range ps).sup (range pt)).sol M → smulVec O x = 0 := by
    intro M _ _ x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := (mem_sup_sol _ _ _).1 hx
    obtain ⟨a', rfl⟩ := (mem_range_sol _ _).1 ha
    obtain ⟨b', rfl⟩ := (mem_range_sol _ _).1 hb
    rw [smulVec_add, ← mul_smulVec, ← mul_smulVec]
    have e₁ : O * ps = 0 := by
      rw [hOdef, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, hps, hts, sub_self, sub_zero]
    have e₂ : O * pt = 0 := by
      rw [hOdef, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, hpt, hst, sub_zero, sub_self]
    rw [e₁, e₂, zero_smulVec, zero_smulVec, add_zero]
  have h₁ := dim_eq_kernel_add_map r ps G
  have h₂ : (map ps G).dim r ≤ r.rankOn ps := by
    rw [← dim_range r ps]
    exact dim_le_of_implies r fun M _ _ y hy => by
      obtain ⟨x, -, rfl⟩ := (mem_map_sol _ _ _).1 hy
      exact (mem_range_sol _ _).2 ⟨x, rfl⟩
  have h₃ := dim_eq_kernel_add_map r O (graph ps G).zeroFiber
  have h₄ : (graph O (graph ps G).zeroFiber).zeroFiber.dim r ≤ (G.inf (range pt)).dim r := by
    refine dim_le_of_implies r fun M _ _ x hx => ?_
    rw [mem_kernel_sol, mem_kernel_sol] at hx
    obtain ⟨⟨hG, hs⟩, ho⟩ := hx
    refine (mem_inf_sol _ _ _).2 ⟨hG, (mem_range_sol _ _).2 ⟨x, ?_⟩⟩
    have e : smulVec O x = x - smulVec ps x - smulVec pt x := by
      rw [hOdef, sub_matrix_smulVec, sub_matrix_smulVec, one_smulVec]
    rw [e, hs, sub_zero, sub_eq_zero] at ho
    exact ho.symm
  have h₅ : (map O (graph ps G).zeroFiber).dim r ≤ (map O G).dim r :=
    dim_le_of_implies r fun M _ _ y hy => by
    obtain ⟨x, hx, rfl⟩ := (mem_map_sol _ _ _).1 hy
    exact (mem_map_sol _ _ _).2 ⟨x, ((mem_kernel_sol _ _ _).1 hx).1, rfl⟩
  have h₆ := dim_map_le_sub r O (φ := G) (ψ := G.inf ((range ps).sup (range pt)))
    (fun M _ _ x hx => ((mem_inf_sol _ _ _).1 hx).1)
    (fun M _ _ x hx => hO M x ((mem_inf_sol _ _ _).1 hx).2)
  linarith [dim_sup_add_dim_inf r G ((range ps).sup (range pt))]

theorem dim_composite_inf_le {p₀ p₁ p₂ T T' : Matrix ν ν U} (h₀ : p₀ * p₀ = p₀)
    (h₁ : p₁ * p₁ = p₁) (h₀₁ : p₀ * p₁ = 0) (h₀₂ : p₀ * p₂ = 0)
    (h₁₂ : p₁ * p₂ = 0) (hT₀ : p₀ * T = 0) (hT' : p₂ * T' = T')
    (W W' G G' : PPFormula U ν) (hW : W.Implies (range p₀)) (hW' : W'.Implies (range p₁))
    (hG : ∀ (M : Type u) [AddCommGroup M] [Module U M] (x : ν → M), x ∈ W.sol M →
      x + smulVec T x ∈ G.sol M)
    (hG' : ∀ (M : Type u) [AddCommGroup M] [Module U M] (x : ν → M), x ∈ W'.sol M →
      x + smulVec T' x ∈ G'.sol M) :
    ((G.sup G').inf (range p₂)).dim r ≤ G.dim r + G'.dim r - W.dim r - W'.dim r := by
  have hp₀ : ∀ (M : Type u) [AddCommGroup M] [Module U M] (x : ν → M), x ∈ W.sol M →
      smulVec p₀ x = x := fun M _ _ x hx => by
    obtain ⟨z, rfl⟩ := (mem_range_sol _ _).1 (hW M hx)
    exact smulVec_idempotent h₀ z
  have hp₁ : ∀ (M : Type u) [AddCommGroup M] [Module U M] (x : ν → M), x ∈ W'.sol M →
      smulVec p₀ x = 0 ∧ smulVec p₁ x = x := fun M _ _ x hx => by
    obtain ⟨z, rfl⟩ := (mem_range_sol _ _).1 (hW' M hx)
    rw [← mul_smulVec, h₀₁, zero_smulVec]
    exact ⟨rfl, smulVec_idempotent h₁ z⟩
  have hI : (map (1 + T) W).dim r = W.dim r := by
    have e := dim_eq_kernel_add_map r (1 + T) W
    have : (graph (1 + T) W).zeroFiber.dim r = 0 := dim_eq_zero_of_implies_bot r
      fun M _ _ x hx => by
        rw [mem_kernel_sol, one_add_smulVec] at hx
        have := congrArg (smulVec p₀) hx.2
        rw [smulVec_add, ← mul_smulVec p₀ T, hT₀, zero_smulVec, add_zero, hp₀ M x hx.1,
          smulVec_zero] at this
        exact this
    linarith
  have hJ : (W'.sup (range p₂)).dim r = W'.dim r + r.rankOn p₂ := by
    have e := dim_sup_add_dim_inf r W' (range p₂)
    have : (W'.inf (range p₂)).dim r = 0 := dim_eq_zero_of_implies_bot r fun M _ _ x hx => by
      rw [mem_inf_sol] at hx
      obtain ⟨z, rfl⟩ := (mem_range_sol _ _).1 hx.2
      rw [← (hp₁ M _ hx.1).2, ← mul_smulVec, h₁₂, zero_smulVec]
    rw [this, add_zero, dim_range] at e
    exact e
  have hIJ : ((map (1 + T) W).inf (W'.sup (range p₂))).dim r = 0 :=
    dim_eq_zero_of_implies_bot r fun M _ _ y hy => by
      rw [mem_inf_sol] at hy
      obtain ⟨x, hx, rfl⟩ := (mem_map_sol _ _ _).1 hy.1
      obtain ⟨a, ha, b, hb, hab⟩ := (mem_sup_sol _ _ _).1 hy.2
      obtain ⟨z, rfl⟩ := (mem_range_sol _ _).1 hb
      have := congrArg (smulVec p₀) hab
      rw [smulVec_add, (hp₁ M a ha).1, ← mul_smulVec p₀ p₂, h₀₂, zero_smulVec, add_zero,
        one_add_smulVec, smulVec_add, ← mul_smulVec p₀ T, hT₀, zero_smulVec, add_zero,
        hp₀ M x hx] at this
      rw [one_add_smulVec, ← this, smulVec_zero, add_zero]
  have hsum : ((map (1 + T) W).sup (W'.sup (range p₂))).dim r =
      W.dim r + W'.dim r + r.rankOn p₂ := by
    linarith [dim_sup_add_dim_inf r (map (1 + T) W) (W'.sup (range p₂))]
  have hsub : ((map (1 + T) W).sup (W'.sup (range p₂))).Implies
      ((G.sup G').sup (range p₂)) := fun M _ _ y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := (mem_sup_sol _ _ _).1 hy
    obtain ⟨x, hx, rfl⟩ := (mem_map_sol _ _ _).1 ha
    obtain ⟨c, hc, d, hd, rfl⟩ := (mem_sup_sol _ _ _).1 hb
    obtain ⟨z, rfl⟩ := (mem_range_sol _ _).1 hd
    refine (mem_sup_sol _ _ _).2 ⟨smulVec (1 + T) x + (c + smulVec T' c),
      (mem_sup_sol _ _ _).2 ⟨_, by rw [one_add_smulVec]; exact hG M x hx, _, hG' M c hc, rfl⟩,
      smulVec p₂ z - smulVec T' c, (mem_range_sol _ _).2 ⟨z - smulVec T' c, ?_⟩, by abel⟩
    rw [sub_eq_add_neg, smulVec_add, smulVec_neg, ← mul_smulVec, hT', ← sub_eq_add_neg]
  have hle := dim_le_of_implies r hsub
  have hGG := dim_sup_add_dim_inf r G G'
  have hm := dim_sup_add_dim_inf r (G.sup G') (range p₂)
  rw [dim_range] at hm
  linarith [dim_nonneg r (G.inf G')]

end Graphs

end B0179
