module

public import B0179.Gate.Graph

@[expose] public noncomputable section

namespace B0179

open B0177

open Matrix PPFormula

universe u

variable {U : Type u} [Ring U] {ν : Type} [Fintype ν] [DecidableEq ν]

namespace PPFormula

open B0177.PPFormula

variable (r : SylvesterRank U)

theorem dim_map_sub_le (T : Matrix ν ν U) {V W : PPFormula U ν} (h : W.Implies V) :
    (map T V).dim r - (map T W).dim r ≤ V.dim r - W.dim r := by
  have h₁ := dim_eq_kernel_add_map r T V
  have h₂ := dim_eq_kernel_add_map r T W
  have h₃ : (graph T W).zeroFiber.dim r ≤ (graph T V).zeroFiber.dim r :=
    dim_le_of_implies r fun M _ _ x hx => by
      rw [mem_kernel_sol] at hx ⊢
      exact ⟨h M hx.1, hx.2⟩
  linarith

theorem dim_sup_sub_le {X X' : PPFormula U ν} (Y : PPFormula U ν) (h : X'.Implies X) :
    (X.sup Y).dim r - (X'.sup Y).dim r ≤ X.dim r - X'.dim r := by
  have h₁ := dim_sup_add_dim_inf r X Y
  have h₂ := dim_sup_add_dim_inf r X' Y
  have h₃ := dim_le_of_implies r (inf_implies_inf h fun _ _ _ _ hx => hx : (X'.inf Y).Implies _)
  linarith

theorem dim_inf_ker_eq (P : Matrix ν ν U) (G : PPFormula U ν) :
    (graph P G).zeroFiber.dim r = (G.inf (ker P)).dim r := by
  refine dim_eq_of_sol_eq r fun M _ _ => ?_
  ext x
  rw [mem_kernel_sol, mem_inf_sol, mem_ker_sol]

theorem dim_le_rankOn_add (P : Matrix ν ν U) (G : PPFormula U ν) :
    G.dim r ≤ r.rankOn P + (G.inf (ker P)).dim r := by
  have h₁ := dim_eq_kernel_add_map r P G
  have h₂ : (map P G).dim r ≤ r.rankOn P := by
    rw [← dim_range r P]
    exact dim_le_of_implies r fun M _ _ y hy => by
      obtain ⟨x, -, rfl⟩ := (mem_map_sol _ _ _).1 hy
      exact (mem_range_sol _ _).2 ⟨x, rfl⟩
  rw [dim_inf_ker_eq] at h₁
  linarith

theorem dim_inf_range_eq_zero {p q : Matrix ν ν U} (hp : p * p = p) (hpq : p * q = 0) :
    ((range p).inf (range q)).dim r = 0 :=
  dim_eq_zero_of_implies_bot r fun M _ _ x hx => by
    rw [mem_inf_sol] at hx
    obtain ⟨z, rfl⟩ := (mem_range_sol _ _).1 hx.1
    obtain ⟨w, hw⟩ := (mem_range_sol _ _).1 hx.2
    rw [← smulVec_idempotent hp z, ← hw, ← mul_smulVec, hpq, zero_smulVec]

theorem dim_inf_ker_le {ps pt : Matrix ν ν U} (hps : ps * ps = ps) (hpt : pt * pt = pt)
    (hst : ps * pt = 0) (hts : pt * ps = 0) (G : PPFormula U ν) :
    (G.inf (ker ps)).dim r ≤ (G.inf (range pt)).dim r +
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
  have h₃ := dim_eq_kernel_add_map r O (G.inf (ker ps))
  have h₄ : (graph O (G.inf (ker ps))).zeroFiber.dim r ≤ (G.inf (range pt)).dim r := by
    refine dim_le_of_implies r fun M _ _ x hx => ?_
    rw [mem_kernel_sol, mem_inf_sol, mem_ker_sol] at hx
    obtain ⟨⟨hG, hs⟩, ho⟩ := hx
    refine (mem_inf_sol _ _ _).2 ⟨hG, (mem_range_sol _ _).2 ⟨x, ?_⟩⟩
    have e : smulVec O x = x - smulVec ps x - smulVec pt x := by
      rw [hOdef, sub_matrix_smulVec, sub_matrix_smulVec, one_smulVec]
    rw [e, hs, sub_zero, sub_eq_zero] at ho
    exact ho.symm
  have h₅ : (map O (G.inf (ker ps))).dim r ≤ (map O G).dim r :=
    dim_le_of_implies r fun M _ _ y hy => by
      obtain ⟨x, hx, rfl⟩ := (mem_map_sol _ _ _).1 hy
      exact (mem_map_sol _ _ _).2 ⟨x, ((mem_inf_sol _ _ _).1 hx).1, rfl⟩
  have h₆ := dim_map_le_sub r O (φ := G) (ψ := G.inf ((range ps).sup (range pt)))
    (fun M _ _ x hx => ((mem_inf_sol _ _ _).1 hx).1)
    (fun M _ _ x hx => hO M x ((mem_inf_sol _ _ _).1 hx).2)
  linarith [dim_sup_add_dim_inf r G ((range ps).sup (range pt))]

end PPFormula

structure GraphBound (r : SylvesterRank U) (ps pt T : Matrix ν ν U) (W G : PPFormula U ν)
    (ε : ℝ) : Prop where
  implies : W.Implies (range ps)
  mem : ∀ (M : Type u) [AddCommGroup M] [Module U M] (x : ν → M), x ∈ W.sol M →
    x + smulVec T x ∈ G.sol M
  left : pt * T = T
  right : T * ps = T
  codim : r.rankOn ps - W.dim r ≤ ε
  kernel : (G.inf (ker ps)).dim r ≤ ε

namespace GraphBound

variable {r : SylvesterRank U} {ps pt T : Matrix ν ν U} {W G : PPFormula U ν} {ε : ℝ}

theorem dim_le (h : GraphBound r ps pt T W G ε) : G.dim r ≤ r.rankOn ps + ε := by
  linarith [dim_le_rankOn_add r ps G, h.kernel]

theorem source_mul (h : GraphBound r ps pt T W G ε) (hst : ps * pt = 0) : ps * T = 0 := by
  rw [← h.left, ← Matrix.mul_assoc, hst, Matrix.zero_mul]

theorem smulVec_source (h : GraphBound r ps pt T W G ε) (hps : ps * ps = ps)
    {M : Type u} [AddCommGroup M] [Module U M] {x : ν → M} (hx : x ∈ W.sol M) :
    smulVec ps x = x := by
  obtain ⟨z, rfl⟩ := (mem_range_sol _ _).1 (h.implies M hx)
  exact smulVec_idempotent hps z

theorem dim_map (h : GraphBound r ps pt T W G ε) (hps : ps * ps = ps) (hst : ps * pt = 0) :
    (map (1 + T) W).dim r = W.dim r := by
  have e := dim_eq_kernel_add_map r (1 + T) W
  have : (graph (1 + T) W).zeroFiber.dim r = 0 := dim_eq_zero_of_implies_bot r
    fun M _ _ x hx => by
      rw [mem_kernel_sol, one_add_smulVec] at hx
      have := congrArg (smulVec ps) hx.2
      rw [smulVec_add, ← mul_smulVec ps T, h.source_mul hst, zero_smulVec, add_zero,
        h.smulVec_source hps hx.1, smulVec_zero] at this
      exact this
  linarith

theorem rankOn_ge (h : GraphBound r ps pt T W G ε) {ε' : ℝ}
    (hG : (G.inf (range ps)).dim r ≤ ε') : r.rankOn ps - ε - ε' ≤ r.rankOn T := by
  have e := dim_eq_kernel_add_map r T W
  have h₁ : (graph T W).zeroFiber.dim r ≤ (G.inf (range ps)).dim r :=
    dim_le_of_implies r fun M _ _ x hx => by
      rw [mem_kernel_sol] at hx
      have hm := h.mem M x hx.1
      rw [hx.2, add_zero] at hm
      exact (mem_inf_sol _ _ _).2 ⟨hm, h.implies M hx.1⟩
  have h₂ : (map T W).dim r ≤ r.rankOn T := by
    rw [← dim_range r T]
    exact dim_le_of_implies r fun M _ _ y hy => by
      obtain ⟨x, -, rfl⟩ := (mem_map_sol _ _ _).1 hy
      exact (mem_range_sol _ _).2 ⟨x, rfl⟩
  linarith [h.codim]

theorem rankForm (h : GraphBound r ps pt T W G ε) (hps : ps * ps = ps) (hpt : pt * pt = pt)
    (hst : ps * pt = 0) (hts : pt * ps = 0) :
    r.rankOn T - ε ≤ (G.sup (range ps)).dim r - r.rankOn ps ∧
      (G.sup (range ps)).dim r - r.rankOn ps ≤ r.rankOn T + 2 * ε := by
  have hrange : (map T (range ps)).dim r = r.rankOn T := by
    rw [← dim_range r T]
    refine dim_eq_of_sol_eq r fun M _ _ => ?_
    ext y
    rw [mem_map_sol, mem_range_sol]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, rfl⟩ := (mem_range_sol _ _).1 hx
      exact ⟨z, by rw [← mul_smulVec, h.right]⟩
    · rintro ⟨z, rfl⟩
      exact ⟨smulVec ps z, (mem_range_sol _ _).2 ⟨z, rfl⟩, by rw [← mul_smulVec, h.right]⟩
  have hlip := dim_map_sub_le r T h.implies
  rw [dim_range] at hlip
  have hmapT : (map T W).Implies (range pt) := fun M _ _ y hy => by
    obtain ⟨x, -, rfl⟩ := (mem_map_sol _ _ _).1 hy
    exact (mem_range_sol _ _).2 ⟨smulVec T x, by rw [← mul_smulVec, h.left]⟩
  have hind : ((map T W).inf (range ps)).dim r = 0 := dim_eq_zero_of_implies_bot r
    fun M _ _ x hx => by
      rw [mem_inf_sol] at hx
      obtain ⟨z, rfl⟩ := (mem_range_sol _ _).1 (hmapT M hx.1)
      obtain ⟨w, hw⟩ := (mem_range_sol _ _).1 hx.2
      rw [← smulVec_idempotent hpt z, ← hw, ← mul_smulVec, hts, zero_smulVec]
  have hsum := dim_sup_add_dim_inf r (map T W) (range ps)
  rw [hind, add_zero, dim_range] at hsum
  have hlow : ((map T W).sup (range ps)).Implies (G.sup (range ps)) := fun M _ _ y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := (mem_sup_sol _ _ _).1 hy
    obtain ⟨x, hx, rfl⟩ := (mem_map_sol _ _ _).1 ha
    refine (mem_sup_sol _ _ _).2 ⟨x + smulVec T x, h.mem M x hx, b - x,
      sub_mem_sol _ hb (h.implies M hx), by abel⟩
  have h₁ := dim_le_of_implies r hlow
  have hX : (map (1 + T) W).Implies G := fun M _ _ y hy => by
    obtain ⟨x, hx, rfl⟩ := (mem_map_sol _ _ _).1 hy
    rw [one_add_smulVec]
    exact h.mem M x hx
  have h₂ := dim_sup_sub_le r (range ps) hX
  have h₃ : ((map (1 + T) W).sup (range ps)).dim r ≤ r.rankOn T + r.rankOn ps := by
    have : ((map (1 + T) W).sup (range ps)).Implies ((range T).sup (range ps)) :=
      fun M _ _ y hy => by
        obtain ⟨a, ha, b, hb, rfl⟩ := (mem_sup_sol _ _ _).1 hy
        obtain ⟨x, hx, rfl⟩ := (mem_map_sol _ _ _).1 ha
        rw [one_add_smulVec]
        refine (mem_sup_sol _ _ _).2 ⟨smulVec T x, (mem_range_sol _ _).2 ⟨x, rfl⟩, x + b,
          add_mem_sol _ (h.implies M hx) hb, by abel⟩
    have h' := dim_le_of_implies r this
    have h'' := dim_sup_le r (range T) (range ps)
    rw [dim_range, dim_range] at h''
    linarith
  have h₄ := h.dim_map hps hst
  have h₅ := h.dim_le
  have h₆ : (map T W).dim r ≤ r.rankOn T := by
    rw [← hrange]
    exact dim_le_of_implies r fun M _ _ y hy => by
      obtain ⟨x, hx, rfl⟩ := (mem_map_sol _ _ _).1 hy
      exact (mem_map_sol _ _ _).2 ⟨x, h.implies M hx, rfl⟩
  constructor <;> linarith [h.codim]

end GraphBound

section Comparison

variable (r : SylvesterRank U)

theorem rankOn_mul_sub_le_of_graphs {p T T' : Matrix ν ν U} (P : Matrix ν ν U)
    (hp : p * p = p) (hT : T * p = T) (hT' : T' * p = T') (hpT : p * T = 0) (hpT' : p * T' = 0)
    (W W' G G' : PPFormula U ν) (hW : W.Implies (range p)) (hW' : W'.Implies (range p))
    (hG : ∀ (M : Type u) [AddCommGroup M] [Module U M] (x : ν → M), x ∈ W.sol M →
      x + smulVec T x ∈ G.sol M)
    (hG' : ∀ (M : Type u) [AddCommGroup M] [Module U M] (x : ν → M), x ∈ W'.sol M →
      x + smulVec T' x ∈ G'.sol M) :
    r.rankOn (P * (T - T')) ≤ (r.rankOn p - W.dim r) + (r.rankOn p - W'.dim r) +
      ((G.sup G').dim r - G'.dim r) + (map P (G'.inf (ker p))).dim r := by
  have hV := dim_sub_dim_inf_comap_le r (W.inf W') G' (1 + T)
  have hmap : ((map (1 + T) (W.inf W')).sup G').dim r ≤ (G.sup G').dim r := by
    refine dim_le_of_implies r (sup_implies_sup (fun M _ _ y hy => ?_) fun _ _ _ _ h => h)
    obtain ⟨x, hx, rfl⟩ := (mem_map_sol _ _ _).1 hy
    rw [one_add_smulVec]
    exact hG M x ((mem_inf_sol _ _ _).1 hx).1
  have hWW := dim_inf_ge_sup r W W'
  have hsup := dim_sup_le_rankOn r hW hW'
  have hX : P * (T - T') * p = P * (T - T') := by
    rw [Matrix.mul_assoc, Matrix.sub_mul, hT, hT']
  have h := rankOn_le_of_mapsTo_range r hp hX ((W.inf W').inf (comap (1 + T) G'))
    (map P (G'.inf (ker p)))
    (fun M _ _ x hx => hW M ((mem_inf_sol _ _ _).1 ((mem_inf_sol _ _ _).1 hx).1).1)
    (fun M _ _ x hx => by
      rw [mem_inf_sol, mem_inf_sol, mem_comap_sol, one_add_smulVec] at hx
      obtain ⟨⟨-, hx'⟩, hx''⟩ := hx
      have e : smulVec (T - T') x = (x + smulVec T x) - (x + smulVec T' x) := by
        rw [sub_matrix_smulVec, add_sub_add_left_eq_sub]
      refine (mem_map_sol _ _ _).2 ⟨smulVec (T - T') x, (mem_inf_sol _ _ _).2
        ⟨e ▸ sub_mem_sol _ hx'' (hG' M x hx'), ?_⟩, by rw [mul_smulVec]⟩
      rw [mem_ker_sol, ← mul_smulVec, Matrix.mul_sub, hpT, hpT', sub_self, zero_smulVec])
  linarith

variable {p₀ p₁ p₂ Ta Tb Tc : Matrix ν ν U} {Wa Wb Wc Ga Gb Gc : PPFormula U ν} {ε : ℝ}

theorem GraphBound.product (h₀ : p₀ * p₀ = p₀) (h₁ : p₁ * p₁ = p₁)
    (h₀₁ : p₀ * p₁ = 0) (h₀₂ : p₀ * p₂ = 0) (h₁₂ : p₁ * p₂ = 0)
    (ha : GraphBound r p₀ p₁ Ta Wa Ga ε) (hb : GraphBound r p₁ p₂ Tb Wb Gb ε)
    (hc : GraphBound r p₀ p₂ Tc Wc Gc ε) :
    r.rankOn (Tc + Tb * Ta) ≤ 7 * ε + ((Gc.sup (Ga.sup Gb)).dim r - (Ga.sup Gb).dim r) := by
  have hW : (Wa.inf (comap Ta Wb)).Implies (range p₀) :=
    fun M _ _ x hx => ha.implies M ((mem_inf_sol _ _ _).1 hx).1
  have hcod := dim_sub_dim_inf_comap_le r Wa Wb Ta
  have hmap : (map Ta Wa).Implies (range p₁) := fun M _ _ y hy => by
    obtain ⟨x, -, rfl⟩ := (mem_map_sol _ _ _).1 hy
    exact (mem_range_sol _ _).2 ⟨smulVec Ta x, by rw [← mul_smulVec, ha.left]⟩
  have hsup := dim_sup_le_rankOn r hmap hb.implies
  have hH : ∀ (M : Type u) [AddCommGroup M] [Module U M] (x : ν → M),
      x ∈ (Wa.inf (comap Ta Wb)).sol M → x + smulVec (-(Tb * Ta)) x ∈ (Ga.sup Gb).sol M := by
    intro M _ _ x hx
    rw [mem_inf_sol, mem_comap_sol] at hx
    refine (mem_sup_sol _ _ _).2 ⟨x + smulVec Ta x, ha.mem M x hx.1,
      -(smulVec Ta x + smulVec Tb (smulVec Ta x)), neg_mem_sol _ (hb.mem M _ hx.2), ?_⟩
    rw [neg_smulVec, mul_smulVec]
    abel
  have hcmp := rankOn_sub_le_of_graphs r h₀ hc.right
    (show -(Tb * Ta) * p₀ = -(Tb * Ta) by rw [Matrix.neg_mul, Matrix.mul_assoc, ha.right])
    (show p₂ * (Tc - -(Tb * Ta)) = Tc - -(Tb * Ta) by
      rw [Matrix.mul_sub, hc.left, Matrix.mul_neg, ← Matrix.mul_assoc, hb.left])
    Wc (Wa.inf (comap Ta Wb)) Gc (Ga.sup Gb) hc.implies hW hc.mem hH
  have hcomp := dim_composite_inf_le r h₀ h₁ h₀₁ h₀₂ h₁₂ (ha.source_mul h₀₁) hb.left
    Wa Wb Ga Gb ha.implies hb.implies ha.mem hb.mem
  rw [sub_neg_eq_add] at hcmp
  linarith [ha.dim_le, hb.dim_le, ha.codim, hb.codim, hc.codim]

theorem dim_map_sup_range_inf_ker_le {P p q : Matrix ν ν U} (hPq : P * q = 0) (hpq : p * q = 0)
    (G : PPFormula U ν) :
    (map P ((G.sup (range q)).inf (ker p))).dim r ≤ (G.inf (ker p)).dim r := by
  refine (dim_le_of_implies r fun M _ _ y hy => ?_).trans (dim_map_le r P (G.inf (ker p)))
  obtain ⟨x, hx, rfl⟩ := (mem_map_sol _ _ _).1 hy
  rw [mem_inf_sol, mem_ker_sol] at hx
  obtain ⟨⟨a, ha, b, hb, rfl⟩, h0⟩ := And.imp_left (mem_sup_sol _ _ _).1 hx
  obtain ⟨z, rfl⟩ := (mem_range_sol _ _).1 hb
  have e₁ : smulVec p (smulVec q z) = 0 := by rw [← mul_smulVec, hpq, zero_smulVec]
  have e₂ : smulVec P (smulVec q z) = 0 := by rw [← mul_smulVec, hPq, zero_smulVec]
  rw [smulVec_add, e₁, add_zero] at h0
  refine (mem_map_sol _ _ _).2 ⟨a, (mem_inf_sol _ _ _).2 ⟨ha, (mem_ker_sol _ _).2 h0⟩, ?_⟩
  rw [smulVec_add, e₂, add_zero]

end Comparison

end B0179
