module

public import B0179.Gate.Decoding

@[expose] public noncomputable section

namespace B0179

open B0177

open Matrix PPFormula RankProfile

universe u

namespace Circuit

variable {C : Circuit} {U : Type u} [Ring U] {r : SylvesterRank U} {m : ℕ}
  {e : Fin C.size → RM U m m}

namespace Decoder

variable (d : C.Decoder r e)

theorem graph_zero (a : Fin C.names) : GraphBound r (d.A 0) (d.A 1) (d.T 0 a) (d.W 0 a)
    (C.lab e (C.graph 0 a)) (8 * C.defectValue r e) := d.graph 0 a

theorem graph_one (a : Fin C.names) : GraphBound r (d.A 1) (d.A 2) (d.T 1 a) (d.W 1 a)
    (C.lab e (C.graph 1 a)) (8 * C.defectValue r e) := d.graph 1 a

theorem graph_two (a : Fin C.names) : GraphBound r (d.A 0) (d.A 2) (d.T 2 a) (d.W 2 a)
    (C.lab e (C.graph 2 a)) (8 * C.defectValue r e) := d.graph 2 a

theorem defectValue_nonneg : 0 ≤ C.defectValue r e :=
  defect_nonneg (matrixRankPolymatroid U r C.size m (fun _ => m) e)

theorem defectValue_eq : C.defectValue r e = evaluate C.defect (profile r (n := fun _ => m) e) :=
  rfl

theorem product_le (a b c : Fin C.names) :
    r.rankOn (d.T 2 c + d.T 1 b * d.T 0 a) ≤ 56 * C.defectValue r e +
      evaluate (C.productDefect a b c) (profile r (n := fun _ => m) e) := by
  have h := GraphBound.product r (d.idem 0) (d.idem 1) (d.orth 0 1 (by decide))
    (d.orth 0 2 (by decide)) (d.orth 1 2 (by decide)) (d.graph_zero a) (d.graph_one b)
    (d.graph_two c)
  rw [productDefect, C.evaluate_condForm_of r e (C.labelSpan_singleton e (C.graph 2 c))
    (C.labelSpan_pair e (C.graph 0 a) (C.graph 1 b))]
  linarith

theorem rank_axis_zero : r.rankOn (d.A 0) = (C.lab e (C.axis 0)).dim r := by
  rw [← dim_range r, d.axis_zero.dim_eq r]

theorem rank_axis_le (k : Fin 3) : r.rankOn (d.A k) ≤ (C.lab e (C.axis k)).dim r := by
  rw [← dim_range r]
  exact dim_le_of_implies r (d.axis_implies k)

theorem identity_eval (p : Fin 3) {s t : Fin 3} (hs : source p = s) (ht : target p = t) :
    evaluate (C.identityDefect p) (profile r (n := fun _ => m) e) =
      ((((C.lab e (C.graph p C.one)).sup ((C.lab e (C.axis s)).sup (C.lab e (C.axis t)))).dim r -
        ((C.lab e (C.axis s)).sup (C.lab e (C.axis t))).dim r) +
      ((C.lab e (C.graph p C.one)).dim r + (C.lab e (C.axis s)).dim r -
        ((C.lab e (C.graph p C.one)).sup (C.lab e (C.axis s))).dim r) +
      ((((C.lab e (C.axis s)).sup (C.lab e (C.axis t))).sup
        ((C.lab e (C.graph p C.one)).sup (C.lab e (C.axis s)))).dim r -
        ((C.lab e (C.graph p C.one)).sup (C.lab e (C.axis s))).dim r)) := by
  rw [identityDefect, hs, ht]
  exact C.evaluate_complementForm_of r e (C.labelSpan_singleton e _) (C.labelSpan_pair e _ _)
    (C.labelSpan_singleton e _)

theorem graph_eval (p : Fin 3) (a : Fin C.names) {s t : Fin 3} (hs : source p = s)
    (ht : target p = t) :
    evaluate (C.graphDefect p a) (profile r (n := fun _ => m) e) =
      ((((C.lab e (C.graph p a)).sup ((C.lab e (C.axis s)).sup (C.lab e (C.axis t)))).dim r -
        ((C.lab e (C.axis s)).sup (C.lab e (C.axis t))).dim r) +
      ((C.lab e (C.graph p a)).dim r + (C.lab e (C.axis t)).dim r -
        ((C.lab e (C.graph p a)).sup (C.lab e (C.axis t))).dim r) +
      ((((C.lab e (C.axis s)).sup (C.lab e (C.axis t))).sup
        ((C.lab e (C.graph p a)).sup (C.lab e (C.axis t)))).dim r -
        ((C.lab e (C.graph p a)).sup (C.lab e (C.axis t))).dim r)) := by
  rw [graphDefect, hs, ht]
  exact C.evaluate_complementForm_of r e (C.labelSpan_singleton e _) (C.labelSpan_pair e _ _)
    (C.labelSpan_singleton e _)

theorem slope_rank_ge (p : Fin 3) {s t : Fin 3} (hs : source p = s) (ht : target p = t)
    (hb : GraphBound r (d.A s) (d.A t) (d.T p C.one) (d.W p C.one) (C.lab e (C.graph p C.one))
      (8 * C.defectValue r e)) :
    r.rankOn (d.A s) - 9 * C.defectValue r e ≤ r.rankOn (d.T p C.one) := by
  have hev := identity_eval (r := r) (e := e) p hs ht
  have hid := (defect_parts_le (C := C) (matrixRankPolymatroid U r _ m (fun _ => m) e)).2.2.1 p
  rw [hev, ← defectValue_eq] at hid
  have h₁ : ((C.lab e (C.graph p C.one)).inf (range (d.A s))).dim r ≤
      ((C.lab e (C.graph p C.one)).inf (C.lab e (C.axis s))).dim r :=
    dim_le_of_implies r (inf_implies_inf (implies_refl _) (d.axis_implies s))
  have h₂ := dim_sup_add_dim_inf r (C.lab e (C.graph p C.one)) (C.lab e (C.axis s))
  have n₁ := conditional_nonneg r (φ := C.lab e (C.graph p C.one))
    (ψ := (C.lab e (C.axis s)).sup (C.lab e (C.axis t)))
  have n₃ := conditional_nonneg r (φ := (C.lab e (C.axis s)).sup (C.lab e (C.axis t)))
    (ψ := (C.lab e (C.graph p C.one)).sup (C.lab e (C.axis s)))
  have := hb.rankOn_ge (ε' := C.defectValue r e) (by linarith)
  linarith

theorem axis_one_le :
    (C.lab e (C.axis 1)).dim r ≤ (C.lab e (C.axis 0)).dim r + 2 * C.defectValue r e := by
  have hg := (defect_parts_le (C := C) (matrixRankPolymatroid U r _ m (fun _ => m) e)).2.1 0 C.one
  have hi := (defect_parts_le (C := C) (matrixRankPolymatroid U r _ m (fun _ => m) e)).2.2.1 0
  rw [graph_eval (r := r) (e := e) 0 C.one (rfl : source 0 = 0) (rfl : target 0 = 1),
    ← defectValue_eq] at hg
  rw [identity_eval (r := r) (e := e) 0 (rfl : source 0 = 0) (rfl : target 0 = 1),
    ← defectValue_eq] at hi
  have c₁ := (complement_dims r (implies_sup_right (C.lab e (C.axis 0)) (C.lab e (C.axis 1)))
    hg).2
  have c₂ := (complement_dims r (implies_sup_left (C.lab e (C.axis 0)) (C.lab e (C.axis 1)))
    hi).1
  linarith

theorem addition_le (g : Fin C.addGates) {a b c : Fin C.names} (hg : C.addGate g = (a, b, c)) :
    r.rankOn (d.T 2 c - d.T 2 b + d.T 1 C.one * d.T 0 a) ≤ 117 * C.defectValue r e := by
  have hΔ : 0 ≤ C.defectValue r e := defectValue_nonneg
  obtain ⟨-, -, -, -, -, -, had⟩ :=
    defect_parts_le (C := C) (matrixRankPolymatroid U r C.size m (fun _ => m) e)
  have hp := matrixRankPolymatroid U r C.size m (fun _ => m) e
  have hadd := adderDefect_eq (C := C) g (profile r (n := fun _ => m) e)
  simp only [hg] at hadd
  have k₀ := complementForm_nonneg hp {C.adder g} Finset.univ {C.axis 1, C.axis 2}
  have k₁ := condForm_nonneg hp {C.adder g} {C.graph 0 a, C.axis 2}
  have k₂ := condForm_nonneg hp {C.adder g} {C.graph 2 b, C.axis 1}
  have k₃ := condForm_nonneg hp {C.adder g} {C.graph 2 c, C.graph 1 C.one}
  have hadΔ := had g
  rw [← defectValue_eq] at hadΔ
  have hK := d.adder g
  have h0 : d.A 0 * (d.A 1 + d.A 2) = 0 := by
    rw [Matrix.mul_add, d.orth 0 1 (by decide), d.orth 0 2 (by decide), add_zero]
  have ga := d.graph_zero a
  have gb := d.graph_two b
  have gc := d.graph_two c
  have g1 := d.graph_one C.one
  have i₁ := rankOn_mul_sub_le_of_graphs r (d.A 1) (d.idem 0) hK.right ga.right
    (hK.source_mul h0) (ga.source_mul (d.orth 0 1 (by decide))) (d.WK g) (d.W 0 a)
    (C.lab e (C.adder g)) ((C.lab e (C.graph 0 a)).sup (range (d.A 2))) hK.implies ga.implies
    hK.mem (fun M _ _ x hx => implies_sup_left _ _ M (ga.mem M x hx))
  have i₂ := dim_map_sup_range_inf_ker_le r (P := d.A 1) (p := d.A 0) (q := d.A 2)
    (d.orth 1 2 (by decide)) (d.orth 0 2 (by decide)) (C.lab e (C.graph 0 a))
  have i₃ : ((C.lab e (C.adder g)).sup ((C.lab e (C.graph 0 a)).sup (range (d.A 2)))).dim r ≤
      ((C.lab e (C.adder g)).sup ((C.lab e (C.graph 0 a)).sup (C.lab e (C.axis 2)))).dim r :=
    dim_mono_sup r (implies_refl _) (sup_implies_sup (implies_refl _) (d.axis_implies 2))
  have i₄ := dim_sup_sub_le r (C.lab e (C.graph 0 a)) (d.axis_implies 2)
  rw [dim_sup_comm r (C.lab e (C.axis 2)), dim_sup_comm r (range (d.A 2)), dim_range] at i₄
  have i₅ := C.evaluate_condForm_of r e (C.labelSpan_singleton e (C.adder g))
    (C.labelSpan_pair e (C.graph 0 a) (C.axis 2))
  have i₆ : d.A 1 * (d.TK g - d.T 0 a) = d.A 1 * d.TK g - d.T 0 a := by
    rw [Matrix.mul_sub, ga.left]
  rw [i₆] at i₁
  have hx₂ := d.axis_dim 2
  have j₁ := rankOn_mul_sub_le_of_graphs r (d.A 2) (d.idem 0) hK.right gb.right
    (hK.source_mul h0) (gb.source_mul (d.orth 0 2 (by decide))) (d.WK g) (d.W 2 b)
    (C.lab e (C.adder g)) ((C.lab e (C.graph 2 b)).sup (range (d.A 1))) hK.implies gb.implies
    hK.mem (fun M _ _ x hx => implies_sup_left _ _ M (gb.mem M x hx))
  have j₂ := dim_map_sup_range_inf_ker_le r (P := d.A 2) (p := d.A 0) (q := d.A 1)
    (d.orth 2 1 (by decide)) (d.orth 0 1 (by decide)) (C.lab e (C.graph 2 b))
  have j₃ : ((C.lab e (C.adder g)).sup ((C.lab e (C.graph 2 b)).sup (range (d.A 1)))).dim r ≤
      ((C.lab e (C.adder g)).sup ((C.lab e (C.graph 2 b)).sup (C.lab e (C.axis 1)))).dim r :=
    dim_mono_sup r (implies_refl _) (sup_implies_sup (implies_refl _) (d.axis_implies 1))
  have j₄ := dim_sup_sub_le r (C.lab e (C.graph 2 b)) (d.axis_implies 1)
  rw [dim_sup_comm r (C.lab e (C.axis 1)), dim_sup_comm r (range (d.A 1)), dim_range] at j₄
  have j₅ := C.evaluate_condForm_of r e (C.labelSpan_singleton e (C.adder g))
    (C.labelSpan_pair e (C.graph 2 b) (C.axis 1))
  have j₆ : d.A 2 * (d.TK g - d.T 2 b) = d.A 2 * d.TK g - d.T 2 b := by
    rw [Matrix.mul_sub, gb.left]
  rw [j₆] at j₁
  have hx₁ := d.axis_dim 1
  have hT' : (d.A 1 * d.TK g + d.T 2 c + d.T 1 C.one * (d.A 1 * d.TK g)) * d.A 0 =
      d.A 1 * d.TK g + d.T 2 c + d.T 1 C.one * (d.A 1 * d.TK g) := by
    simp only [Matrix.add_mul, Matrix.mul_assoc, hK.right, gc.right]
  have hTK : d.TK g = d.A 1 * d.TK g + d.A 2 * d.TK g := by rw [← Matrix.add_mul, hK.left]
  have e₁ : d.TK g - (d.A 1 * d.TK g + d.T 2 c + d.T 1 C.one * (d.A 1 * d.TK g)) =
      d.A 2 * d.TK g - d.T 2 c - d.T 1 C.one * (d.A 1 * d.TK g) := by
    calc d.TK g - (d.A 1 * d.TK g + d.T 2 c + d.T 1 C.one * (d.A 1 * d.TK g))
        = (d.A 1 * d.TK g + d.A 2 * d.TK g) -
          (d.A 1 * d.TK g + d.T 2 c + d.T 1 C.one * (d.A 1 * d.TK g)) := by rw [← hTK]
      _ = _ := by abel
  have hq : d.A 2 * (d.TK g - (d.A 1 * d.TK g + d.T 2 c + d.T 1 C.one * (d.A 1 * d.TK g))) =
      d.TK g - (d.A 1 * d.TK g + d.T 2 c + d.T 1 C.one * (d.A 1 * d.TK g)) := by
    rw [e₁]
    simp only [Matrix.mul_sub, ← Matrix.mul_assoc, d.idem 2, gc.left, g1.left]
  have hW' : (((d.WK g).inf (d.W 2 c)).inf (comap (d.A 1 * d.TK g) (d.W 1 C.one))).Implies
      (range (d.A 0)) := fun M _ _ x hx =>
    hK.implies M ((mem_inf_sol _ _ _).1 ((mem_inf_sol _ _ _).1 hx).1).1
  have hG' : ∀ (M : Type u) [AddCommGroup M] [Module U M] (x : Fin m → M),
      x ∈ (((d.WK g).inf (d.W 2 c)).inf (comap (d.A 1 * d.TK g) (d.W 1 C.one))).sol M →
      x + smulVec (d.A 1 * d.TK g + d.T 2 c + d.T 1 C.one * (d.A 1 * d.TK g)) x ∈
        ((C.lab e (C.graph 2 c)).sup (C.lab e (C.graph 1 C.one))).sol M := by
    intro M _ _ x hx
    rw [mem_inf_sol, mem_inf_sol, mem_comap_sol] at hx
    refine (mem_sup_sol _ _ _).2 ⟨x + smulVec (d.T 2 c) x, gc.mem M x hx.1.2,
      smulVec (d.A 1 * d.TK g) x + smulVec (d.T 1 C.one) (smulVec (d.A 1 * d.TK g) x),
      g1.mem M _ hx.2, ?_⟩
    rw [add_smulVec, add_smulVec, mul_smulVec (d.T 1 C.one) (d.A 1 * d.TK g)]
    abel
  have l₁ := rankOn_sub_le_of_graphs r (d.idem 0) hK.right hT' hq (d.WK g)
    (((d.WK g).inf (d.W 2 c)).inf (comap (d.A 1 * d.TK g) (d.W 1 C.one)))
    (C.lab e (C.adder g)) ((C.lab e (C.graph 2 c)).sup (C.lab e (C.graph 1 C.one))) hK.implies
    hW' hK.mem hG'
  have l₂ := dim_inf_ge_sup r (d.WK g) (d.W 2 c)
  have l₃ := dim_sup_le_rankOn r hK.implies gc.implies
  have l₄ := dim_sub_dim_inf_comap_le r ((d.WK g).inf (d.W 2 c)) (d.W 1 C.one)
    (d.A 1 * d.TK g)
  have hmap : (map (d.A 1 * d.TK g) ((d.WK g).inf (d.W 2 c))).Implies (range (d.A 1)) :=
    fun M _ _ y hy => by
      obtain ⟨x, -, rfl⟩ := (mem_map_sol _ _ _).1 hy
      exact (mem_range_sol _ _).2 ⟨smulVec (d.TK g) x, by rw [mul_smulVec]⟩
  have l₅ := dim_sup_le_rankOn r hmap g1.implies
  have l₆ := dim_composite_inf_le r (d.idem 0) (d.idem 1) (d.orth 0 1 (by decide))
    (d.orth 0 2 (by decide)) (d.orth 1 2 (by decide)) (gc.source_mul (d.orth 0 2 (by decide)))
    g1.left (d.W 2 c) (d.W 1 C.one) (C.lab e (C.graph 2 c)) (C.lab e (C.graph 1 C.one))
    gc.implies g1.implies gc.mem g1.mem
  have l₇ := C.evaluate_condForm_of r e (C.labelSpan_singleton e (C.adder g))
    (C.labelSpan_pair e (C.graph 2 c) (C.graph 1 C.one))
  have hsum : d.T 2 c - d.T 2 b + d.T 1 C.one * d.T 0 a =
      (d.A 2 * d.TK g - d.T 2 b) +
        (-(d.TK g - (d.A 1 * d.TK g + d.T 2 c + d.T 1 C.one * (d.A 1 * d.TK g)))) +
        (-(d.T 1 C.one * (d.A 1 * d.TK g - d.T 0 a))) := by
    rw [e₁]
    noncomm_ring
  have t₁ := r.rankOn_add_le ((d.A 2 * d.TK g - d.T 2 b) +
    (-(d.TK g - (d.A 1 * d.TK g + d.T 2 c + d.T 1 C.one * (d.A 1 * d.TK g)))))
    (-(d.T 1 C.one * (d.A 1 * d.TK g - d.T 0 a)))
  have t₂ := r.rankOn_add_le (d.A 2 * d.TK g - d.T 2 b)
    (-(d.TK g - (d.A 1 * d.TK g + d.T 2 c + d.T 1 C.one * (d.A 1 * d.TK g))))
  rw [SylvesterRank.rankOn_neg] at t₁ t₂
  have t₃ := r.rankOn_mul_le_right (d.T 1 C.one) (d.A 1 * d.TK g - d.T 0 a)
  rw [hsum]
  linarith [hK.codim, ga.codim, gb.codim, gc.codim, g1.codim, ga.kernel, gb.kernel, ga.dim_le,
    gc.dim_le, g1.dim_le, hK.dim_le]

end Decoder

end Circuit

end B0179
