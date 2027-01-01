module

public import B0179.Gate.Configuration
public import B0179.Gate.Components

@[expose] public noncomputable section

namespace B0179

open B0177

open Matrix PPFormula RankProfile

universe u

theorem GraphBound.mono {U : Type u} [Ring U] {ν : Type} [Fintype ν] [DecidableEq ν]
    {r : SylvesterRank U} {ps pt T : Matrix ν ν U} {W G : PPFormula U ν} {ε ε' : ℝ}
    (h : GraphBound r ps pt T W G ε) (hε : ε ≤ ε') : GraphBound r ps pt T W G ε' :=
  ⟨h.implies, h.mem, h.left, h.right, h.codim.trans hε, h.kernel.trans hε⟩

namespace Circuit

variable (C : Circuit) {U : Type u} [Ring U] (r : SylvesterRank U) {m : ℕ}
  (e : Fin C.size → RM U m m)

theorem evaluate_condForm_of {S T : Finset C.Label} {φS φT : PPFormula U (Fin m)}
    (hS : SolEq (C.labelSpan e S) φS) (hT : SolEq (C.labelSpan e T) φT) :
    evaluate (C.condForm S T) (profile r (n := fun _ => m) e) =
      (φS.sup φT).dim r - φT.dim r := by
  rw [C.evaluate_condForm' r e, ((C.labelSpan_union e S T).trans (hS.sup hT)).dim_eq r,
    hT.dim_eq r]

theorem evaluate_mutualForm_of {S T : Finset C.Label} {φS φT : PPFormula U (Fin m)}
    (hS : SolEq (C.labelSpan e S) φS) (hT : SolEq (C.labelSpan e T) φT) :
    evaluate (C.mutualForm S T) (profile r (n := fun _ => m) e) =
      φS.dim r + φT.dim r - (φS.sup φT).dim r := by
  rw [C.evaluate_mutualForm' r e, ((C.labelSpan_union e S T).trans (hS.sup hT)).dim_eq r,
    hT.dim_eq r, hS.dim_eq r]

theorem evaluate_complementForm_of {X Z E : Finset C.Label} {φX φZ φE : PPFormula U (Fin m)}
    (hX : SolEq (C.labelSpan e X) φX) (hZ : SolEq (C.labelSpan e Z) φZ)
    (hE : SolEq (C.labelSpan e E) φE) :
    evaluate (C.complementForm X Z E) (profile r (n := fun _ => m) e) =
      ((φX.sup φZ).dim r - φZ.dim r) + (φX.dim r + φE.dim r - (φX.sup φE).dim r) +
        ((φZ.sup (φX.sup φE)).dim r - (φX.sup φE).dim r) := by
  have hXE := (C.labelSpan_union e X E).trans (hX.sup hE)
  rw [C.evaluate_complementForm' r e, ((C.labelSpan_union e X Z).trans (hX.sup hZ)).dim_eq r,
    ((C.labelSpan_union e Z (X ∪ E)).trans (hZ.sup hXE)).dim_eq r, hXE.dim_eq r, hX.dim_eq r,
    hZ.dim_eq r, hE.dim_eq r]

variable (hU : IsVonNeumannRegular U) (he : ∀ i, e i * e i = e i)

include hU he in
theorem exists_axes : ∃ A : Fin 3 → Matrix (Fin m) (Fin m) U,
    (∀ k, A k * A k = A k) ∧ (∀ k l, k ≠ l → A k * A l = 0) ∧
    (∀ k, (range (A k)).Implies (C.lab e (C.axis k))) ∧
    SolEq (range (A 0)) (C.lab e (C.axis 0)) ∧
    ∀ k, (C.lab e (C.axis k)).dim r - r.rankOn (A k) ≤
      evaluate C.axisDefect (profile r (n := fun _ => m) e) := by
  have hp := matrixRankPolymatroid U r C.size m (fun _ => m) e
  obtain ⟨p, -, horth, h₁, h₁', h₂, h₃, hr₂, hr₃, -⟩ :=
    exists_splitting hU r (he (C.index (C.axis 0))) (he (C.index (C.axis 1)))
      (he (C.index (C.axis 2)))
  have hax := axisDefect_eq (C := C) (profile r (n := fun _ => m) e)
  have n₁ := mutualForm_nonneg hp {C.axis 0} {C.axis 1}
  have n₂ := mutualForm_nonneg hp {C.axis 0, C.axis 1} {C.axis 2}
  have n₃ := condForm_nonneg hp Finset.univ {C.axis 0, C.axis 1, C.axis 2}
  have m₁ := C.evaluate_mutualForm_of r e (C.labelSpan_singleton e (C.axis 0))
    (C.labelSpan_singleton e (C.axis 1))
  have m₂ := C.evaluate_mutualForm_of r e (C.labelSpan_pair e (C.axis 0) (C.axis 1))
    (C.labelSpan_singleton e (C.axis 2))
  have hrange : ∀ {d q : Matrix (Fin m) (Fin m) U}, d * q = q → (range q).Implies (range d) :=
    fun {d q} h M _ _ x hx => by
      obtain ⟨z, rfl⟩ := (mem_range_sol _ _).1 hx
      exact (mem_range_sol _ _).2 ⟨smulVec q z, by rw [← mul_smulVec, h]⟩
  have hs₀ : SolEq (range (p 0)) (C.lab e (C.axis 0)) :=
    SolEq.of_implies (hrange h₁) (hrange h₁')
  refine ⟨fun k => p k.castSucc, fun k => ?_, fun k l hkl => ?_, fun k => ?_, hs₀, fun k => ?_⟩
  · have := horth k.castSucc k.castSucc
    simpa using this
  · have := horth k.castSucc l.castSucc
    simpa [Fin.castSucc_inj, hkl] using this
  · fin_cases k
    · exact hrange h₁
    · exact hrange h₂
    · exact hrange h₃
  · fin_cases k
    · change (C.lab e (C.axis 0)).dim r - r.rankOn (p 0) ≤ _
      rw [← hs₀.dim_eq r, dim_range]
      linarith
    · change (range (e (C.index (C.axis 1)))).dim r - r.rankOn (p 1) ≤ _
      rw [hr₂, dim_range]
      have := dim_sup_add_dim_inf r (range (e (C.index (C.axis 0))))
        (range (e (C.index (C.axis 1))))
      have e₁ : evaluate (C.mutualForm {C.axis 0} {C.axis 1}) (profile r (n := fun _ => m) e) =
          ((range (e (C.index (C.axis 0)))).inf (range (e (C.index (C.axis 1))))).dim r := by
        rw [m₁]
        unfold lab
        linarith
      linarith
    · change (range (e (C.index (C.axis 2)))).dim r - r.rankOn (p 2) ≤ _
      rw [hr₃, dim_range]
      have := dim_sup_add_dim_inf r ((range (e (C.index (C.axis 0)))).sup
        (range (e (C.index (C.axis 1))))) (range (e (C.index (C.axis 2))))
      have e₂ : evaluate (C.mutualForm {C.axis 0, C.axis 1} {C.axis 2})
          (profile r (n := fun _ => m) e) = (((range (e (C.index (C.axis 0)))).sup
            (range (e (C.index (C.axis 1))))).inf (range (e (C.index (C.axis 2))))).dim r := by
        rw [m₂]
        unfold lab
        linarith
      linarith

def defectValue : ℝ := evaluate C.defect (profile r (n := fun _ => m) e)

structure Decoder where
  A : Fin 3 → Matrix (Fin m) (Fin m) U
  T : Fin 3 → Fin C.names → Matrix (Fin m) (Fin m) U
  W : Fin 3 → Fin C.names → PPFormula U (Fin m)
  TK : Fin C.addGates → Matrix (Fin m) (Fin m) U
  WK : Fin C.addGates → PPFormula U (Fin m)
  idem : ∀ k, A k * A k = A k
  orth : ∀ k l, k ≠ l → A k * A l = 0
  axis_implies : ∀ k, (range (A k)).Implies (C.lab e (C.axis k))
  axis_zero : SolEq (range (A 0)) (C.lab e (C.axis 0))
  axis_dim : ∀ k, (C.lab e (C.axis k)).dim r - r.rankOn (A k) ≤ C.defectValue r e
  graph : ∀ p a, GraphBound r (A (source p)) (A (target p)) (T p a) (W p a)
    (C.lab e (C.graph p a)) (8 * C.defectValue r e)
  adder : ∀ g, GraphBound r (A 0) (A 1 + A 2) (TK g) (WK g) (C.lab e (C.adder g))
    (8 * C.defectValue r e)

include hU he in
theorem nonempty_decoder : Nonempty (C.Decoder r e) := by
  have hp := matrixRankPolymatroid U r C.size m (fun _ => m) e
  obtain ⟨hax, hgr, hid, hpr, hcl, hcr, had⟩ := defect_parts_le (C := C) hp
  have hΔ : 0 ≤ C.defectValue r e := defect_nonneg hp
  obtain ⟨A, idem, orth, ximp, x0, xdim⟩ := C.exists_axes r e hU he
  have xdim' : ∀ k, (C.lab e (C.axis k)).dim r - r.rankOn (A k) ≤ C.defectValue r e :=
    fun k => (xdim k).trans hax
  have hgraph : ∀ p a, ∃ T W, GraphBound r (A (source p)) (A (target p)) T W
      (C.lab e (C.graph p a)) (8 * C.defectValue r e) := by
    intro p a
    have heval := C.evaluate_complementForm_of r e (C.labelSpan_singleton e (C.graph p a))
      (C.labelSpan_pair e (C.axis (source p)) (C.axis (target p)))
      (C.labelSpan_singleton e (C.axis (target p)))
    have hκ : evaluate (C.graphDefect p a) (profile r (n := fun _ => m) e) ≤
        C.defectValue r e := hgr p a
    rw [graphDefect, heval] at hκ
    obtain ⟨T, W, hb⟩ := graphBound_of_complement hU r (g := e (C.index (C.graph p a)))
      (idem _) (idem _) (orth _ _ (source_ne_target p)) (orth _ _ (source_ne_target p).symm)
      (ximp _) (ximp _) hκ (xdim' _) (xdim' _)
    exact ⟨T, W, hb.mono (by linarith)⟩
  have hadder : ∀ g, ∃ T W, GraphBound r (A 0) (A 1 + A 2) T W
      (C.lab e (C.adder g)) (8 * C.defectValue r e) := by
    intro g
    have h12 : (A 1 + A 2) * (A 1 + A 2) = A 1 + A 2 := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, idem 1, idem 2, orth 1 2 (by decide),
        orth 2 1 (by decide), add_zero, zero_add]
    have h0 : A 0 * (A 1 + A 2) = 0 := by
      rw [Matrix.mul_add, orth 0 1 (by decide), orth 0 2 (by decide), add_zero]
    have h0' : (A 1 + A 2) * A 0 = 0 := by
      rw [Matrix.add_mul, orth 1 0 (by decide), orth 2 0 (by decide), add_zero]
    have ht : (range (A 1 + A 2)).Implies ((C.lab e (C.axis 1)).sup (C.lab e (C.axis 2))) :=
      fun M _ _ x hx => by
        obtain ⟨z, rfl⟩ := (mem_range_sol _ _).1 hx
        rw [add_smulVec]
        exact (mem_sup_sol _ _ _).2 ⟨_, ximp 1 M ((mem_range_sol _ _).2 ⟨z, rfl⟩), _,
          ximp 2 M ((mem_range_sol _ _).2 ⟨z, rfl⟩), rfl⟩
    have hδt : ((C.lab e (C.axis 1)).sup (C.lab e (C.axis 2))).dim r - r.rankOn (A 1 + A 2) ≤
        2 * C.defectValue r e := by
      have := rankOn_add_of_orthogonal r (idem 1) (idem 2) (orth 1 2 (by decide))
        (orth 2 1 (by decide))
      linarith [dim_sup_le r (C.lab e (C.axis 1)) (C.lab e (C.axis 2)), xdim' 1, xdim' 2]
    have hcomp := C.evaluate_complementForm_of r e (C.labelSpan_singleton e (C.adder g))
      (SolEq.refl (C.labelSpan e Finset.univ)) (C.labelSpan_pair e (C.axis 1) (C.axis 2))
    have hcond := C.evaluate_condForm_of r e (SolEq.refl (C.labelSpan e Finset.univ))
      (C.labelSpan_triple e (C.axis 0) (C.axis 1) (C.axis 2))
    have hadd := adderDefect_eq (C := C) g (profile r (n := fun _ => m) e)
    have hax' := axisDefect_eq (C := C) (profile r (n := fun _ => m) e)
    have c₁ := condForm_nonneg hp {C.adder g} {C.graph 0 (C.addGate g).1, C.axis 2}
    have c₂ := condForm_nonneg hp {C.adder g} {C.graph 2 (C.addGate g).2.1, C.axis 1}
    have c₃ := condForm_nonneg hp {C.adder g} {C.graph 2 (C.addGate g).2.2, C.graph 1 C.one}
    have c₄ := mutualForm_nonneg hp {C.axis 0} {C.axis 1}
    have c₅ := mutualForm_nonneg hp {C.axis 0, C.axis 1} {C.axis 2}
    have hK := C.lab_implies_univ e (C.adder g)
    have hZ : ((C.lab e (C.axis 0)).sup ((C.lab e (C.axis 1)).sup (C.lab e (C.axis 2)))).Implies
        (C.labelSpan e Finset.univ) :=
      sup_implies (C.lab_implies_univ e _) (sup_implies (C.lab_implies_univ e _)
        (C.lab_implies_univ e _))
    have i₁ := dim_mono_sup r hK (implies_refl ((C.lab e (C.axis 0)).sup
      ((C.lab e (C.axis 1)).sup (C.lab e (C.axis 2)))))
    have i₂ := dim_mono_sup r hZ (implies_refl ((C.lab e (C.adder g)).sup
      ((C.lab e (C.axis 1)).sup (C.lab e (C.axis 2)))))
    have n₀ := conditional_nonneg r (φ := C.lab e (C.adder g)) (ψ := C.labelSpan e Finset.univ)
    have hκ : (((range (e (C.index (C.adder g)))).sup ((C.lab e (C.axis 0)).sup
        ((C.lab e (C.axis 1)).sup (C.lab e (C.axis 2))))).dim r -
        ((C.lab e (C.axis 0)).sup ((C.lab e (C.axis 1)).sup (C.lab e (C.axis 2)))).dim r) +
        ((range (e (C.index (C.adder g)))).dim r +
          ((C.lab e (C.axis 1)).sup (C.lab e (C.axis 2))).dim r -
          ((range (e (C.index (C.adder g)))).sup
            ((C.lab e (C.axis 1)).sup (C.lab e (C.axis 2)))).dim r) +
        ((((C.lab e (C.axis 0)).sup ((C.lab e (C.axis 1)).sup (C.lab e (C.axis 2)))).sup
          ((range (e (C.index (C.adder g)))).sup
            ((C.lab e (C.axis 1)).sup (C.lab e (C.axis 2))))).dim r -
          ((range (e (C.index (C.adder g)))).sup
            ((C.lab e (C.axis 1)).sup (C.lab e (C.axis 2)))).dim r) ≤
        2 * C.defectValue r e := by
      have a₁ := had g
      have a₂ := hax
      unfold lab defectValue at *
      linarith
    obtain ⟨T, W, hb⟩ := graphBound_of_complement hU r (g := e (C.index (C.adder g)))
      (idem 0) h12 h0 h0' (ximp 0) ht hκ (xdim' 0) hδt
    exact ⟨T, W, hb.mono (by linarith)⟩
  choose T W hTW using hgraph
  choose TK WK hK using hadder
  exact ⟨⟨A, T, W, TK, WK, idem, orth, ximp, x0, xdim', hTW, hK⟩⟩

end Circuit

end B0179
