module

public import B0194.Rank.FiniteGroup
public import B0194.Rank.LcmBound
public import B0194.Rank.VertexTwist

@[expose] public noncomputable section

namespace B0194

open scoped Classical

variable {G : Type*} [Group G] {ι : Type*} [Fintype ι]

theorem card_mul_dim [Fintype G] (W : InvariantSubspace ι G) :
    (Nat.card G : ℝ) * InvariantSubspace.dim W = Module.finrank ℂ W.1 := by
  have he := sum_norm_sq_starProjection (inst := inferInstance) W.1.topologicalClosure
  have hc : Module.finrank ℂ W.1.topologicalClosure = Module.finrank ℂ W.1 := by
    rw [IsClosed.submodule_topologicalClosure_eq W.2.1]
  rw [← hc, ← he, Fintype.sum_prod_type, InvariantSubspace.dim, vnDim, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun g _ =>
    congrArg (· ^ 2) (norm_starProjection_single_eq _ W.2.2.closure i g)]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

def finiteOrderGroup (G : Type*) [Group G] : AddSubgroup ℝ :=
  AddSubgroup.closure {x | ∃ H : Subgroup G, Finite H ∧ 1 / (Nat.card H : ℝ) = x}

theorem one_div_card_mem (H : Subgroup G) [Finite H] :
    1 / (Nat.card H : ℝ) ∈ finiteOrderGroup G :=
  AddSubgroup.subset_closure ⟨H, inferInstance, rfl⟩

theorem finiteOrderGroup_le_rankGroup (k : Subfield ℂ) : finiteOrderGroup G ≤ rankGroup k G := by
  rw [finiteOrderGroup, AddSubgroup.closure_le]
  rintro _ ⟨H, hH, rfl⟩
  let := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card]
  exact AddSubgroup.subset_closure ⟨1, 1, Matrix.of fun _ _ => average H k, tau_average H k⟩

theorem natCast_mem_finiteOrderGroup (n : ℕ) : (n : ℝ) ∈ finiteOrderGroup G := by
  have h := one_div_card_mem (⊥ : Subgroup G)
  rw [Subgroup.card_bot, Nat.cast_one, div_one] at h
  simpa only [nsmul_eq_mul, mul_one] using (finiteOrderGroup G).nsmul_mem h n

theorem dim_mem_finiteOrderGroup (H : Subgroup G) [Finite H] (W : InvariantSubspace ι H) :
    InvariantSubspace.dim W ∈ finiteOrderGroup G := by
  let := Fintype.ofFinite H
  have h := (finiteOrderGroup G).nsmul_mem (one_div_card_mem H) (Module.finrank ℂ W.1)
  have hn : (Nat.card H : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [nsmul_eq_mul, ← card_mul_dim] at h
  convert h using 1
  field_simp

variable {T : TreeAction G} {ρ κ ε : Type*} [Fintype ρ] [Fintype κ] [Fintype ε]
  {row : ρ → T.V} {loc : κ → T.V} {edge : ε → T.V × T.V}
  {M : Matrix ρ (κ ⊕ ε) (MonoidAlgebra ℂ G)}

omit [Fintype ρ] [Fintype κ] [Fintype ε] in
theorem IsIncidence.finite_stabilizer (h : IsIncidence T row loc edge M)
    (hf : ∀ v, Finite (T.stab v)) (i : κ ⊕ ε) :
    Finite (MulAction.stabilizer G (T.position loc edge i)) := by
  suffices ∃ x, MulAction.stabilizer G (T.position loc edge i) ≤ T.stab x by
    obtain ⟨x, hx⟩ := this
    let := hf x
    exact Finite.of_injective (Subgroup.inclusion hx) (Subgroup.inclusion_injective hx)
  rcases i with i | j
  · exact ⟨loc i, fun _ hg => TreeAction.Position.vertex.inj (T := T) hg⟩
  · exact ⟨(edge j).1, fun g hg =>
      (TreeAction.fixes_endpoints (T := T) (h.1 j) (g := g) hg).1⟩

theorem IsIncidence.vnRank_mem (h : IsIncidence T row loc edge M)
    (hf : ∀ v, Finite (T.stab v)) : vnRank M ∈ finiteOrderGroup G := by
  let C := OrbitCoordinates.ofLabel G (T.position loc edge)
  let R := OrbitCoordinates.ofLabel G row
  obtain ⟨W, Y, _, he⟩ := h.isIncidenceOperator.attainsMinimum C R
  rw [vnRank_eq_vnDim, opRange_eq_range, he]
  refine (finiteOrderGroup G).add_mem ((finiteOrderGroup G).sub_mem
    (natCast_mem_finiteOrderGroup _) ?_) ?_
  · refine (finiteOrderGroup G).sum_mem fun a _ => ?_
    have : Finite (C.H a) := by
      obtain ⟨i, hi⟩ := OrbitCoordinates.ofLabel_representative (G := G) (T.position loc edge) a
      unfold OrbitCoordinates.H
      rw [show C.r a = _ from hi]
      exact h.finite_stabilizer hf i
    exact dim_mem_finiteOrderGroup _ (W a)
  · refine (finiteOrderGroup G).sum_mem fun b _ => ?_
    have : Finite (R.H b) := hf (R.r b)
    exact dim_mem_finiteOrderGroup _ (Y b)

theorem vnRank_mem_of_finite_stabilizers (T : TreeAction G) (hf : ∀ v, Finite (T.stab v))
    (A : Matrix ρ κ (MonoidAlgebra ℂ G)) : vnRank A ∈ finiteOrderGroup G := by
  obtain ⟨o⟩ := T.isTree.connected.nonempty
  have h := (isIncidence_linearMatrix T o A).vnRank_mem hf
  rw [vnRank_linearMatrix] at h
  simpa using (finiteOrderGroup G).sub_mem h
    (natCast_mem_finiteOrderGroup (Fintype.card (LinearAux T o A)))

end B0194
