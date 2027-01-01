module

public import B0194.Rank.IncidenceReindex
public import B0194.Rank.Linearization

@[expose] public noncomputable section

namespace B0194

universe u

variable {G : Type u} [Group G] {T : TreeAction G} {ρ κ ε : Type*}
  {row : ρ → T.V} {loc : κ → T.V} {edge : ε → T.V × T.V}
  {M : Matrix ρ (κ ⊕ ε) (MonoidAlgebra ℂ G)}
  {d : ℕ} (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ)

theorem OrbitCoordinates.ofLabel_representative {V ι : Type*} [MulAction G V] [Fintype ι]
    (label : ι → V) (a : (OrbitCoordinates.ofLabel G label).A) :
    ∃ i, (OrbitCoordinates.ofLabel G label).r a = label i := by
  unfold OrbitCoordinates.ofLabel
  exact ⟨_, rfl⟩

theorem IsIncidence.unitarizable (h : IsIncidence T row loc edge M)
    (hu : ∀ x, IsUnitarizableOn π (T.stab x)) (i : κ ⊕ ε) :
    IsUnitarizableOn π (MulAction.stabilizer G (T.position loc edge i)) := by
  rcases i with i | j
  · obtain ⟨B, hB⟩ := hu (loc i)
    exact ⟨B, fun g hg => hB g (TreeAction.Position.vertex.inj (T := T) hg)⟩
  · obtain ⟨B, hB⟩ := hu (edge j).1
    exact ⟨B, fun g hg => hB g (TreeAction.fixes_endpoints (T := T) (h.1 j) (g := g) hg).1⟩

def sumProduct (κ ε : Type*) (d : ℕ) :
    (κ × Fin d) ⊕ (ε × Fin d) ≃ (κ ⊕ ε) × Fin d where
  toFun := Sum.elim (fun p => (Sum.inl p.1, p.2)) (fun p => (Sum.inr p.1, p.2))
  invFun := fun p => Sum.elim (fun i => Sum.inl (i, p.2)) (fun j => Sum.inr (j, p.2)) p.1
  left_inv := by rintro (p | p) <;> rfl
  right_inv := by rintro ⟨i | j, a⟩ <;> rfl

theorem IsIncidence.twist (h : IsIncidence T row loc edge M) :
    IsIncidence T (fun i => row i.1) (fun j => loc j.1) (fun j => edge j.1)
      ((twistOf π M).submatrix (Equiv.refl _) (sumProduct κ ε d)) := by
  refine ⟨fun j => h.1 j.1, ?_, ?_⟩
  · exact fun i j g hg => h.2.1 i.1 j.1 g
      (mem_support_twistOf π M i (Sum.inl j.1, j.2) hg)
  · exact fun i j g hg => h.2.2 i.1 j.1 g
      (mem_support_twistOf π M i (Sum.inr j.1, j.2) hg)

theorem IsIncidence.vnRank_twistOf [Fintype ρ] [Fintype κ] [Fintype ε]
    (h : IsIncidence T row loc edge M) (hu : ∀ x, IsUnitarizableOn π (T.stab x)) :
    vnRank (twistOf π M) = d * vnRank M := by
  let C := OrbitCoordinates.ofLabel G (T.position loc edge)
  let R := OrbitCoordinates.ofLabel G row
  have hc : ∀ a, IsUnitarizableOn π (C.H a) := by
    intro a
    obtain ⟨i, hi⟩ := OrbitCoordinates.ofLabel_representative (G := G) (T.position loc edge) a
    change IsUnitarizableOn π (MulAction.stabilizer G (C.r a))
    rw [show C.r a = _ from hi]
    exact h.unitarizable π hu i
  have hr : ∀ b, IsUnitarizableOn π (R.H b) := fun b => hu (R.r b)
  have he : ∀ i, T.position loc edge (sumProduct κ ε d i).1 =
      T.position (fun j : κ × Fin d => loc j.1) (fun j : ε × Fin d => edge j.1) i := by
    rintro (i | j) <;> rfl
  have hS := h.twist π
  have hs := reindex_respectsStabilizers
    (label := fun p => T.position loc edge p.1) (sumProduct κ ε d) he hS
  have ha := reindex_attainsMinimum (label := fun p => T.position loc edge p.1)
    (sumProduct κ ε d) he hS (C.prod d) (R.prod d)
  have hF := C.compatible_twistOf π R M hc hr
  rw [vnRank_eq_vnDim, vnRank_eq_vnDim, opRange_eq_range, opRange_eq_range]
  exact le_antisymm
    (hF.rank_le (convolveCLM_commutes _) hs (h.isIncidenceOperator.attainsMinimum C R))
    (hF.le_rank (convolveCLM_commutes _) (convolveCLM_commutes _)
      h.isIncidenceOperator.respectsStabilizers ha)

theorem vertex_twist : Statements.VertexTwist.{u} := by
  intro G _ T d π hu
  have h : Twists π := by
    apply twists_of_incidence T π
    intro ρ κ ε _ _ _ row loc edge M hm
    exact hm.vnRank_twistOf π hu
  exact ⟨h, bettiTwists_of_twists π h⟩

end B0194
