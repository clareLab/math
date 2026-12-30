module

public import B0190.Pictures.MatrixColours
public import B0190.Pictures.PermutationBlocks

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

open Matrix

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a : List α} {g : Geometry} (L : Diagram P G a a)

def matrixBase := 8 * Fintype.card L.Edge

abbrev matrixIndex (m : ℕ) := ColourSpace m (Fintype.card L.Edge)

structure MatrixBlocks (k : Type*) [Field k] (z : L.Edge → ℕ)
    (F : ∀ x, Finset (G x)) (ε : ℝ) where
  size : ℕ
  pos : 0 < size
  model : ∀ x, G x → GL (L.matrixIndex size) k
  approximation : ∀ x, IsMatrixApproximation (F x) ε (model x)
  count : L.Edge → ℕ
  index : ∀ s, Bool → Fin (count s) ↪ L.matrixIndex size
  disjoint : ∀ s t b c i j, index s b i = index t c j → (s, b) = (t, c)
  card : ∀ s, count s * L.matrixBase ^ z s = Nat.card (L.matrixIndex size)
  column : ∀ s i y, ((model (L.label s).1 (L.label s).2)⁻¹).val y (index s false i) =
    if y = index s (L.edgeSign s) i then 1 else 0

variable {L}

theorem exists_matrix_block_size {d n m : ℕ} (hn : 0 < n) (hd : (8 * d) ^ n ∣ m) :
    ∃ t, 4 * t ≤ m ∧ t * (8 * d) ^ n = (m + m) * d := by
  obtain ⟨l, rfl⟩ := hd
  refine ⟨2 * d * l, ?_, by ring⟩
  rw [← mul_assoc, ← mul_assoc, show 4 * 2 = 8 by rfl]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)

theorem exists_matrixBlocks (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ [])
    (h : IsReducedLoop g L) (k : Type*) [Field k]
    (hs : ∀ c x, ReachableWord P g a c → x ∈ c → B0062.Statements.IsLinearSofic k (G x))
    (z : L.Edge → ℕ) (hz : ∀ s, 0 < z s)
    (F : ∀ x, Finset (G x)) (hf : ∀ s, (L.label s).2 ∈ F (L.label s).1)
    {ε : ℝ} (hε : 0 < ε) : Nonempty (L.MatrixBlocks k z F ε) := by
  classical
  let S := Finset.univ.image fun s => (L.label s).1
  have hS (x) (hx : x ∈ S) : B0062.Statements.IsLinearSofic k (G x) := by
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
    rw [L.letter_label]
    obtain ⟨b, hb, he⟩ := h.1 s
    exact hs b _ hb he
  have hw := edge_nonempty hn h
  have hk : 0 < L.matrixBase := Nat.mul_pos (by decide) Fintype.card_pos
  obtain ⟨m, σ, hm, hd, hσ, ht⟩ :=
    exists_matrix_label_models k S hS F hε _ (pow_pos hk (Finset.univ.sup z))
  have he (s : L.Edge) : L.matrixBase ^ z s ∣ m :=
    dvd_trans (pow_dvd_pow _ (Finset.le_sup (f := z) (Finset.mem_univ s))) hd
  choose t ht₁ ht₂ using fun s => exists_matrix_block_size (hz s) (he s)
  let A (s) := (σ (L.label s).1 (L.label s).2)⁻¹
  have h₁ (s) (hb : L.edgeSign s = false) : (A s).val = 1 := by
    have hu : (L.label s).2 = 1 := by simpa [edgeSign] using hb
    simp [A, hu, (hσ _).1]
  have h₂ (s) (hb : L.edgeSign s = true) : t s ≤ ((A s).val - 1).rank := by
    have hu : (L.label s).2 ≠ 1 := by simpa [edgeSign] using hb
    have hh : m ≤ 4 * ((A s).val - 1).rank :=
      ht _ (Finset.mem_image_of_mem _ (Finset.mem_univ s)) _ (hf s) hu
    have := ht₁ s
    omega
  choose B e hB using fun s => exists_graph_basis (A s).val (L.edgeSign s) (h₁ s)
    (h₂ s) (by have := ht₁ s; omega)
  let f := Fintype.equivFin L.Edge
  let C := B ∘ f.symm
  refine ⟨⟨m, hm, fun x => colourRepresentation C ∘ σ x,
    fun x => (hσ x).colourRepresentation hε.le C, t,
    fun s => colourEmbedding (f s) (e s), ?_, ?_, ?_⟩⟩
  · intro s u b c i j hh
    have hs' : s = u := f.injective (congrArg Prod.snd hh)
    subst u
    exact Prod.ext rfl (colourEmbedding_unique _ _ _ _ _ ⟨i, rfl⟩ ⟨j, hh.symm⟩)
  · intro s
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact ht₂ s
  · intro s i y
    rw [Function.comp_apply, ← map_inv]
    apply colourRepresentation_column C (A s) (f s) (e s (.inl i))
      (e s (sumIndex (L.edgeSign s) i))
    simpa [C] using hB s i

end

end B0190.Statements.Diagram
