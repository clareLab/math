module

public import B0190.Pictures.EdgeBlocks
public import B0190.Pictures.LabelModels

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a : List α} {g : Geometry} (L : Diagram P G a a)

structure PermutationBlocks (z : L.Edge → ℕ) (F : ∀ x, Finset (G x)) (ε : ℝ) where
  size : ℕ
  pos : 0 < size
  perm : ∀ x, G x → Equiv.Perm (Fin size)
  approximation : ∀ x, IsApproximation (F x) ε (perm x)
  block : L.EdgeColour → Set (L.Edge × Fin size)
  disjoint : ∀ i j x, x ∈ block i → x ∈ block j → i = j
  card : ∀ i, Nat.card (block i) * L.blockBase ^ z i.1 = Nat.card (L.Edge × Fin size)
  image : ∀ s x, (x.1, (perm (L.label s).1 (L.label s).2).symm x.2) ∈
    block (s, L.edgeSign s) ↔ x ∈ block (s, false)

variable {L}

theorem edge_nonempty (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) (h : IsReducedLoop g L) :
    Nonempty L.Edge := by
  by_contra he
  exact (pattern_separation hn h).1 fun z _ => (he ⟨z.2.1⟩).elim

theorem exists_permutationBlocks (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ [])
    (h : IsReducedLoop g L)
    (hs : ∀ c x, ReachableWord P g a c → x ∈ c → B0062.Statements.IsSofic (G x))
    (z : L.Edge → ℕ) (hz : ∀ s, 0 < z s)
    (F : ∀ x, Finset (G x)) (hf : ∀ s, (L.label s).2 ∈ F (L.label s).1)
    {ε : ℝ} (hε : 0 < ε) : Nonempty (L.PermutationBlocks z F ε) := by
  classical
  let S := Finset.univ.image fun s => (L.label s).1
  have hS (x) (hx : x ∈ S) : B0062.Statements.IsSofic (G x) := by
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
    rw [L.letter_label]
    obtain ⟨b, hb, he⟩ := h.1 s
    exact hs b _ hb he
  have hw := edge_nonempty hn h
  have hk : 0 < L.blockBase := Nat.mul_pos (by decide) Fintype.card_pos
  obtain ⟨m, σ, hm, hd, hσ, ht⟩ :=
    exists_label_models S hS F hε _ (pow_pos hk (Finset.univ.sup z))
  let p := fun s => (σ (L.label s).1 (L.label s).2).symm
  have hp (s) (he : (L.label s).2 = 1) : p s = 1 := by
    unfold p
    rw [he, (hσ _).2.1]
    rfl
  have hmov (s) (he : (L.label s).2 ≠ 1) :
      2 * B0062.fixCount (p s) ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    exact ht _ (Finset.mem_image_of_mem _ (Finset.mem_univ s)) _ (hf s) he
  obtain ⟨B, hb, hc, hi⟩ := L.exists_edge_blocks z hz (by rwa [Fintype.card_fin]) p hp hmov
  exact ⟨⟨m, hm, σ, hσ, B, hb, hc, hi⟩⟩

namespace PermutationBlocks

variable {z : L.Edge → ℕ} {F : ∀ x, Finset (G x)} {ε : ℝ} (B : L.PermutationBlocks z F ε)

abbrev Carrier := L.Edge × Fin B.size

def boundarySet (u : Values L.cells L.EdgeColour) :=
  rectangle B.block (row u none a.length)

theorem boundary_card (u : Values L.cells L.EdgeColour) :
    Nat.card (B.boundarySet u) * L.blockBase ^ (∑ i : Fin a.length, z (u none i).1) =
      Nat.card (Fin a.length → B.Carrier) :=
  rectangle_card B.block (fun t => z t.1) L.blockBase B.card _

variable [Inhabited L.EdgeColour]

theorem boundary_disjoint (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) (h : IsReducedLoop g L) :
    Disjoint (B.boundarySet L.initialColours) (B.boundarySet L.finalColours) :=
  Set.disjoint_left.mpr fun _ hx hy =>
    L.coloured.boundary hn h (rectangle_unique B.block B.disjoint hx hy)

def prescribedSet (r : P.Name) (b : Bool) (i : L.Occurrence r) :=
  rectangle B.block (L.sideRow L.initialColours L.finalColours r b i)

theorem exists_table (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) (h : IsReducedLoop g L)
    (hz : ∀ i, incidentSum (fun s => s.val.1) z i =
      incidentSum (fun s => (L.edge s).val.1) z i)
    (r : P.Name) (Z W : Type*) [Finite Z] [Finite W] [Nonempty W] {M j : ℕ} (hj : j < M) :
    let X := ruleSpace B.Carrier Z (P.lhs r).length
    let Y := ruleSpace B.Carrier W (P.rhs r).length
    let d := levelDimension (Nat.card X) (Nat.card Y) M
    ∃ e : X × Fin (d j) ≃ Y × Fin (d (j + 1)), ∀ (i : L.Occurrence r) p,
      (e p).1.1 ∈ B.prescribedSet r false i ↔ p.1.1 ∈ B.prescribedSet r true i := by
  have hw := edge_nonempty hn h
  let : Nonempty (Fin B.size) := ⟨⟨0, B.pos⟩⟩
  exact L.coloured.rule_table hn h z hz B.block B.disjoint L.blockBase B.card r Z W hj

end PermutationBlocks

end

end B0190.Statements.Diagram
