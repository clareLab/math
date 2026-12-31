module

public import B0198.RamifiedCharacters.Algebra.Translation

public section

namespace B0198.RamifiedCharacters

variable {V : Type} [AddCommGroup V] (q : Refinement V)

variable {L : AddSubgroup V} {e h : Coefficients V}

theorem double_sub {a b : V} (ha : a + a = 0) (hb : b + b = 0) :
    a - b + (a - b) = 0 := by
  rw [sub_add_sub_comm, ha, hb, sub_zero]

theorem Defect.translate_mem (he : Defect L e) (i : Bits) : Defect L (translate i e) := by
  rcases he with ⟨hf, hy, hz, hd, ef, ey, ez⟩
  rcases i with ⟨_ | _, _ | _⟩
  · exact ⟨hf, hy, hz, hd, ef, ey, ez⟩
  · exact ⟨hf, hy, L.sub_mem hf hz, L.sub_mem hy hd, ef, ey, double_sub ef ez⟩
  · exact ⟨hf, L.sub_mem hf hy, hz, L.sub_mem hz hd, ef, double_sub ef ey, ez⟩
  · exact ⟨hf, L.sub_mem hf hy, L.sub_mem hf hz,
      L.sub_mem (L.sub_mem hf hy) (L.sub_mem hz hd), ef, double_sub ef ey, double_sub ef ez⟩

theorem pair_orthogonal (hL : Isotropic q L) (he : Defect L e) (hh : Defect L h) :
    pair q e h = 0 := by
  rw [pair, q.orthogonal hL he.2.2.2.1 hh.1, q.orthogonal hL he.2.2.1 hh.2.1, add_zero]

theorem contraction_defect (x : Coefficients V) (he : Defect L e) :
    contraction q x e = -pair q x e := by
  rcases he with ⟨_, _, _, _, hf, hy, hz⟩
  unfold contraction pair
  rw [q.add_right]
  have h₀ := q.double_right hf x.2.2.2
  have h₁ := q.double_right hy x.2.2.1
  have h₂ := q.double_right hy x.2.2.2
  have h₃ := q.double_right hz x.2.2.2
  grind

theorem top_defect (he : Defect L e) (x : Coefficients V) :
    top q e x = contraction q e x + pair q x e := by
  rcases he with ⟨_, _, _, _, _, hy, hz⟩
  unfold top contraction
  rw [q.add_right _ e.2.1]
  have h₁ := q.double_right hy x.2.2.2
  have h₂ := q.double_right hz x.2.2.2
  grind

end B0198.RamifiedCharacters
