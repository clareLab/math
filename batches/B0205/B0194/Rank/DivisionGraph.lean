module

public import B0194.Rank.DivisionClosure
public import B0194.Rank.UltraproductRank

@[expose] public noncomputable section

namespace B0194

variable {R D S : Type*} [Ring R] [DivisionRing D] [Ring S]
  (φ : R →+* D) (ψ : R →+* S)

def divisionRank (D : Type*) [DivisionRing D] : SylvesterRank D :=
  representationRank (Matrix.scalar (Fin 1) : D →+* Matrix (Fin 1) (Fin 1) D)

theorem SylvesterRank.scalarRank_eq_one {r : SylvesterRank S} {x : S} (hx : IsUnit x) :
    r.scalarRank x = 1 := by
  obtain ⟨y, he, _⟩ := isUnit_iff_exists.mp hx
  have ht := (r.scalarRank_mul_le x y).1
  rw [he, scalarRank_one] at ht
  have hl := r.rank_le_width (Matrix.of fun (_ _ : Fin 1) => x)
  rw [Nat.cast_one] at hl
  exact le_antisymm hl ht

theorem SylvesterRank.scalarRank_eq_zero_iff (r : SylvesterRank D) (x : D) :
    r.scalarRank x = 0 ↔ x = 0 := by
  by_cases hx : x = 0
  · simp [hx, scalarRank_zero]
  · rw [scalarRank_eq_one (isUnit_iff_ne_zero.mpr hx)]
    simp [hx]

theorem scalarRank_of_mem_graph (r : SylvesterRank S)
    (he : ∀ m n (A : Mat R m n), r.rank (A.map ψ) = rowRank (A.map φ))
    {x : D} {y : S} (h : (x, y) ∈ divisionClosure (φ.prod ψ).range) :
    r.scalarRank y = (divisionRank D).scalarRank x := by
  let p := (divisionRank D).comap (RingHom.fst D S)
  let q := r.comap (RingHom.snd D S)
  have he' (m n) (A : Mat (D × S) m n) (ha : ∀ i j, A i j ∈ (φ.prod ψ).range) :
      q.rank A = p.rank A := by
    choose B hb using fun i j => show ∃ z, (φ.prod ψ) z = A i j from ha i j
    have hh : A = (Matrix.of B).map (φ.prod ψ) := Matrix.ext fun i j => (hb i j).symm
    rw [hh]
    change r.rank ((Matrix.of B).map ψ) = (divisionRank D).rank ((Matrix.of B).map φ)
    rw [SylvesterRank.rank_eq_rowRank, he]
  have hl : q.LeOn p (φ.prod ψ).range := fun m n A ha => (he' m n A ha).le
  have hr : p.LeOn q (φ.prod ψ).range := fun m n A ha => (he' m n A ha).ge
  let M := Matrix.of fun (_ _ : Fin 1) => (x, y)
  exact le_antisymm (hl.divisionClosure 1 1 M fun _ _ => h)
    (hr.divisionClosure 1 1 M fun _ _ => h)

theorem exists_mem_divisionClosure_prod (hc : Subfield.closure (Set.range φ) = ⊤)
    (hu : ∀ x y, (x, y) ∈ divisionClosure (φ.prod ψ).range → x ≠ 0 → IsUnit y)
    (x : D) : ∃ y : S, (x, y) ∈ divisionClosure (φ.prod ψ).range := by
  let T := divisionClosure (φ.prod ψ).range
  let K : Subfield D :=
    { carrier := {a | ∃ b : S, (a, b) ∈ T}
      zero_mem' := ⟨0, T.zero_mem⟩
      one_mem' := ⟨1, T.one_mem⟩
      add_mem' := by
        rintro a b ⟨u, h⟩ ⟨v, h'⟩
        exact ⟨u + v, T.add_mem h h'⟩
      mul_mem' := by
        rintro a b ⟨u, h⟩ ⟨v, h'⟩
        exact ⟨u * v, T.mul_mem h h'⟩
      neg_mem' := by
        rintro a ⟨u, h⟩
        exact ⟨-u, T.neg_mem h⟩
      inv_mem' := by
        rintro a ⟨u, h⟩
        by_cases ha : a = 0
        · rw [ha, inv_zero]
          exact ⟨0, T.zero_mem⟩
        obtain ⟨v, hv, hv'⟩ := isUnit_iff_exists.mp (hu a u h ha)
        exact ⟨v, inv_mem_divisionClosure _ h (Prod.ext (mul_inv_cancel₀ ha) hv)
          (Prod.ext (inv_mul_cancel₀ ha) hv')⟩ }
  have hk : Subfield.closure (Set.range φ) ≤ K := by
    refine Subfield.closure_le.mpr ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨ψ a, le_divisionClosure (φ.prod ψ).range ⟨a, rfl⟩⟩
  rw [hc] at hk
  exact hk (show x ∈ (⊤ : Subfield D) from trivial)

end B0194
