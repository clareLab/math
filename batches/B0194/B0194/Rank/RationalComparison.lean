module

public import B0194.Rank.CyclicRankEquality

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra SylvesterRank

variable {R D U V : Type*} [Ring R] [DivisionRing D] [Ring U] [Ring V]

theorem scalarRank_le_of_mem_graph {φ : R →+* U} {ψ : R →+* V}
    (p : SylvesterRank U) (q : SylvesterRank V)
    (hle : ∀ m n (A : Mat R m n), p.rank (A.map φ) ≤ q.rank (A.map ψ))
    {x : U} {y : V} (h : (x, y) ∈ divisionClosure (φ.prod ψ).range) :
    p.scalarRank x ≤ q.scalarRank y := by
  have he : (p.comap (RingHom.fst U V)).LeOn (q.comap (RingHom.snd U V))
      (φ.prod ψ).range := by
    intro m n A ha
    choose B hb using fun i j => show ∃ z, (φ.prod ψ) z = A i j from ha i j
    rw [show A = (Matrix.of B).map (φ.prod ψ) from Matrix.ext fun i j => (hb i j).symm]
    exact hle m n (Matrix.of B)
  exact he.divisionClosure 1 1 (Matrix.of fun _ _ => (x, y)) fun _ _ => h

theorem isUnit_of_scalarRank_le {p : SylvesterRank U} {q : SylvesterRank V}
    (hu : ∀ n (A : Mat V n n), q.rank A = n → IsUnit A)
    {x : U} {y : V} (h : p.scalarRank x ≤ q.scalarRank y) (hx : IsUnit x) :
    IsUnit y := by
  rw [scalarRank_eq_one hx] at h
  apply isUnit_of_scalar_matrix
  apply hu
  rw [Nat.cast_one]
  have hl := q.rank_le_width (Matrix.of fun (_ _ : Fin 1) => y)
  rw [Nat.cast_one] at hl
  exact le_antisymm hl h

variable {G E : Type*} [Group G] [DivisionRing E] {k : Bool} {g : G}
  {S : Set G} {a : Weight}

theorem RationalExpression.mem_divisionClosure {φ : MonoidAlgebra E G →+* U} {x : U}
    (h : RationalExpression φ k g S a x) : x ∈ divisionClosure φ.range := by
  induction h with
  | monomial t => exact le_divisionClosure _ ⟨single t.1 t.2.val, rfl⟩
  | inverse _ hxy hyx _ ih ij =>
    exact (divisionClosure φ.range).mul_mem (inv_mem_divisionClosure _ ih hxy hyx) ij
  | term _ ih => exact ih
  | add _ _ ih ij => exact (divisionClosure φ.range).add_mem ih ij

theorem RationalExpression.transfer {φ : MonoidAlgebra E G →+* D}
    {ψ : MonoidAlgebra E G →+* U} {H : Subgroup G} (ρ : MonoidAlgebra E H →+* V)
    (p : SylvesterRank U) (q : SylvesterRank V)
    (hu : ∀ n (A : Mat V n n), q.rank A = n → IsUnit A)
    (hle : ∀ m n (A : Mat (MonoidAlgebra E H) m n),
      p.rank (A.map (ψ.comp (mapDomainRingHom E H.subtype))) ≤ q.rank (A.map ρ))
    {x : D × U} (h : RationalExpression (φ.prod ψ) k g S a x)
    (hs : S ⊆ H) (hg : g ∈ H) :
    let i := mapDomainRingHom E H.subtype
    ∃ y : V, (x.2, y) ∈ divisionClosure ((ψ.comp i).prod ρ).range ∧
      RationalExpression ((φ.comp i).prod ρ) k (⟨g, hg⟩ : H) (H.subtype ⁻¹' S) a (x.1, y) := by
  let i := mapDomainRingHom E H.subtype
  let L := divisionClosure ((ψ.comp i).prod ρ).range
  induction h with
  | monomial t =>
    let z := single (⟨t.1, hg⟩ : H) t.2.val
    have hz : i z = single t.1 t.2.val := by simp [z, i]
    refine ⟨ρ z, le_divisionClosure _ ⟨z, Prod.ext (congrArg ψ hz) rfl⟩, ?_⟩
    have he : homogeneousUnit ((φ.comp i).prod ρ) (⟨t.1, hg⟩, t.2) =
        ((homogeneousUnit (φ.prod ψ) t).1, ρ z) := Prod.ext (congrArg φ hz) rfl
    rw [← he]
    exact .monomial ((⟨t.1, hg⟩ : H), t.2)
  | @inverse S T c w g x y z _ hxy hyx _ ih ij =>
    obtain ⟨b, hb, eb⟩ := ih (fun _ ht => hs (.inl ht)) H.one_mem
    obtain ⟨d, hd, ed⟩ := ij (fun _ ht => hs (.inr ht)) hg
    have hx : IsUnit x.2 :=
      (isUnit_iff_exists.mpr ⟨y, hxy, hyx⟩ : IsUnit x).map (RingHom.snd D U)
    obtain ⟨v, hbv, hvb⟩ := isUnit_iff_exists.mp (isUnit_of_scalarRank_le hu
      (scalarRank_le_of_mem_graph p q hle hb) hx)
    have hv : (y.2, v) ∈ L := inv_mem_divisionClosure _ hb
      (Prod.ext (congrArg Prod.snd hxy) hbv) (Prod.ext (congrArg Prod.snd hyx) hvb)
    exact ⟨v * d, L.mul_mem hv hd, eb.inverse (y := (y.1, v))
      (Prod.ext (show x.1 * y.1 = 1 from congrArg Prod.fst hxy) hbv)
      (Prod.ext (show y.1 * x.1 = 1 from congrArg Prod.fst hyx) hvb) ed⟩
  | @term S w g x _ ih =>
    obtain ⟨y, hy, ey⟩ := ih (fun _ ht => hs (Set.mem_insert_of_mem _ ht)) hg
    refine ⟨y, hy, ?_⟩
    rw [show H.subtype ⁻¹' insert g S = insert (⟨g, hg⟩ : H) (H.subtype ⁻¹' S) by
      ext t; simp [Subtype.ext_iff]]
    exact ey.term
  | add _ ey ih ij =>
    obtain ⟨y, hy, e⟩ := ih (fun _ ht => hs (.inl ht)) hg
    obtain ⟨z, hz, f⟩ := ij (fun _ ht => hs (.inr ht)) (hs (.inr (ey.head_mem rfl)))
    exact ⟨y + z, L.add_mem hy hz, e.add f⟩

end B0194
