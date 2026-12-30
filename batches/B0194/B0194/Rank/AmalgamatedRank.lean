module

public import B0194.Rank.AmalgamatedAlgebra
public import B0194.Rank.CoproductRank

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra triangularSubring

universe u v

variable {H G : Type u} [Group H] [Group G] (i : H →* G)
  {k : Type v} [Ring k]

def doubleRingMap (k : Type v) [Ring k] (j : Bool) :=
  mapDomainRingHom k (doubleMap i j)

theorem doubleRingMap_agree :
    (doubleRingMap i k false).comp (mapDomainRingHom k i) =
      (doubleRingMap i k true).comp (mapDomainRingHom k i) := by
  apply RingHom.ext
  intro x
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single x t =>
    change mapDomain _ (mapDomain i (single x t)) = mapDomain _ (mapDomain i (single x t))
    rw [mapDomain_single, mapDomain_single, mapDomain_single]
    exact congrArg (fun y => single y t) (DFunLike.congr_fun (doubleMap_agree i) x)

theorem doubleRingMap_generate :
    Subring.closure (((doubleRingMap i k false).range : Set (MonoidAlgebra k (GroupDouble i))) ∪
      (doubleRingMap i k true).range) = ⊤ := by
  let L :=
    Subring.closure (((doubleRingMap i k false).range : Set (MonoidAlgebra k (GroupDouble i))) ∪
      (doubleRingMap i k true).range)
  have he (j : Bool) (x : G) (t : k) : single (doubleMap i j x) t ∈ L := by
    have hh : doubleRingMap i k j (single x t) = single (doubleMap i j x) t :=
      mapDomain_single
    apply Subring.subset_closure
    cases j
    · exact Or.inl ⟨_, hh⟩
    · exact Or.inr ⟨_, hh⟩
  apply top_unique
  intro x hx
  clear hx
  change x ∈ L
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact L.zero_mem
  | add x y hx hy => exact L.add_mem hx hy
  | single x t =>
    induction x using Monoid.PushoutI.induction_on generalizing t with
    | of j y => exact he j y t
    | base y =>
      rw [← Monoid.PushoutI.of_apply_eq_base _ false]
      exact he false _ t
    | mul x y hx hy =>
      simpa only [single_mul_single, mul_one] using L.mul_mem (hx t) (hy 1)

theorem exists_greatest_doubleRank (p : SylvesterRank (MonoidAlgebra k H))
    (q : SylvesterRank (MonoidAlgebra k G))
    (hc : ∀ m n (A : Mat (MonoidAlgebra k H) m n),
      q.rank (A.map (mapDomainRingHom k i)) = p.rank A) :
    ∃ r : SylvesterRank (MonoidAlgebra k (GroupDouble i)),
      (∀ j m n (X : Mat (MonoidAlgebra k G) m n),
        r.rank (X.map (doubleRingMap i k j)) = q.rank X) ∧
      (∀ s : SylvesterRank (MonoidAlgebra k (GroupDouble i)),
        (∀ j m n (X : Mat (MonoidAlgebra k G) m n),
          s.rank (X.map (doubleRingMap i k j)) = q.rank X) →
        ∀ m n (X : Mat (MonoidAlgebra k (GroupDouble i)) m n), s.rank X ≤ r.rank X) ∧
      ∀ (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ]
        (A : Matrix ι κ (MonoidAlgebra k G)) (B : Matrix ι μ (MonoidAlgebra k G)),
        let a := doubleRingMap i k false
        let b := doubleRingMap i k true
        r.rankOf (PP.stack (A.map a) (B.map a) (A.map b) (B.map b)) =
          (system (mapDomainRingHom k i) Bool p q).value
            (doubleIncidence (mapDomainRingHom k i) A B) := by
  let f := mapDomainRingHom k i
  obtain ⟨L, hl⟩ := exists_double_lift i (copyHom f Bool p q hc)
    (fun j => agree f Bool p q hc j false)
  have he (j : Bool) : L.comp (doubleRingMap i k j) = copyHom f Bool p q hc j :=
    RingHom.ext (hl j)
  obtain ⟨ha, hb⟩ := inducedRank_compatible f p q hc _ _ L (he false) (he true)
  refine ⟨inducedRank f p q L, ?_, ?_, ?_⟩
  · rintro (_ | _)
    · exact ha
    · exact hb
  · intro s hs
    exact le_inducedRank f p q hc _ _ (doubleRingMap_agree i) (doubleRingMap_generate i)
      L (he false) (he true) s (hs false) (hs true)
  · intro ι κ μ _ _ _ A B
    exact inducedRank_double f p q hc _ _ L (he false) (he true) A B

end B0194
