module

public import B0194.Rank.CyclicExtension
public import B0194.Rank.CyclicSection
public import B0194.Rank.RegularEmbedding

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra
open scoped Classical

variable {G E U : Type*} [Group G] [DivisionRing E] [Ring U]
  {φ : MonoidAlgebra E G →+* U} {H : Subgroup G} {χ : H →* Multiplicative ℤ}
  (p : SylvesterRank U)

def cyclicReindex {C : Type} [Fintype C] {n : ℕ} (e : Fin n ≃ C) :
    Matrix C C U →+* Mat U n n where
  toFun A := A.submatrix e e
  map_zero' := rfl
  map_one' := Matrix.submatrix_one_equiv _
  map_add' _ _ := rfl
  map_mul' A B := Matrix.submatrix_mul A B _ e _ e.bijective

abbrev subgroupDivisionClosure (φ : MonoidAlgebra E G →+* U) (H : Subgroup G) :=
  divisionClosure (φ.comp (mapDomainRingHom E H.subtype)).range

theorem CyclicInvariant.exists_cyclic_sections
    (hz : ∀ n (A : Mat U n n), p.rank A = 0 → A = 0)
    (hu : ∀ n (A : Mat U n n), p.rank A = n → IsUnit A)
    {r : SylvesterRank (MonoidAlgebra E G)}
    (hr : ∀ m n (A : Mat (MonoidAlgebra E G) m n), r.rank A = p.rank (A.map φ))
    (h : CyclicInvariant r χ) (n : ℕ) :
    ∃ f : subgroupDivisionClosure φ H →+* Mat U (n + 1) (n + 1),
      (∀ (g : H) (a : E) (x : subgroupDivisionClosure φ H), x.val = φ (single g.val a) →
        ∀ i j, f x i j = if cyclicExponent n (χ g) * cyclicIndex n j = cyclicIndex n i
          then x.val else 0) ∧
      ∀ x, p.rank (f x) = ((n + 1 : ℕ) : ℝ) * p.scalarRank x.val := by
  obtain ⟨f, hf, he⟩ := h.divisionClosure_extension φ χ (cyclicExponent n) p hz hu hr
  refine ⟨(cyclicReindex (cyclicIndex n)).comp f, ?_, fun x => ?_⟩
  · intro g a x hx i j
    change f x (cyclicIndex n i) (cyclicIndex n j) = _
    rw [hf g a x hx]
    split_ifs <;> rfl
  have hh := he x _ (cyclicIndex n)
  rw [← Fintype.card_congr (cyclicIndex n), Fintype.card_fin] at hh
  exact hh

theorem LaurentEvaluation.approximation {x : U} {X : ℤ → U} (hx : LaurentEvaluation φ χ x X)
    (f : ∀ n : ℕ, subgroupDivisionClosure φ H →+* Mat U (n + 1) (n + 1))
    (hf : ∀ n (g : H) (a : E) (y : subgroupDivisionClosure φ H), y.val = φ (single g.val a) →
      ∀ i j, f n y i j = if cyclicExponent n (χ g) * cyclicIndex n j = cyclicIndex n i
        then y.val else 0) :
    ∃ y : subgroupDivisionClosure φ H, y.val = x ∧
      HasToeplitzApproximation p (fun n => f n y) X := by
  induction hx with
  | monomial g a =>
    let ψ := φ.comp (mapDomainRingHom E H.subtype)
    have hg : ψ (single g a) = φ (single g.val a) := by simp [ψ]
    let y : subgroupDivisionClosure φ H :=
      ⟨φ (single g.val a), le_divisionClosure ψ.range ⟨single g a, hg⟩⟩
    exact ⟨y, rfl, ((χ g).toAdd.natAbs : ℝ), fun n =>
      rank_cyclicSection p (χ g).toAdd y.val n (f n y) (hf n g a y rfl)⟩
  | add _ _ ih ih' =>
    obtain ⟨z, rfl, hz⟩ := ih
    obtain ⟨w, rfl, hw⟩ := ih'
    refine ⟨z + w, rfl, ?_⟩
    simp only [map_add]
    exact hz.add hw
  | mul a b _ _ hX hY ih ih' =>
    obtain ⟨z, rfl, hz⟩ := ih
    obtain ⟨w, rfl, hw⟩ := ih'
    refine ⟨z * w, rfl, ?_⟩
    simp only [map_mul]
    exact hz.mul hw a b hX hY
  | @inv x y X Y a b _ hxy hyx hX hY hZ ih =>
    obtain ⟨z, rfl, hz⟩ := ih
    let w : subgroupDivisionClosure φ H :=
      ⟨y, inv_mem_divisionClosure _ z.property hxy hyx⟩
    have hw : w * z = 1 := Subtype.ext hyx
    exact ⟨w, rfl, hz.inv (fun n => by rw [← map_mul, hw, map_one]) a b hX hY hZ⟩

theorem LaurentEvaluation.rank
    (hz : ∀ n (A : Mat U n n), p.rank A = 0 → A = 0)
    (hu : ∀ n (A : Mat U n n), p.rank A = n → IsUnit A)
    {r : SylvesterRank (MonoidAlgebra E G)}
    (hr : ∀ m n (A : Mat (MonoidAlgebra E G) m n), r.rank A = p.rank (A.map φ))
    (h : CyclicInvariant r χ) {x : U} {X : ℤ → U} (hx : LaurentEvaluation φ χ x X) :
    (X = 0 → x = 0) ∧ ∀ d : ℤ, (∀ i, i < d → X i = 0) →
      p.scalarRank (X d) ≤ p.scalarRank x ∧ (IsUnit (X d) → IsUnit x) := by
  choose f hf he using h.exists_cyclic_sections p hz hu hr
  obtain ⟨y, rfl, hy⟩ := hx.approximation p f hf
  have hm := fun n => he n y
  constructor
  · intro hX
    subst X
    have hh := hz 1 (Matrix.of fun _ _ => y.val) (hy.zero hm)
    exact congrArg (fun A => A 0 0) hh
  intro d hd
  have hl := hy.lower hm d hd
  refine ⟨hl, fun hunit => ?_⟩
  rw [SylvesterRank.scalarRank_eq_one hunit] at hl
  have ht := p.rank_le_width (Matrix.of fun (_ _ : Fin 1) => y.val)
  apply isUnit_of_scalar_matrix
  apply hu
  rw [Nat.cast_one] at ht ⊢
  exact le_antisymm ht hl

end B0194
