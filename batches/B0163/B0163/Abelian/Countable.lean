module

public import B0163.Abelian.Main
public import B0163.Abelian.Quotient
public import B0163.Rank.Minors
public import Mathlib.RingTheory.Algebraic.LinearIndependent
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Data.Finsupp.Encodable

@[expose] public section

namespace B0163

open Matrix Cardinal

universe u v

theorem exists_common_zero_of_countable {K σ ι : Type u} [Field K] [IsAlgClosed K]
    [Countable σ] (hK : ℵ₀ < #K) (e : ι → MvPolynomial σ K)
    (h : ∀ T : Finset ι, ∃ p : σ → K, ∀ i ∈ T, MvPolynomial.eval p (e i) = 0) :
    ∃ p : σ → K, ∀ i, MvPolynomial.eval p (e i) = 0 := by
  classical
  set I : Ideal (MvPolynomial σ K) := Ideal.span (Set.range e) with hIdef
  have hI : I ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one]
    intro h1
    obtain ⟨T, hT, h1T⟩ := Submodule.mem_span_finite_of_mem_span h1
    rw [← Set.image_univ] at hT
    obtain ⟨T', -, rfl⟩ := Finset.subset_set_image_iff.1 hT
    obtain ⟨p, hp⟩ := h T'
    have hle : Submodule.span (MvPolynomial σ K) (↑(T'.image e) : Set (MvPolynomial σ K)) ≤
        RingHom.ker (MvPolynomial.eval p) := by
      rw [Submodule.span_le]
      intro q hq
      rw [Finset.coe_image] at hq
      obtain ⟨i, hi, rfl⟩ := hq
      exact RingHom.mem_ker.2 (hp i hi)
    have h0 := RingHom.mem_ker.1 (hle h1T)
    rw [map_one] at h0
    exact one_ne_zero h0
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
  let _ := Ideal.Quotient.field M
  have hrank : Module.rank K (MvPolynomial σ K ⧸ M) ≤ ℵ₀ := by
    refine ((Ideal.Quotient.mkₐ K M).toLinearMap.rank_le_of_surjective
      (Ideal.Quotient.mkₐ_surjective K M)).trans ?_
    rw [MvPolynomial.rank_eq_lift, Cardinal.lift_id]
    exact Cardinal.mk_le_aleph0
  have : Algebra.IsIntegral K (MvPolynomial σ K ⧸ M) := ⟨fun x => by
    by_contra hx
    have ht : Transcendental K x := fun ha => hx ha.isIntegral
    exact absurd (ht.linearIndependent_sub_inv.cardinal_le_rank.trans hrank) (not_le.2 hK)⟩
  have hsurj := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K)
    (K := MvPolynomial σ K ⧸ M)).2
  choose p hp using fun s => hsurj (Ideal.Quotient.mkₐ K M (MvPolynomial.X s))
  refine ⟨p, fun i => ?_⟩
  have hmem : e i ∈ M := hIM (Ideal.subset_span ⟨i, rfl⟩)
  have hcomp : (Ideal.Quotient.mkₐ K M ∘ MvPolynomial.X) =
      algebraMap K (MvPolynomial σ K ⧸ M) ∘ p := by
    funext s
    exact (hp s).symm
  have h1 : Ideal.Quotient.mkₐ K M (e i) =
      algebraMap K (MvPolynomial σ K ⧸ M) (MvPolynomial.eval p (e i)) := by
    rw [MvPolynomial.aeval_unique (Ideal.Quotient.mkₐ K M), hcomp,
      MvPolynomial.aeval_algebraMap_apply]
    rfl
  have h2 : algebraMap K (MvPolynomial σ K ⧸ M) (MvPolynomial.eval p (e i)) = 0 := by
    rw [← h1, Ideal.Quotient.mkₐ_eq_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hmem
  exact (map_eq_zero_iff _ (algebraMap K (MvPolynomial σ K ⧸ M)).injective).1 h2

theorem natCast_card_torsion_ne_zero (k : Type*) [Field k] [CharZero k] (G : Type*)
    [AddCommGroup G] [AddGroup.FG G] : (Nat.card (AddCommGroup.torsion G) : k) ≠ 0 := by
  have : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.2 ‹_›
  have hfg := (Submodule.fg_iff_addSubgroup_fg
    (AddSubgroup.toIntSubmodule (AddCommGroup.torsion G))).1 (IsNoetherian.noetherian _)
  rw [AddSubgroup.toIntSubmodule_toAddSubgroup] at hfg
  have : AddGroup.FG (AddCommGroup.torsion G) := (AddGroup.fg_iff_addSubgroup_fg _).2 hfg
  have htor : IsAddTorsion (AddCommGroup.torsion G) := fun g => by
    obtain ⟨n, hn, hg⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 g.2
    exact (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨n, hn, Subtype.ext (by simpa using hg)⟩
  have : Finite (AddCommGroup.torsion G) :=
    AddCommGroup.finite_of_fg_isAddTorsion (G := AddCommGroup.torsion G) htor
  exact Nat.cast_ne_zero.2 Nat.card_pos.ne'

variable {K : Type*} [Field K] {d : ℕ}

noncomputable def entryMatrix (Γ : Type*) (d : ℕ) (K : Type*) [CommSemiring K] (x : Γ) :
    Matrix (Fin d) (Fin d) (MvPolynomial (Γ × Fin d × Fin d) K) :=
  Matrix.of fun i j => MvPolynomial.X (x, i, j)

noncomputable def homRelation {Γ : Type*} [AddCommGroup Γ] (d C : ℕ)
    (F : Γ → Matrix (Fin d) (Fin d) K) :
    (Γ × Γ × Fin d × Fin d) ⊕ (Fin d × Fin d) ⊕
      (Γ × (Fin (C + 1) → Fin d) × (Fin (C + 1) → Fin d)) → MvPolynomial (Γ × Fin d × Fin d) K
  | Sum.inl (x, y, i, j) =>
    (entryMatrix Γ d K (x + y) - entryMatrix Γ d K x * entryMatrix Γ d K y) i j
  | Sum.inr (Sum.inl (i, j)) => (entryMatrix Γ d K 0 - 1) i j
  | Sum.inr (Sum.inr (x, a, b)) =>
    (((F x).map MvPolynomial.C - entryMatrix Γ d K x).submatrix a b).det

theorem mapMatrix_eval_entryMatrix {Γ : Type*} (p : Γ × Fin d × Fin d → K) (x : Γ) :
    (MvPolynomial.eval p).mapMatrix (entryMatrix Γ d K x) = Matrix.of fun i j => p (x, i, j) := by
  ext i j
  simp [entryMatrix]

section

variable {Γ : Type*} [AddCommGroup Γ] (C : ℕ) (F : Γ → Matrix (Fin d) (Fin d) K)
  (p : Γ × Fin d × Fin d → K)

theorem eval_homRelation_mul (x y : Γ) (i j : Fin d) :
    MvPolynomial.eval p (homRelation d C F (Sum.inl (x, y, i, j))) =
      ((Matrix.of fun i j => p (x + y, i, j)) -
        (Matrix.of fun i j => p (x, i, j)) * Matrix.of fun i j => p (y, i, j)) i j := by
  change (MvPolynomial.eval p).mapMatrix
    (entryMatrix Γ d K (x + y) - entryMatrix Γ d K x * entryMatrix Γ d K y) i j = _
  rw [map_sub, map_mul, mapMatrix_eval_entryMatrix, mapMatrix_eval_entryMatrix,
    mapMatrix_eval_entryMatrix]

theorem eval_homRelation_one (i j : Fin d) :
    MvPolynomial.eval p (homRelation d C F (Sum.inr (Sum.inl (i, j)))) =
      ((Matrix.of fun i j => p (0, i, j)) - 1) i j := by
  change (MvPolynomial.eval p).mapMatrix (entryMatrix Γ d K 0 - 1) i j = _
  rw [map_sub, map_one, mapMatrix_eval_entryMatrix]

theorem eval_homRelation_rank (x : Γ) (a b : Fin (C + 1) → Fin d) :
    MvPolynomial.eval p (homRelation d C F (Sum.inr (Sum.inr (x, a, b)))) =
      ((F x - Matrix.of fun i j => p (x, i, j)).submatrix a b).det := by
  change MvPolynomial.eval p
    (((F x).map MvPolynomial.C - entryMatrix Γ d K x).submatrix a b).det = _
  rw [RingHom.map_det]
  congr 1
  ext u v
  simp [entryMatrix]

end

theorem countable_abelian_exists_hom_of_finset {L : Type u} [Field L] [IsAlgClosed L]
    (hK : ℵ₀ < #L) (Γ : Type u) [AddCommGroup Γ] [Countable Γ] (B : ℕ)
    (hfg : ∀ s : Finset Γ, Statements.AddLinearRankStable L (AddSubgroup.closure (s : Set Γ)) B) :
    Statements.AddLinearRankStable L Γ B := by
  intro d r f hf
  classical
  set C := B * r with hC
  set F : Γ → Matrix (Fin d) (Fin d) L := fun x => (f x : Matrix (Fin d) (Fin d) L) with hFdef
  obtain ⟨p, hp⟩ := exists_common_zero_of_countable hK (homRelation d C F) (fun T => by
    let G0 : Finset Γ := T.biUnion fun o => match o with
      | Sum.inl (x, y, _, _) => {x, y}
      | Sum.inr (Sum.inl _) => ∅
      | Sum.inr (Sum.inr (x, _, _)) => {x}
    let Γ0 := AddSubgroup.closure (G0 : Set Γ)
    have hG0 : ∀ x ∈ G0, x ∈ Γ0 := fun x hx => AddSubgroup.subset_closure hx
    obtain ⟨ρ, hρ⟩ := hfg G0 d r (fun x => f x)
      (fun x y => by
        rw [AddSubgroup.coe_add]
        exact hf x y)
    refine ⟨fun z => if h : z.1 ∈ Γ0 then
      (ρ (Multiplicative.ofAdd ⟨z.1, h⟩) : Matrix (Fin d) (Fin d) L) z.2.1 z.2.2 else 0,
      fun o ho => ?_⟩
    have hmat : ∀ x (hx : x ∈ Γ0), (Matrix.of fun i j => (fun z : Γ × Fin d × Fin d =>
        if h : z.1 ∈ Γ0 then (ρ (Multiplicative.ofAdd ⟨z.1, h⟩) :
          Matrix (Fin d) (Fin d) L) z.2.1 z.2.2 else 0) (x, i, j)) =
        (ρ (Multiplicative.ofAdd ⟨x, hx⟩) : Matrix (Fin d) (Fin d) L) := by
      intro x hx
      ext i j
      simp [hx]
    rcases o with ⟨x, y, i, j⟩ | ⟨i, j⟩ | ⟨x, a, b⟩
    · have hx : x ∈ Γ0 := hG0 x (Finset.mem_biUnion.2 ⟨_, ho, by simp⟩)
      have hy : y ∈ Γ0 := hG0 y (Finset.mem_biUnion.2 ⟨_, ho, by simp⟩)
      rw [eval_homRelation_mul, hmat x hx, hmat y hy, hmat (x + y) (Γ0.add_mem hx hy)]
      have : (⟨x + y, Γ0.add_mem hx hy⟩ : Γ0) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [this, ofAdd_add, map_mul, Units.val_mul, sub_self]
      rfl
    · rw [eval_homRelation_one, hmat 0 Γ0.zero_mem]
      have : (⟨0, Γ0.zero_mem⟩ : Γ0) = 0 := rfl
      rw [this, ofAdd_zero, map_one, Units.val_one, sub_self]
      rfl
    · have hx : x ∈ Γ0 := hG0 x (Finset.mem_biUnion.2 ⟨_, ho, by simp⟩)
      rw [eval_homRelation_rank, hmat x hx]
      exact (rank_le_iff_det_submatrix_eq_zero _ C).1 (hρ ⟨x, hx⟩) a b)
  set P : Γ → Matrix (Fin d) (Fin d) L := fun x => Matrix.of fun i j => p (x, i, j) with hPdef
  have hmul : ∀ x y, P (x + y) = P x * P y := fun x y => by
    ext i j
    have := hp (Sum.inl (x, y, i, j))
    rw [eval_homRelation_mul] at this
    exact sub_eq_zero.1 this
  have hone : P 0 = 1 := by
    ext i j
    have := hp (Sum.inr (Sum.inl (i, j)))
    rw [eval_homRelation_one] at this
    exact sub_eq_zero.1 this
  have hinv : ∀ x, P x * P (-x) = 1 := fun x => by rw [← hmul, add_neg_cancel, hone]
  have hinv' : ∀ x, P (-x) * P x = 1 := fun x => by rw [← hmul, neg_add_cancel, hone]
  let ρ : Multiplicative Γ →* GL (Fin d) L :=
    { toFun := fun x => ⟨P x.toAdd, P (-x.toAdd), hinv _, hinv' _⟩
      map_one' := Units.ext hone
      map_mul' := fun x y => Units.ext (hmul x.toAdd y.toAdd) }
  refine ⟨ρ, fun x => ?_⟩
  refine (rank_le_iff_det_submatrix_eq_zero _ C).2 fun a b => ?_
  have := hp (Sum.inr (Sum.inr (x, a, b)))
  rw [eval_homRelation_rank] at this
  exact this


theorem abelian_uniform_rank_stable : Statements.AbelianUniformRankStable.{u, v} := by
  refine ⟨fun k _ _ Γ _ _ => ⟨fun d r f hf => ?_, fun hT d r f hf => ?_⟩,
    fun k _ _ Γ _ _ hK => ⟨?_, fun _ => ?_⟩⟩
  · exact fg_abelian_exists_hom_rank_sub_le_all_char k Γ d r f hf
  · exact fg_abelian_exists_hom_rank_sub_le k Γ hT d r f hf
  · exact countable_abelian_exists_hom_of_finset hK Γ 148616 fun s =>
      fg_abelian_exists_hom_rank_sub_le_all_char k (AddSubgroup.closure (s : Set Γ))
  · exact countable_abelian_exists_hom_of_finset hK Γ 49538 fun s =>
      fg_abelian_exists_hom_rank_sub_le k (AddSubgroup.closure (s : Set Γ))
        (natCast_card_torsion_ne_zero k (AddSubgroup.closure (s : Set Γ)))

end B0163
