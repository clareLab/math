module

public import B0163.Abelian.Hankel
public import B0163.Subspace.CommutingFamily
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Group.Units.Hom

@[expose] public section

namespace B0163

open Matrix Module

variable {k : Type*} [Field k]

section Group

variable {G : Type*} [Group G] {n : Type*} [Fintype n]

omit [Fintype n] in
theorem exists_reindex_hom {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (τ : G →* GL ι k) (O : Matrix n ι k) (P : Matrix ι n k) :
    ∃ (τ' : G →* GL κ k) (O' : Matrix n κ k) (P' : Matrix κ n k),
      ∀ g, O' * (τ' g : Matrix κ κ k) * P' = O * (τ g : Matrix ι ι k) * P := by
  refine ⟨(Units.map (reindexAlgEquiv k k e).toRingEquiv.toMonoidHom).comp τ,
    O.submatrix id e.symm, P.submatrix e.symm id, fun g => ?_⟩
  show O.submatrix id e.symm * reindexAlgEquiv k k e (τ g : Matrix ι ι k) *
    P.submatrix e.symm id = _
  rw [coe_reindexAlgEquiv, reindex_apply, submatrix_mul_equiv, submatrix_mul_equiv,
    submatrix_id_id]

omit [Fintype n] in
theorem exists_hom_pad {p d : ℕ} (h : p ≤ d) (τ : G →* GL (Fin p) k)
    (O : Matrix n (Fin p) k) (P : Matrix (Fin p) n k) :
    ∃ (τ' : G →* GL (Fin d) k) (O' : Matrix n (Fin d) k) (P' : Matrix (Fin d) n k),
      ∀ g, O' * (τ' g : Matrix (Fin d) (Fin d) k) * P' = O * (τ g : Matrix _ _ k) * P := by
  let σ : G →* Matrix (Fin p ⊕ Fin (d - p)) (Fin p ⊕ Fin (d - p)) k :=
    { toFun := fun g => fromBlocks (τ g : Matrix (Fin p) (Fin p) k) 0 0 1
      map_one' := by simp [fromBlocks_one]
      map_mul' := fun g g' => by simp [fromBlocks_multiply] }
  obtain ⟨τ', O', P', h'⟩ := exists_reindex_hom
    (finSumFinEquiv.trans (finCongr (by omega : p + (d - p) = d))) σ.toHomUnits
    (Matrix.of fun x => Sum.elim (O x) 0) (Matrix.of fun c y => Sum.elim (fun c => P c y) 0 c)
  refine ⟨τ', O', P', fun g => ?_⟩
  rw [h' g, MonoidHom.coe_toHomUnits]
  ext x y
  simp [σ, Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks]

theorem rank_one_sub_mul_le {p d : ℕ} (Emb : Matrix (Fin p) (Fin d) k)
    (Pj : Matrix (Fin d) (Fin p) k) (h : Pj * Emb = 1) : (1 - Emb * Pj).rank ≤ p - d := by
  have hz : (1 - Emb * Pj) * Emb = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h, Matrix.mul_one, sub_self]
  have hEmb : Emb.rank = d := by
    have := rank_mul_le_right Pj Emb
    rw [h, rank_one, Fintype.card_fin] at this
    exact le_antisymm ((rank_le_card_width Emb).trans (Fintype.card_fin d).le) this
  have hle : LinearMap.range Emb.mulVecLin ≤ LinearMap.ker (1 - Emb * Pj).mulVecLin := by
    rintro x ⟨y, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, mulVec_mulVec, hz,
      zero_mulVec]
  have h1 := Submodule.finrank_mono hle
  have h2 := LinearMap.finrank_range_add_finrank_ker (1 - Emb * Pj).mulVecLin
  rw [finrank_fin_fun] at h2
  have h3 : finrank k (LinearMap.range Emb.mulVecLin) = d := hEmb
  unfold Matrix.rank
  omega

theorem exists_hom_restrict {p d : ℕ} (τ : G →* GL (Fin p) k) (E : Submodule k (Fin p → k))
    (hE : finrank k E = d) (hinv : ∀ g, ∀ x ∈ E, (τ g).1 *ᵥ x ∈ E)
    (O : Matrix n (Fin p) k) (P : Matrix (Fin p) n k) :
    ∃ (τ' : G →* GL (Fin d) k) (O' : Matrix n (Fin d) k) (P' : Matrix (Fin d) n k),
      ∀ g, (O * (τ g).1 * P - O' * (τ' g).1 * P').rank ≤
        p - d := by
  classical
  let b : Basis (Fin d) k E := finBasisOfFinrankEq k E hE
  let Emb : Matrix (Fin p) (Fin d) k := Matrix.of fun i c => (b c : Fin p → k) i
  have hcol : Set.range Emb.col = Set.range fun c => (b c : Fin p → k) := rfl
  have hli : LinearIndependent k fun c => (b c : Fin p → k) :=
    b.linearIndependent.map' E.subtype (Submodule.ker_subtype E)
  have hrange : LinearMap.range Emb.mulVecLin = E := by
    rw [Matrix.range_mulVecLin, hcol]
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨c, rfl⟩
      exact (b c).2
    · rw [finrank_span_eq_card hli, Fintype.card_fin, hE]
  have hEmb : Emb.rank = d := by
    unfold Matrix.rank
    rw [hrange, hE]
  obtain ⟨Pj, hPj⟩ := exists_mul_eq_one_of_rank_eq' Emb hEmb
  have hK : ∀ g, Emb * Pj * ((τ g).1 * Emb) = (τ g).1 * Emb := by
    intro g
    refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    simp only [Matrix.toLin'_apply]
    have hx : ((τ g).1 * Emb) *ᵥ v ∈ LinearMap.range Emb.mulVecLin := by
      rw [hrange, ← mulVec_mulVec]
      exact hinv g _ (hrange ▸ ⟨v, rfl⟩)
    obtain ⟨y, hy⟩ := hx
    rw [Matrix.mulVecLin_apply] at hy
    rw [← mulVec_mulVec v (Emb * Pj), ← hy, mulVec_mulVec, Matrix.mul_assoc Emb Pj Emb, hPj,
      Matrix.mul_one]
  let σ : G →* Matrix (Fin d) (Fin d) k :=
    { toFun := fun g => Pj * (τ g).1 * Emb
      map_one' := by simp [hPj]
      map_mul' := fun g g' => by
        rw [map_mul, Units.val_mul]
        calc Pj * ((τ g).1 * (τ g').1) * Emb =
            Pj * (τ g).1 * ((τ g').1 * Emb) := by
              simp only [Matrix.mul_assoc]
          _ = Pj * (τ g).1 * (Emb * Pj * ((τ g').1 * Emb)) := by
              rw [hK]
          _ = _ := by simp only [Matrix.mul_assoc] }
  refine ⟨σ.toHomUnits, O * Emb, Pj * P, fun g => ?_⟩
  rw [MonoidHom.coe_toHomUnits]
  have e : O * (τ g).1 * P - O * Emb * σ g * (Pj * P) =
      O * (τ g).1 * (1 - Emb * Pj) * P := by
    rw [show O * Emb * σ g * (Pj * P) = O * (Emb * Pj * ((τ g).1 * Emb)) * Pj * P by
      simp only [σ, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.mul_assoc], hK]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
  rw [e]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans
    (rank_one_sub_mul_le Emb Pj hPj))

theorem exists_hom_conj {d D : ℕ} (τ : G →* GL (Fin d) k) (O P : Matrix (Fin d) (Fin d) k)
    (h : (O * P - 1).rank ≤ 2 * D) :
    ∃ ρ : G →* GL (Fin d) k, ∀ g,
      ((ρ g).1 - O * (τ g).1 * P).rank ≤ 6 * D := by
  have hP : d - 2 * D ≤ P.rank := by
    have h1 := rank_sub_le (O * P) (O * P - 1)
    rw [sub_sub_cancel, rank_one, Fintype.card_fin] at h1
    have h2 := rank_mul_le_right O P
    omega
  obtain ⟨J, hJ⟩ := exists_units_rank_sub_le P
  rw [Fintype.card_fin] at hJ
  have hJP : (J.1 - P).rank ≤ 2 * D := hJ.trans (by omega)
  have hOJ : (O * J.1 - 1).rank ≤ 4 * D := by
    have e : O * J.1 - 1 = O * (J.1 - P) + (O * P - 1) := by
      rw [Matrix.mul_sub]
      abel
    rw [e]
    exact (rank_add_le _ _).trans (by
      have := rank_mul_le_right O (J.1 - P)
      omega)
  have hinv : ((J⁻¹).1 - O).rank ≤ 4 * D := by
    have e : (J⁻¹).1 - O =
        -((O * J.1 - 1) * (J⁻¹).1) := by
      rw [Matrix.sub_mul, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.mul_one, Matrix.one_mul, neg_sub]
    rw [e, rank_neg, rank_mul_units]
    exact hOJ
  refine ⟨(MulAut.conj J⁻¹).toMonoidHom.comp τ, fun g => ?_⟩
  have e : (((MulAut.conj J⁻¹).toMonoidHom.comp τ g : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) =
      (J⁻¹).1 * ((τ g).1 * J.1) := by
    simp [Matrix.mul_assoc]
  rw [e, Matrix.mul_assoc O]
  refine (rank_mul_sub_mul_le _ _ _ _).trans ?_
  rw [← Matrix.mul_sub, rank_units_mul]
  omega

end Group

section Abelian

variable [IsAlgClosed k] {Γ : Type*} [AddCommGroup Γ]

theorem exists_invariant_submodule_of_closure {p : ℕ} (S : Finset Γ)
    (hS : AddSubmonoid.closure (S : Set Γ) = ⊤) (τ : Multiplicative Γ →* GL (Fin p) k)
    {e : ℕ} (he : e ≤ p) :
    ∃ E : Submodule k (Fin p → k), finrank k E = e ∧
      ∀ u, ∀ x ∈ E, (τ u : Matrix (Fin p) (Fin p) k) *ᵥ x ∈ E := by
  obtain ⟨E, hE, hinv⟩ := exists_invariant_submodule_finrank (ι := S) p (Fin p → k)
    (finrank_fin_fun k) (fun s => (τ (Multiplicative.ofAdd (s : Γ)) : Matrix _ _ k).mulVecLin)
    (fun s t => by
      have hc := commute_map τ (Multiplicative.ofAdd (s : Γ)) (Multiplicative.ofAdd (t : Γ))
      refine LinearMap.ext fun v => ?_
      simp only [mul_apply_eq_comp, Matrix.mulVecLin_apply, mulVec_mulVec]
      rw [← Units.val_mul, ← Units.val_mul, hc.eq]) e he
  refine ⟨E, hE, fun u => ?_⟩
  have hall : ∀ u, u ∈ AddSubmonoid.closure (S : Set Γ) →
      ∀ x ∈ E, (τ (Multiplicative.ofAdd u) : Matrix (Fin p) (Fin p) k) *ᵥ x ∈ E := by
    intro u hu
    induction hu using AddSubmonoid.closure_induction with
    | mem s hs => exact fun x hx => hinv ⟨s, hs⟩ x hx
    | zero =>
      intro x hx
      simpa using hx
    | add u v _ _ hu hv =>
      intro x hx
      rw [ofAdd_add, map_mul, Units.val_mul, ← mulVec_mulVec]
      exact hu _ (hv x hx)
  have := hall (Multiplicative.toAdd u) (hS ▸ AddSubmonoid.mem_top _)
  simpa using this

theorem exists_hom_rank_sub_le {p d : ℕ} {n : Type*} [Fintype n] (S : Finset Γ)
    (hS : AddSubmonoid.closure (S : Set Γ) = ⊤) (τ : Multiplicative Γ →* GL (Fin p) k)
    (O : Matrix n (Fin p) k) (P : Matrix (Fin p) n k) :
    ∃ (τ' : Multiplicative Γ →* GL (Fin d) k) (O' : Matrix n (Fin d) k)
      (P' : Matrix (Fin d) n k),
      ∀ u, (O * (τ u : Matrix _ _ k) * P - O' * (τ' u : Matrix (Fin d) (Fin d) k) * P').rank ≤
        p - d := by
  rcases le_or_gt p d with hpd | hpd
  · obtain ⟨τ', O', P', h'⟩ := exists_hom_pad hpd τ O P
    refine ⟨τ', O', P', fun u => ?_⟩
    rw [h' u, sub_self, rank_zero]
    exact Nat.zero_le _
  · obtain ⟨E, hE, hinv⟩ := exists_invariant_submodule_of_closure S hS τ hpd.le
    exact exists_hom_restrict τ E hE hinv O P

end Abelian

end B0163
