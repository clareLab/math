module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

noncomputable section

namespace B0183

universe u v w

theorem exists_eq_mul_of_rank {k : Type*} [Field k] {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n k) :
    ∃ (P : Matrix m (Fin B.rank) k) (Q : Matrix (Fin B.rank) n k), B = P * Q := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' k B.col
  have : Finite κ := Finite.of_injective a ha
  let _ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = B.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, ← hspan, finrank_span_eq_card hli]
  let e : Fin B.rank ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  have hrange : Set.range (B.col ∘ a ∘ e) = Set.range (B.col ∘ a) := by
    ext x
    simp only [Set.mem_range, Function.comp_apply]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨e t, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨e.symm s, by simp⟩
  have hmem : ∀ j, B.col j ∈ Submodule.span k (Set.range (B.col ∘ a ∘ e)) := by
    intro j
    rw [hrange, hspan]
    exact Submodule.subset_span ⟨j, rfl⟩
  choose q hq using fun j => (Submodule.mem_span_range_iff_exists_fun k).mp (hmem j)
  refine ⟨Matrix.of fun i t => B i (a (e t)), Matrix.of fun t j => q j t, ?_⟩
  ext i j
  have h1 := congrFun (hq j) i
  simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul] at h1
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [← show B.col j i = B i j from rfl, ← h1]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mul_comm]
  rfl

section Triangular

variable {D : Type u} [DivisionRing D] {M : Type v} [AddCommGroup M] [Module D M]
  [FiniteDimensional D M] {M' : Type w} [AddCommGroup M'] [Module D M'] {Y : Type*}
  [AddCommGroup Y] [Module D Y]

theorem mul_finrank_range_le_of_triangular (N : ℕ) (f : (Fin N → M) →ₗ[D] Y)
    (π : Fin N → Y →ₗ[D] M') (S : M →ₗ[D] M')
    (hlow : ∀ l x, (∀ i ≤ l, x i = 0) → π l (f x) = 0)
    (hdiag : ∀ l m, π l (f (Pi.single l m)) = S m) :
    N * Module.finrank D (LinearMap.range S) ≤ Module.finrank D (LinearMap.range f) := by
  classical
  set r := Module.finrank D (LinearMap.range S)
  let bS := Module.finBasis D (LinearMap.range S)
  choose m hm using fun t => LinearMap.mem_range.mp (bS t).2
  have hli : LinearIndependent D fun t => S (m t) := by
    have h := bS.linearIndependent.map' (LinearMap.range S).subtype (Submodule.ker_subtype _)
    convert h using 1
    funext t
    simp [hm]
  let v : Fin N × Fin r → LinearMap.range f := fun q =>
    ⟨f (Pi.single q.1 (m q.2)), LinearMap.mem_range_self f _⟩
  have hv : LinearIndependent D v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have key : ∀ l : ℕ, ∀ (hl : l < N), ∀ t, g (⟨l, hl⟩, t) = 0 := by
      intro l
      induction l using Nat.strong_induction_on with
      | _ l ih =>
        intro hl
        have h1 := congrArg (fun y : LinearMap.range f => π ⟨l, hl⟩ (y : Y)) hg
        simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul,
          ZeroMemClass.coe_zero, map_zero, v] at h1
        rw [Fintype.sum_prod_type, Finset.sum_eq_single ⟨l, hl⟩] at h1
        · simp only [hdiag] at h1
          exact (Fintype.linearIndependent_iff.mp hli) _ h1
        · intro l' _ hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h0 : ∀ t, g (l', t) = 0 := fun t => by simpa using ih l'.1 hlt l'.2 t
            simp [h0]
          · refine Finset.sum_eq_zero fun t _ => ?_
            rw [hlow ⟨l, hl⟩ _ (fun i hi => Pi.single_eq_of_ne
              (ne_of_lt (lt_of_le_of_lt hi hgt)) _), smul_zero]
        · simp
    intro q
    simpa using key q.1.1 q.1.2 q.2
  have h := hv.fintype_card_le_finrank
  simpa [Fintype.card_prod, Fintype.card_fin] using h

end Triangular

theorem exists_triangular_basis {k : Type u} [Field k] {ι : Type v} (L : ℕ) :
    ∀ (n : ℕ) (W : Type w) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
      (s : ι → W →ₗ[k] W), (∀ l : List ι, l.length = L → (l.map s).prod = 0) →
      Module.finrank k W = n →
      ∃ b : Module.Basis (Fin n) k W, ∀ i (j l : Fin n), l ≤ j → b.coord l (s i (b j)) = 0 := by
  intro n
  induction n with
  | zero =>
    intro W _ _ _ s _ hn
    exact ⟨(Module.finBasis k W).reindex (finCongr hn), fun _ j => j.elim0⟩
  | succ n ih =>
    intro W _ _ _ s hs hn
    classical
    have : Nontrivial W := Module.nontrivial_of_finrank_eq_succ hn
    have hex : ∃ t, ∀ l : List ι, l.length = t → (l.map s).prod = 0 := ⟨L, hs⟩
    have ht0 : Nat.find hex ≠ 0 := by
      intro h
      have h1 := Nat.find_spec hex [] (by simp [h])
      simp only [List.map_nil, List.prod_nil] at h1
      exact one_ne_zero h1
    obtain ⟨l0, hl0len, hl0⟩ : ∃ l0 : List ι, l0.length = Nat.find hex - 1 ∧
        (l0.map s).prod ≠ 0 := by
      have h := Nat.find_min hex (Nat.sub_one_lt ht0)
      simp only [not_forall] at h
      obtain ⟨l0, hl0, h0⟩ := h
      exact ⟨l0, hl0, h0⟩
    obtain ⟨u, hu⟩ : ∃ u, (l0.map s).prod u ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hl0 (LinearMap.ext h)
    set w := (l0.map s).prod u with hwdef
    have hw : ∀ i, s i w = 0 := by
      intro i
      have h1 := Nat.find_spec hex (i :: l0) (by simp only [List.length_cons, hl0len]; omega)
      have h2 := LinearMap.congr_fun h1 u
      simpa [List.map_cons, List.prod_cons, mul_apply_eq_comp, hwdef] using h2
    let P : Submodule k W := k ∙ w
    have hP : ∀ i, P ≤ P.comap (s i) := fun i x hx => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      simp [hw i]
    let s' : ι → (W ⧸ P) →ₗ[k] (W ⧸ P) := fun i => P.mapQ P (s i) (hP i)
    have hprod : ∀ l : List ι, ∀ x, (l.map s').prod (P.mkQ x) = P.mkQ ((l.map s).prod x) := by
      intro l
      induction l with
      | nil => intro x; simp
      | cons i l ihl =>
        intro x
        simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, ihl]
        rfl
    have hs' : ∀ l : List ι, l.length = L → (l.map s').prod = 0 := by
      intro l hl
      refine LinearMap.ext fun z => ?_
      obtain ⟨x, rfl⟩ := P.mkQ_surjective z
      rw [hprod, hs l hl]
      simp
    have hdim : Module.finrank k (W ⧸ P) = n := by
      have h1 := Submodule.finrank_quotient_add_finrank P
      rw [finrank_span_singleton hu] at h1
      omega
    obtain ⟨b', hb'⟩ := ih (W ⧸ P) s' hs' hdim
    choose lift hlift using fun j => P.mkQ_surjective (b' j)
    let v : Fin (n + 1) → W := Fin.snoc lift w
    have hv : LinearIndependent k v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_castSucc] at hg
      simp only [v, Fin.snoc_castSucc, Fin.snoc_last] at hg
      have h1 := congrArg P.mkQ hg
      rw [map_add, map_sum, map_smul, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero P).mpr (Submodule.mem_span_singleton_self w),
        smul_zero, add_zero, map_zero] at h1
      simp only [map_smul, hlift] at h1
      have hcs : ∀ j, g (Fin.castSucc j) = 0 :=
        (Fintype.linearIndependent_iff.mp b'.linearIndependent) _ h1
      have hlast : g (Fin.last n) = 0 := by
        simp only [hcs, zero_smul, Finset.sum_const_zero, zero_add] at hg
        exact (smul_eq_zero.mp hg).resolve_right hu
      intro j
      exact Fin.lastCases hlast hcs j
    let b := basisOfLinearIndependentOfCardEqFinrank hv (by rw [Fintype.card_fin, hn])
    have hb : ∀ j, b j = v j := fun j => by
      simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
    have hcoord : ∀ (l' : Fin n) (x : W), b.coord (Fin.castSucc l') x = b'.coord l' (P.mkQ x) := by
      intro l' x
      conv_rhs => rw [← b.sum_repr x]
      rw [map_sum, map_sum, Fin.sum_univ_castSucc]
      simp only [map_smul, hb, v, Fin.snoc_castSucc, Fin.snoc_last, hlift,
        (Submodule.Quotient.mk_eq_zero P).mpr (Submodule.mem_span_singleton_self w),
        Submodule.mkQ_apply, smul_zero, map_zero, add_zero, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine ⟨b, fun i j l hlj => ?_⟩
    induction j using Fin.lastCases with
    | last => rw [hb, show v (Fin.last n) = w from Fin.snoc_last _ _, hw i, map_zero]
    | cast j' =>
      induction l using Fin.lastCases with
      | last => exact absurd hlj (not_le.mpr (Fin.castSucc_lt_last j'))
      | cast l' =>
        rw [hcoord, hb, show v (Fin.castSucc j') = lift j' from Fin.snoc_castSucc _ _ _]
        have h1 : P.mkQ (s i (lift j')) = s' i (b' j') := by
          rw [← hlift j']
          rfl
        rw [h1]
        exact hb' i j' l' (Fin.castSucc_le_castSucc_iff.mp hlj)

end B0183
