module

public import B0206.Interpolation.Forest.Tensor
public import B0206.Interpolation.Forest.Segments

@[expose] public section

noncomputable section

namespace B0206.Interpolation

open Finset

theorem le_rpow_of_rpow_one_div_le {x c r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (h : x ^ (1 / r) ≤ c) :
    x ≤ c ^ r := by
  calc x = (x ^ (1 / r)) ^ r := by
        rw [← Real.rpow_mul hx, one_div_mul_cancel hr.ne', Real.rpow_one]
    _ ≤ c ^ r := Real.rpow_le_rpow (Real.rpow_nonneg hx _) h hr.le

section Families

variable (S : ForestShape)

def IsDisjointFamily (P : Finset (S.Node × S.Node)) : Prop :=
  (∀ I ∈ P, S.IsAncestor I.1 I.2) ∧
    (P : Set (S.Node × S.Node)).PairwiseDisjoint fun I => S.segment I.1 I.2

def familySup (φ : Finset (S.Node × S.Node) → ℝ) : ℝ :=
  ⨆ P : {P : Finset (S.Node × S.Node) // IsDisjointFamily S P}, φ P.1

variable {S}

theorem le_familySup (φ : Finset (S.Node × S.Node) → ℝ) {P : Finset (S.Node × S.Node)}
    (hP : IsDisjointFamily S P) : φ P ≤ familySup S φ :=
  le_iSup_of_finite (fun Q : {P : Finset (S.Node × S.Node) // IsDisjointFamily S P} => φ Q.1)
    ⟨P, hP⟩

theorem familySup_le {φ : Finset (S.Node × S.Node) → ℝ} {c : ℝ}
    (h : ∀ P, IsDisjointFamily S P → φ P ≤ c) (hc : 0 ≤ c) : familySup S φ ≤ c :=
  iSup_le_of_le (fun Q => h Q.1 Q.2) hc

theorem familySup_nonneg {φ : Finset (S.Node × S.Node) → ℝ} (hφ : ∀ P, 0 ≤ φ P) :
    0 ≤ familySup S φ :=
  iSup_nonneg_of_nonneg fun Q => hφ Q.1

theorem isDisjointFamily_singleton {u v : S.Node} (h : S.IsAncestor u v) :
    IsDisjointFamily S {(u, v)} := by
  refine ⟨fun I hI => ?_, ?_⟩
  · rw [mem_singleton] at hI
    rw [hI]
    exact h
  · rw [coe_singleton]
    exact Set.pairwiseDisjoint_singleton _ _

theorem isDisjointFamily_diag (M : Finset S.Node) :
    IsDisjointFamily S (M.image fun v => (v, v)) := by
  refine ⟨fun I hI => ?_, ?_⟩
  · obtain ⟨v, _, rfl⟩ := mem_image.1 hI
    exact isAncestor_refl v
  · intro I hI J hJ hIJ
    obtain ⟨v, _, rfl⟩ := mem_image.1 (mem_coe.1 hI)
    obtain ⟨w, _, rfl⟩ := mem_image.1 (mem_coe.1 hJ)
    have hvw : v ≠ w := fun h => hIJ (by rw [h])
    simp only [Function.onFun, segment_self]
    exact disjoint_singleton.2 hvw

end Families

section PathVariation

variable (T : NormedForest) (r : ℝ)

def pathVar (f : T.Family) : ℝ :=
  familySup T.toForestShape fun P => (∑ I ∈ P, ‖segDiff T I.1 I.2 f‖ ^ r) ^ (1 / r)

def tensorPathVar (n : ℕ) (F : Fin n → T.Family) : ℝ :=
  familySup T.toForestShape fun P => (∑ I ∈ P, ∑ i, ‖segDiff T I.1 I.2 (F i)‖ ^ r) ^ (1 / r)

theorem pathVar_nonneg (f : T.Family) : 0 ≤ pathVar T r f :=
  familySup_nonneg fun _ => Real.rpow_nonneg (sum_nonneg fun _ _ =>
    Real.rpow_nonneg (norm_nonneg _) _) _

theorem tensorPathVar_nonneg (n : ℕ) (F : Fin n → T.Family) : 0 ≤ tensorPathVar T r n F :=
  familySup_nonneg fun _ => Real.rpow_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    Real.rpow_nonneg (norm_nonneg _) _) _

variable {r}

theorem sum_rpow_le_pathVar (hr : 0 < r) {P : Finset (T.Node × T.Node)}
    (hP : IsDisjointFamily T.toForestShape P) (f : T.Family) :
    ∑ I ∈ P, ‖segDiff T I.1 I.2 f‖ ^ r ≤ pathVar T r f ^ r :=
  le_rpow_of_rpow_one_div_le (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) hr
    (le_familySup (fun P => (∑ I ∈ P, ‖segDiff T I.1 I.2 f‖ ^ r) ^ (1 / r)) hP)

theorem norm_le_pathVar (hr : 0 < r) (f : T.Family) (v : T.Node) : ‖f v‖ ≤ pathVar T r f := by
  obtain ⟨ρ, hρ, hρv⟩ := exists_root v
  calc ‖f v‖ = (‖segDiff T ρ v f‖ ^ r) ^ (1 / r) := by
        rw [← segDiff_root_eq T hρ f, ← Real.rpow_mul (norm_nonneg _),
          mul_one_div_cancel hr.ne', Real.rpow_one]
    _ = (∑ I ∈ {(ρ, v)}, ‖segDiff T I.1 I.2 f‖ ^ r) ^ (1 / r) := by rw [sum_singleton]
    _ ≤ pathVar T r f :=
        le_familySup (fun P => (∑ I ∈ P, ‖segDiff T I.1 I.2 f‖ ^ r) ^ (1 / r))
          (isDisjointFamily_singleton hρv)

end PathVariation

section Marking

variable (T : NormedForest)

def markedExtension (M : Finset T.Node) (f : T.Family) (v : T.Node) : T.X v :=
  if v ∈ M then f v else
    match hp : T.parent v with
    | none => 0
    | some u => T.edge v u hp (markedExtension M f u)
termination_by T.rank v
decreasing_by exact T.rank_lt v u hp

variable {T}

theorem markedExtension_of_mem {M : Finset T.Node} {f : T.Family} {v : T.Node} (hv : v ∈ M) :
    markedExtension T M f v = f v := by
  rw [markedExtension, ite_eq_left hv]

theorem markedExtension_of_root {M : Finset T.Node} {f : T.Family} {v : T.Node} (hv : v ∉ M)
    (hp : T.parent v = none) : markedExtension T M f v = 0 := by
  rw [markedExtension, ite_eq_right hv]
  split
  · rfl
  · next u h =>
    rw [hp] at h
    cases h

theorem markedExtension_of_parent {M : Finset T.Node} {f : T.Family} {v u : T.Node} (hv : v ∉ M)
    (hp : T.parent v = some u) :
    markedExtension T M f v = T.edge v u hp (markedExtension T M f u) := by
  rw [markedExtension, ite_eq_right hv]
  split
  · next h =>
    rw [hp] at h
    cases h
  · next u' h =>
    have e : u' = u := by
      rw [hp] at h
      exact (Option.some.inj h).symm
    subst e
    rfl

theorem increment_markedExtension_of_not_mem {M : Finset T.Node} {f : T.Family} {v : T.Node}
    (hv : v ∉ M) : T.increment (markedExtension T M f) v = 0 := by
  rcases hp : T.parent v with _ | u
  · rw [increment_of_root T hp, markedExtension_of_root hv hp]
  · rw [increment_of_parent T hp, markedExtension_of_parent hv hp, sub_self]

theorem norm_increment_markedExtension_le (hT : T.TransferLE 2) {M : Finset T.Node}
    {f : T.Family} {v : T.Node} (hv : v ∈ M) {δ : ℝ}
    (hδ : ∀ w, ‖f w - markedExtension T M f w‖ ≤ δ) (hδ0 : 0 ≤ δ) :
    ‖T.increment (markedExtension T M f) v‖ ≤ ‖T.increment f v‖ + 2 * δ := by
  rcases hp : T.parent v with _ | u
  · rw [increment_of_root T hp, increment_of_root T hp, markedExtension_of_mem hv]
    linarith
  · rw [increment_of_parent T hp, increment_of_parent T hp, markedExtension_of_mem hv]
    have e : f v - T.edge v u hp (markedExtension T M f u) =
        (f v - T.edge v u hp (f u)) + T.edge v u hp (f u - markedExtension T M f u) := by
      rw [map_sub]
      abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    have h1 := (T.edge v u hp).le_opNorm (f u - markedExtension T M f u)
    have h2 : ‖T.edge v u hp‖ ≤ 2 := by
      rw [← transfer_parent T hp]
      exact hT v u
    have h3 := hδ u
    have h4 := norm_nonneg (f u - markedExtension T M f u)
    nlinarith

theorem markedExtension_residual (M : Finset T.Node) (f : T.Family) (v : T.Node) (hv : v ∉ M) :
    ∃ a, T.IsAncestor a v ∧ (∀ x ∈ T.segment a v, x ∉ M) ∧
      f v - markedExtension T M f v = segDiff T a v f := by
  induction hk : T.rank v using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    have hself : ∀ x ∈ T.segment v v, x ∉ M := by
      intro x hx
      rw [segment_self, mem_singleton] at hx
      rw [hx]
      exact hv
    rcases hp : T.parent v with _ | u
    · refine ⟨v, isAncestor_refl v, hself, ?_⟩
      rw [markedExtension_of_root hv hp, sub_zero, segDiff_of_root T hp]
    · by_cases hu : u ∈ M
      · refine ⟨v, isAncestor_refl v, hself, ?_⟩
        rw [markedExtension_of_parent hv hp, markedExtension_of_mem hu, segDiff_self,
          increment_of_parent T hp]
      · obtain ⟨a, hau, hseg, heq⟩ := ih (T.rank u) (hk ▸ T.rank_lt v u hp) (v := u) hu rfl
        refine ⟨a, isAncestor_trans hau (isAncestor_of_parent hp), ?_, ?_⟩
        · intro x hx
          rcases mem_segment_of_parent hp hx with rfl | hx'
          · exact hv
          · exact hseg x hx'
        · rw [markedExtension_of_parent hv hp, segDiff_step T hp hau, increment_of_parent T hp,
            ← heq, map_sub]
          abel

end Marking

section Lemma52

variable (T : NormedForest)

theorem kFun_le_pathVar (hT : T.TransferLE 2) {r : ℝ} (hr : 1 < r) {t : ℝ} (ht : 0 < t)
    (f : T.Family) : kFun T.normA T.normB t f ≤ 4 * t ^ (1 - 1 / r) * pathVar T r f := by
  classical
  have hr0 : 0 < r := by linarith
  have hA := isNormFun_normA T
  have hB := isNormFun_normB T
  set V := pathVar T r f with hVdef
  have hV0 : 0 ≤ V := pathVar_nonneg T r f
  have hfV : ∀ v, ‖f v‖ ≤ V := norm_le_pathVar T hr0 f
  have hBV : T.normB f ≤ V := iSup_le_of_le hfV hV0
  have hexp : 0 ≤ 1 - 1 / r := by
    rw [sub_nonneg, div_le_one hr0]
    exact hr.le
  have htpow : 0 ≤ t ^ (1 - 1 / r) := Real.rpow_nonneg ht.le _
  have hKtV : kFun T.normA T.normB t f ≤ t * V :=
    (kFun_le_right hA hB ht.le f).trans (mul_le_mul_of_nonneg_left hBV ht.le)
  rcases le_or_gt t 1 with ht1 | ht1
  · have h1 : t ≤ t ^ (1 - 1 / r) := by
      calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
        _ ≤ t ^ (1 - 1 / r) :=
            Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith [one_div_pos.2 hr0])
    have h2 : t * V ≤ t ^ (1 - 1 / r) * V := mul_le_mul_of_nonneg_right h1 hV0
    nlinarith
  rcases hV0.lt_or_eq with hVpos | hV
  swap
  · rw [← hV, mul_zero] at hKtV
    rw [← hV, mul_zero]
    exact hKtV
  have et : t ^ (1 - 1 / r) = t * t ^ (-1 / r) := by
    rw [show 1 - 1 / r = 1 + -1 / r by ring, Real.rpow_add ht, Real.rpow_one]
  set δ := t ^ (-1 / r) * V with hδdef
  have hδ0 : 0 < δ := mul_pos (Real.rpow_pos_of_pos ht _) hVpos
  have htδ : t * δ = t ^ (1 - 1 / r) * V := by rw [hδdef, et, mul_assoc]
  have hδr : δ ^ r = t⁻¹ * V ^ r := by
    rw [hδdef, Real.mul_rpow (Real.rpow_nonneg ht.le _) hVpos.le, ← Real.rpow_mul ht.le,
      div_mul_cancel₀ (-1 : ℝ) hr0.ne', Real.rpow_neg_one]
  set P := univ.filter fun I : T.Node × T.Node =>
    T.IsAncestor I.1 I.2 ∧ δ < ‖segDiff T I.1 I.2 f‖ with hPdef
  have hPanc : ∀ I ∈ P, T.IsAncestor I.1 I.2 := fun I hI => (mem_filter.1 hI).2.1
  have hPcard : ∀ D ⊆ P, (D : Set (T.Node × T.Node)).PairwiseDisjoint
      (fun I => T.segment I.1 I.2) → (D.card : ℝ) < t := by
    intro D hDP hDd
    rcases D.eq_empty_or_nonempty with hDe | hDne
    · rw [hDe, card_empty, Nat.cast_zero]
      exact ht
    · have hfam : IsDisjointFamily T.toForestShape D := ⟨fun I hI => hPanc I (hDP hI), hDd⟩
      have h1 := sum_rpow_le_pathVar T hr0 hfam f
      have h2 : ∑ I ∈ D, δ ^ r < ∑ I ∈ D, ‖segDiff T I.1 I.2 f‖ ^ r :=
        sum_lt_sum_of_nonempty hDne fun I hI =>
          Real.rpow_lt_rpow hδ0.le (mem_filter.1 (hDP hI)).2.2 hr0
      rw [sum_const, nsmul_eq_mul, hδr] at h2
      have hVr : 0 < V ^ r := Real.rpow_pos_of_pos hVpos r
      have h3 : (D.card : ℝ) * (t⁻¹ * V ^ r) < V ^ r := lt_of_lt_of_le h2 h1
      by_contra hcon
      rw [not_lt] at hcon
      have h4 : t * (t⁻¹ * V ^ r) ≤ D.card * (t⁻¹ * V ^ r) :=
        mul_le_mul_of_nonneg_right hcon (mul_nonneg (inv_pos.2 ht).le hVr.le)
      rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at h4
      linarith
  obtain ⟨M, hMcard, hMhit⟩ := greedy_marking T.toForestShape P t hPanc hPcard
  set g := markedExtension T M f with hgdef
  have hres : ∀ v, ‖f v - g v‖ ≤ δ := by
    intro v
    by_cases hv : v ∈ M
    · rw [hgdef, markedExtension_of_mem hv, sub_self, norm_zero]
      exact hδ0.le
    · obtain ⟨a, hav, hseg, heq⟩ := markedExtension_residual M f v hv
      rw [hgdef, heq]
      by_contra hlt
      rw [not_le] at hlt
      have hmem : (a, v) ∈ P := mem_filter.2 ⟨mem_univ _, hav, hlt⟩
      obtain ⟨w, hwM, hwseg⟩ := hMhit _ hmem
      exact hseg w hwseg hwM
  have hBres : T.normB (f - g) ≤ δ := iSup_le_of_le (fun v => hres v) hδ0.le
  have hAg : T.normA g ≤ ∑ v ∈ M, (‖T.increment f v‖ + 2 * δ) := by
    unfold NormedForest.normA
    calc ∑ v, ‖T.increment g v‖ = ∑ v ∈ M, ‖T.increment g v‖ := by
          symm
          refine sum_subset (subset_univ M) fun v _ hv => ?_
          rw [hgdef, increment_markedExtension_of_not_mem hv, norm_zero]
      _ ≤ ∑ v ∈ M, (‖T.increment f v‖ + 2 * δ) :=
          sum_le_sum fun v hv => norm_increment_markedExtension_le hT hv hres hδ0.le
  have hdiag : ∑ v ∈ M, ‖T.increment f v‖ ≤ t ^ (1 - 1 / r) * V := by
    have hfam := isDisjointFamily_diag (S := T.toForestShape) M
    have h1 := sum_rpow_le_pathVar T hr0 hfam f
    rw [sum_image fun x _ y _ h => (Prod.mk.inj h).1] at h1
    simp only [segDiff_self] at h1
    have h2 := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg M hr.le
      (fun v _ => norm_nonneg (T.increment f v))
    set X := ∑ v ∈ M, ‖T.increment f v‖
    have hX0 : 0 ≤ X := sum_nonneg fun v _ => norm_nonneg _
    have hc0 : (0 : ℝ) ≤ (M.card : ℝ) := Nat.cast_nonneg _
    calc X = (X ^ r) ^ (1 / r) := by
          rw [← Real.rpow_mul hX0, mul_one_div_cancel hr0.ne', Real.rpow_one]
      _ ≤ ((M.card : ℝ) ^ (r - 1) * V ^ r) ^ (1 / r) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hX0 _)
            (h2.trans (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hc0 _))) (by positivity)
      _ = (M.card : ℝ) ^ (1 - 1 / r) * V := by
          rw [Real.mul_rpow (Real.rpow_nonneg hc0 _) (Real.rpow_nonneg hVpos.le _),
            ← Real.rpow_mul hc0, ← Real.rpow_mul hVpos.le, mul_one_div_cancel hr0.ne',
            Real.rpow_one, show (r - 1) * (1 / r) = 1 - 1 / r by field_simp]
      _ ≤ t ^ (1 - 1 / r) * V :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hc0 hMcard.le hexp) hV0
  have hcardM : (M.card : ℝ) * δ ≤ t ^ (1 - 1 / r) * V := by
    rw [← htδ]
    exact mul_le_mul_of_nonneg_right hMcard.le hδ0.le
  have hK := kFun_le hA hB ht.le f g
  have e1 : T.normA g ≤ t ^ (1 - 1 / r) * V + 2 * (t ^ (1 - 1 / r) * V) := by
    calc T.normA g ≤ ∑ v ∈ M, (‖T.increment f v‖ + 2 * δ) := hAg
      _ = ∑ v ∈ M, ‖T.increment f v‖ + 2 * ((M.card : ℝ) * δ) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul]
          ring
      _ ≤ _ := by linarith [hdiag, hcardM]
  have e2 : t * T.normB (f - g) ≤ t ^ (1 - 1 / r) * V := by
    rw [← htδ]
    exact mul_le_mul_of_nonneg_left hBres ht.le
  linarith

theorem tensor_kFun_le (hT : T.TransferLE 2) {r : ℝ} (hr : 1 < r) (n : ℕ)
    (F : Fin n → T.Family) {t : ℝ} (ht : 0 < t) :
    kFun (T.tensorA r n) (T.tensorB r n) t F ≤ 4 * t ^ (1 - 1 / r) * tensorPathVar T r n F := by
  have hr0 : 0 < r := by linarith
  have : Fact (1 ≤ ENNReal.ofReal r) := ⟨one_le_ofReal hr.le⟩
  have hT' := tensor_transferLE T r n hr.le hT
  have h1 := kFun_le_pathVar (tensorForest T r n) hT' hr ht (tensorFamily T r n F)
  have h2 : pathVar (tensorForest T r n) r (tensorFamily T r n F) = tensorPathVar T r n F := by
    unfold pathVar tensorPathVar
    show familySup T.toForestShape _ = familySup T.toForestShape _
    congr 1
    funext P
    congr 1
    refine sum_congr rfl fun I _ => ?_
    rw [tensor_segDiff, norm_piLp_eq hr.le]
    dsimp only
    have hx : 0 ≤ ∑ i, ‖segDiff T I.1 I.2 (F i)‖ ^ r :=
      sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _
    rw [← Real.rpow_mul hx, one_div_mul_cancel hr0.ne', Real.rpow_one]
  have hN := (forest_couple_norms T).2.2 r hr.le n
  have h3 : kFun (T.tensorA r n) (T.tensorB r n) t F ≤
      kFun (tensorForest T r n).normA (tensorForest T r n).normB t (tensorFamily T r n F) := by
    refine le_kFun fun g' => ?_
    let g : Fin n → T.Family := fun i v => WithLp.ofLp (g' v) i
    calc kFun (T.tensorA r n) (T.tensorB r n) t F
        ≤ T.tensorA r n g + t * T.tensorB r n (F - g) := kFun_le hN.1 hN.2 ht.le F g
      _ = (tensorForest T r n).normA g' +
          t * (tensorForest T r n).normB (tensorFamily T r n F - g') := by
          rw [tensorA_eq T r n hr.le, tensorB_eq T r n hr.le]
          rfl
  rw [h2] at h1
  exact h3.trans h1

theorem family_le_wNorm (hT : T.TransferLE 2) {r : ℝ} (hr : 1 < r)
    {P : Finset (T.Node × T.Node)} (hP : IsDisjointFamily T.toForestShape P) (f : T.Family) :
    (∑ I ∈ P, ‖segDiff T I.1 I.2 f‖ ^ r) ^ (1 / r) ≤ 4 * T.wNorm r f := by
  have hr0 : 0 < r := by linarith
  have hA := isNormFun_normA T
  have hB := isNormFun_normB T
  let R : T.Family → ∀ I : P, T.X I.1.2 := fun f I => segDiff T I.1.1 I.1.2 f
  set A₁ : (∀ I : P, T.X I.1.2) → ℝ := fun y => ∑ I, ((1 : ℕ) : ℝ) * ‖y I‖
  set B₁ : (∀ I : P, T.X I.1.2) → ℝ := fun y => ⨆ I, ‖y I‖
  have hA₁ : IsNormFun A₁ := isNormFun_weightedSum (fun _ => 1) fun _ => le_rfl
  have hB₁ : IsNormFun B₁ := isNormFun_supNorm
  have h45 := weighted_norm_le_kNorm (Y := fun I : P => T.X I.1.2) (fun _ => 1)
    (fun _ => le_rfl) hr (R f)
  have hlhs : (∑ I : P, ((1 : ℕ) : ℝ) * ‖R f I‖ ^ r) ^ (1 / r) =
      (∑ I ∈ P, ‖segDiff T I.1 I.2 f‖ ^ r) ^ (1 / r) := by
    simp only [Nat.cast_one, one_mul, R]
    rw [show (∑ I : P, ‖segDiff T I.1.1 I.1.2 f‖ ^ r) = ∑ I ∈ P, ‖segDiff T I.1 I.2 f‖ ^ r from
      sum_coe_sort P fun I => ‖segDiff T I.1 I.2 f‖ ^ r]
  rw [hlhs] at h45
  have hK : ∀ τ : ℝ, 0 < τ → kFun A₁ B₁ τ (R f) ≤ 2 * kFun T.normA T.normB (2 * τ) f := by
    intro τ hτ
    have key : kFun A₁ B₁ τ (R f) / 2 ≤ kFun T.normA T.normB (2 * τ) f := by
      refine le_kFun fun g => ?_
      have hAR : A₁ (R g) ≤ 2 * T.normA g := by
        simp only [A₁, Nat.cast_one, one_mul, R]
        rw [show (∑ I : P, ‖segDiff T I.1.1 I.1.2 g‖) = ∑ I ∈ P, ‖segDiff T I.1 I.2 g‖ from
          sum_coe_sort P fun I => ‖segDiff T I.1 I.2 g‖]
        calc ∑ I ∈ P, ‖segDiff T I.1 I.2 g‖
            ≤ ∑ I ∈ P, 2 * ∑ x ∈ T.segment I.1 I.2, ‖T.increment g x‖ :=
              sum_le_sum fun I hI => norm_segDiff_le_sum T hT (hP.1 I hI) g
          _ = 2 * ∑ x ∈ P.biUnion (fun I => T.segment I.1 I.2), ‖T.increment g x‖ := by
              rw [← mul_sum, sum_biUnion hP.2]
          _ ≤ 2 * T.normA g := by
              refine mul_le_mul_of_nonneg_left ?_ zero_le_two
              exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => norm_nonneg _
      have hBR : B₁ (R f - R g) ≤ 3 * T.normB (f - g) := by
        refine iSup_le_of_le (fun I => ?_) (mul_nonneg (by norm_num) (hB.nonneg _))
        simp only [R, Pi.sub_apply]
        rw [← segDiff_sub]
        exact norm_segDiff_le_normB T hT _ _ _
      have h1 := kFun_le hA₁ hB₁ hτ.le (R f) (R g)
      have h2 := hB.nonneg (f - g)
      have h3 : τ * B₁ (R f - R g) ≤ τ * (3 * T.normB (f - g)) :=
        mul_le_mul_of_nonneg_left hBR hτ.le
      have h4 : 0 ≤ τ * T.normB (f - g) := mul_nonneg hτ.le h2
      linarith
    linarith
  have hsum := kTerm_summable hA hB hr f
  have hsum₁ := kTerm_summable hA₁ hB₁ hr (R f)
  set c₀ : ℝ := 2 * (2 : ℝ) ^ (1 - 1 / r)
  have hc₀ : 0 ≤ c₀ := mul_nonneg zero_le_two (two_rpow_nonneg _)
  have hterm : ∀ j : ℤ, kTerm A₁ B₁ r j (R f) ≤ c₀ * kTerm T.normA T.normB r (j + 1) f := by
    intro j
    have h1 := hK _ (two_rpow_pos (j : ℝ))
    have e : 2 * (2 : ℝ) ^ (j : ℝ) = (2 : ℝ) ^ (((j + 1 : ℤ)) : ℝ) := by
      rw [Int.cast_add, Int.cast_one, Real.rpow_add two_pos, Real.rpow_one, mul_comm]
    rw [e] at h1
    have e2 : (2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / r)) =
        (2 : ℝ) ^ (1 - 1 / r) * (2 : ℝ) ^ (-((j + 1 : ℤ) : ℝ) * (1 - 1 / r)) := by
      rw [← Real.rpow_add two_pos]
      congr 1
      push_cast
      ring
    simp only [kTerm, c₀]
    rw [e2]
    calc (2 : ℝ) ^ (1 - 1 / r) * (2 : ℝ) ^ (-((j + 1 : ℤ) : ℝ) * (1 - 1 / r)) *
          kFun A₁ B₁ ((2 : ℝ) ^ (j : ℝ)) (R f)
        ≤ (2 : ℝ) ^ (1 - 1 / r) * (2 : ℝ) ^ (-((j + 1 : ℤ) : ℝ) * (1 - 1 / r)) *
          (2 * kFun T.normA T.normB ((2 : ℝ) ^ (((j + 1 : ℤ)) : ℝ)) f) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (two_rpow_nonneg _) (two_rpow_nonneg _))
      _ = 2 * (2 : ℝ) ^ (1 - 1 / r) * ((2 : ℝ) ^ (-((j + 1 : ℤ) : ℝ) * (1 - 1 / r)) *
          kFun T.normA T.normB ((2 : ℝ) ^ (((j + 1 : ℤ)) : ℝ)) f) := by ring
  have hshift : Summable fun j : ℤ => (c₀ * kTerm T.normA T.normB r (j + 1) f) ^ r := by
    have h := ((Equiv.addRight (1 : ℤ)).summable_iff.2 hsum).mul_left (c₀ ^ r)
    refine h.congr fun j => ?_
    simp only [Equiv.coe_addRight, Function.comp]
    rw [Real.mul_rpow hc₀ (kTerm_nonneg hA hB r _ f)]
  have hkN : kNorm A₁ B₁ r (R f) ≤ c₀ * T.wNorm r f := by
    rw [kNorm_eq]
    calc (∑' j : ℤ, kTerm A₁ B₁ r j (R f) ^ r) ^ (1 / r)
        ≤ (∑' j : ℤ, (c₀ * kTerm T.normA T.normB r (j + 1) f) ^ r) ^ (1 / r) := by
          refine Real.rpow_le_rpow (tsum_nonneg fun j => Real.rpow_nonneg
            (kTerm_nonneg hA₁ hB₁ r j _) _) ?_ (by positivity)
          exact hsum₁.tsum_le_tsum (fun j => Real.rpow_le_rpow (kTerm_nonneg hA₁ hB₁ r j _)
            (hterm j) hr0.le) hshift
      _ = c₀ * T.wNorm r f := by
          have hsh : ∑' j : ℤ, kTerm T.normA T.normB r (j + 1) f ^ r =
              ∑' j : ℤ, kTerm T.normA T.normB r j f ^ r :=
            (Equiv.addRight (1 : ℤ)).tsum_eq (fun j => kTerm T.normA T.normB r j f ^ r)
          simp_rw [Real.mul_rpow hc₀ (kTerm_nonneg hA hB r _ f)]
          rw [tsum_mul_left, hsh, Real.mul_rpow (Real.rpow_nonneg hc₀ _)
            (tsum_nonneg fun j => Real.rpow_nonneg (kTerm_nonneg hA hB r j f) _),
            ← Real.rpow_mul hc₀, mul_one_div_cancel hr0.ne', Real.rpow_one]
          rfl
  have h2r : (2 : ℝ) ^ (1 / r) * c₀ = 4 := by
    simp only [c₀]
    rw [mul_left_comm, ← Real.rpow_add two_pos, show 1 / r + (1 - 1 / r) = 1 by ring,
      Real.rpow_one]
    norm_num
  calc (∑ I ∈ P, ‖segDiff T I.1 I.2 f‖ ^ r) ^ (1 / r)
      ≤ 2 ^ (1 / r) * kNorm A₁ B₁ r (R f) := h45
    _ ≤ 2 ^ (1 / r) * (c₀ * T.wNorm r f) :=
        mul_le_mul_of_nonneg_left hkN (two_rpow_nonneg _)
    _ = 4 * T.wNorm r f := by rw [← mul_assoc, h2r]

theorem path_variation_bounds (hT : T.TransferLE 2) {r : ℝ} (hr : 1 < r) :
    ∃ V : ∀ n : ℕ, (Fin n → T.Family) → ℝ, (∀ n F, 0 ≤ V n F) ∧
      (∀ f : T.Family, V 1 (fun _ => f) ≤ 4 * T.wNorm r f) ∧
      (∀ n (F : Fin n → T.Family) (t : ℝ), 0 < t →
        kFun (T.tensorA r n) (T.tensorB r n) t F ≤ 4 * t ^ (1 - 1 / r) * V n F) ∧
      ∀ n (F : Fin n → T.Family), V n F ≤ (∑ i, V 1 (fun _ => F i) ^ r) ^ (1 / r) := by
  have hr0 : 0 < r := by linarith
  refine ⟨tensorPathVar T r, tensorPathVar_nonneg T r, fun f => ?_,
    fun n F t ht => tensor_kFun_le T hT hr n F ht, fun n F => ?_⟩
  · refine familySup_le (fun P hP => ?_)
      (mul_nonneg (by norm_num)
        ((isNormFun_kNorm (isNormFun_normA T) (isNormFun_normB T) hr).nonneg f))
    simp only [Fin.sum_univ_one]
    exact family_le_wNorm T hT hr hP f
  · refine familySup_le (fun P hP => ?_) (Real.rpow_nonneg (sum_nonneg fun i _ =>
      Real.rpow_nonneg (tensorPathVar_nonneg T r 1 _) _) _)
    refine Real.rpow_le_rpow (sum_nonneg fun I _ => sum_nonneg fun i _ =>
      Real.rpow_nonneg (norm_nonneg _) _) ?_ (by positivity)
    rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    have h : (∑ I ∈ P, ∑ j : Fin 1, ‖segDiff T I.1 I.2 ((fun _ => F i) j)‖ ^ r) ^ (1 / r) ≤
        tensorPathVar T r 1 (fun _ => F i) :=
      le_familySup (fun P => (∑ I ∈ P, ∑ j : Fin 1,
        ‖segDiff T I.1 I.2 ((fun _ => F i) j)‖ ^ r) ^ (1 / r)) hP
    simp only [Fin.sum_univ_one] at h
    exact le_rpow_of_rpow_one_div_le (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
      hr0 h

end Lemma52

end B0206.Interpolation
