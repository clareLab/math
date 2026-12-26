module

public import B0139.Minors.Permutation
public import B0139.Minors.Quotient
public import B0139.Statements.Main
public import B0034.Main
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.List.Infix

@[expose] public section

namespace B0139

open Finset Matrix Pointwise

universe u v

section Rank

variable {n : ℕ} {k : Type*} [Field k]

theorem rank_sub_comm (A B : Matrix (Fin n) (Fin n) k) : (A - B).rank = (B - A).rank := by
  rw [← neg_sub, B0034.rank_neg]

theorem rank_sub_le_add (A B C : Matrix (Fin n) (Fin n) k) :
    ((A - C).rank : ℝ) ≤ (A - B).rank + (B - C).rank := by
  have h := B0034.rank_add_le (A - B) (B - C)
  rw [sub_add_sub_cancel] at h
  exact_mod_cast h

theorem rank_mul_sub_mul_le (A A' B B' : Matrix (Fin n) (Fin n) k) :
    ((A * B - A' * B').rank : ℝ) ≤ (A - A').rank + (B - B').rank := by
  have h : A * B - A' * B' = (A - A') * B + A' * (B - B') := by
    rw [Matrix.sub_mul, Matrix.mul_sub]
    abel
  have h1 := B0034.rank_add_le ((A - A') * B) (A' * (B - B'))
  rw [← h] at h1
  have h2 := Matrix.rank_mul_le_left (A - A') B
  have h3 := Matrix.rank_mul_le_right A' (B - B')
  exact_mod_cast h1.trans (Nat.add_le_add h2 h3)

theorem rank_list_prod_sub_le {G : Type*} (f g : G → Matrix (Fin n) (Fin n) k) (β : ℝ)
    (l : List G) (h : ∀ x ∈ l, ((f x - g x).rank : ℝ) ≤ β) :
    (((l.map f).prod - (l.map g).prod).rank : ℝ) ≤ l.length * β := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, List.length_cons]
    have h1 := rank_mul_sub_mul_le (f a) (g a) (l.map f).prod (l.map g).prod
    have h2 := h a (List.mem_cons.mpr (Or.inl rfl))
    have h3 := ih (fun x hx => h x (List.mem_cons.mpr (Or.inr hx)))
    push_cast
    linarith

theorem rank_apply_list_prod_sub_le {G : Type*} [Monoid G] (θ : G → Matrix (Fin n) (Fin n) k)
    (h1 : θ 1 = 1) (F : Set G) (β : ℝ)
    (hdef : ∀ g ∈ F, ∀ h ∈ F, ((θ (g * h) - θ g * θ h).rank : ℝ) ≤ β)
    (l : List G) (hl : ∀ x ∈ l, x ∈ F) (hsuf : ∀ t ∈ l.tails, t.prod ∈ F) :
    ((θ l.prod - (l.map θ).prod).rank : ℝ) ≤ l.length * β := by
  induction l with
  | nil => simp [h1]
  | cons a l ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons, List.length_cons]
    have hp : l.prod ∈ F := hsuf l ((List.mem_tails l (a :: l)).mpr (List.suffix_cons a l))
    have e1 := hdef a (hl a (List.mem_cons.mpr (Or.inl rfl))) l.prod hp
    have e2 := ih (fun x hx => hl x (List.mem_cons.mpr (Or.inr hx)))
      (fun t ht => hsuf t ((List.mem_tails t (a :: l)).mpr
        (((List.mem_tails t l).mp ht).trans (List.suffix_cons a l))))
    have e3 := rank_mul_sub_mul_le (θ a) (θ a) (θ l.prod) (l.map θ).prod
    rw [sub_self, Matrix.rank_zero, Nat.cast_zero, zero_add] at e3
    have e4 := rank_sub_le_add (θ (a * l.prod)) (θ a * θ l.prod) (θ a * (l.map θ).prod)
    push_cast
    linarith

end Rank

def NonSoficRankModelsManyMinors : Prop :=
  ∀ (G : Type u) [Group G] (S : Set G), S.Finite → Subgroup.closure S = ⊤ →
    ¬ B0062.Statements.IsSofic G → Statements.RankModelsNeedManyMinors.{u, v} G S

theorem nonSoficRankModelsManyMinors : NonSoficRankModelsManyMinors.{u, v} := by
  intro G _ S hS hgen hns
  unfold Statements.RankModelsNeedManyMinors
  intro c hc
  classical
  by_contra hcon
  have key : ∀ (F : Finset G) (η : ℝ), 0 < η → ∃ (k : Type v) (_ : Field k) (n : ℕ)
      (θ : G → GL (Fin n) k), 0 < n ∧ θ 1 = 1 ∧
      (∀ g ∈ F, ∀ h ∈ F, (((θ (g * h) : Matrix (Fin n) (Fin n) k) -
        (θ g : Matrix (Fin n) (Fin n) k) * (θ h : Matrix (Fin n) (Fin n) k)).rank : ℝ) ≤
          η * n) ∧
      (∀ g ∈ F, g ≠ 1 → c g * n ≤ (((θ g : Matrix (Fin n) (Fin n) k) - 1).rank : ℝ)) ∧
      ∀ s ∈ S, Real.logb 2 (B0034.Statements.minorCount (θ s : Matrix (Fin n) (Fin n) k)) <
        (1 + η) * n := by
    intro F η hη
    by_contra h
    apply hcon
    refine ⟨F, η, hη, fun k _ n θ hn h1 hdef hsep => ?_⟩
    by_contra h'
    push Not at h'
    exact h ⟨k, inferInstance, n, θ, hn, h1, hdef, hsep, h'⟩
  apply hns
  intro E0 ε hε
  have hword : ∀ g : G, ∃ l : List G, (∀ x ∈ l, x ∈ S ∨ x⁻¹ ∈ S) ∧ l.prod = g := by
    intro g
    have hg : g ∈ Submonoid.closure (S ∪ S⁻¹) := by
      rw [← Subgroup.closure_toSubmonoid, Subgroup.mem_toSubmonoid, hgen]
      exact Subgroup.mem_top g
    obtain ⟨l, hl, hp⟩ := Submonoid.exists_list_of_mem_closure hg
    exact ⟨l, fun x hx => ((Set.mem_union _ _ _).mp (hl x hx)).imp id Set.mem_inv.mp, hp⟩
  choose wd hwd using hword
  set w : G → List G := fun g => if g = 1 then [] else wd g with hw
  have hwprod : ∀ g, (w g).prod = g := by
    intro g
    by_cases h : g = 1
    · subst h
      simp [hw]
    · rw [hw]
      simp only [ite_eq_right h]
      exact (hwd g).2
  have hwlet : ∀ g, ∀ x ∈ w g, x ∈ S ∨ x⁻¹ ∈ S := by
    intro g x hx
    by_cases h : g = 1
    · simp [hw, h] at hx
    · rw [hw] at hx
      simp only [ite_eq_right h] at hx
      exact (hwd g).1 x hx
  have hw1 : w 1 = [] := by simp [hw]
  set Sf := hS.toFinset
  set A : Finset G := Sf ∪ Sf.image (·⁻¹)
  have hA : ∀ x, x ∈ S ∨ x⁻¹ ∈ S → x ∈ A := by
    intro x hx
    rcases hx with hx | hx
    · exact mem_union_left _ (hS.mem_toFinset.mpr hx)
    · exact mem_union_right _ (mem_image.mpr ⟨x⁻¹, hS.mem_toFinset.mpr hx, inv_inv x⟩)
  set T : Finset G := insert 1 (E0 ∪ (E0 ×ˢ E0).image fun p => p.1 * p.2)
  set F : Finset G := T ∪ A ∪ T.biUnion fun g => ((w g).tails.map List.prod).toFinset
  have hTF : ∀ g ∈ T, g ∈ F := fun g hg => mem_union_left _ (mem_union_left _ hg)
  have hAF : ∀ g ∈ A, g ∈ F := fun g hg => mem_union_left _ (mem_union_right _ hg)
  have hsufF : ∀ g ∈ T, ∀ t ∈ (w g).tails, t.prod ∈ F := fun g hg t ht =>
    mem_union_right _ (mem_biUnion.mpr
      ⟨g, hg, List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, ht, rfl⟩)⟩)
  have hE0T : ∀ g ∈ E0, g ∈ T := fun g hg => mem_insert_of_mem (mem_union_left _ hg)
  have hE0T2 : ∀ g ∈ E0, ∀ h ∈ E0, g * h ∈ T := fun g hg h hh =>
    mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨(g, h), mem_product.mpr ⟨hg, hh⟩, rfl⟩))
  set ℓ : ℕ := T.sup fun g => (w g).length
  have hℓ : ∀ g ∈ T, (w g).length ≤ ℓ := fun g hg => le_sup (f := fun g => (w g).length) hg
  set C : Finset ℝ := insert 1 ((E0.filter (· ≠ 1)).image c)
  have hCne : C.Nonempty := insert_nonempty _ _
  set c0 := C.min' hCne
  have hc0pos : 0 < c0 := by
    have hmem : c0 ∈ C := min'_mem C hCne
    rcases mem_insert.mp hmem with h | h
    · rw [h]
      exact one_pos
    · obtain ⟨g, hg, hgc⟩ := mem_image.mp h
      rw [← hgc]
      exact hc g (mem_filter.mp hg).2
  have hc0le : c0 ≤ 1 := min'_le C 1 (mem_insert_self _ _)
  have hc0c : ∀ g ∈ E0, g ≠ 1 → c0 ≤ c g := fun g hg hg1 =>
    min'_le _ _ (mem_insert_of_mem (mem_image_of_mem c (mem_filter.mpr ⟨hg, hg1⟩)))
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hε (by linarith : 1 - c0 / 2 < 1)
  set η : ℝ := min (c0 / (3124 * (ℓ + 1))) (ε / (2 * (r + 1) * (1 + 4686 * ℓ)))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηc : 1562 * ℓ * η ≤ c0 / 2 := by
    have h1 : η ≤ c0 / (3124 * (ℓ + 1)) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hηε : 2 * r * ((1 + 4686 * ℓ) * η) ≤ ε := by
    have h1 : η ≤ ε / (2 * (r + 1) * (1 + 4686 * ℓ)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : (0 : ℝ) ≤ ℓ * η := mul_nonneg (Nat.cast_nonneg ℓ) hη.le
    nlinarith
  obtain ⟨k, _, n, θ, hn, h1, hdef, hsepθ, hlog⟩ := key F η hη
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (MonomialMatrix n k) := ⟨1⟩
  set M : G → Matrix (Fin n) (Fin n) k := fun g => (θ g : Matrix (Fin n) (Fin n) k) with hM
  have hM1 : M 1 = 1 := by
    show (θ 1 : Matrix (Fin n) (Fin n) k) = 1
    rw [h1, Units.val_one]
  have hdefM : ∀ g ∈ (F : Set G), ∀ h ∈ (F : Set G),
      ((M (g * h) - M g * M h).rank : ℝ) ≤ η * n := fun g hg h hh => hdef g hg h hh
  have hηn : 0 ≤ η * n := by positivity
  have hmonS : ∀ s ∈ S, ∃ d : MonomialMatrix n k,
      ((M s - d.toMatrix).rank : ℝ) ≤ 1560 * (η * n) := by
    intro s hs
    obtain ⟨-, ⟨P, hP, hrk⟩, -⟩ := B0034.few_minors_near_monomial.{v} k n (M s)
    obtain ⟨d, rfl⟩ := MonomialMatrix.exists_eq_toMatrix hP
    refine ⟨d, ?_⟩
    have hr : (M s).rank = n := by
      rw [Matrix.rank_of_isUnit _ (Units.isUnit (θ s)), Fintype.card_fin]
    rw [hr] at hrk
    have := hlog s hs
    change Real.logb 2 (B0034.Statements.minorCount (M s)) < (1 + η) * n at this
    linarith
  choose! dS hdS using hmonS
  set dl : G → MonomialMatrix n k := fun a => if a ∈ S then dS a else (dS a⁻¹)⁻¹ with hdl
  have hdl_rank : ∀ a, (a ∈ S ∨ a⁻¹ ∈ S) →
      ((M a - (dl a).toMatrix).rank : ℝ) ≤ 1561 * (η * n) := by
    intro a ha
    by_cases has : a ∈ S
    · have hda : dl a = dS a := by
        rw [hdl]
        simp only [ite_eq_left has]
      rw [hda]
      have := hdS a has
      linarith
    · have hs : a⁻¹ ∈ S := ha.resolve_left has
      have hda : dl a = (dS a⁻¹)⁻¹ := by
        rw [hdl]
        simp only [ite_eq_right has]
      rw [hda]
      have hinv : (dS a⁻¹)⁻¹.toMatrix * (dS a⁻¹).toMatrix = 1 := by
        have h0 : (dS a⁻¹)⁻¹ * dS a⁻¹ = 1 := inv_mul_cancel _
        rw [← MonomialMatrix.toMatrix_mul, h0, MonomialMatrix.toMatrix_one]
      have e1 : M a - (dS a⁻¹)⁻¹.toMatrix = (dS a⁻¹)⁻¹.toMatrix *
          (((dS a⁻¹).toMatrix - M a⁻¹) * M a + (M a⁻¹ * M a - M (a⁻¹ * a))) := by
        rw [inv_mul_cancel, hM1]
        have h2 : ((dS a⁻¹).toMatrix - M a⁻¹) * M a + (M a⁻¹ * M a - 1) =
            (dS a⁻¹).toMatrix * M a - 1 := by
          rw [Matrix.sub_mul]
          abel
        rw [h2, Matrix.mul_sub, ← Matrix.mul_assoc, hinv, Matrix.one_mul, Matrix.mul_one]
      rw [e1]
      have r1 := Matrix.rank_mul_le_right (dS a⁻¹)⁻¹.toMatrix
        (((dS a⁻¹).toMatrix - M a⁻¹) * M a + (M a⁻¹ * M a - M (a⁻¹ * a)))
      have r2 := B0034.rank_add_le (((dS a⁻¹).toMatrix - M a⁻¹) * M a)
        (M a⁻¹ * M a - M (a⁻¹ * a))
      have r3 := Matrix.rank_mul_le_left ((dS a⁻¹).toMatrix - M a⁻¹) (M a)
      have r4 := rank_sub_comm ((dS a⁻¹).toMatrix) (M a⁻¹)
      have r5 := rank_sub_comm (M a⁻¹ * M a) (M (a⁻¹ * a))
      have r6 := hdS a⁻¹ hs
      have r7 := hdefM a⁻¹ (hAF _ (hA _ (Or.inl hs))) a (hAF a (hA a ha))
      have r8 : (((dS a⁻¹)⁻¹.toMatrix * (((dS a⁻¹).toMatrix - M a⁻¹) * M a +
          (M a⁻¹ * M a - M (a⁻¹ * a)))).rank : ℝ) ≤
          (((dS a⁻¹).toMatrix - M a⁻¹).rank : ℝ) + ((M a⁻¹ * M a - M (a⁻¹ * a)).rank : ℝ) := by
        exact_mod_cast r1.trans (r2.trans (Nat.add_le_add_right r3 _))
      rw [r4, r5] at r8
      linarith
  set σd : G → MonomialMatrix n k := fun g => ((w g).map dl).prod with hσd
  have hσmat : ∀ g, (σd g).toMatrix = ((w g).map fun a => (dl a).toMatrix).prod := by
    intro g
    show MonomialMatrix.toMatrixHom ((w g).map dl).prod = _
    rw [map_list_prod, List.map_map]
    rfl
  have hσθ : ∀ g ∈ T, ((M g - (σd g).toMatrix).rank : ℝ) ≤ 1562 * ℓ * (η * n) := by
    intro g hg
    have e1 := rank_apply_list_prod_sub_le M hM1 (F : Set G) (η * n) hdefM (w g)
      (fun x hx => hAF x (hA x (hwlet g x hx))) (hsufF g hg)
    rw [hwprod] at e1
    have e2 := rank_list_prod_sub_le M (fun a => (dl a).toMatrix) (1561 * (η * n)) (w g)
      (fun x hx => hdl_rank x (hwlet g x hx))
    rw [← hσmat] at e2
    have e3 := rank_sub_le_add (M g) ((w g).map M).prod (σd g).toMatrix
    have hlen : ((w g).length : ℝ) ≤ ℓ := by exact_mod_cast hℓ g hg
    have e4 := mul_le_mul_of_nonneg_right hlen hηn
    linarith
  have hσdef : ∀ g ∈ E0, ∀ h ∈ E0, (((σd (g * h)).toMatrix - (σd g * σd h).toMatrix).rank : ℝ) ≤
      (1 + 4686 * ℓ) * η * n := by
    intro g hg h hh
    rw [MonomialMatrix.toMatrix_mul]
    have e1 := hσθ _ (hE0T2 g hg h hh)
    rw [rank_sub_comm] at e1
    have e2 := hdefM g (hTF g (hE0T g hg)) h (hTF h (hE0T h hh))
    have e3 := rank_mul_sub_mul_le (M g) (σd g).toMatrix (M h) (σd h).toMatrix
    have e4 := hσθ g (hE0T g hg)
    have e5 := hσθ h (hE0T h hh)
    have e6 := rank_sub_le_add (σd (g * h)).toMatrix (M (g * h))
      ((σd g).toMatrix * (σd h).toMatrix)
    have e7 := rank_sub_le_add (M (g * h)) (M g * M h) ((σd g).toMatrix * (σd h).toMatrix)
    linarith
  have hσsep : ∀ g ∈ E0, g ≠ 1 → c0 / 2 * n ≤ (((σd g).toMatrix - 1).rank : ℝ) := by
    intro g hg hg1
    have e1 := hsepθ g (hTF g (hE0T g hg)) hg1
    have e2 := rank_sub_le_add (M g) (σd g).toMatrix 1
    have e3 := hσθ g (hE0T g hg)
    have e4 := mul_le_mul_of_nonneg_right (hc0c g hg hg1) (Nat.cast_nonneg n)
    have e5 := mul_le_mul_of_nonneg_right hηc (Nat.cast_nonneg n)
    change c g * n ≤ ((M g - 1).rank : ℝ) at e1
    linarith
  set W : Finset kˣ := (Sf ×ˢ (univ : Finset (Fin n))).image fun p => (dS p.1).weight p.2
  set Λ := Subgroup.closure (W : Set kˣ)
  have hSΛ : ∀ s ∈ S, dS s ∈ MonomialMatrix.weightSubgroup Λ := fun s hs j =>
    Subgroup.subset_closure (mem_coe.mpr (mem_image.mpr
      ⟨(s, j), mem_product.mpr ⟨hS.mem_toFinset.mpr hs, mem_univ j⟩, rfl⟩))
  have hdlΛ : ∀ a, (a ∈ S ∨ a⁻¹ ∈ S) → dl a ∈ MonomialMatrix.weightSubgroup Λ := by
    intro a ha
    by_cases has : a ∈ S
    · have hda : dl a = dS a := by
        rw [hdl]
        simp only [ite_eq_left has]
      rw [hda]
      exact hSΛ a has
    · have hda : dl a = (dS a⁻¹)⁻¹ := by
        rw [hdl]
        simp only [ite_eq_right has]
      rw [hda]
      exact Subgroup.inv_mem _ (hSΛ _ (ha.resolve_left has))
  have hσΛ : ∀ g, σd g ∈ MonomialMatrix.weightSubgroup Λ := fun g =>
    list_prod_mem (fun x hx => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      exact hdlΛ a (hwlet g a ha))
  set Esep : Finset kˣ := ((E0 ×ˢ (univ : Finset (Fin n))).filter fun p =>
      (σd p.1).perm p.2 = p.2 ∧ (σd p.1).weight p.2 ≠ 1).image fun p => (σd p.1).weight p.2
  have hEsep : ∀ x ∈ Esep, x ∈ Λ ∧ x ≠ 1 := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact ⟨hσΛ p.1 p.2, (mem_filter.mp hp).2.2⟩
  obtain ⟨Q, _, _, φ, hφadd, hφsep⟩ := exists_map_finite_ne_zero W Esep hEsep
  have hφ1 : φ 1 = 0 := by
    have h2 := hφadd 1 Λ.one_mem 1 Λ.one_mem
    rw [one_mul] at h2
    have h3 : φ 1 + φ 1 = φ 1 + 0 := by
      rw [add_zero]
      exact h2.symm
    exact add_left_cancel h3
  set Ψ : G → Equiv.Perm (Q × Fin n) := fun g => MonomialMatrix.toPerm φ (σd g) with hΨ
  have hΨmul : ∀ g h, MonomialMatrix.toPerm φ (σd g * σd h) = Ψ g * Ψ h := fun g h =>
    MonomialMatrix.toPerm_mul φ (σd g) (σd h) (fun j => hφadd _ (hσΛ g _) _ (hσΛ h j))
  have hcardΩ : (Fintype.card (Q × Fin n) : ℝ) = Fintype.card Q * n := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  have hbad : ∀ g ∈ E0, ∀ h ∈ E0,
      ((univ.filter fun p => Ψ (g * h) p ≠ (Ψ g * Ψ h) p).card : ℝ) ≤
        2 * ((1 + 4686 * ℓ) * η) * Fintype.card (Q × Fin n) := by
    intro g hg h hh
    rw [← hΨmul]
    have e1 := MonomialMatrix.card_toPerm_ne_le φ (σd (g * h)) (σd g * σd h)
    have e2 := MonomialMatrix.card_ne_le (σd (g * h)) (σd g * σd h)
    have e3 := hσdef g hg h hh
    have e4 : ((univ.filter fun p => Ψ (g * h) p ≠
        MonomialMatrix.toPerm φ (σd g * σd h) p).card : ℝ) ≤
        Fintype.card Q * (2 * (((σd (g * h)).toMatrix - (σd g * σd h).toMatrix).rank : ℝ)) := by
      have e5 := e1.trans (Nat.mul_le_mul_left _ e2)
      exact_mod_cast e5
    rw [hcardΩ]
    have hQ : (0 : ℝ) ≤ Fintype.card Q := Nat.cast_nonneg _
    have e6 := mul_le_mul_of_nonneg_left e3 hQ
    nlinarith
  have hfix : ∀ g ∈ E0, g ≠ 1 → ((univ.filter fun p => Ψ g p = p).card : ℝ) ≤
      (1 - c0 / 2) * Fintype.card (Q × Fin n) := by
    intro g hg hg1
    have e1 := MonomialMatrix.card_toPerm_fixed_le φ (σd g) (fun j hj hw1' => hφsep _
      (mem_image.mpr ⟨(g, j), mem_filter.mpr ⟨mem_product.mpr ⟨hg, mem_univ j⟩, hj, hw1'⟩, rfl⟩))
    have e2 := MonomialMatrix.card_fixed_add_rank_le (σd g)
    have e3 := hσsep g hg hg1
    have e4 : ((univ.filter fun j => (σd g).perm j = j ∧ (σd g).weight j = 1).card : ℝ) +
        (((σd g).toMatrix - 1).rank : ℝ) ≤ n := by exact_mod_cast e2
    have e5 : ((univ.filter fun p => Ψ g p = p).card : ℝ) ≤ Fintype.card Q *
        ((univ.filter fun j => (σd g).perm j = j ∧ (σd g).weight j = 1).card : ℝ) := by
      exact_mod_cast e1
    rw [hcardΩ]
    have hQ : (0 : ℝ) ≤ Fintype.card Q := Nat.cast_nonneg _
    have e6 : ((univ.filter fun j => (σd g).perm j = j ∧ (σd g).weight j = 1).card : ℝ) ≤
        (1 - c0 / 2) * n := by linarith
    have e7 := mul_le_mul_of_nonneg_left e6 hQ
    nlinarith
  set P : G → Equiv.Perm (Fin r → Q × Fin n) := fun g => Equiv.piCongrRight fun _ => Ψ g
  set e := Fintype.equivFin (Fin r → Q × Fin n)
  have hm : Fintype.card (Fin r → Q × Fin n) = Fintype.card (Q × Fin n) ^ r := by
    rw [Fintype.card_fun, Fintype.card_fin]
  refine ⟨Fintype.card (Fin r → Q × Fin n), fun g => e.permCongr (P g), Fintype.card_pos, ?_, ?_,
    ?_⟩
  · have hΨ1 : Ψ 1 = 1 := by
      rw [hΨ]
      simp only [hσd, hw1, List.map_nil, List.prod_nil]
      exact MonomialMatrix.toPerm_one φ hφ1
    refine Equiv.ext fun x => ?_
    rw [Equiv.permCongr_apply]
    show e ((P 1) (e.symm x)) = x
    have hP1 : P 1 = 1 := by
      refine Equiv.ext fun y => funext fun i => ?_
      show Ψ 1 (y i) = y i
      rw [hΨ1]
      rfl
    rw [hP1]
    exact e.apply_symm_apply x
  · intro g hg h hh
    beta_reduce
    have hc : (univ.filter fun x => e.permCongr (P (g * h)) x ≠
        e.permCongr (P g) (e.permCongr (P h) x)) =
        univ.filter fun x => (fun y => P (g * h) y ≠ P g (P h y)) (e.symm x) := by
      refine filter_congr fun x _ => ?_
      simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, ne_eq,
        EmbeddingLike.apply_eq_iff_eq]
    rw [hc, card_filter_equiv e.symm (fun y => P (g * h) y ≠ P g (P h y))]
    have e1 := card_pi_ne_le r (Ψ (g * h)) (Ψ g * Ψ h) _ (hbad g hg h hh)
    rw [hm]
    push_cast
    have hpow : (0 : ℝ) ≤ (Fintype.card (Q × Fin n) : ℝ) ^ r := by positivity
    have e2 := mul_le_mul_of_nonneg_right hηε hpow
    calc ((univ.filter fun y => P (g * h) y ≠ P g (P h y)).card : ℝ) ≤
        r * (2 * ((1 + 4686 * ℓ) * η)) * (Fintype.card (Q × Fin n) : ℝ) ^ r := e1
      _ ≤ ε * (Fintype.card (Q × Fin n) : ℝ) ^ r := by linarith
  · intro g hg hg1
    beta_reduce
    have hc : (univ.filter fun x => e.permCongr (P g) x = x) =
        univ.filter fun x => (fun y => P g y = y) (e.symm x) := by
      refine filter_congr fun x _ => ?_
      simp only [Equiv.permCongr_apply]
      constructor
      · intro hx
        exact e.injective (by rw [Equiv.apply_symm_apply]; exact hx)
      · intro hx
        rw [hx, Equiv.apply_symm_apply]
    rw [hc, card_filter_equiv e.symm (fun y => P g y = y)]
    have e1 := card_pi_fixed_le r (Ψ g) _ (hfix g hg hg1)
    rw [hm]
    push_cast
    have hpow : (0 : ℝ) ≤ (Fintype.card (Q × Fin n) : ℝ) ^ r := by positivity
    have hb : (0 : ℝ) ≤ 1 - c0 / 2 := by linarith
    have e2 := mul_le_mul_of_nonneg_right hr.le hpow
    calc ((univ.filter fun y => P g y = y).card : ℝ) ≤
        (1 - c0 / 2) ^ r * (Fintype.card (Q × Fin n) : ℝ) ^ r := e1
      _ ≤ ε * (Fintype.card (Q × Fin n) : ℝ) ^ r := e2

end B0139
