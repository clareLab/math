module

public import B0014.NormalForm
public import B0014.Support
public import B0014.Deletion

@[expose] public section

namespace B0014

open Finset Module Statements

variable {n b m : ℕ} (S : Scopes n b m) (σ : Signing n m) {s B : ℕ} {c : ℝ}

theorem mem_Sat {ax : Fin m → BoolFun n} {J : Finset (Fin m)} {x : Point n} :
    x ∈ Sat ax J ↔ ∀ i ∈ J, ax i x = 0 :=
  Iff.rfl

theorem sat_anti {ax : Fin m → BoolFun n} {J K : Finset (Fin m)} (h : J ⊆ K) {x : Point n}
    (hx : x ∈ Sat ax K) : x ∈ Sat ax J :=
  mem_Sat.2 fun i hi => mem_Sat.1 hx i (h hi)

theorem sat_empty (ax : Fin m → BoolFun n) : Sat ax ∅ = Set.univ :=
  Set.eq_univ_of_forall fun _ => mem_Sat.2 fun i hi => absurd hi (notMem_empty i)

theorem mono_congr (A : Finset (Fin n)) {x y : Point n} (h : ∀ i ∈ A, x i = y i) :
    mono A x = mono A y := by
  have hiff : (∀ i ∈ A, x i = true) ↔ ∀ i ∈ A, y i = true :=
    ⟨fun h' i hi => (h i hi).symm.trans (h' i hi), fun h' i hi => (h i hi).trans (h' i hi)⟩
  simp only [mono, hiff]

theorem mono_update {A : Finset (Fin n)} {v : Fin n} (hv : v ∉ A) (x : Point n) (a : Bool) :
    mono A (Function.update x v a) = mono A x :=
  mono_congr A fun i hi => Function.update_of_ne (fun (e : i = v) => hv (e ▸ hi)) a x

theorem mono_empty : mono (∅ : Finset (Fin n)) = 1 := by
  funext x
  simp [mono]

theorem mono_subst (E V : Finset (Fin n)) (ρ x : Point n) :
    mono E (fun u => if u ∈ V then ρ u else x u) = mono (E ∩ V) ρ * mono (E \ V) x := by
  have h := congrFun (mono_mul (E ∩ V) (E \ V)) (fun u => if u ∈ V then ρ u else x u)
  rw [Pi.mul_apply, union_comm, sdiff_union_inter] at h
  rw [← h]
  congr 1
  · exact mono_congr _ fun i hi => ite_eq_left (mem_inter.1 hi).2
  · exact mono_congr _ fun i hi => ite_eq_right (mem_sdiff.1 hi).2

theorem monoKey_le_of_subset {A A' : Finset (Fin n)} (h : A ⊆ A') :
    monoKey n A ≤ monoKey n A' := by
  unfold monoKey
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (card_le_card h)) (sum_le_sum_of_subset h)

theorem pointOf_update (t : Finset (Fin n)) (v : Fin n) :
    Function.update (pointOf t) v false = pointOf (t.erase v) := by
  funext i
  by_cases h : i = v
  · rw [h, Function.update_self]
    simp [pointOf]
  · rw [Function.update_of_ne h]
    simp [pointOf, h]

theorem anfCoeff_update (f : BoolFun n) (v : Fin n) (D : Finset (Fin n)) :
    anfCoeff (fun x => f (Function.update x v false)) D =
      if v ∈ D then 0 else anfCoeff f D := by
  unfold anfCoeff
  simp only [pointOf_update]
  by_cases hv : v ∈ D
  · rw [ite_eq_left hv]
    refine sum_eq_zero_of_flipAt _ v _ (fun t ht => ?_) (fun t _ => ?_)
    · rw [mem_powerset] at ht ⊢
      intro j hj
      rcases mem_flipAt.1 hj with ⟨rfl, _⟩ | ⟨_, hj'⟩
      · exact hv
      · exact ht hj'
    · show f (pointOf ((flipAt v t).erase v)) = f (pointOf (t.erase v))
      congr 2
      ext j
      by_cases hj : j = v
      · simp [hj]
      · simp [hj, mem_flipAt]
  · rw [ite_eq_right hv]
    refine sum_congr rfl fun t ht => ?_
    rw [erase_eq_of_notMem fun h => hv (mem_powerset.1 ht h)]

theorem normalOn_notMem (X : Set (Point n)) (f : BoolFun n) (v : Fin n)
    (hX : ∀ x ∈ X, Function.update x v false ∈ X)
    (hf : ∀ x ∈ X, f (Function.update x v false) = f x) {D : Finset (Fin n)}
    (hD : anfCoeff (normalOn X f) D ≠ 0) : v ∉ D := by
  obtain ⟨h1, h2⟩ := normalOn_spec X f
  have heq : normalOn X f = fun x => normalOn X f (Function.update x v false) := by
    refine normalOn_unique X (fun A hA => ?_) (fun x hx => ?_)
    · rw [anfCoeff_update] at hA
      by_cases hv : v ∈ A
      · rw [ite_eq_left hv] at hA
        exact absurd rfl hA
      · rw [ite_eq_right hv] at hA
        exact h1 A hA
    · show normalOn X f (Function.update x v false) = f x
      rw [h2 _ (hX x hx), hf x hx]
  intro hv
  have h3 := anfCoeff_update (normalOn X f) v D
  rw [← heq, ite_eq_left hv] at h3
  exact hD h3

theorem normalOn_zero (X : Set (Point n)) : normalOn X 0 = 0 :=
  normalOn_unique X (fun A hA => absurd (anfCoeff_zero A) hA) fun _ _ => rfl

theorem normalOn_congr (X : Set (Point n)) {f g : BoolFun n} (h : ∀ x ∈ X, f x = g x) :
    normalOn X f = normalOn X g := by
  obtain ⟨h1, h2⟩ := normalOn_spec X g
  exact normalOn_unique X h1 fun x hx => (h2 x hx).trans (h x hx).symm

theorem normalOn_sum {ι : Type} (X : Set (Point n)) (t : Finset ι) (F : ι → BoolFun n) :
    normalOn X (∑ i ∈ t, F i) = ∑ i ∈ t, normalOn X (F i) := by
  classical
  refine Finset.induction_on t ?_ ?_
  · rw [sum_empty, sum_empty]
    exact normalOn_zero X
  · intro a t ha ih
    rw [sum_insert ha, sum_insert ha, normalOn_add, ih]

theorem normalOn_sum_smul {ι : Type} (X : Set (Point n)) (t : Finset ι) (a : ι → ZMod 2)
    (F : ι → BoolFun n) :
    normalOn X (∑ i ∈ t, a i • F i) = ∑ i ∈ t, a i • normalOn X (F i) := by
  rw [normalOn_sum]
  simp only [normalOn_smul]

theorem standardOn_of_subst {X Y : Set (Point n)} {V : Finset (Fin n)} {ρ : Point n}
    (hXY : ∀ x ∈ X, (fun u => if u ∈ V then ρ u else x u) ∈ Y) {D : Finset (Fin n)}
    (hD : Disjoint D V) (h : StandardOn X D) : StandardOn Y D := by
  unfold StandardOn NotInLowerSpan at h ⊢
  intro hY
  apply h
  set φ : X → Y := fun x => ⟨fun u => if u ∈ V then ρ u else x.1 u, hXY x.1 x.2⟩ with hφ
  have hmap := Submodule.mem_map_of_mem (f := LinearMap.funLeft (ZMod 2) (ZMod 2) φ) hY
  rw [Submodule.map_span] at hmap
  have hD' : LinearMap.funLeft (ZMod 2) (ZMod 2) φ (fun y : Y => mono D y) =
      fun x : X => mono D x := by
    funext x
    rw [LinearMap.funLeft_apply]
    exact mono_congr D fun i hi => ite_eq_right (disjoint_left.1 hD hi)
  rw [hD'] at hmap
  refine Submodule.span_le.2 ?_ hmap
  rintro _ ⟨_, ⟨E, hE, rfl⟩, rfl⟩
  have hE' : LinearMap.funLeft (ZMod 2) (ZMod 2) φ (fun y : Y => mono E y) =
      mono (E ∩ V) ρ • fun x : X => mono (E \ V) x := by
    funext x
    rw [LinearMap.funLeft_apply, Pi.smul_apply, smul_eq_mul]
    exact mono_subst E V ρ x.1
  rw [hE']
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨E \ V, lt_of_le_of_lt (monoKey_le_of_subset sdiff_subset) hE, rfl⟩)

theorem mem_vars_iff {J : Finset (Fin m)} {v : Fin n} :
    v ∈ vars S J ↔ Support.touches (fun i => (S i).1) J v := by
  unfold vars Support.touches
  rw [mem_biUnion]

theorem mem_boundary_iff {J : Finset (Fin m)} {v : Fin n} :
    v ∈ boundary S J ↔ Support.uniqueAt (fun i => (S i).1) J v := by
  unfold boundary Support.uniqueAt
  rw [mem_filter, mem_vars_iff, card_eq_one]
  constructor
  · rintro ⟨-, i, hi⟩
    have hiJ : i ∈ J.filter fun j => v ∈ (S j).1 := by
      rw [hi]
      exact mem_singleton_self i
    rw [mem_filter] at hiJ
    refine ⟨i, hiJ.1, hiJ.2, fun j hj hvj => ?_⟩
    have hj' : j ∈ J.filter fun j => v ∈ (S j).1 := mem_filter.2 ⟨hj, hvj⟩
    rw [hi] at hj'
    exact mem_singleton.1 hj'
  · rintro ⟨i, hi, hvi, honly⟩
    refine ⟨⟨i, hi, hvi⟩, i, ?_⟩
    ext j
    rw [mem_filter, mem_singleton]
    constructor
    · exact fun h => honly j h.1 h.2
    · rintro rfl
      exact ⟨hi, hvi⟩

theorem boundary_subset_iff (J : Finset (Fin m)) (A : Finset (Fin n)) :
    boundary S J ⊆ A ↔ Support.enclosed (fun i => (S i).1) J A := by
  unfold Support.enclosed
  constructor
  · intro h x hx
    exact h ((mem_boundary_iff S).2 hx)
  · intro h x hx
    exact h x ((mem_boundary_iff S).1 hx)

theorem subset_boundaryClosure {A : Finset (Fin n)} {K : Finset (Fin m)} (hK : K.card ≤ s)
    (hKA : boundary S K ⊆ A) : K ⊆ boundaryClosure S s A := by
  unfold boundaryClosure
  exact le_sup (f := id) (mem_filter.2 ⟨mem_univ K, hK, hKA⟩)

theorem boundaryClosure_subset {A A' : Finset (Fin n)} (h : A ⊆ A') :
    boundaryClosure S s A ⊆ boundaryClosure S s A' := by
  unfold boundaryClosure
  refine Finset.sup_le fun J hJ => ?_
  rw [mem_filter] at hJ
  exact subset_boundaryClosure S hJ.2.1 (hJ.2.2.trans h)

theorem card_mul_two_le (hexp : Expanding S s c) (hB : (B + 1 : ℝ) ≤ c * s / 2)
    {A : Finset (Fin n)} (hA : A.card ≤ B + 1) {J : Finset (Fin m)} (hJ : J.card ≤ s)
    (hJA : boundary S J ⊆ A) : J.card * 2 ≤ s := by
  rcases Nat.eq_zero_or_pos J.card with h0 | hpos
  · rw [h0]
    exact Nat.zero_le s
  · have h1 := hexp J hpos hJ
    have h2 : ((boundary S J).card : ℝ) ≤ A.card := by exact_mod_cast card_le_card hJA
    have h3 : (A.card : ℝ) ≤ B + 1 := by exact_mod_cast hA
    have h4 : c * (J.card * 2 : ℝ) ≤ c * s := by linarith
    have hc : 0 < c := by
      by_contra hc
      have : c * (J.card : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (Nat.cast_nonneg _)
      have h5 : (1 : ℝ) ≤ J.card := by exact_mod_cast hpos
      have h6 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
      have h7 : c * (s : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (Nat.cast_nonneg _)
      linarith
    have h5 : (J.card * 2 : ℝ) ≤ s := le_of_mul_le_mul_left h4 hc
    exact_mod_cast h5

theorem boundaryClosure_spec (hexp : Expanding S s c)
    (hB : (B + 1 : ℝ) ≤ c * s / 2) {A : Finset (Fin n)} (hA : A.card ≤ B + 1) :
    (boundaryClosure S s A).card * 2 ≤ s ∧ boundary S (boundaryClosure S s A) ⊆ A := by
  unfold boundaryClosure
  refine Finset.sup_induction (p := fun J => J.card * 2 ≤ s ∧ boundary S J ⊆ A) ?_ ?_ ?_
  · show (∅ : Finset (Fin m)).card * 2 ≤ s ∧ boundary S ∅ ⊆ A
    refine ⟨by simp, fun v hv => ?_⟩
    simp [boundary] at hv
  · rintro J1 ⟨h1c, h1b⟩ J2 ⟨h2c, h2b⟩
    show (J1 ∪ J2).card * 2 ≤ s ∧ boundary S (J1 ∪ J2) ⊆ A
    have hb : boundary S (J1 ∪ J2) ⊆ A := by
      rw [boundary_subset_iff] at h1b h2b ⊢
      exact Support.union_closed _ h1b h2b
    have hcard : (J1 ∪ J2).card ≤ s := by
      have := card_union_le J1 J2
      omega
    exact ⟨card_mul_two_le S hexp hB hA hcard hb, hb⟩
  · intro J hJ
    rw [mem_filter] at hJ
    exact ⟨card_mul_two_le S hexp hB hA hJ.2.1 hJ.2.2, hJ.2.2⟩

theorem axioms_congr (i : Fin m) {x y : Point n} (h : ∀ u ∈ (S i).1, x u = y u) :
    axioms S σ i x = axioms S σ i y := by
  have hiff : (∀ v ∈ (S i).1, x v = σ i v) ↔ ∀ v ∈ (S i).1, y v = σ i v :=
    ⟨fun h' v hv => (h v hv).symm.trans (h' v hv), fun h' v hv => (h v hv).trans (h' v hv)⟩
  simp only [axioms, clauseAxiom, hiff]

theorem axioms_eq_zero_of_congr (i : Fin m) {x y : Point n} (h : ∀ u ∈ (S i).1, x u = y u)
    (hx : axioms S σ i x = 0) : axioms S σ i y = 0 := by
  rw [← axioms_congr S σ i h]
  exact hx

theorem mem_sat_congr {J : Finset (Fin m)} {x y : Point n} (h : ∀ u ∈ vars S J, x u = y u)
    (hx : x ∈ Sat (axioms S σ) J) : y ∈ Sat (axioms S σ) J :=
  mem_Sat.2 fun i hi => axioms_eq_zero_of_congr S σ i
    (fun u hu => h u (mem_biUnion.2 ⟨i, hi, hu⟩)) (mem_Sat.1 hx i hi)

theorem mem_sat_update {J : Finset (Fin m)} {v : Fin n} (hv : v ∉ vars S J) {x : Point n}
    (hx : x ∈ Sat (axioms S σ) J) (a : Bool) : Function.update x v a ∈ Sat (axioms S σ) J :=
  mem_sat_congr S σ
    (fun u hu => (Function.update_of_ne (fun (e : u = v) => hv (e ▸ hu)) a x).symm) hx

theorem support_normalOn_mono (A : Finset (Fin n)) (J : Finset (Fin m)) {D : Finset (Fin n)}
    (hD : anfCoeff (normalOn (Sat (axioms S σ) J) (mono A)) D ≠ 0) : D ⊆ A ∪ vars S J := by
  intro v hvD
  by_contra hv
  rw [mem_union, not_or] at hv
  exact normalOn_notMem _ _ v (fun x hx => mem_sat_update S σ hv.2 hx false)
    (fun x _ => mono_update hv.1 x false) hD hvD

theorem exists_leaf_substitution {J₀ : Finset (Fin m)} {A : Finset (Fin n)} (hJ : boundary S J₀ ⊆ A)
    (hmax : ∀ K : Finset (Fin m), K.card ≤ s → boundary S K ⊆ A → K ⊆ J₀) (N : ℕ) :
    ∀ K : Finset (Fin m), (K \ J₀).card = N → J₀ ⊆ K → K.card ≤ s →
      ∃ (V : Finset (Fin n)) (ρ : Point n), Disjoint V A ∧ Disjoint V (vars S J₀) ∧
        ∀ x ∈ Sat (axioms S σ) J₀,
          (fun u => if u ∈ V then ρ u else x u) ∈ Sat (axioms S σ) K := by
  induction N with
  | zero =>
    intro K hN _ _
    refine ⟨∅, fun _ => false, disjoint_empty_left _, disjoint_empty_left _, fun x hx => ?_⟩
    have hK : K ⊆ J₀ := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 hN)
    have hx' : (fun u => if u ∈ (∅ : Finset (Fin n)) then false else x u) = x := by
      funext u
      simp
    rw [hx']
    exact sat_anti hK hx
  | succ N ih =>
    intro K hN hJK hKs
    have hne : ¬ Support.enclosed (fun i => (S i).1) K A := by
      intro h
      have hsub := hmax K hKs ((boundary_subset_iff S K A).2 h)
      rw [sdiff_eq_empty_iff_subset.2 hsub, card_empty] at hN
      omega
    obtain ⟨v, ⟨i, hiK, hvi, honly⟩, hvA, hvJ⟩ :=
      Support.fresh_leaf _ hJK ((boundary_subset_iff S J₀ A).1 hJ) hne
    have hvJ' : v ∉ vars S J₀ := fun h => hvJ ((mem_vars_iff S).1 h)
    have hiJ : i ∉ J₀ := fun h => hvJ ⟨i, h, hvi⟩
    have hJK' : J₀ ⊆ K.erase i := fun j hj => mem_erase.2 ⟨fun e => hiJ (e ▸ hj), hJK hj⟩
    have hN' : (K.erase i \ J₀).card = N := by
      have := card_erase_of_mem (mem_sdiff.2 ⟨hiK, hiJ⟩)
      rw [erase_sdiff_comm]
      omega
    obtain ⟨V, ρ, hVA, hVJ, hV⟩ := ih (K.erase i) hN' hJK' (card_erase_le.trans hKs)
    refine ⟨insert v V, Function.update ρ v (!(σ i v)), disjoint_insert_left.2 ⟨hvA, hVA⟩,
      disjoint_insert_left.2 ⟨hvJ', hVJ⟩, fun x hx => mem_Sat.2 fun j hj => ?_⟩
    by_cases hji : j = i
    · rw [hji]
      unfold axioms clauseAxiom
      rw [ite_eq_right]
      intro h
      have h' := h v hvi
      revert h'
      simp
    · refine axioms_eq_zero_of_congr S σ j (fun u hu => ?_)
        (mem_Sat.1 (hV x hx) j (mem_erase.2 ⟨hji, hj⟩))
      have huv : u ≠ v := fun e => hji (honly j hj (by rw [← e]; exact hu))
      simp only [mem_insert, huv, false_or, Function.update_of_ne huv]

theorem normalOn_local (hexp : Expanding S s c) (hB : (B + 1 : ℝ) ≤ c * s / 2)
    {A : Finset (Fin n)} (hA : A.card ≤ B + 1) {K : Finset (Fin m)}
    (hK : boundaryClosure S s A ⊆ K) (hKs : K.card ≤ s) :
    normalOn (Sat (axioms S σ) K) (mono A) =
      normalOn (Sat (axioms S σ) (boundaryClosure S s A)) (mono A) := by
  have hspec := boundaryClosure_spec S hexp hB hA
  obtain ⟨V, ρ, hVA, hVJ, hV⟩ := exists_leaf_substitution S σ hspec.2
    (fun K' hK' hKA => subset_boundaryClosure S hK' hKA) _ K rfl hK hKs
  obtain ⟨h1, h2⟩ := normalOn_spec (Sat (axioms S σ) (boundaryClosure S s A)) (mono A)
  refine normalOn_unique _ (fun D hD => ?_) (fun x hx => h2 x (sat_anti hK hx))
  refine standardOn_of_subst hV (disjoint_left.2 fun v hvD hvV => ?_) (h1 D hD)
  rcases mem_union.1 (support_normalOn_mono S σ A _ hD hvD) with hvA | hvJ
  · exact disjoint_left.1 hVA hvV hvA
  · exact disjoint_left.1 hVJ hvV hvJ

theorem reduce_add (f g : BoolFun n) :
    reduce S σ s B (f + g) = reduce S σ s B f + reduce S σ s B g := by
  simp only [reduce, anfCoeff_add, add_smul, sum_add_distrib]

theorem reduce_smul (a : ZMod 2) (f : BoolFun n) :
    reduce S σ s B (a • f) = a • reduce S σ s B f := by
  simp only [reduce, anfCoeff_smul, mul_smul, smul_sum]

theorem reduce_zero : reduce S σ s B 0 = 0 := by
  simp only [reduce, anfCoeff_zero, zero_smul, sum_const_zero]

theorem reduce_sum_smul {ι : Type} (t : Finset ι) (a : ι → ZMod 2) (F : ι → BoolFun n) :
    reduce S σ s B (∑ i ∈ t, a i • F i) = ∑ i ∈ t, a i • reduce S σ s B (F i) := by
  classical
  refine Finset.induction_on t ?_ ?_
  · rw [sum_empty, sum_empty, reduce_zero]
  · intro i t hi ih
    rw [sum_insert hi, sum_insert hi, reduce_add, reduce_smul, ih]

theorem reduce_eq_sum (f : BoolFun n) :
    reduce S σ s B f = ∑ A, anfCoeff f A • reduce S σ s B (mono A) := by
  conv_lhs => rw [eq_sum_anfCoeff f]
  exact reduce_sum_smul S σ univ _ _

theorem reduce_mono {A : Finset (Fin n)} (hA : A.card ≤ B) :
    reduce S σ s B (mono A) = normalOn (Sat (axioms S σ) (boundaryClosure S s A)) (mono A) := by
  unfold reduce
  rw [sum_eq_single_of_mem A (mem_filter.2 ⟨mem_univ A, hA⟩)]
  · rw [anfCoeff_mono, ite_eq_left rfl, one_smul]
  · intro D _ hD
    rw [anfCoeff_mono, ite_eq_right fun h => hD h.symm, zero_smul]

theorem reduce_eq_normalOn {f : BoolFun n} {K : Finset (Fin m)} (hdeg : degree f ≤ B)
    (hK : ∀ D, anfCoeff f D ≠ 0 →
      normalOn (Sat (axioms S σ) (boundaryClosure S s D)) (mono D) =
        normalOn (Sat (axioms S σ) K) (mono D)) :
    reduce S σ s B f = normalOn (Sat (axioms S σ) K) f := by
  have hsum : f = ∑ A ∈ (univ : Finset (Finset (Fin n))).filter (fun A => A.card ≤ B),
      anfCoeff f A • mono A := by
    rw [sum_filter_of_ne fun A _ hA =>
      (le_degree fun h0 => hA (by rw [h0, zero_smul])).trans hdeg]
    exact eq_sum_anfCoeff f
  conv_rhs => rw [hsum]
  rw [normalOn_sum_smul]
  unfold reduce
  refine sum_congr rfl fun A _ => ?_
  by_cases hA : anfCoeff f A = 0
  · rw [hA, zero_smul, zero_smul]
  · rw [hK A hA]

theorem exists_of_anfCoeff_mul_ne_zero {g h : BoolFun n} {E : Finset (Fin n)}
    (hE : anfCoeff (g * h) E ≠ 0) :
    ∃ A D, anfCoeff g A ≠ 0 ∧ anfCoeff h D ≠ 0 ∧ A ∪ D = E := by
  rw [mul_eq_sum, anfCoeff_sum] at hE
  obtain ⟨A, -, hA⟩ := exists_ne_zero_of_sum_ne_zero hE
  rw [anfCoeff_sum] at hA
  obtain ⟨D, -, hD⟩ := exists_ne_zero_of_sum_ne_zero hA
  rw [anfCoeff_smul, anfCoeff_mono] at hD
  by_cases hADE : A ∪ D = E
  · rw [ite_eq_left hADE, mul_one] at hD
    exact ⟨A, D, left_ne_zero_of_mul hD, right_ne_zero_of_mul hD, hADE⟩
  · rw [ite_eq_right hADE, mul_zero] at hD
    exact absurd rfl hD

theorem reduce_axiom (hexp : Expanding S s c) (hB : (B + 1 : ℝ) ≤ c * s / 2)
    (hbB : b ≤ B) (i : Fin m) : reduce S σ s B (axioms S σ i) = 0 := by
  have hs : 1 ≤ s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    rw [hs0, Nat.cast_zero, mul_zero, zero_div] at hB
    have : (0 : ℝ) ≤ B := Nat.cast_nonneg B
    linarith
  have hCb : (S i).1.card = b := (S i).2
  obtain ⟨hKs, -⟩ := boundaryClosure_spec S hexp hB (A := (S i).1) (by omega)
  have hiK : i ∈ boundaryClosure S s (S i).1 := by
    refine subset_boundaryClosure S (K := {i}) ((card_singleton i).trans_le hs) ?_
      (mem_singleton_self i)
    intro v hv
    have hv' := (mem_filter.1 hv).1
    simpa [vars] using hv'
  rw [reduce_eq_normalOn S σ (K := boundaryClosure S s (S i).1) ?_ ?_]
  · rw [normalOn_congr _ (g := 0) fun x hx => mem_Sat.1 hx i hiK, normalOn_zero]
  · exact (degree_clauseAxiom _ _).trans (hCb.trans_le hbB)
  · intro D hD
    have hDC : D ⊆ (S i).1 :=
      anfCoeff_subset_of_depends _ (fun x y h => axioms_congr S σ i h) hD
    have hDB : D.card ≤ B + 1 := by
      have := card_le_card hDC
      omega
    exact (normalOn_local S σ hexp hB hDB (boundaryClosure_subset S hDC) (by omega)).symm

theorem reduce_mono_mul_reduce (hexp : Expanding S s c)
    (hB : (B + 1 : ℝ) ≤ c * s / 2) {A : Finset (Fin n)} (hA : A.card + 1 ≤ B) (i : Fin n) :
    reduce S σ s B (mono {i} * reduce S σ s B (mono A)) =
      reduce S σ s B (mono {i} * mono A) := by
  have hiA : ({i} ∪ A).card ≤ B := by
    have := card_union_le {i} A
    rw [card_singleton] at this
    omega
  obtain ⟨hJs, hJb⟩ := boundaryClosure_spec S hexp hB (A := A) (by omega)
  obtain ⟨hJ's, -⟩ := boundaryClosure_spec S hexp hB (A := {i} ∪ A) (by omega)
  have hJJ' : boundaryClosure S s A ⊆ boundaryClosure S s ({i} ∪ A) :=
    boundaryClosure_subset S subset_union_right
  have hsub : ∀ D,
      anfCoeff (normalOn (Sat (axioms S σ) (boundaryClosure S s A)) (mono A)) D ≠ 0 →
        D ⊆ A ∪ vars S (boundaryClosure S s A) :=
    fun D hD => support_normalOn_mono S σ A _ hD
  have hdg : degree (normalOn (Sat (axioms S σ) (boundaryClosure S s A)) (mono A)) ≤ A.card :=
    (degree_normalOn_le _ _).trans (degree_mono A).le
  have hval := (normalOn_spec (Sat (axioms S σ) (boundaryClosure S s A)) (mono A)).2
  rw [reduce_mono S σ (by omega : A.card ≤ B)]
  generalize normalOn (Sat (axioms S σ) (boundaryClosure S s A)) (mono A) = g at hsub hdg hval ⊢
  have hdeg : degree (mono {i} * g) ≤ B := by
    have h1 := degree_mul_le (mono {i}) g
    rw [degree_mono, card_singleton] at h1
    omega
  have hsupp : ∀ E, anfCoeff (mono {i} * g) E ≠ 0 →
      normalOn (Sat (axioms S σ) (boundaryClosure S s E)) (mono E) =
        normalOn (Sat (axioms S σ) (boundaryClosure S s ({i} ∪ A))) (mono E) := by
    intro E hE
    obtain ⟨A0, D, hA0, hD, rfl⟩ := exists_of_anfCoeff_mul_ne_zero hE
    have hA0i : A0 = {i} := by
      by_contra h
      rw [anfCoeff_mono, ite_eq_right fun h' => h h'.symm] at hA0
      exact hA0 rfl
    rw [hA0i]
    have hDs := hsub D hD
    have hDc := (le_degree hD).trans hdg
    have hiD : ({i} ∪ D).card ≤ B := by
      have := card_union_le {i} D
      rw [card_singleton] at this
      omega
    obtain ⟨hJ''s, hJ''b⟩ := boundaryClosure_spec S hexp hB (A := {i} ∪ D) (by omega)
    have hU : boundaryClosure S s A ∪ boundaryClosure S s ({i} ∪ D) ⊆
        boundaryClosure S s ({i} ∪ A) := by
      refine subset_boundaryClosure S ?_ ?_
      · have := card_union_le (boundaryClosure S s A) (boundaryClosure S s ({i} ∪ D))
        omega
      · rw [boundary_subset_iff] at hJb hJ''b ⊢
        refine Support.absorb _ (fun x hx => mem_union_right _ (hJb x hx)) (fun x hx => ?_)
        rcases mem_union.1 (hJ''b x hx) with hxi | hxD
        · exact Or.inl (mem_union_left _ hxi)
        · rcases mem_union.1 (hDs hxD) with hxA | hxJ
          · exact Or.inl (mem_union_right _ hxA)
          · exact Or.inr ((mem_vars_iff S).1 hxJ)
    exact (normalOn_local S σ hexp hB (by omega) (subset_union_right.trans hU)
      (by omega)).symm
  rw [reduce_eq_normalOn S σ hdeg hsupp, mono_mul, reduce_mono S σ hiA, ← mono_mul]
  exact normalOn_congr _ fun x hx => by
    rw [Pi.mul_apply, Pi.mul_apply, hval x (sat_anti hJJ' hx)]

theorem reduce_mono_mul_reduce_of_degree (hexp : Expanding S s c)
    (hB : (B + 1 : ℝ) ≤ c * s / 2) {f : BoolFun n} (hf : degree f + 1 ≤ B) (i : Fin n) :
    reduce S σ s B (mono {i} * reduce S σ s B f) = reduce S σ s B (mono {i} * f) := by
  have h1 : mono {i} * reduce S σ s B f =
      ∑ A, anfCoeff f A • (mono {i} * reduce S σ s B (mono A)) := by
    rw [reduce_eq_sum S σ f, mul_sum]
    simp only [mul_smul_comm]
  have h2 : mono {i} * f = ∑ A, anfCoeff f A • (mono {i} * mono A) := by
    conv_lhs => rw [eq_sum_anfCoeff f]
    rw [mul_sum]
    simp only [mul_smul_comm]
  rw [h1, h2, reduce_sum_smul, reduce_sum_smul]
  refine sum_congr rfl fun A _ => ?_
  by_cases hA : anfCoeff f A = 0
  · rw [hA, zero_smul, zero_smul]
  · have := le_degree hA
    rw [reduce_mono_mul_reduce S σ hexp hB (by omega) i]

theorem reduce_mono_mul_eq_zero (hexp : Expanding S s c)
    (hB : (B + 1 : ℝ) ≤ c * s / 2) {f : BoolFun n} (hf : reduce S σ s B f = 0)
    (E : Finset (Fin n)) : E.card + degree f ≤ B → reduce S σ s B (mono E * f) = 0 := by
  refine Finset.induction_on E ?_ ?_
  · intro _
    rw [mono_empty, one_mul, hf]
  · intro i E hi ih hE
    rw [card_insert_of_notMem hi] at hE
    have hdeg := degree_mul_le (mono E) f
    rw [degree_mono] at hdeg
    rw [Finset.insert_eq, ← mono_mul, mul_assoc,
      ← reduce_mono_mul_reduce_of_degree S σ hexp hB (by omega) i, ih (by omega), mul_zero,
      reduce_zero]

theorem reduce_mul_zero (hexp : Expanding S s c) (hB : (B + 1 : ℝ) ≤ c * s / 2)
    {f h : BoolFun n} (hdeg : degree h + degree f ≤ B) (hf : reduce S σ s B f = 0) :
    reduce S σ s B (h * f) = 0 := by
  have h1 : h * f = ∑ E, anfCoeff h E • (mono E * f) := by
    conv_lhs => rw [eq_sum_anfCoeff h]
    rw [sum_mul]
    simp only [smul_mul_assoc]
  rw [h1, reduce_sum_smul]
  refine sum_eq_zero fun E _ => ?_
  by_cases hE : anfCoeff h E = 0
  · rw [hE, zero_smul]
  · have := le_degree hE
    rw [reduce_mono_mul_eq_zero S σ hexp hB hf E (by omega), smul_zero]

noncomputable def reduceLin (S : Scopes n b m) (σ : Signing n m) (s B k : ℕ) :
    degLE n k →ₗ[ZMod 2] BoolFun n where
  toFun f := reduce S σ s B f
  map_add' f g := by
    rw [Submodule.coe_add, reduce_add]
  map_smul' a f := by
    rw [Submodule.coe_smul, reduce_smul, RingHom.id_apply]

theorem reduceLin_apply (k : ℕ) (f : degLE n k) :
    reduceLin S σ s B k f = reduce S σ s B f :=
  rfl

theorem boundaryClosure_eq_empty {A : Finset (Fin n)}
    (hA : ∀ e ∈ boundaryFamily S s, ¬ e ⊆ A) : boundaryClosure S s A = ∅ := by
  classical
  by_contra hne
  obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 hne
  unfold boundaryClosure at hj
  obtain ⟨Q0, hQ0, hjQ0⟩ := Finset.mem_sup.1 hj
  rw [mem_filter] at hQ0
  have hP : ((univ : Finset (Finset (Fin m))).filter fun Q =>
      Q.Nonempty ∧ Q.card ≤ s ∧ boundary S Q ⊆ A).Nonempty :=
    ⟨Q0, mem_filter.2 ⟨mem_univ Q0, ⟨j, hjQ0⟩, hQ0.2.1, hQ0.2.2⟩⟩
  obtain ⟨Q, hQ, hmin⟩ := exists_min_image _ card hP
  rw [mem_filter] at hQ
  obtain ⟨-, hQne, hQs, hQA⟩ := hQ
  refine hA (boundary S Q) (mem_image.2 ⟨Q, mem_filter.2 ⟨mem_univ Q,
    ⟨hQne, fun I hIQ hIne hIQ' => ?_⟩, hQs⟩, rfl⟩) hQA
  by_contra hcut
  have hIb : boundary S I ⊆ A := by
    intro v hv
    apply hQA
    rw [mem_boundary_iff] at hv ⊢
    obtain ⟨i, hi, hvi, honly⟩ := hv
    refine ⟨i, hIQ hi, hvi, fun j hj hvj => ?_⟩
    by_cases hjI : j ∈ I
    · exact honly j hjI hvj
    · exact absurd ⟨i, hi, j, mem_sdiff.2 ⟨hj, hjI⟩, ⟨v, mem_inter.2 ⟨hvi, hvj⟩⟩⟩ hcut
  have hlt : I.card < Q.card := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hIQ, hIQ'⟩)
  have := hmin I (mem_filter.2 ⟨mem_univ I, hIne, by omega, hIb⟩)
  omega

theorem count_le_rank {k : ℕ} (hk : k ≤ B) :
    LayerDeletion.count univ (boundaryFamily S s) k ≤
      finrank (ZMod 2) (LinearMap.range (reduceLin S σ s B k)) := by
  unfold LayerDeletion.count
  have hfix : ∀ A ∈ LayerDeletion.good univ (boundaryFamily S s) k,
      reduce S σ s B (mono A) = mono A := by
    intro A hA
    replace hA := LayerDeletion.mem.1 hA
    rw [reduce_mono S σ (hA.1.2.trans_le hk), boundaryClosure_eq_empty S hA.2, sat_empty]
    exact normalOn_mono_of_standardOn (standardOn_univ A)
  have hmem : ∀ A ∈ LayerDeletion.good univ (boundaryFamily S s) k, mono A ∈ degLE n k := by
    intro A hA
    replace hA := LayerDeletion.mem.1 hA
    rw [mem_degLE, degree_mono]
    exact hA.1.2.le
  have hli : LinearIndependent (ZMod 2)
      (fun A : LayerDeletion.good univ (boundaryFamily S s) k => mono A.1) :=
    linearIndependent_mono.comp _ Subtype.val_injective
  have hspan : Submodule.span (ZMod 2)
      (Set.range fun A : LayerDeletion.good univ (boundaryFamily S s) k => mono A.1) ≤
        LinearMap.range (reduceLin S σ s B k) := by
    rw [Submodule.span_le]
    rintro _ ⟨A, rfl⟩
    exact LinearMap.mem_range.2 ⟨⟨mono A.1, hmem A.1 A.2⟩, hfix A.1 A.2⟩
  have h := Submodule.finrank_mono hspan
  rw [finrank_span_eq_card hli, Fintype.card_coe] at h
  exact_mod_cast h

end B0014
