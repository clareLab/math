module

public import B0075.Tensor.Degenerate
public import B0075.Tensor.Distribution
public import Mathlib.Data.Finset.Max
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.Finiteness

@[expose] public section

namespace B0075

open Finset Module

section

variable {α V : Type*} [DecidableEq α] [Fintype α] [Fintype V] [DecidableEq V]

theorem card_update_mem (a : α) (B : Finset (α → V)) :
    #(univ.filter fun p : V × (α → V) => Function.update p.2 a p.1 ∈ B) =
      B.card * Fintype.card V := by
  let e : V × (α → V) ≃ (α → V) × V :=
    { toFun := fun p => (Function.update p.2 a p.1, p.2 a)
      invFun := fun q => (q.1 a, Function.update q.1 a q.2)
      left_inv := fun p => by simp
      right_inv := fun q => by simp }
  rw [card_equiv e (t := B ×ˢ univ) (fun p => by simp [e]), card_product, card_univ]

theorem card_piecewise_mem (I : Finset α) (B : Finset (α → V)) :
    #(univ.filter fun p : (α → V) × (α → V) => I.piecewise p.1 p.2 ∈ B) =
      B.card * Fintype.card (α → V) := by
  have hinv : ∀ x t : α → V, I.piecewise (I.piecewise x t) (I.piecewise t x) = x := by
    intro x t
    funext i
    by_cases hi : i ∈ I <;> simp [Finset.piecewise, hi]
  let e : (α → V) × (α → V) ≃ (α → V) × (α → V) :=
    { toFun := fun p => (I.piecewise p.1 p.2, I.piecewise p.2 p.1)
      invFun := fun q => (I.piecewise q.1 q.2, I.piecewise q.2 q.1)
      left_inv := fun p => by simp only [hinv, Prod.mk.eta]
      right_inv := fun q => by simp only [hinv, Prod.mk.eta] }
  rw [card_equiv e (t := B ×ˢ univ) (fun p => by simp [e]), card_product, card_univ]

end

theorem card_le_two_mul_card_filter {ι : Type*} [Fintype ι] (f : ι → ℕ) {M L : ℕ}
    (hM : 0 < M) (hf : ∀ i, f i ≤ M) (h : Fintype.card ι * M ≤ L * ∑ i, f i) :
    Fintype.card ι ≤ 2 * L * #(univ.filter fun i => M ≤ 2 * L * f i) := by
  set G := univ.filter fun i => M ≤ 2 * L * f i
  have h1 : ∀ i, 2 * L * f i ≤ (if M ≤ 2 * L * f i then 2 * L * M else M) := fun i => by
    split_ifs with hi
    · exact Nat.mul_le_mul_left _ (hf i)
    · omega
  have h2 : ∑ i, (if M ≤ 2 * L * f i then 2 * L * M else M) ≤
      G.card * (2 * L * M) + Fintype.card ι * M := by
    rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_filter_le _ _)) _
  have h3 : 2 * (Fintype.card ι * M) ≤ G.card * (2 * L * M) + Fintype.card ι * M :=
    calc 2 * (Fintype.card ι * M) ≤ 2 * (L * ∑ i, f i) := Nat.mul_le_mul_left _ h
      _ = ∑ i, 2 * L * f i := by rw [← mul_assoc, mul_sum]
      _ ≤ _ := sum_le_sum fun i _ => h1 i
      _ ≤ _ := h2
  have h4 : Fintype.card ι * M ≤ 2 * L * G.card * M := by
    have e : G.card * (2 * L * M) = 2 * L * G.card * M := by ring
    linarith
  exact Nat.le_of_mul_le_mul_right h4 hM

section

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem finrank_le_finrank_inf_add {A B : Submodule F V} {l l' : ℕ}
    (hA : finrank F V ≤ finrank F A + l) (hB : finrank F V ≤ finrank F B + l') :
    finrank F V ≤ finrank F ↥(A ⊓ B) + (l + l') := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq A B
  have h2 := Submodule.finrank_le (A ⊔ B)
  omega

theorem finrank_le_finrank_iInf_add {ι : Type*} (s : Finset ι) (W : ι → Submodule F V) {l : ℕ}
    (h : ∀ i ∈ s, finrank F V ≤ finrank F (W i) + l) :
    finrank F V ≤ finrank F ↥(⨅ i ∈ s, W i) + s.card * l := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (⨅ i ∈ (∅ : Finset ι), W i) = ⊤ := by simp
    rw [h0, finrank_top]
    exact Nat.le_add_right _ _
  | insert a s ha ih =>
    rw [Finset.iInf_insert, card_insert_of_notMem ha]
    have h1 := finrank_le_finrank_inf_add (h a (mem_insert_self a s))
      (ih fun i hi => h i (mem_insert_of_mem hi))
    linarith

end

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
  {α : Type*} [LinearOrder α]

def IsSubspaceSystem (S : Finset α) (l : ℕ) (U : α → (α → V) → Submodule F V) : Prop :=
  ∀ i ∈ S, (∀ u u' : α → V, (∀ j ∈ S, j < i → u j = u' j) → U i u = U i u') ∧
    ∀ u, finrank F V ≤ finrank F (U i u) + l

def admissible (S : Finset α) (U : α → (α → V) → Submodule F V) : Set (α → V) :=
  {u | ∀ i ∈ S, u i ∈ U i u}

variable {S : Finset α} {l l' : ℕ} {U U' : α → (α → V) → Submodule F V}

theorem isSubspaceSystem_top : IsSubspaceSystem S 0 (fun _ _ => (⊤ : Submodule F V)) :=
  fun _ _ => ⟨fun _ _ _ => rfl, fun _ => by simp⟩

theorem IsSubspaceSystem.mono (h : IsSubspaceSystem S l U) (hl : l ≤ l') :
    IsSubspaceSystem S l' U :=
  fun i hi => ⟨(h i hi).1, fun u => ((h i hi).2 u).trans (Nat.add_le_add_left hl _)⟩

theorem isSubspaceSystem_iInf [FiniteDimensional F V] {ι : Type*} (T : Finset ι)
    {P : ι → α → (α → V) → Submodule F V} (h : ∀ x ∈ T, IsSubspaceSystem S l (P x)) :
    IsSubspaceSystem S (T.card * l) (fun i u => ⨅ x ∈ T, P x i u) := by
  intro i hi
  refine ⟨fun u u' hu => ?_, fun u => finrank_le_finrank_iInf_add T _ fun x hx =>
    ((h x hx) i hi).2 u⟩
  exact iInf_congr fun x => iInf_congr fun hx => ((h x hx) i hi).1 u u' hu

omit [LinearOrder α] in
theorem mem_admissible_of_mem_admissible_iInf {ι : Type*} {T : Finset ι}
    {P : ι → α → (α → V) → Submodule F V} {u : α → V}
    (hu : u ∈ admissible S (fun i u => ⨅ x ∈ T, P x i u)) {x : ι} (hx : x ∈ T) :
    u ∈ admissible S (P x) :=
  fun i hi => (iInf₂_le x hx : (⨅ x ∈ T, P x i u) ≤ P x i u) (hu i hi)

theorem IsSubspaceSystem.of_insert {a : α} {s : Finset α} (h : IsSubspaceSystem (insert a s) l U)
    (ha : ∀ x ∈ s, x < a) : IsSubspaceSystem s l U := by
  intro i hi
  refine ⟨fun u u' hu => (h i (mem_insert_of_mem hi)).1 u u' fun j hj hji => ?_,
    (h i (mem_insert_of_mem hi)).2⟩
  rcases mem_insert.1 hj with rfl | hj
  · exact absurd (hji.trans (ha i hi)) (lt_irrefl _)
  · exact hu j hj hji

open scoped Classical in
theorem card_filter_le_pow_mul [Fintype F] [Fintype α] [Fintype V] (a : α)
    (P : (α → V) → Prop) (hP : ∀ u y, P (Function.update u a y) ↔ P u)
    (W : (α → V) → Submodule F V) (hW : ∀ u y, W (Function.update u a y) = W u)
    (hl : ∀ u, finrank F V ≤ finrank F (W u) + l) :
    #(univ.filter P) ≤ Fintype.card F ^ l * #(univ.filter fun u => P u ∧ u a ∈ W u) := by
  classical
  let Z := {b : α → V // b a = 0 ∧ P b}
  have hZ : ∀ u : α → V, P u → Function.update u a 0 a = 0 ∧ P (Function.update u a 0) :=
    fun u hu => ⟨by simp, (hP u 0).2 hu⟩
  let e1 : {u // P u} ≃ Z × V :=
    { toFun := fun u => (⟨Function.update u.1 a 0, hZ u.1 u.2⟩, u.1 a)
      invFun := fun p => ⟨Function.update p.1.1 a p.2, (hP p.1.1 p.2).2 p.1.2.2⟩
      left_inv := fun u => Subtype.ext (by simp)
      right_inv := fun p => by
        refine Prod.ext (Subtype.ext ?_) (by simp)
        simp only [Function.update_idem]
        exact Function.update_eq_self_iff.2 p.1.2.1.symm }
  let e2 : {u // P u ∧ u a ∈ W u} ≃ {p : Z × V // p.2 ∈ W p.1.1} :=
    { toFun := fun u => ⟨(⟨Function.update u.1 a 0, hZ u.1 u.2.1⟩, u.1 a), by
        simp only [hW]
        exact u.2.2⟩
      invFun := fun p => ⟨Function.update p.1.1.1 a p.1.2, (hP _ _).2 p.1.1.2.2, by
        rw [Function.update_self, hW]
        exact p.2⟩
      left_inv := fun u => Subtype.ext (by simp)
      right_inv := fun p => by
        refine Subtype.ext (Prod.ext (Subtype.ext ?_) (by simp))
        simp only [Function.update_idem]
        exact Function.update_eq_self_iff.2 p.1.1.2.1.symm }
  have hcount : Fintype.card {p : Z × V // p.2 ∈ W p.1.1} =
      ∑ b : Z, ∑ y : V, (if y ∈ W b.1 then 1 else 0) := by
    rw [Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
  rw [← Fintype.card_subtype, ← Fintype.card_subtype, Fintype.card_congr e1,
    Fintype.card_congr e2, Fintype.card_prod, hcount]
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hb : ∀ b : Z, Fintype.card V ≤ Fintype.card F ^ l *
      ∑ y : V, (if y ∈ W b.1 then 1 else 0) := by
    intro b
    have h1 : ∑ y : V, (if y ∈ W b.1 then 1 else 0) = Fintype.card (W b.1) := by
      rw [← card_filter, ← Fintype.card_subtype]
    rw [h1, card_eq_pow_finrank (K := F) (V := V), card_eq_pow_finrank (K := F) (V := W b.1),
      ← pow_add, add_comm]
    exact Nat.pow_le_pow_right hq (hl b.1)
  calc Fintype.card Z * Fintype.card V = ∑ _b : Z, Fintype.card V := by simp
    _ ≤ ∑ b : Z, Fintype.card F ^ l * ∑ y : V, (if y ∈ W b.1 then 1 else 0) :=
      sum_le_sum fun b _ => hb b
    _ = _ := by rw [← mul_sum]

theorem card_le_card_admissible [Fintype F] [Fintype α] [Fintype V] (hU : IsSubspaceSystem S l U)
    (B : Finset (α → V)) (hB : ∀ u ∈ admissible S U, u ∈ B) :
    Fintype.card (α → V) ≤ Fintype.card F ^ (S.card * l) * B.card := by
  classical
  suffices h : ∀ s : Finset α, IsSubspaceSystem s l U →
      Fintype.card (α → V) ≤ Fintype.card F ^ (s.card * l) * #(univ.filter (· ∈ admissible s U)) by
    refine (h S hU).trans (Nat.mul_le_mul_left _ (card_le_card fun u hu => hB u ?_))
    exact (mem_filter.1 hu).2
  intro s
  induction s using Finset.induction_on_max with
  | empty => intro _; simp [admissible]
  | insert a s ha ih =>
    intro hs
    have hs' := hs.of_insert ha
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    have hP : ∀ (u : α → V) y, Function.update u a y ∈ admissible s U ↔ u ∈ admissible s U := by
      intro u y
      have hagree : ∀ i ∈ s, ∀ j ∈ insert a s, j < i → Function.update u a y j = u j :=
        fun i hi j _ hji => Function.update_of_ne (ne_of_lt (hji.trans (ha i hi))) _ _
      simp only [admissible, Set.mem_ofPred_eq]
      refine forall₂_congr fun i hi => ?_
      rw [Function.update_of_ne (ne_of_lt (ha i hi)),
        (hs i (mem_insert_of_mem hi)).1 _ _ (hagree i hi)]
    have hW : ∀ (u : α → V) y, U a (Function.update u a y) = U a u := fun u y =>
      (hs a (mem_insert_self a s)).1 _ _ fun j _ hja => Function.update_of_ne hja.ne _ _
    have hc := card_filter_le_pow_mul a (· ∈ admissible s U) hP (U a) hW
      (hs a (mem_insert_self a s)).2
    have hmem : ∀ u, u ∈ admissible (insert a s) U ↔ u ∈ admissible s U ∧ u a ∈ U a u := fun u =>
      ⟨fun h => ⟨fun i hi => h i (mem_insert_of_mem hi), h a (mem_insert_self a s)⟩,
        fun h i hi => (mem_insert.1 hi).elim (fun hia => by subst hia; exact h.2)
          (fun hi => h.1 i hi)⟩
    have heq : (univ.filter fun u => u ∈ admissible s U ∧ u a ∈ U a u) =
        univ.filter (· ∈ admissible (insert a s) U) := by
      ext u
      simp only [mem_filter, mem_univ, true_and]
      exact (hmem u).symm
    rw [heq] at hc
    rw [card_insert_of_notMem has, add_mul, one_mul, pow_add, mul_assoc]
    exact (ih hs').trans (Nat.mul_le_mul_left _ hc)

section

variable [Fintype α] [Fintype V]

def orthMap (W : Submodule F ((α → V) → F)) {J : Finset α} (hW : W ≤ forms J) {i : α}
    (hi : i ∈ J) (u : α → V) : V →ₗ[F] (W →ₗ[F] F) where
  toFun y :=
    { toFun := fun x : W => (x : (α → V) → F) (Function.update u i y)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_add' y y' := LinearMap.ext fun x => forms_update_add (hW x.2) hi u y y'
  map_smul' c y := LinearMap.ext fun x => forms_update_smul (hW x.2) hi u c y

def orthSpace (W : Submodule F ((α → V) → F)) {J : Finset α} (hW : W ≤ forms J) {i : α}
    (hi : i ∈ J) (u : α → V) : Submodule F V :=
  LinearMap.ker (orthMap W hW hi u)

omit [Fintype α] [Fintype V] in
theorem mem_orthSpace {W : Submodule F ((α → V) → F)} {J : Finset α} (hW : W ≤ forms J)
    {i : α} (hi : i ∈ J) (u : α → V) (y : V) :
    y ∈ orthSpace W hW hi u ↔ ∀ x ∈ W, x (Function.update u i y) = 0 := by
  simp only [orthSpace, LinearMap.mem_ker, LinearMap.ext_iff]
  exact ⟨fun h x hx => h ⟨x, hx⟩, fun h x => h x.1 x.2⟩

theorem finrank_le_finrank_orthSpace_add {W : Submodule F ((α → V) → F)} {J : Finset α}
    (hW : W ≤ forms J) {i : α} (hi : i ∈ J) (u : α → V) :
    finrank F V ≤ finrank F (orthSpace W hW hi u) + finrank F W := by
  have h := LinearMap.finrank_range_add_finrank_ker (orthMap W hW hi u)
  have h2 : finrank F (LinearMap.range (orthMap W hW hi u)) ≤ finrank F W :=
    (Submodule.finrank_le _).trans (Subspace.dual_finrank_eq (K := F) (V := W)).le
  unfold orthSpace
  omega

open scoped Classical in
noncomputable def annihilatorSystem (S : Finset α) (U : α → (α → V) → Submodule F V)
    (W : Finset α → Submodule F ((α → V) → F)) (hW : ∀ J, W J ≤ forms J) :
    α → (α → V) → Submodule F V :=
  fun i u => U i u ⊓ ⨅ J ∈ S.powerset.filter (fun J => J.max = (i : WithBot α)),
    if h : i ∈ J then orthSpace (W J) (hW J) h u else ⊤

theorem isSubspaceSystem_annihilatorSystem [Fintype F] {W : Finset α → Submodule F ((α → V) → F)}
    (hW : ∀ J, W J ≤ forms J) (hWk : ∀ J, finrank F (W J) ≤ l') (hU : IsSubspaceSystem S l U) :
    IsSubspaceSystem S (l + 2 ^ S.card * l') (annihilatorSystem S U W hW) := by
  classical
  intro i hi
  refine ⟨fun u u' hu => ?_, fun u => ?_⟩
  · simp only [annihilatorSystem]
    rw [(hU i hi).1 u u' hu]
    congr 1
    refine iInf_congr fun J => iInf_congr fun hJ => ?_
    have hJ' := mem_filter.1 hJ
    by_cases hiJ : i ∈ J
    · simp only [hiJ, ↓reduceDIte]
      ext y
      rw [mem_orthSpace, mem_orthSpace]
      refine forall₂_congr fun x hx => ?_
      rw [forms_apply_eq ((hW J) hx) (u := Function.update u i y)
        (u' := Function.update u' i y) fun j hj => ?_]
      by_cases hji : j = i
      · subst hji
        simp
      · rw [Function.update_of_ne hji, Function.update_of_ne hji]
        exact hu j (mem_powerset.1 hJ'.1 hj)
          (lt_of_le_of_ne (le_max_of_eq hj hJ'.2) hji)
    · simp only [hiJ, ↓reduceDIte]
  · have h1 := (hU i hi).2 u
    have h2 := finrank_le_finrank_iInf_add (S.powerset.filter fun J => J.max = (i : WithBot α))
      (fun J => if h : i ∈ J then orthSpace (W J) (hW J) h u else ⊤) (l := l') fun J _ => by
        by_cases hiJ : i ∈ J
        · have e : (if h : i ∈ J then orthSpace (W J) (hW J) h u else ⊤) =
              orthSpace (W J) (hW J) hiJ u := by simp [hiJ]
          rw [e]
          exact (finrank_le_finrank_orthSpace_add (hW J) hiJ u).trans
            (Nat.add_le_add_left (hWk J) _)
        · have e : (if h : i ∈ J then orthSpace (W J) (hW J) h u else ⊤) = ⊤ := by simp [hiJ]
          rw [e, finrank_top]
          exact Nat.le_add_right _ _
    have h3 := finrank_le_finrank_inf_add h1 h2
    have h4 : (S.powerset.filter fun J => J.max = (i : WithBot α)).card ≤ 2 ^ S.card :=
      (card_filter_le _ _).trans (card_powerset S).le
    simp only [annihilatorSystem]
    calc finrank F V ≤ _ := h3
      _ ≤ _ := Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right _ h4) _) _

omit [Fintype α] [Fintype V] in
theorem admissible_annihilatorSystem_subset {W : Finset α → Submodule F ((α → V) → F)}
    (hW : ∀ J, W J ≤ forms J) : admissible S (annihilatorSystem S U W hW) ⊆ admissible S U :=
  fun _ hu i hi => (inf_le_left : annihilatorSystem S U W hW i _ ≤ U i _) (hu i hi)

omit [Fintype α] [Fintype V] in
theorem apply_eq_zero_of_mem_admissible_annihilatorSystem {W : Finset α → Submodule F ((α → V) → F)}
    (hW : ∀ J, W J ≤ forms J) {u : α → V} (hu : u ∈ admissible S (annihilatorSystem S U W hW))
    {J : Finset α} (hJ : J ∈ S.powerset.erase ∅) {x : (α → V) → F} (hx : x ∈ W J) :
    x u = 0 := by
  classical
  have hJne : J.Nonempty := nonempty_iff_ne_empty.2 (mem_erase.1 hJ).1
  have hJS := mem_powerset.1 (mem_erase.1 hJ).2
  set i := J.max' hJne
  have hi : i ∈ J := max'_mem J hJne
  have hmem := hu i (hJS hi)
  simp only [annihilatorSystem] at hmem
  have hle : (⨅ J' ∈ S.powerset.filter (fun J' => J'.max = (i : WithBot α)),
      if h : i ∈ J' then orthSpace (W J') (hW J') h u else ⊤) ≤
      orthSpace (W J) (hW J) hi u := by
    refine (iInf₂_le J (mem_filter.2 ⟨mem_powerset.2 hJS, (coe_max' hJne).symm⟩)).trans ?_
    simp only [hi, ↓reduceDIte, le_refl]
  have h := (mem_orthSpace (hW J) hi u (u i)).1 (hle (Submodule.mem_inf.1 hmem).2) x hx
  rwa [Function.update_eq_self] at h

end

end B0075
