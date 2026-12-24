module

public import B0087.Statements.Main
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace B0087

open Finset Module Submodule

variable {W : Type*} {A : Type*}

section Basic

theorem SubsetQueryTree.identifies_output (v : W → A → ℝ) (x a : W) (q : ℕ) :
    (SubsetQueryTree.output a : SubsetQueryTree W A).Identifies v x q ↔ x = a := by
  cases q <;> exact Iff.rfl

open scoped Classical in
noncomputable def remaining (v : W → A → ℝ) (F : Finset W) (j : A) : Finset W :=
  F.filter fun w => v w j = 0

theorem mem_remaining {v : W → A → ℝ} {F : Finset W} {j : A} {w : W} :
    w ∈ remaining v F j ↔ w ∈ F ∧ v w j = 0 := by
  classical
  unfold remaining
  rw [mem_filter]

theorem remaining_subset (v : W → A → ℝ) (F : Finset W) (j : A) : remaining v F j ⊆ F :=
  fun _ hw => (mem_remaining.mp hw).1

inductive Solves (v : W → A → ℝ) : Finset W → ℕ → Prop
  | output {F : Finset W} {q : ℕ} : F.card ≤ 1 → Solves v F q
  | query {F : Finset W} {q : ℕ} (g : W) :
      (∀ j, v g j = 1 → (remaining v F j).Nonempty → Solves v (remaining v F j) q) →
      Solves v F (q + 1)

theorem Solves.counterexamplesSuffice [Nonempty W] {v : W → A → ℝ} {F : Finset W} {q : ℕ}
    (h : Solves v F q) : CounterexamplesSuffice v F q := by
  classical
  induction h with
  | output hF =>
    obtain ⟨a, ha⟩ := Finset.card_le_one_iff_subset_singleton.mp hF
    refine ⟨SubsetQueryTree.output a, fun x hx => ?_⟩
    rw [SubsetQueryTree.identifies_output]
    simpa using ha hx
  | @query F q g _ ih =>
    refine ⟨SubsetQueryTree.query g fun j =>
      if h : v g j = 1 ∧ (remaining v F j).Nonempty then (ih j h.1 h.2).choose
      else SubsetQueryTree.output g, fun x hx => ?_⟩
    intro j hgj hxj
    have hmem : x ∈ remaining v F j := mem_remaining.mpr ⟨hx, hxj⟩
    have h : v g j = 1 ∧ (remaining v F j).Nonempty := ⟨hgj, x, hmem⟩
    simp only [h]
    exact (ih j h.1 h.2).choose_spec x hmem

theorem solves_of_identifies {v : W → A → ℝ} (T : SubsetQueryTree W A) :
    ∀ (F : Finset W) (q : ℕ), (∀ x ∈ F, T.Identifies v x q) → Solves v F q := by
  induction T with
  | output a =>
    intro F q h
    refine Solves.output (Finset.card_le_one.mpr fun x hx y hy => ?_)
    rw [(SubsetQueryTree.identifies_output v x a q).mp (h x hx),
      (SubsetQueryTree.identifies_output v y a q).mp (h y hy)]
  | query a next ih =>
    intro F q h
    cases q with
    | zero =>
      refine Solves.output (Finset.card_le_one.mpr fun x hx y hy => ?_)
      rw [(h x hx : x = a), (h y hy : y = a)]
    | succ q =>
      refine Solves.query a fun j haj _ => ih j _ q fun x hx => ?_
      obtain ⟨hxF, hxj⟩ := mem_remaining.mp hx
      exact h x hxF j haj hxj

end Basic

section Rank

variable [Fintype A]

omit [Fintype A] in
theorem notMem_span_remaining {v : W → A → ℝ} {F : Finset W} {j : A} {a : W} (ha : v a j = 1) :
    v a ∉ span ℝ (v '' (remaining v F j : Set W)) := fun h => by
  have hle : span ℝ (v '' (remaining v F j : Set W)) ≤ LinearMap.ker (LinearMap.proj j) := by
    rw [Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    simpa using (mem_remaining.mp hw).2
  have := hle h
  simp [ha] at this

theorem spanFinrank_remaining_add_one {v : W → A → ℝ} {F : Finset W} {j : A} {a : W}
    (ha : v a j = 1) :
    finrank ℝ (span ℝ (v '' (remaining v F j : Set W)) ⊔ span ℝ {v a} : Submodule ℝ (A → ℝ)) =
      spanFinrank v (remaining v F j) + 1 :=
  finrank_sup_span_singleton (notMem_span_remaining ha)

theorem spanFinrank_drop {v : W → A → ℝ} {F : Finset W} {j : A} {a : W} (haF : a ∈ F)
    (ha : v a j = 1) : spanFinrank v (remaining v F j) + 1 ≤ spanFinrank v F := by
  rw [← spanFinrank_remaining_add_one ha]
  refine Submodule.finrank_mono (sup_le ?_ ?_)
  · exact span_mono (Set.image_mono (Finset.coe_subset.mpr (remaining_subset v F j)))
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact subset_span ⟨a, haF, rfl⟩

theorem one_le_spanFinrank {v : W → A → ℝ} (hne : ∀ w, v w ≠ 0) {F : Finset W}
    (hF : F.Nonempty) : 1 ≤ spanFinrank v F := by
  obtain ⟨w, hw⟩ := hF
  unfold spanFinrank
  rw [Submodule.one_le_finrank_iff, Submodule.ne_bot_iff]
  exact ⟨v w, subset_span ⟨w, hw, rfl⟩, hne w⟩

theorem spanFinrank_le_card (v : W → A → ℝ) (F : Finset W) : spanFinrank v F ≤ F.card := by
  classical
  have h := finrank_span_finset_le_card (R := ℝ) (F.image v)
  rw [Finset.coe_image] at h
  exact h.trans Finset.card_image_le

theorem card_le_one_of_spanFinrank_le_one {v : W → A → ℝ} (hne : ∀ w, v w ≠ 0)
    (hsep : ∀ a b, a ≠ b → ∃ j, v a j = 1 ∧ v b j = 0) {F : Finset W}
    (hF : spanFinrank v F ≤ 1) : F.card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  by_contra hab
  obtain ⟨j, haj, hbj⟩ := hsep a b hab
  have h1 := spanFinrank_drop ha haj
  have h2 := one_le_spanFinrank hne ⟨b, mem_remaining.mpr ⟨hb, hbj⟩⟩
  omega

theorem solves_of_spanFinrank_le {v : W → A → ℝ} (hne : ∀ w, v w ≠ 0)
    (hsep : ∀ a b, a ≠ b → ∃ j, v a j = 1 ∧ v b j = 0) :
    ∀ (q : ℕ) (F : Finset W), F.Nonempty → spanFinrank v F ≤ q + 1 → Solves v F q := by
  intro q
  induction q with
  | zero =>
    intro F _ hF
    exact Solves.output (card_le_one_of_spanFinrank_le_one hne hsep hF)
  | succ q ih =>
    intro F hFne hF
    obtain ⟨a, haF⟩ := hFne
    refine Solves.query a fun j haj hrem => ih _ hrem ?_
    have := spanFinrank_drop haF haj
    omega

omit [Fintype A] in
theorem supportClosed_remaining {v : W → A → ℝ} {F : Finset W} (hF : SupportClosed v F)
    (j : A) : SupportClosed v (remaining v F j) := by
  intro a ha
  have haF : a ∈ F := hF a fun k hk => by
    obtain ⟨w, hw, hwk⟩ := ha k hk
    exact ⟨w, remaining_subset v F j hw, hwk⟩
  refine mem_remaining.mpr ⟨haF, ?_⟩
  by_contra hne
  obtain ⟨w, hw, hwj⟩ := ha j hne
  exact hwj (mem_remaining.mp hw).2

omit [Fintype A] in
theorem span_le_sup_of_maximal {v : W → A → ℝ} (h01 : ∀ w j, v w j = 0 ∨ v w j = 1)
    (hgen : ∀ z ∈ span ℝ (Set.range v), (∀ j, 0 ≤ z j) →
      z ∈ span ℝ (v '' {w | ∀ j, z j = 0 → v w j = 0}))
    {F : Finset W} (hF : SupportClosed v F) {a : W} (haF : a ∈ F) {j : A} (haj : v a j = 1)
    (hmax : ∀ k, v a k = 1 → (remaining v F k).card ≤ (remaining v F j).card) :
    span ℝ (v '' (F : Set W)) ≤
      span ℝ (v '' (remaining v F j : Set W)) ⊔ span ℝ {v a} := by
  set R := remaining v F j
  set S := span ℝ (v '' (R : Set W)) ⊔ span ℝ {v a}
  have hRS : span ℝ (v '' (R : Set W)) ≤ S := le_sup_left
  have haS : v a ∈ S := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hnn : ∀ w k, 0 ≤ v w k := fun w k => by rcases h01 w k with h | h <;> rw [h]; norm_num
  rw [Submodule.span_le]
  rintro _ ⟨b, hbF, rfl⟩
  by_cases hbj : v b j = 0
  · exact hRS (subset_span ⟨b, mem_remaining.mpr ⟨hbF, hbj⟩, rfl⟩)
  have hbj1 : v b j = 1 := (h01 b j).resolve_left hbj
  set σ : A → ℝ := ∑ w ∈ R, v w with hσ
  have hσS : σ ∈ span ℝ (v '' (R : Set W)) :=
    Submodule.sum_mem _ fun w hw => subset_span ⟨w, hw, rfl⟩
  have hσk : ∀ k, σ k = ∑ w ∈ R, v w k := fun k => by rw [hσ, Finset.sum_apply]
  set z : A → ℝ := v b - v a + σ with hz
  have hzk : ∀ k, z k = v b k - v a k + σ k := fun k => rfl
  have hzspan : z ∈ span ℝ (Set.range v) :=
    add_mem (sub_mem (subset_span ⟨b, rfl⟩) (subset_span ⟨a, rfl⟩))
      (Submodule.sum_mem _ fun w _ => subset_span ⟨w, rfl⟩)
  have hσnn : ∀ k, 0 ≤ σ k := fun k => by
    rw [hσk]
    exact Finset.sum_nonneg fun w _ => hnn w k
  have hznn : ∀ k, 0 ≤ z k := by
    intro k
    rw [hzk]
    rcases h01 a k with hak | hak
    · rw [hak]
      have := hnn b k
      have := hσnn k
      linarith
    rcases h01 b k with hbk | hbk
    · have hex : ∃ w ∈ R, v w k = 1 := by
        by_contra hno
        push Not at hno
        have hsub : R ⊆ remaining v F k := fun w hw =>
          mem_remaining.mpr ⟨remaining_subset v F j hw, (h01 w k).resolve_right (hno w hw)⟩
        have heq : R = remaining v F k := Finset.eq_of_subset_of_card_le hsub (hmax k hak)
        have hbR : b ∈ R := by
          rw [heq]
          exact mem_remaining.mpr ⟨hbF, hbk⟩
        exact hbj (mem_remaining.mp hbR).2
      obtain ⟨w, hwR, hwk⟩ := hex
      have : 1 ≤ σ k := by
        rw [hσk, ← hwk]
        exact Finset.single_le_sum (fun w _ => hnn w k) hwR
      rw [hak, hbk]
      linarith
    · rw [hak, hbk]
      have := hσnn k
      linarith
  have hzj : z j = 0 := by
    rw [hzk, hbj1, haj, hσk, Finset.sum_eq_zero fun w hw => (mem_remaining.mp hw).2]
    norm_num
  have hzR : z ∈ span ℝ (v '' (R : Set W)) := by
    refine span_mono ?_ (hgen z hzspan hznn)
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨w, ?_, rfl⟩
    have hwF : w ∈ F := hF w fun k hk => by
      have hzk0 : z k ≠ 0 := fun h0 => hk (hw k h0)
      rw [hzk] at hzk0
      by_cases hbk : v b k = 0
      · by_cases hak : v a k = 0
        · rw [hbk, hak] at hzk0
          have hσ0 : σ k ≠ 0 := by simpa using hzk0
          rw [hσk] at hσ0
          obtain ⟨u, huR, huk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hσ0
          exact ⟨u, remaining_subset v F j huR, huk⟩
        · exact ⟨a, haF, hak⟩
      · exact ⟨b, hbF, hbk⟩
    exact mem_remaining.mpr ⟨hwF, hw j hzj⟩
  have hb : v b = (z - σ) + v a := by
    rw [hz]
    abel
  rw [hb]
  exact add_mem (hRS (sub_mem hzR hσS)) haS

theorem exists_tight_counterexample {v : W → A → ℝ} (h01 : ∀ w j, v w j = 0 ∨ v w j = 1)
    (hsep : ∀ a b, a ≠ b → ∃ j, v a j = 1 ∧ v b j = 0)
    (hgen : ∀ z ∈ span ℝ (Set.range v), (∀ j, 0 ≤ z j) →
      z ∈ span ℝ (v '' {w | ∀ j, z j = 0 → v w j = 0}))
    {F : Finset W} (hF : SupportClosed v F) (hcard : 1 < F.card) (g : W) :
    ∃ j, v g j = 1 ∧ (remaining v F j).Nonempty ∧
      spanFinrank v F ≤ spanFinrank v (remaining v F j) + 1 := by
  classical
  by_cases hgF : g ∈ F
  · obtain ⟨b, hbF, hbg⟩ := Finset.exists_mem_ne hcard g
    obtain ⟨k₀, hgk₀, hbk₀⟩ := hsep g b hbg.symm
    have hK : (univ.filter fun k => v g k = 1).Nonempty := ⟨k₀, by simpa using hgk₀⟩
    obtain ⟨j, hjK, hjmax⟩ := Finset.exists_max_image _ (fun k => (remaining v F k).card) hK
    have hgj : v g j = 1 := by simpa using hjK
    have hmax : ∀ k, v g k = 1 → (remaining v F k).card ≤ (remaining v F j).card :=
      fun k hk => hjmax k (by simpa using hk)
    have hrem : (remaining v F j).Nonempty := by
      rw [← Finset.card_pos]
      have h1 : 0 < (remaining v F k₀).card :=
        Finset.card_pos.mpr ⟨b, mem_remaining.mpr ⟨hbF, hbk₀⟩⟩
      exact lt_of_lt_of_le h1 (hmax k₀ hgk₀)
    refine ⟨j, hgj, hrem, ?_⟩
    rw [← spanFinrank_remaining_add_one hgj]
    exact Submodule.finrank_mono (span_le_sup_of_maximal h01 hgen hF hgF hgj hmax)
  · have hex : ∃ j, v g j ≠ 0 ∧ ∀ w ∈ F, v w j = 0 := by
      by_contra hno
      push Not at hno
      exact hgF (hF g hno)
    obtain ⟨j, hgj, hFj⟩ := hex
    have hrem : remaining v F j = F := by
      ext w
      rw [mem_remaining]
      exact ⟨fun h => h.1, fun h => ⟨h, hFj w h⟩⟩
    refine ⟨j, (h01 g j).resolve_left hgj, ?_, ?_⟩
    · rw [hrem]
      exact Finset.card_pos.mp (by omega)
    · rw [hrem]
      omega

theorem spanFinrank_le_of_solves {v : W → A → ℝ} (h01 : ∀ w j, v w j = 0 ∨ v w j = 1)
    (hsep : ∀ a b, a ≠ b → ∃ j, v a j = 1 ∧ v b j = 0)
    (hgen : ∀ z ∈ span ℝ (Set.range v), (∀ j, 0 ≤ z j) →
      z ∈ span ℝ (v '' {w | ∀ j, z j = 0 → v w j = 0}))
    {F : Finset W} {q : ℕ} (h : Solves v F q) :
    SupportClosed v F → spanFinrank v F ≤ q + 1 := by
  induction h with
  | output hF =>
    intro _
    have := (spanFinrank_le_card v _).trans hF
    omega
  | @query F q g _ ih =>
    intro hF
    by_cases hcard : F.card ≤ 1
    · have := (spanFinrank_le_card v F).trans hcard
      omega
    · obtain ⟨j, hgj, hrem, hle⟩ := exists_tight_counterexample h01 hsep hgen hF (by omega) g
      have := ih j hgj hrem (supportClosed_remaining hF j)
      omega

end Rank

theorem subsetQueriesOnClosedSets : Statements.SubsetQueriesOnClosedSets := by
  intro W A _ v h01 hne hsep hgen F hF hcl
  have : Nonempty W := ⟨hF.choose⟩
  have h1 := one_le_spanFinrank hne hF
  constructor
  · show CounterexamplesSuffice v F (spanFinrank v F - 1)
    exact (solves_of_spanFinrank_le hne hsep _ F hF (by omega)).counterexamplesSuffice
  · rintro q ⟨T, hT⟩
    have := spanFinrank_le_of_solves h01 hsep hgen (solves_of_identifies T F q hT) hcl
    omega

end B0087
