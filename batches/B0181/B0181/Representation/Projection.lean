module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

noncomputable section

namespace B0181

open Module Submodule

variable {K : Type} [DivisionRing K]

theorem exists_forall_notMem [Infinite K] {V : Type} [AddCommGroup V] [Module K V]
    (𝒲 : Finset (Submodule K V)) (h : ∀ W ∈ 𝒲, W ≠ ⊤) : ∃ v : V, ∀ W ∈ 𝒲, v ∉ W := by
  classical
  induction 𝒲 using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert W₀ 𝒲 hW₀ ih =>
    obtain ⟨v, hv⟩ := ih fun W hW => h W (Finset.mem_insert_of_mem hW)
    obtain ⟨w, hw⟩ : ∃ w, w ∉ W₀ := by
      by_contra hc
      push Not at hc
      exact h W₀ (Finset.mem_insert_self _ _) (eq_top_iff.2 fun x _ => hc x)
    have hsub : ∀ W ∈ insert W₀ 𝒲, ∀ c c' : K, v + c • w ∈ W → v + c' • w ∈ W → c = c' := by
      intro W hW c c' hc hc'
      by_contra hne
      have hdiff : (c - c') • w ∈ W := by
        have := W.sub_mem hc hc'
        rwa [show v + c • w - (v + c' • w) = (c - c') • w by rw [sub_smul]; abel] at this
      have hwW : w ∈ W := by
        have := W.smul_mem (c - c')⁻¹ hdiff
        rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul] at this
      have hvW : v ∈ W := by
        have := W.sub_mem hc (W.smul_mem c hwW)
        rwa [add_sub_cancel_right] at this
      rcases Finset.mem_insert.1 hW with rfl | hW'
      · exact hw hwW
      · exact hv W hW' hvW
    have hfin : {c : K | ∃ W ∈ insert W₀ 𝒲, v + c • w ∈ W}.Finite := by
      refine Set.Finite.subset ((insert W₀ 𝒲).finite_toSet.biUnion fun W hW =>
        Set.Subsingleton.finite (s := {c : K | v + c • w ∈ W})
          fun c hc c' hc' => hsub W hW c c' hc hc') ?_
      rintro c ⟨W, hW, hc⟩
      exact Set.mem_biUnion hW hc
    obtain ⟨c, hc⟩ := hfin.infinite_compl.nonempty
    exact ⟨v + c • w, fun W hW hmem => hc ⟨W, hW, hmem⟩⟩

theorem finrank_span_image_le_ncard {V β : Type} [AddCommGroup V] [Module K V] [Finite β]
    (v : β → V) (S : Set β) : finrank K (span K (v '' S)) ≤ S.ncard := by
  have : Fintype S := Fintype.ofFinite S
  rw [Set.image_eq_range, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact finrank_range_le_card _

theorem exists_linearMap_linearIndepOn [Infinite K] {β : Type} [Finite β] (r : ℕ) :
    ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      finrank K V = n → ∀ v : β → V, ∃ f : V →ₗ[K] (Fin r → K),
        ∀ S : Set β, S.ncard ≤ r → LinearIndepOn K v S → LinearIndepOn K (f ∘ v) S := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ hV v
    obtain ⟨f, hf⟩ := (finrank_le_iff_exists_linearMap (R := K) (M := V)
      (M' := Fin r → K)).1 (by rw [hV]; exact Nat.zero_le _)
    exact ⟨f, fun S _ hS => hS.map' f (LinearMap.ker_eq_bot.2 hf)⟩
  | succ n ih =>
    intro V _ _ _ hV v
    by_cases hle : n + 1 ≤ r
    · obtain ⟨f, hf⟩ := (finrank_le_iff_exists_linearMap (R := K) (M := V)
        (M' := Fin r → K)).1 (by rw [hV, Module.finrank_fin_fun]; exact hle)
      exact ⟨f, fun S _ hS => hS.map' f (LinearMap.ker_eq_bot.2 hf)⟩
    · have hfin : (Set.range fun S : {S : Set β // S.ncard ≤ r} => span K (v '' S.1)).Finite :=
        Set.finite_range _
      obtain ⟨u, hu⟩ := exists_forall_notMem hfin.toFinset (by
        intro W hW
        rw [Set.Finite.mem_toFinset] at hW
        obtain ⟨⟨S, hS⟩, rfl⟩ := hW
        intro htop
        have htop' : span K (v '' S) = ⊤ := htop
        have h₁ := finrank_span_image_le_ncard (K := K) v S
        rw [htop', finrank_top, hV] at h₁
        omega)
      have hu' : ∀ S : Set β, S.ncard ≤ r → u ∉ span K (v '' S) := fun S hS =>
        hu _ (by rw [Set.Finite.mem_toFinset]; exact ⟨⟨S, hS⟩, rfl⟩)
      have hu0 : u ≠ 0 := by
        intro h0
        apply hu' ∅ (by simp)
        rw [h0]
        exact zero_mem _
      have hQ : finrank K (V ⧸ K ∙ u) = n := by
        have := Submodule.finrank_quotient_add_finrank (K ∙ u)
        rw [finrank_span_singleton hu0, hV] at this
        omega
      obtain ⟨g, hg⟩ := ih (V ⧸ K ∙ u) hQ ((K ∙ u).mkQ ∘ v)
      refine ⟨g ∘ₗ (K ∙ u).mkQ, fun S hS hvS => hg S hS ?_⟩
      have hdisj : Disjoint (span K (Set.range fun x : S => v x)) (LinearMap.ker (K ∙ u).mkQ) := by
        rw [Submodule.ker_mkQ, Submodule.disjoint_span_singleton]
        intro hmem
        exact (hu' S hS (by rwa [Set.image_eq_range])).elim
      exact hvS.map hdisj

end B0181
