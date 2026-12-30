module

public import B0193.Algebra.Avoidance
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Order.Filter.AtTopBot.Finite

public section

namespace B0193

open Filter

theorem eventually_notMem {K V : Type} [Field K] [CharZero K] [AddCommGroup V]
    [Module K V] (S : Submodule K V) (x y : V) (p : ℕ) (hp : 0 < p)
    (h : x ∉ S ∨ y ∉ S) :
    ∀ᶠ n : ℕ in atTop, x + ((p * n.factorial : ℕ) : K) • y ∉ S := by
  by_cases hy : y ∈ S
  · apply Eventually.of_forall
    exact fun n hx => (h.resolve_right (not_not.mpr hy))
      (by simpa using S.sub_mem hx (S.smul_mem ((p * n.factorial : ℕ) : K) hy))
  by_cases he : ∃ k : ℕ, x + (k : K) • y ∈ S
  · obtain ⟨k, hk⟩ := he
    filter_upwards [eventually_gt_atTop k] with n hn
    intro hm
    have hl := hn.trans_le (n.self_le_factorial.trans (Nat.le_mul_of_pos_left _ hp))
    have hz : (↑(p * n.factorial) : K) - k ≠ 0 :=
      sub_ne_zero.mpr (Nat.cast_injective.ne hl.ne')
    have hs := S.sub_mem hm hk
    rw [add_sub_add_left_eq_sub, ← sub_smul] at hs
    exact hy ((S.smul_mem_iff hz).mp hs)
  · exact Eventually.of_forall fun _ h' => he ⟨_, h'⟩

theorem exists_coordinate {K : Type} [Field K] {d : ℕ}
    (S : Submodule K (Fin d → K)) (h : S ≠ ⊤) :
    ∃ l : Fin d, Pi.single l (1 : K) ∉ S := by
  by_contra! hh
  apply h
  refine eq_top_iff.mpr fun x _ => ?_
  rw [← Finset.univ_sum_single x]
  apply S.sum_mem
  intro i _
  have hx : Pi.single i (x i) = x i • (Pi.single i (1 : K) : Fin d → K) := by
    ext j
    by_cases hj : j = i <;> simp [hj]
  rw [hx]
  exact S.smul_mem _ (hh i)

theorem exponentVector_add (p : ℕ) [Fact p.Prime] {d : ℕ} (i l : Fin d)
    (a : Fin d → ℕ) (k : ℕ) :
    exponentVector p i (fun j => a j + if l = j then k else 0) =
      exponentVector p i a + ((p * k : ℕ) : Padic p) • Pi.single l (1 : Padic p) := by
  ext j
  by_cases hj : j = l
  · subst j
    simp [exponentVector, mul_add, add_assoc]
  · simp [exponentVector, hj, Ne.symm hj]

theorem exists_generator_avoiding_subspaces (p d : ℕ) [hp : Fact p.Prime]
    (s : Set (Ideal (Series p d))) (hs : s.Finite) (i : Fin d)
    (h : ∀ P ∈ s, P.IsPrime ∧
      (P.height < d ∨ ((p : Series p d) ∈ P ∧ P.height < (d : ENat) + 1)))
    (U : Set (Submodule (Padic p) (Fin d → Padic p))) (hu : U.Finite)
    (hn : ∀ V ∈ U, V ≠ ⊤) :
    ∃ a : Fin d → ℕ, (∀ P ∈ s, generatorProduct p i a - 1 ∉ P) ∧
      ∀ V ∈ U, exponentVector p i a ∉ V := by
  classical
  induction U, hu using Set.Finite.induction_on with
  | empty =>
    obtain ⟨a, ha⟩ := exists_generator_avoiding p d s hs i h
    exact ⟨a, ha, by simp⟩
  | @insert V U _ hu ih =>
    obtain ⟨a, ha, hv⟩ := ih (fun W hW => hn W (Set.mem_insert_of_mem _ hW))
    obtain ⟨l, hl⟩ := exists_coordinate V (hn V (Set.mem_insert _ _))
    let b := fun (n : ℕ) (j : Fin d) => a j + if l = j then n.factorial else 0
    have hb : ∀ᶠ n in atTop, ∀ P ∈ s, generatorProduct p i (b n) - 1 ∉ P := by
      rw [eventually_all_finite hs]
      intro P hP
      have := (h P hP).1
      let π := Ideal.Quotient.mk P
      have hx : π (generatorProduct p i a) ≠ 1 := by
        intro he
        apply ha P hP
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one]
        exact sub_eq_zero.mpr he
      filter_upwards [eventually_product_ne_one _ (π (1 + MvPowerSeries.X l))
        p hp.out.pos (Or.inl hx)] with n hn'
      intro he
      apply hn'
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero] at he
      unfold b at he
      rwa [generatorProduct_add, map_mul, map_pow] at he
    have hw : ∀ᶠ n in atTop, ∀ W ∈ insert V U, exponentVector p i (b n) ∉ W := by
      rw [eventually_all_finite (hu.insert V)]
      intro W hW
      have he : exponentVector p i a ∉ W ∨ Pi.single l (1 : Padic p) ∉ W := by
        rcases Set.mem_insert_iff.mp hW with rfl | h'
        · exact Or.inr hl
        · exact Or.inl (hv W h')
      unfold b
      simp only [exponentVector_add]
      exact eventually_notMem W _ _ p hp.out.pos he
    obtain ⟨n, hn'⟩ := (hb.and hw).exists
    exact ⟨b n, hn'⟩

theorem extend_avoiding (p d : ℕ) [Fact p.Prime] (s : Set (Ideal (Series p d)))
    (hs : s.Finite) (i : Fin d)
    (h : ∀ P ∈ s, P.IsPrime ∧
      (P.height < d ∨ ((p : Series p d) ∈ P ∧ P.height < (d : ENat) + 1)))
    (U : Set (Submodule (Padic p) (Fin d → Padic p))) (hu : U.Finite)
    (A : Submodule (Padic p) (Fin d → Padic p)) (ha : Module.finrank (Padic p) A < d)
    (hd : ∀ V ∈ U, Disjoint A V ∧
      Module.finrank (Padic p) A + Module.finrank (Padic p) V < d) :
    ∃ a : Fin d → ℕ, (∀ P ∈ s, generatorProduct p i a - 1 ∉ P) ∧
      let B := Submodule.span (Padic p) {exponentVector p i a} ⊔ A
      Module.finrank (Padic p) B = Module.finrank (Padic p) A + 1 ∧
      ∀ V ∈ U, Disjoint B V := by
  let W := insert A ((fun V => A ⊔ V) '' U)
  have hw : W.Finite := (hu.image _).insert _
  have hn : ∀ V ∈ W, V ≠ ⊤ := by
    intro V hV
    have hlt : Module.finrank (Padic p) V < d := by
      rcases Set.mem_insert_iff.mp hV with rfl | ⟨B, hb, rfl⟩
      · exact ha
      · exact (A.finrank_add_le_finrank_add_finrank B).trans_lt (hd B hb).2
    intro he
    rw [he, finrank_top, Module.finrank_pi, Fintype.card_fin] at hlt
    exact (lt_irrefl _ hlt)
  obtain ⟨a, hP, hV⟩ := exists_generator_avoiding_subspaces p d s hs i h W hw hn
  have hx := hV A (Set.mem_insert _ _)
  have hdj := Submodule.disjoint_span_singleton_of_notMem hx
  refine ⟨a, hP, ?_, ?_⟩
  · have he := A.finrank_sup_add_finrank_inf_eq
      (Submodule.span (Padic p) {exponentVector p i a})
    rw [hdj.eq_bot, finrank_bot, add_zero, finrank_span_singleton
      (show exponentVector p i a ≠ 0 from fun e => hx (e ▸ A.zero_mem)), sup_comm] at he
    exact he
  · intro V hv
    have hnot := hV (A ⊔ V) (Set.mem_insert_of_mem _ ⟨V, hv, rfl⟩)
    exact (hd V hv).1.disjoint_sup_left_of_disjoint_sup_right
      (Submodule.disjoint_span_singleton_of_notMem hnot).symm

end B0193
