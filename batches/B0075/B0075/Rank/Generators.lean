module

public import B0075.Rank.Symmetrise
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace B0075

open Finset Function

open scoped Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

theorem exists_generators (W : Set V) (hW : (0 : V) ∈ W) (n : ℕ) :
    ∀ (J : Finset (Fin d)), J.card ≤ n →
    ∀ {ι : Type} [Fintype ι] (t : ι → Term K V d) (π : Finset (Finset (Fin d))),
    (∀ a, (t a).IsPartitionProduct J) → IsPartition J π → (∀ a, weight (t a).P ≤ weight π) →
    (∀ h, (∀ i, h i ∈ W) → ∑ a, (t a).eval h = 0) →
    ∃ (κ : Type) (_ : Fintype κ) (g : κ → Finset (Fin d) × ((Fin d → V) → K)),
      Fintype.card κ + 1 ≤ (Fintype.card ι + 1) ^ n ∧
      (∀ j, IsMultilinearOn (g j).1 (g j).2 ∧ DecompOn W (g j).1 (g j).2 (Fintype.card ι)) ∧
      ∀ ψ : Finset (Fin d) → Module.Dual K ((Fin d → V) → K), (∀ j, ψ (g j).1 (g j).2 = 0) →
        ∑ a ∈ univ.filter (fun a => (t a).P = π), (t a).c * ∏ B ∈ π, ψ B ((t a).f B) = 0 := by
  have hgen : ∀ {q m S N X : ℕ}, q ≤ N → m ≤ N → 1 ≤ X → S + m ≤ m * X →
      q + S + 1 ≤ X * (N + 1) := by
    intro q m S N X hq hm hX hS
    nlinarith
  have hempty : ∀ (e : ℕ) {ι : Type} [Fintype ι] (t : ι → Term K V d)
      (π : Finset (Finset (Fin d))),
      (∀ a, (t a).IsPartitionProduct ∅) → IsPartition ∅ π →
      (∀ h, (∀ i, h i ∈ W) → ∑ a, (t a).eval h = 0) →
      ∃ (κ : Type) (_ : Fintype κ) (g : κ → Finset (Fin d) × ((Fin d → V) → K)),
        Fintype.card κ + 1 ≤ (Fintype.card ι + 1) ^ e ∧
        (∀ j, IsMultilinearOn (g j).1 (g j).2 ∧ DecompOn W (g j).1 (g j).2 (Fintype.card ι)) ∧
        ∀ ψ : Finset (Fin d) → Module.Dual K ((Fin d → V) → K), (∀ j, ψ (g j).1 (g j).2 = 0) →
          ∑ a ∈ univ.filter (fun a => (t a).P = π), (t a).c * ∏ B ∈ π, ψ B ((t a).f B) = 0 := by
    intro e ι _ t π hv hπ hrel
    refine ⟨Empty, inferInstance, Empty.elim, by simpa using Nat.one_le_pow _ _ (by omega),
      fun j => j.elim, fun ψ _ => ?_⟩
    have hπ0 := hπ.eq_empty_of_empty
    have hP0 : ∀ a, (t a).P = ∅ := fun a => (hv a).part.eq_empty_of_empty
    have h0 := hrel 0 fun _ => hW
    rw [hπ0]
    simp only [Term.eval, hP0, prod_empty, mul_one] at h0
    simp only [hP0, prod_empty, mul_one, filter_true_of_mem (fun a _ => trivial)]
    simpa using h0
  induction n with
  | zero =>
    intro J hJ ι _ t π hv hπ _ hrel
    have : J = ∅ := card_eq_zero.1 (by omega)
    subst this
    exact hempty _ t π hv hπ hrel
  | succ n ih =>
    intro J hJ ι _ t π hv hπ hw hrel
    by_cases hJe : J = ∅
    · subst hJe
      exact hempty _ t π hv hπ hrel
    have hπne : π.Nonempty := by
      obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hJe
      obtain ⟨B, hB, -⟩ := (hπ.mem_iff i).1 hi
      exact ⟨B, hB⟩
    obtain ⟨I, hIπ, hImax⟩ := exists_max_image π Finset.card hπne
    have hIne : I.Nonempty := hπ.nonempty I hIπ
    have hIJ : I ⊆ J := hπ.subset hIπ
    let T1 := univ.filter fun a => I ∈ (t a).P
    have hT1 : ∀ a ∈ T1, I ∈ (t a).P := fun a ha => (mem_filter.1 ha).2
    have hno : ∀ a, I ∉ (t a).P → ∀ B ∈ (t a).P, ¬I ⊆ B := by
      intro a ha B hB hIB
      have hBI : B ≠ I := fun h => ha (h ▸ hB)
      have hlt : I.card < B.card := card_lt_card (ssubset_of_subset_of_ne hIB hBI.symm)
      have := weight_lt_of_large_block hπ hImax hB hlt
      exact absurd (hw a) (not_le.2 this)
    let Y := {y : Fin d → V // ∀ i, y i ∈ W}
    let A : T1 → (Fin d → V) → K := fun a => (t a.1).f I
    let Bf : T1 → (Fin d → V) → K := fun a y =>
      (t a.1).c * ∏ B ∈ (t a.1).P.erase I, (t a.1).f B y
    let u : Y → (Fin d → V) → K := fun y => ∑ a : T1, Bf a y.1 • A a
    have hu : ∀ y, u y ∈ Submodule.span K (Set.range A) := fun y =>
      Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    obtain ⟨q, ys, φ, hq, hrep⟩ := exists_span_reps u A hu
    have hevG : ∀ (a : T1) (x y : Fin d → V),
        (t a.1).eval (I.piecewise x y) = Bf a y * A a x := by
      intro a x y
      rw [Term.eval_piecewise_of_subset (hv a.1) (hT1 a.1 a.2) subset_rfl]
      congr 1
      refine ((hv a.1).form I (hT1 a.1 a.2)).eq_of_eqOn _ _ fun i hi => ?_
      simp [Finset.piecewise, hi]
    have hu_eval : ∀ (y : Y) (x : Fin d → V), u y x = ∑ a : T1, Bf a y.1 * A a x := by
      intro y x
      simp only [u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hu_mult : ∀ y, IsMultilinearOn I (u y) := by
      intro y
      refine (IsMultilinearOn.sum univ fun a _ =>
        ((hv a.1).form I (hT1 a.1 a.2)).const_mul (Bf a y.1)).congr fun x => ?_
      rw [hu_eval]
    have hu_dec : ∀ y, DecompOn W I (u y) (Fintype.card ι) := by
      intro y
      let Rs := univ.filter fun a => ¬(I ∈ (t a).P)
      refine ⟨Rs, inferInstance, fun a => ((t a.1).slice I y.1).withCoeff
        (-((t a.1).slice I y.1).c), by rw [Fintype.card_coe]; exact card_le_univ _,
        fun a => ⟨?_, ?_⟩, fun x hx => ?_⟩
      · exact ((hv a.1).slice hIJ y.1).withCoeff _
      · exact Term.two_le_card_slice (hv a.1) hIJ hIne (hno a.1 (mem_filter.1 a.2).2) y.1
      · have hpw : ∀ i, I.piecewise x y.1 i ∈ W := fun i => by
          by_cases hi : i ∈ I
          · simp only [Finset.piecewise, hi, ↓reduceIte]; exact hx i
          · simp only [Finset.piecewise, hi, ↓reduceIte]; exact y.2 i
        have h1 := hrel _ hpw
        rw [← Finset.sum_filter_add_sum_filter_not univ (fun a => I ∈ (t a).P)] at h1
        rw [hu_eval]
        have e1 : ∑ a : T1, Bf a y.1 * A a x = ∑ a ∈ T1, (t a).eval (I.piecewise x y.1) := by
          rw [← Finset.sum_coe_sort T1]
          exact Finset.sum_congr rfl fun a _ => (hevG a x y.1).symm
        have e2 : ∑ a : Rs, (((t a.1).slice I y.1).withCoeff (-((t a.1).slice I y.1).c)).eval x
            = ∑ a ∈ Rs, -(t a).eval (I.piecewise x y.1) := by
          rw [← Finset.sum_coe_sort Rs]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Term.eval_withCoeff, ← Term.eval_slice (hv a.1) I y.1 x, Term.eval]
          ring
        rw [e1, e2, Finset.sum_neg_distrib]
        exact eq_neg_of_add_eq_zero_left h1
    let Φ : Module.Dual K ((Fin d → V) → K) →ₗ[K] (T1 → K) :=
      { toFun := fun ψ a => ψ (A a)
        map_add' := fun ψ ψ' => by funext a; simp
        map_smul' := fun c ψ => by funext a; simp }
    let Ann : Submodule K (Module.Dual K ((Fin d → V) → K)) :=
      ⨅ l : Fin q, LinearMap.ker (Module.Dual.eval K ((Fin d → V) → K) (u (ys l)))
    have hAnn : ∀ ψ, ψ ∈ Ann ↔ ∀ l, ψ (u (ys l)) = 0 := by
      intro ψ
      simp [Ann, Submodule.mem_iInf, LinearMap.mem_ker]
    let 𝒜 := Ann.map Φ
    let m := Module.finrank K 𝒜
    let bas := Module.finBasis K 𝒜
    have hbas : ∀ j : Fin m, ∃ ψ ∈ Ann, Φ ψ = (bas j : T1 → K) := fun j =>
      Submodule.mem_map.1 (bas j).2
    choose ψs hψsA hψs using hbas
    have hm : m ≤ Fintype.card T1 := by
      have := Submodule.finrank_le 𝒜
      rwa [Module.finrank_fintype_fun_eq_card] at this
    have hrelj : ∀ j : Fin m, ∀ h, (∀ i, h i ∈ W) → ∑ a : T1,
        (⟨(t a.1).P.erase I, (t a.1).f, (t a.1).c * ψs j (A a)⟩ : Term K V d).eval h = 0 := by
      intro j y hy
      have hz : ψs j (u ⟨y, hy⟩) = 0 := by
        rw [hrep ⟨y, hy⟩, map_sum]
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [map_smul, (hAnn _).1 (hψsA j) l, smul_zero]
      rw [← hz]
      simp only [u, map_sum, map_smul, smul_eq_mul, Term.eval, Bf]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    have hIH : ∀ j : Fin m, ∃ (κ : Type) (_ : Fintype κ)
        (g : κ → Finset (Fin d) × ((Fin d → V) → K)),
        Fintype.card κ + 1 ≤ (Fintype.card T1 + 1) ^ n ∧
        (∀ k, IsMultilinearOn (g k).1 (g k).2 ∧ DecompOn W (g k).1 (g k).2 (Fintype.card T1)) ∧
        ∀ ψ : Finset (Fin d) → Module.Dual K ((Fin d → V) → K), (∀ k, ψ (g k).1 (g k).2 = 0) →
          ∑ a ∈ univ.filter (fun a : T1 => (t a.1).P.erase I = π.erase I),
            ((t a.1).c * ψs j (A a)) * ∏ B ∈ π.erase I, ψ B ((t a.1).f B) = 0 := by
      intro j
      have hcard : (J \ I).card ≤ n := by
        rw [card_sdiff_of_subset hIJ]; have := hIne.card_pos; omega
      exact ih (J \ I) hcard (fun a : T1 =>
        (⟨(t a.1).P.erase I, (t a.1).f, (t a.1).c * ψs j (A a)⟩ : Term K V d)) (π.erase I)
        (fun a => ⟨(hv a.1).part.erase (hT1 a.1 a.2), fun B hB =>
          (hv a.1).form B (mem_of_mem_erase hB)⟩) (hπ.erase hIπ)
        (fun a => by
          have h1 := weight_erase (hT1 a.1 a.2)
          have h2 := weight_erase hIπ
          have h3 := hw a.1
          show weight ((t a.1).P.erase I) ≤ weight (π.erase I)
          omega) (hrelj j)
    choose κs hκs gs hgc hgv hgψ using hIH
    refine ⟨Fin q ⊕ Σ j : Fin m, κs j, inferInstance,
      Sum.elim (fun l => (I, u (ys l))) (fun p => gs p.1 p.2), ?_, ?_, ?_⟩
    · have hT1c : Fintype.card T1 ≤ Fintype.card ι := by
        rw [Fintype.card_coe]; exact card_le_univ _
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
      have hX : 1 ≤ (Fintype.card ι + 1) ^ n := Nat.one_le_pow _ _ (by omega)
      have hsum : ∑ j : Fin m, Fintype.card (κs j) + m ≤ m * (Fintype.card ι + 1) ^ n := by
        calc ∑ j : Fin m, Fintype.card (κs j) + m = ∑ j : Fin m, (Fintype.card (κs j) + 1) := by
              rw [Finset.sum_add_distrib]; simp
          _ ≤ ∑ _j : Fin m, (Fintype.card ι + 1) ^ n :=
              Finset.sum_le_sum fun j _ => (hgc j).trans (Nat.pow_le_pow_left (by omega) _)
          _ = m * (Fintype.card ι + 1) ^ n := by simp
      rw [pow_succ]
      exact hgen (hq.trans hT1c) (hm.trans hT1c) hX hsum
    · intro j
      rcases j with l | ⟨j, k⟩
      · exact ⟨hu_mult (ys l), hu_dec (ys l)⟩
      · obtain ⟨h1, h2⟩ := hgv j k
        refine ⟨h1, h2.mono ?_⟩
        rw [Fintype.card_coe]; exact card_le_univ _
    · intro ψ hψ
      have hψI : ψ I ∈ Ann := (hAnn _).2 fun l => hψ (Sum.inl l)
      have hΦ : Φ (ψ I) ∈ 𝒜 := Submodule.mem_map_of_mem hψI
      let β := bas.repr ⟨Φ (ψ I), hΦ⟩
      have hβ : ∀ a : T1, ψ I (A a) = ∑ j, β j * ψs j (A a) := by
        intro a
        have h1 := congrArg (fun z : 𝒜 => (z : T1 → K) a) (bas.sum_repr ⟨Φ (ψ I), hΦ⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, ← hψs] at h1
        exact h1.symm
      have hzero : ∀ j : Fin m, ∑ a ∈ univ.filter (fun a : T1 => (t a.1).P.erase I = π.erase I),
          ((t a.1).c * ψs j (A a)) * ∏ B ∈ π.erase I, ψ B ((t a.1).f B) = 0 :=
        fun j => hgψ j ψ fun k => hψ (Sum.inr ⟨j, k⟩)
      have hset : (univ.filter fun a => (t a).P = π) =
          (univ.filter (fun a : T1 => (t a.1).P.erase I = π.erase I)).map
            (Embedding.subtype _) := by
        ext a
        simp only [mem_filter, mem_univ, true_and, mem_map, Embedding.coe_subtype]
        constructor
        · intro ha
          exact ⟨⟨a, mem_filter.2 ⟨mem_univ _, ha ▸ hIπ⟩⟩, by rw [ha], rfl⟩
        · rintro ⟨b, hb, rfl⟩
          rw [← insert_erase (hT1 b.1 b.2), hb, insert_erase hIπ]
      rw [hset, sum_map]
      have e1 : ∀ b ∈ univ.filter (fun a : T1 => (t a.1).P.erase I = π.erase I),
          (t (Embedding.subtype _ b)).c * ∏ B ∈ π, ψ B ((t (Embedding.subtype _ b)).f B) =
          ∑ j, β j * (((t b.1).c * ψs j (A b)) * ∏ B ∈ π.erase I, ψ B ((t b.1).f B)) := by
        intro b _
        simp only [Embedding.coe_subtype]
        rw [← mul_prod_erase π _ hIπ, hβ b, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [A]
        ring
      rw [sum_congr rfl e1, Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.mul_sum, hzero j, mul_zero]

end B0075
