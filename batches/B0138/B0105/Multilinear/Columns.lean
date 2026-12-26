module

public import B0105.Multilinear.InnerApproximation
public import B0105.Multilinear.OuterApproximation
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

namespace B0105

open B0055
open B0057

open Finset Function Module
open scoped Classical BigOperators

noncomputable section

section Fibres

variable {K : Type*} [Field K] {V W : Type*} [AddCommGroup V] [Module K V] [Fintype V]
  [AddCommGroup W] [Module K W]

theorem card_fibre_eq_card_ker (L : V →ₗ[K] W) {w : W}
    (hw : w ∈ LinearMap.range L) : #{t | L t = w} = #{t | L t = 0} := by
  obtain ⟨t₀, rfl⟩ := hw
  refine card_nbij' (fun t => t - t₀) (fun t => t + t₀) (fun t ht => ?_) (fun t ht => ?_)
    (fun t _ => sub_add_cancel t t₀) (fun t _ => add_sub_cancel_right t t₀)
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht ⊢
    rw [map_sub, ht, sub_self]
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht ⊢
    rw [map_add, ht, zero_add]

theorem card_filter_comp_eq_mul [Fintype W] (L : V →ₗ[K] W) (P : W → Prop) :
    #{t | P (L t)} = #{w | P w ∧ w ∈ LinearMap.range L} * #{t | L t = 0} := by
  rw [card_eq_sum_card_fiberwise (f := L) (t := univ.filter fun w => P w ∧ w ∈ LinearMap.range L)
    fun t ht => by
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht ⊢
      exact ⟨ht, LinearMap.mem_range_self L t⟩]
  have hfib : ∀ w ∈ univ.filter (fun w => P w ∧ w ∈ LinearMap.range L),
      #{t ∈ univ.filter (fun t => P (L t)) | L t = w} = #{t | L t = 0} := by
    intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    rw [← card_fibre_eq_card_ker L hw.2]
    congr 1
    ext t
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hw.1, h⟩⟩
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul]

theorem card_filter_comp_eq_of_range_eq [Fintype W] {L L' : V →ₗ[K] W}
    (h : LinearMap.range L = LinearMap.range L') (P : W → Prop) :
    #{t | P (L t)} = #{t | P (L' t)} := by
  have hk : #{t | L t = 0} = #{t | L' t = 0} := by
    have e1 := card_filter_comp_eq_mul L fun _ => True
    have e2 := card_filter_comp_eq_mul L' fun _ => True
    rw [h] at e1
    have hpos : 0 < #{w | True ∧ w ∈ LinearMap.range L'} :=
      card_pos.2 ⟨0, mem_filter.2 ⟨mem_univ _, trivial, Submodule.zero_mem _⟩⟩
    have e3 : #{w | True ∧ w ∈ LinearMap.range L'} * #{t | L t = 0} =
        #{w | True ∧ w ∈ LinearMap.range L'} * #{t | L' t = 0} := by
      convert e1.symm.trans e2 using 4
    exact Nat.eq_of_mul_eq_mul_left hpos e3
  rw [card_filter_comp_eq_mul L P, card_filter_comp_eq_mul L' P, h, hk]

omit [Fintype V] in
theorem mem_range_iff_forall_sum_mul {r : ℕ} (L : V →ₗ[K] (Fin r → K)) (v : Fin r → K) :
    v ∈ LinearMap.range L ↔
      ∀ μ : Fin r → K, (∀ t, ∑ i, μ i * L t i = 0) → ∑ i, μ i * v i = 0 := by
  constructor
  · rintro ⟨t, rfl⟩ μ hμ
    exact hμ t
  · intro hv
    by_contra hnot
    obtain ⟨f, hfv, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    have hfμ : ∀ w, f w = ∑ i, (f fun j => if i = j then 1 else 0) * w i := fun w => by
      rw [LinearMap.pi_apply_eq_sum_univ f w]
      exact sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
    refine hfv ((hfμ v).trans (hv (fun i => f fun j => if i = j then 1 else 0) fun t => ?_))
    have hmem : f (L t) ∈ (LinearMap.range L).map f :=
      Submodule.mem_map_of_mem (LinearMap.mem_range_self L t)
    rw [hf, Submodule.mem_bot] at hmem
    exact (hfμ (L t)).symm.trans hmem

end Fibres

section Column

variable {K : Type*} [Field K] {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module K V]
  {H : Type*} [AddCommGroup H] [Module K H]

theorem IsMultiaffine.column {S : Finset ι} {f : (ι → V) → H} (hf : IsMultiaffine K S f)
    (c : ι) : IsMultiaffine K (S.erase c) (fun x t => f (update x c t)) := by
  refine ⟨fun x x' h => funext fun t => hf.1 _ _ fun i hi => ?_, fun d hd x => ?_⟩
  · by_cases hic : i = c
    · subst hic
      simp
    · rw [update_of_ne hic, update_of_ne hic]
      exact h i (mem_erase.2 ⟨hic, hi⟩)
  · obtain ⟨hdc, hdS⟩ := mem_erase.1 hd
    choose φ hφ using fun t => hf.2 d hdS (update x c t)
    refine ⟨LinearMap.pi fun t => φ t, fun s => funext fun t => ?_⟩
    simp only [Pi.add_apply, LinearMap.pi_apply]
    rw [update_comm hdc, hφ t s, update_comm hdc]

def columnDifference (c : ι) (f : (ι → V) → H) (x : ι → V) : V → H :=
  fun t => f (update x c t) - f (update x c 0)

theorem isMultiaffine_columnDifference {S : Finset ι} {f : (ι → V) → H}
    (hf : IsMultiaffine K S f) (c : ι) : IsMultiaffine K (S.erase c) (columnDifference c f) := by
  let P : (V → H) →ₗ[K] (V → H) :=
    LinearMap.pi fun _ : V => LinearMap.proj (R := K) (φ := fun _ : V => H) 0
  have h := (hf.column c).sub ((hf.column c).linearMap_comp P)
  have e : columnDifference c f = fun x => (fun t => f (update x c t)) -
      P (fun t => f (update x c t)) := by
    funext x t
    simp [columnDifference, P]
  rw [e]
  exact h

end Column

def DenseColumnsWith (k C : ℕ) : Prop :=
  ∀ (K V ι : Type) [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]
    [Fintype ι] [DecidableEq ι] (I : Finset ι) (c : ι) (G : Finset ((ι → V) → K))
    (E : Set (ι → V)) (θ : ℝ) (e : ℕ), I.card = k → c ∈ I → (∀ g ∈ G, IsMultiaffine K I g) →
    IsSaturated G E →
    ∃ F : Finset ((ι → V) → K), F.card ≤ polyBound C (G.card + e) ∧
      (∀ f ∈ F, IsMultiaffine K (I.erase c) f) ∧
      ∃ Y Y' : Set (ι → V), IsSaturated F Y ∧ IsSaturated F Y' ∧
        (∀ x ∈ Y, θ * Fintype.card V ≤ #{t | update x c t ∈ E}) ∧
        (∀ x, θ * Fintype.card V ≤ #{t | update x c t ∈ E} → x ∈ Y') ∧
        #{x | x ∈ Y' ∧ x ∉ Y} * Fintype.card K ^ e ≤ Fintype.card (ι → V)

theorem denseColumnsWith_of_innerApproxWith {m Cin : ℕ} (hIn : InnerApproxWith m Cin) :
    ∃ C, DenseColumnsWith (m + 1) C := by
  refine ⟨1 + (Cin * (1 + 2) ^ Cin + 2 * Cin) + (1 * 2 + 1 + 2),
    fun K V ι _ _ _ _ _ _ _ I c G E θ e hI hc hG hE => ?_⟩
  set r := G.card with hr
  let g : Fin r → (ι → V) → K := fun i => (G.equivFin.symm i).1
  have hgG : ∀ i, g i ∈ G := fun i => (G.equivFin.symm i).2
  have hGg : ∀ f ∈ G, ∃ i, g i = f := fun f hf => ⟨G.equivFin ⟨f, hf⟩, by simp [g]⟩
  have hgI : ∀ i, IsMultiaffine K I (g i) := fun i => hG _ (hgG i)
  have hcI : (I.erase c).card = m := by rw [card_erase_of_mem hc, hI, Nat.add_sub_cancel]
  let B : Fin r → (ι → V) → V → K := fun i => columnDifference c (g i)
  have hBapply : ∀ i x t, B i x t = g i (update x c t) - g i (update x c 0) :=
    fun i x t => rfl
  have hB : ∀ i, IsMultiaffine K (I.erase c) (B i) := fun i =>
    isMultiaffine_columnDifference (hgI i) c
  choose φ hφ using fun (i : Fin r) (x : ι → V) => (hgI i).2 c hc x
  let L : (ι → V) → V →ₗ[K] (Fin r → K) := fun x => LinearMap.pi fun i => φ i x
  have hBL : ∀ i x t, B i x t = L x t i := fun i x t => by
    rw [hBapply, hφ i x t]
    simp [L]
  have hzero : ∀ (μ : Fin r → K) x, (∑ i, μ i • B i x = 0) ↔ ∀ t, ∑ i, μ i * L x t i = 0 := by
    intro μ x
    rw [funext_iff]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hBL]
  let Q : (Fin r → K) → Prop := fun v => ∃ z ∈ E, ∀ i, g i z = v i
  have hEQ : ∀ y, y ∈ E ↔ Q fun i => g i y := fun y =>
    ⟨fun hy => ⟨y, hy, fun i => rfl⟩, fun ⟨z, hz, hzy⟩ => hE z y (fun f hf => by
      obtain ⟨i, rfl⟩ := hGg f hf
      exact hzy i) hz⟩
  have hshift : ∀ y t, (fun i => g i (update y c t)) = fun i => g i (update y c 0) + L y t i :=
    fun y t => funext fun i => by
      rw [← hBL, hBapply]
      abel
  have hcount : ∀ x x', (∀ i, g i (update x c 0) = g i (update x' c 0)) →
      (∀ μ : Fin r → K, (∑ i, μ i • B i x = 0) ↔ (∑ i, μ i • B i x' = 0)) →
      #{t | update x c t ∈ E} = #{t | update x' c t ∈ E} := by
    intro x x' ha hM
    have hrange : LinearMap.range (L x) = LinearMap.range (L x') := by
      ext v
      rw [mem_range_iff_forall_sum_mul, mem_range_iff_forall_sum_mul]
      exact forall_congr' fun μ => by rw [← hzero, ← hzero, hM μ]
    have h := card_filter_comp_eq_of_range_eq hrange
      (fun w => Q fun i => g i (update x' c 0) + w i)
    have e1 : #{t | update x c t ∈ E} =
        #{t | (fun w => Q fun i => g i (update x' c 0) + w i) (L x t)} := by
      congr 1
      ext t
      simp only [mem_filter, mem_univ, true_and]
      rw [hEQ, hshift]
      simp only [ha]
    have e2 : #{t | update x' c t ∈ E} =
        #{t | (fun w => Q fun i => g i (update x' c 0) + w i) (L x' t)} := by
      congr 1
      ext t
      simp only [mem_filter, mem_univ, true_and]
      rw [hEQ, hshift]
    rw [e1, e2]
    convert h
  obtain ⟨F₂, hF₂card, hF₂m, hF₂μ⟩ := hIn K V ι (V → K) (I.erase c) r B (e + r + 1) hcI hB
  choose D hDs hDZ hDerr using hF₂μ
  obtain ⟨h, hh⟩ := exists_outer_approximation (K := K) (H := V → K) B (e + r + 1)
  let τ : Fin r × Fin (r + (e + r + 1)) → (ι → V) → K := fun p x => h (B p.1 x) p.2
  let F₁ : Finset ((ι → V) → K) := univ.image fun i x => g i (update x c 0)
  let F₃ : Finset ((ι → V) → K) := univ.image τ
  let F := F₁ ∪ F₂ ∪ F₃
  let Good : (ι → V) → Prop := fun x => ∀ μ, x ∈ D μ ↔ h (∑ i, μ i • B i x) = 0
  have hF₁ : ∀ x x', (∀ f ∈ F, f x = f x') → ∀ i, g i (update x c 0) = g i (update x' c 0) :=
    fun x x' hxx' i => hxx' (fun x => g i (update x c 0))
      (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i))))
  have hF₂ : ∀ x x', (∀ f ∈ F, f x = f x') → ∀ f ∈ F₂, f x = f x' :=
    fun x x' hxx' f hf => hxx' f (mem_union_left _ (mem_union_right _ hf))
  have hF₃ : ∀ x x', (∀ f ∈ F, f x = f x') → ∀ μ : Fin r → K,
      h (∑ i, μ i • B i x) = h (∑ i, μ i • B i x') := by
    intro x x' hxx' μ
    have hi : ∀ i, h (B i x) = h (B i x') := fun i => funext fun j =>
      hxx' (τ (i, j)) (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
    simp only [map_sum, map_smul, hi]
  have hDiff : ∀ x x', (∀ f ∈ F, f x = f x') → ∀ μ, x ∈ D μ ↔ x' ∈ D μ := fun x x' hxx' μ =>
    ⟨hDs μ x x' (hF₂ x x' hxx'), hDs μ x' x (hF₂ x' x fun f hf => (hxx' f hf).symm)⟩
  have hGood : ∀ x x', (∀ f ∈ F, f x = f x') → (Good x ↔ Good x') := fun x x' hxx' =>
    forall_congr' fun μ => by rw [hDiff x x' hxx' μ, hF₃ x x' hxx' μ]
  have hMx : ∀ x, Good x → ∀ μ : Fin r → K, (∑ i, μ i • B i x = 0 ↔ x ∈ D μ) := fun x hx μ =>
    ⟨fun h0 => (hx μ).2 (by rw [h0, map_zero]), fun hxD => hDZ μ x hxD⟩
  have hX : ∀ x x', (∀ f ∈ F, f x = f x') → Good x →
      #{t | update x c t ∈ E} = #{t | update x' c t ∈ E} := fun x x' hxx' hx =>
    hcount x x' (hF₁ x x' hxx') fun μ => by
      rw [hMx x hx μ, hMx x' ((hGood x x' hxx').1 hx) μ, hDiff x x' hxx' μ]
  refine ⟨F, ?_, ?_, {x | Good x ∧ θ * Fintype.card V ≤ #{t | update x c t ∈ E}},
    {x | ¬Good x ∨ θ * Fintype.card V ≤ #{t | update x c t ∈ E}}, ?_, ?_,
    fun x hx => hx.2, fun x hx => Or.inr hx, ?_⟩
  · have c1 : F₁.card ≤ r := card_image_le.trans (by rw [card_univ, Fintype.card_fin])
    have c3 : F₃.card ≤ r * (r + (e + r + 1)) := card_image_le.trans (by
      rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
    have hcard : F.card ≤ F₁.card + F₂.card + F₃.card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    have ha : r + (e + r + 1) ≤ polyBound 2 (r + e) := by
      unfold polyBound
      have : 1 + (r + e) ≤ (1 + (r + e)) ^ 2 := Nat.le_self_pow two_ne_zero _
      omega
    have hr' : r ≤ polyBound 1 (r + e) := by
      simp only [polyBound, pow_one, one_mul]
      omega
    have hp := polyBound_comp (C₂ := Cin) ha
    exact (hcard.trans (Nat.add_le_add (Nat.add_le_add c1 hF₂card) c3)).trans
      (polyBound_add (polyBound_add hr' hp) (polyBound_mul hr' ha))
  · intro f hf
    rcases mem_union.1 hf with hf | hf
    · rcases mem_union.1 hf with hf | hf
      · obtain ⟨i, -, rfl⟩ := mem_image.1 hf
        exact ((hgI i).column c).linearMap_comp (LinearMap.proj (0 : V))
      · exact hF₂m f hf
    · obtain ⟨p, -, rfl⟩ := mem_image.1 hf
      exact (hB p.1).linearMap_comp ((LinearMap.proj p.2).comp h)
  · intro x x' hxx' hx
    obtain ⟨hg, hxX⟩ := hx
    refine ⟨(hGood x x' hxx').1 hg, ?_⟩
    rw [← hX x x' hxx' hg]
    exact hxX
  · intro x x' hxx' hx
    show ¬Good x' ∨ θ * Fintype.card V ≤ #{t | update x' c t ∈ E}
    by_cases hg : Good x
    · rcases hx with hx | hx
      · exact absurd hg hx
      · right
        rw [← hX x x' hxx' hg]
        exact hx
    · left
      exact fun hg' => hg ((hGood x x' hxx').2 hg')
  · have hsub : ∀ x, ¬Good x → ∃ μ : Fin r → K,
        (∑ i, μ i • B i x ≠ 0 ∧ h (∑ i, μ i • B i x) = 0) ∨
          (∑ i, μ i • B i x = 0 ∧ x ∉ D μ) := by
      intro x hx
      obtain ⟨μ, hμ⟩ := not_forall.1 hx
      refine ⟨μ, ?_⟩
      by_cases hD : x ∈ D μ
      · exact absurd (iff_of_true hD (by rw [hDZ μ x hD, map_zero])) hμ
      · by_cases h0 : ∑ i, μ i • B i x = 0
        · exact Or.inr ⟨h0, hD⟩
        · refine Or.inl ⟨h0, ?_⟩
          by_contra hne
          exact hμ (iff_of_false hD hne)
    let O : (Fin r → K) → Finset (ι → V) := fun μ =>
      univ.filter fun x => ∑ i, μ i • B i x ≠ 0 ∧ h (∑ i, μ i • B i x) = 0
    let P : (Fin r → K) → Finset (ι → V) := fun μ =>
      univ.filter fun x => ∑ i, μ i • B i x = 0 ∧ x ∉ D μ
    have h2 : ∀ μ, (#(O μ) + #(P μ)) * Fintype.card K ^ (e + r + 1) ≤
        2 * Fintype.card (ι → V) := fun μ => by
      have a1 : #(O μ) * Fintype.card K ^ (e + r + 1) ≤ Fintype.card (ι → V) :=
        le_trans (Nat.mul_le_mul_right _ (card_le_card fun x hx => by
          simp only [O, mem_filter, mem_univ, true_and] at hx ⊢
          exact hx)) (hh μ)
      have a2 : #(P μ) * Fintype.card K ^ (e + r + 1) ≤ Fintype.card (ι → V) :=
        le_trans (Nat.mul_le_mul_right _ (card_le_card fun x hx => by
          simp only [P, mem_filter, mem_univ, true_and] at hx ⊢
          exact hx)) (hDerr μ)
      rw [add_mul]
      omega
    have h3 : (∑ μ : Fin r → K, (#(O μ) + #(P μ))) * Fintype.card K ^ (e + r + 1) ≤
        Fintype.card K ^ r * (2 * Fintype.card (ι → V)) := by
      calc (∑ μ : Fin r → K, (#(O μ) + #(P μ))) * Fintype.card K ^ (e + r + 1) =
            ∑ μ : Fin r → K, (#(O μ) + #(P μ)) * Fintype.card K ^ (e + r + 1) := sum_mul _ _ _
        _ ≤ ∑ _μ : Fin r → K, 2 * Fintype.card (ι → V) := sum_le_sum fun μ _ => h2 μ
        _ = Fintype.card K ^ r * (2 * Fintype.card (ι → V)) := by
            simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
    suffices hs : ∀ n : ℕ, n ≤ ∑ μ : Fin r → K, (#(O μ) + #(P μ)) →
        n * Fintype.card K ^ e ≤ Fintype.card (ι → V) by
      refine hs _ (le_trans (card_le_card fun x hx => ?_) (card_biUnion_le.trans
        (sum_le_sum fun μ _ => card_union_le (O μ) (P μ))))
      simp only [mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
      have hg : ¬Good x := fun hg => hx.2 ⟨hg, hx.1.resolve_left (not_not.2 hg)⟩
      obtain ⟨μ, hμ⟩ := hsub x hg
      simp only [mem_biUnion, mem_univ, true_and, mem_union, O, P, mem_filter]
      exact ⟨μ, hμ⟩
    intro n hn
    have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
    have hqr : 0 < Fintype.card K ^ r * 2 := Nat.mul_pos (pow_pos Fintype.card_pos r) two_pos
    refine Nat.le_of_mul_le_mul_left ?_ hqr
    calc Fintype.card K ^ r * 2 * (n * Fintype.card K ^ e) =
          n * (Fintype.card K ^ e * Fintype.card K ^ r * 2) := by ring
      _ ≤ n * (Fintype.card K ^ e * Fintype.card K ^ r * Fintype.card K) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq2)
      _ = n * Fintype.card K ^ (e + r + 1) := by rw [pow_add, pow_add, pow_one]
      _ ≤ (∑ μ : Fin r → K, (#(O μ) + #(P μ))) * Fintype.card K ^ (e + r + 1) :=
          Nat.mul_le_mul_right _ hn
      _ ≤ Fintype.card K ^ r * (2 * Fintype.card (ι → V)) := h3
      _ = Fintype.card K ^ r * 2 * Fintype.card (ι → V) := by ring

end

end B0105
