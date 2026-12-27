module

public import B0055.Integration
public import B0055.Projection
public import Mathlib.Data.Multiset.Fintype

@[expose] public section

namespace B0055

open Finset Function Statements Labelling

open scoped Classical

theorem card_filter_sum_le_pow {Λ : Type} [Fintype Λ] (D E : ℕ) :
    ((Fintype.piFinset fun _ : Λ => range E).filter (fun μ => ∑ x, μ x ≤ D)).card ≤
      (Fintype.card Λ + 1) ^ D := by
  let s := (Fintype.piFinset fun _ : Λ => range E).filter (fun μ => ∑ x, μ x ≤ D)
  let w : (Λ → ℕ) → Fin D → Option Λ :=
    fun μ k => (∑ x, μ x • ({x} : Multiset Λ)).toList[(k : ℕ)]?
  have hlen : ∀ μ ∈ s, (∑ x, μ x • ({x} : Multiset Λ)).toList.length ≤ D := by
    intro μ hμ
    rw [Multiset.length_toList, Multiset.card_sum]
    simpa using (mem_filter.1 hμ).2
  have hinj : Set.InjOn w s := by
    intro μ hμ ν hν hw
    have hl : (∑ x, μ x • ({x} : Multiset Λ)).toList = (∑ x, ν x • ({x} : Multiset Λ)).toList := by
      apply List.ext_getElem?
      intro k
      by_cases hk : k < D
      · exact congrFun hw ⟨k, hk⟩
      · rw [List.getElem?_eq_none (by have := hlen μ hμ; omega),
          List.getElem?_eq_none (by have := hlen ν hν; omega)]
    have hm := congrArg (fun l : List Λ => (l : Multiset Λ)) hl
    simp only [Multiset.coe_toList] at hm
    funext x
    have := congrArg (Multiset.count x) hm
    simpa [Multiset.count_sum', Multiset.count_nsmul, Multiset.count_singleton] using this
  calc s.card ≤ (univ : Finset (Fin D → Option Λ)).card :=
        card_le_card_of_injOn w (fun _ _ => mem_coe.2 (mem_univ _)) hinj
    _ = (Fintype.card Λ + 1) ^ D := by simp [Fintype.card_option]

theorem symmetrisedProduct_eq_zero {K V Λ : Type} [Field K] [AddCommGroup V] [Module K V]
    [Fintype Λ] {d : ℕ} (g : Λ → Form K V) (μ : Λ → ℕ) (hμ : ∑ x, μ x * (g x).1 ≠ d)
    (h : Fin d → V) : symmetrisedProduct g μ h = 0 := by
  unfold symmetrisedProduct
  refine sum_eq_zero fun L hL => ?_
  obtain ⟨hP, hc⟩ := (mem_filter.1 hL).2
  by_contra hne
  have hsz : ∀ B x, L B = some x → B.card = (g x).1 := by
    intro B x hB
    by_contra hc'
    exact hne (labelEval_eq_zero_of_card_ne _ hB hc' h)
  apply hμ
  have h1 := sum_elim_eq_sum_count L (fun x => (g x).1)
  rw [hc] at h1
  simp only [smul_eq_mul] at h1
  rw [← h1]
  have h2 : ∀ B, (L B).elim 0 (fun x => (g x).1) = if B ∈ L.supp then B.card else 0 := by
    intro B
    cases hB : L B with
    | none => simp [mem_supp, hB]
    | some x => simp [mem_supp, hB, hsz B x hB]
  simp only [h2]
  rw [← sum_filter, show univ.filter (· ∈ L.supp) = L.supp by ext; simp, hP.sum_card, card_univ,
    Fintype.card_fin]

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}

noncomputable def termOfCount {Λ : Type} [Fintype Λ] (R : Λ → (Fin n → ZMod p) → ℤ)
    (k μ : Λ → ℕ) : BinomialTerm (Fin n → ZMod p) :=
  ⟨(univ.filter fun x => μ x ≠ 0).card,
    fun i => R ((univ.filter fun x => μ x ≠ 0).equivFin.symm i),
    fun i => k ((univ.filter fun x => μ x ≠ 0).equivFin.symm i),
    fun i => μ ((univ.filter fun x => μ x ≠ 0).equivFin.symm i), 1⟩

theorem sum_termOfCount {Λ : Type} [Fintype Λ] (μ : Λ → ℕ) (f : Λ → ℕ) :
    ∑ i, μ ((univ.filter fun x => μ x ≠ 0).equivFin.symm i) *
      f ((univ.filter fun x => μ x ≠ 0).equivFin.symm i) = ∑ x, μ x * f x := by
  have h1 := Equiv.sum_comp (univ.filter fun x => μ x ≠ 0).equivFin.symm
    (fun x : (univ.filter fun x => μ x ≠ 0) => μ x * f x)
  rw [h1]
  refine (sum_coe_sort (univ.filter fun x => μ x ≠ 0) (fun x => μ x * f x)).trans ?_
  exact sum_filter_of_ne fun x _ hx => by
    intro h0
    rw [h0, zero_mul] at hx
    exact hx rfl

theorem cubeDiff_comp_hom {V V' G : Type} [AddCommGroup V] [AddCommGroup V'] [AddCommGroup G]
    {k : ℕ} (L : V →+ V') (P : V' → G) (h : Fin k → V) (x : V) :
    cubeDiff (fun y => P (L y)) h x = cubeDiff P (fun i => L (h i)) (L x) := by
  simpa [cubeDiff_eq_mixedDiff] using mixedDiff_comp_add L 0 P h univ x

theorem exists_classical_terms (D : ℕ) : ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (n E : ℕ),
    E = D + 1 → ∀ (P : (Fin n → ZMod p) → UnitAddCircle) (T : (Fin E → Fin n → ZMod p) → ZMod p)
    (L₀ : Finset (Module.Dual (ZMod p) (Fin n → ZMod p))) (N : ℕ),
    IsNonclassicalPoly E P → (∀ h x, cubeDiff P h x = toCircle p (T h)) →
    DecompOn (kernel L₀) univ T N →
    (∀ h : Fin E → Fin n → ZMod p, (∀ i, h i ∈ kernel L₀) → ∀ A : Finset (Fin E),
      A.card = p → (∀ i ∈ A, ∀ j ∈ A, h i = h j) → T h = 0) →
    ∃ (L : Finset (Module.Dual (ZMod p) (Fin n → ZMod p))) (m : ℕ)
      (Q : Fin m → BinomialTerm (Fin n → ZMod p)) (z : Fin m → ℤ)
      (Lo : (Fin n → ZMod p) → UnitAddCircle),
      L₀ ⊆ L ∧ L.card ≤ L₀.card + polyBound C N ∧ m ≤ polyBound C N ∧
      (∀ j, (Q j).IsValid p ∧ (Q j).degreeBound p = E) ∧ IsNonclassicalPoly (E - 1) Lo ∧
      ∀ x ∈ kernel L, P x = Lo x + ∑ j, z j • (Q j).toFun p x := by
  obtain ⟨C₀, hC₀⟩ := exists_decomposition_of_decompOn (D + 1)
  refine ⟨C₀ + ((D + 2) * (1 + C₀) ^ (D + 2) + C₀ * (D + 2)),
    fun p hpf n E hE P T L₀ N hP hT hTd hcl => ?_⟩
  subst hE
  obtain ⟨π, -, hπ0, hπid, -⟩ := exists_projection (K := ZMod p) L₀
  have hπW : ∀ x, π x ∈ kernel L₀ := fun x ℓ hℓ => hπ0 ℓ hℓ x
  have hTm := isMultilinearOn_of_toCircle hT
  have hTs := isSymmetricOn_of_toCircle hT
  let T₁ : (Fin (D + 1) → Fin n → ZMod p) → ZMod p := fun h => T fun i => π (h i)
  have hT₁c : InClass (some p) univ T₁ := by
    intro q hq A _ hA h hconst
    obtain rfl : q = p := (Option.some_injective _ hq).symm
    exact hcl _ (fun i => hπW _) A hA fun i hi j hj => by rw [hconst i hi j hj]
  have hT₁d : DecompOn (kernel (∅ : Finset (Module.Dual (ZMod p) (Fin n → ZMod p)))) univ T₁ N :=
    hTd.comp_linear π fun x _ => hπW x
  obtain ⟨L', Λ, hΛf, g, c, -, hL', hΛc, hg, hTeq⟩ := hC₀ (ZMod p) (Fin n → ZMod p) (some p)
    (fun q hq => by
      obtain rfl : q = p := (Option.some_injective _ hq).symm
      exact ⟨ZMod.charP q, hpf.out⟩) T₁ ∅ N (hTm.comp_linear π) (hTs.comp_linear π) hT₁c hT₁d
  rw [card_empty, zero_add] at hL'
  choose R hR hRtop using fun x => exists_integral (hg x).2.2.1 (hg x).2.2.2.1
    ((hg x).2.2.2.2 p rfl)
  have htop : ∀ x, topForm p (fun y => circleDiv p 1 (R x y)) (g x).1 = (g x).2 := by
    intro x
    funext h
    refine topForm_eq ((hR x).isNonclassicalPoly hpf.out.pos 0 |>.mono (by simp))
      (by have := (hg x).1; omega) (fun h y => hRtop x h y) h
  let M := (Fintype.piFinset fun _ : Λ => range (D + 2)).filter
    fun μ => ∑ x, μ x * (g x).1 = D + 1
  let Q : (Λ → ℕ) → BinomialTerm (Fin n → ZMod p) := termOfCount R (fun x => (g x).1)
  have hQv : ∀ μ ∈ M, (Q μ).IsValid p ∧ (Q μ).degreeBound p = D + 1 := by
    intro μ hμ
    have hsum := (mem_filter.1 hμ).2
    have hbud : ∑ i, (Q μ).m i * (Q μ).s i = D + 1 := by
      show ∑ i, μ ((univ.filter fun x => μ x ≠ 0).equivFin.symm i) *
        (g ((univ.filter fun x => μ x ≠ 0).equivFin.symm i)).1 = D + 1
      rw [sum_termOfCount μ (fun x => (g x).1), hsum]
    refine ⟨⟨fun i => hR _, fun i => (hg _).1, fun i => ?_, ?_, le_rfl⟩, ?_⟩
    · have := ((univ.filter fun x => μ x ≠ 0).equivFin.symm i).2
      have := (mem_filter.1 this).2
      show 1 ≤ μ _
      omega
    · by_contra hlt
      rw [not_le] at hlt
      have hm : ∑ i, (Q μ).m i = ∑ x, μ x := by
        have := sum_termOfCount μ (fun _ => 1)
        simp only [mul_one] at this
        exact this
      rw [hm] at hlt
      have hle : ∑ x, μ x * (g x).1 ≤ ∑ x, μ x * D :=
        sum_le_sum fun x _ => Nat.mul_le_mul_left _ (by have := (hg x).2.1; omega)
      rw [← sum_mul] at hle
      have h1 : ∑ x, μ x ≤ 1 := by omega
      have : (∑ x, μ x) * D ≤ D := by nlinarith
      omega
    · show ∑ i, (Q μ).m i * (Q μ).s i + (1 - 1) * (p - 1) = D + 1
      rw [Nat.sub_self, zero_mul, add_zero, hbud]
  have hQtop : ∀ μ ∈ M, ∀ h : Fin (D + 1) → Fin n → ZMod p, ∀ y,
      cubeDiff ((Q μ).toFun p) h y = toCircle p (symmetrisedProduct g μ h) := by
    intro μ hμ h y
    rw [(hQv μ hμ).1.cubeDiff_eq (hQv μ hμ).2 h y,
      BinomialTerm.binomialTopForm_eq_symmetrisedProduct rfl (hQv μ hμ).2 h]
    let e : Fin (univ.filter fun x => μ x ≠ 0).card ↪ Λ :=
      (univ.filter fun x => μ x ≠ 0).equivFin.symm.toEmbedding.trans (Embedding.subtype _)
    have hge : (fun i => (⟨(Q μ).s i,
        topForm p (fun y => circleDiv p 1 ((Q μ).R i y)) ((Q μ).s i)⟩ :
        Form (ZMod p) (Fin n → ZMod p))) = g ∘ e := by
      funext i
      show (⟨(g (e i)).1, topForm p (fun y => circleDiv p 1 (R (e i) y)) (g (e i)).1⟩ :
        Form (ZMod p) (Fin n → ZMod p)) = g (e i)
      rw [htop]
    have hemb := congrFun (symmetrisedProduct_embedding (d := D + 1) e g μ fun x hx => by
      by_contra hne
      exact hx ((univ.filter fun x => μ x ≠ 0).equivFin ⟨x, mem_filter.2 ⟨mem_univ _, hne⟩⟩)
        (by simp [e])) h
    rw [hge]
    exact congrArg (toCircle p) hemb.symm
  obtain ⟨π₂, -, hπ₂0, hπ₂id, -⟩ := exists_projection (K := ZMod p) (L₀ ∪ L')
  let F : (Fin n → ZMod p) → UnitAddCircle := fun x =>
    P x - ∑ μ ∈ M, ((c μ).val : ℤ) • (Q μ).toFun p x
  have hF : ∀ h : Fin (D + 1) → Fin n → ZMod p, (∀ i, h i ∈ kernel (L₀ ∪ L')) →
      ∀ y, cubeDiff F h y = 0 := by
    intro h hh y
    have hh0 : ∀ i, h i ∈ kernel L₀ := fun i => kernel_anti subset_union_left (hh i)
    have hh' : ∀ i, h i ∈ kernel L' := fun i => kernel_anti subset_union_right (hh i)
    have hTT : T h = T₁ h := by
      show T h = T fun i => π (h i)
      congr 1
      funext i
      exact (hπid _ (hh0 i)).symm
    show cubeDiff (fun x => P x - ∑ μ ∈ M, ((c μ).val : ℤ) • (Q μ).toFun p x) h y = 0
    rw [cubeDiff_eq_mixedDiff, mixedDiff_sub, mixedDiff_sum, ← cubeDiff_eq_mixedDiff, hT,
      hTT, hTeq h hh']
    have hzs : ∀ μ ∈ M, mixedDiff (fun x => ((c μ).val : ℤ) • (Q μ).toFun p x) h univ y =
        ((c μ).val : ℤ) • toCircle p (symmetrisedProduct g μ h) := fun μ hμ => by
      rw [mixedDiff_zsmul, ← cubeDiff_eq_mixedDiff, hQtop μ hμ h y]
    rw [sum_congr rfl hzs, sub_eq_zero]
    rw [← sum_filter_of_ne (s := Fintype.piFinset fun _ : Λ => range (D + 2))
      (p := fun μ => ∑ x, μ x * (g x).1 = D + 1) fun μ _ hne => by
      by_contra hμ
      exact hne (by rw [symmetrisedProduct_eq_zero g μ hμ h, mul_zero])]
    rw [toCircle_sum]
    refine sum_congr rfl fun μ _ => ?_
    rw [toCircle_mul, natCast_zsmul]
  let Lo : (Fin n → ZMod p) → UnitAddCircle := fun x => F (π₂ x)
  have hπ₂W : ∀ x, π₂ x ∈ kernel (L₀ ∪ L') := fun x ℓ hℓ => hπ₂0 ℓ hℓ x
  have hLo : IsNonclassicalPoly D Lo := fun h x => by
    show cubeDiff (fun y => F (π₂.toAddMonoidHom y)) h x = 0
    rw [cubeDiff_comp_hom]
    exact hF _ (fun i => hπ₂W _) _
  have hMc : M.card ≤ polyBound ((D + 2) * (1 + C₀) ^ (D + 2) + C₀ * (D + 2)) N := by
    have h1 : M ⊆ (Fintype.piFinset fun _ : Λ => range (D + 2)).filter
        (fun μ => ∑ x, μ x ≤ D + 1) := by
      intro μ hμ
      refine mem_filter.2 ⟨(mem_filter.1 hμ).1, ?_⟩
      rw [← (mem_filter.1 hμ).2]
      exact sum_le_sum fun x _ => by
        have := (hg x).1
        nlinarith
    calc M.card ≤ (Fintype.card Λ + 1) ^ (D + 1) :=
          (card_le_card h1).trans (card_filter_sum_le_pow _ _)
      _ ≤ polyBound (D + 2) (Fintype.card Λ) := by
          rw [add_comm (Fintype.card Λ)]
          exact pow_le_polyBound _ _
      _ ≤ _ := polyBound_comp hΛc
  refine ⟨L₀ ∪ L', M.card, fun j => Q (M.equivFin.symm j),
    fun j => ((c (M.equivFin.symm j)).val : ℤ), Lo, subset_union_left, ?_, ?_,
    fun j => hQv _ (M.equivFin.symm j).2, by simpa using hLo, fun x hx => ?_⟩
  · exact (card_union_le _ _).trans (Nat.add_le_add_left (hL'.trans
      (polyBound_mono (by omega) le_rfl)) _)
  · exact hMc.trans (polyBound_mono (by omega) le_rfl)
  · have hx' : π₂ x = x := hπ₂id x hx
    show P x = F (π₂ x) + _
    rw [hx']
    simp only [F]
    have h1 := Equiv.sum_comp M.equivFin.symm (fun μ : M => ((c μ).val : ℤ) • (Q μ).toFun p x)
    rw [h1, sum_coe_sort M (fun μ => ((c μ).val : ℤ) • (Q μ).toFun p x)]
    abel

end B0055
