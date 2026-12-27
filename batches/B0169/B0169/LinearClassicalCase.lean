module

public import B0055.ClassicalCase
public import B0169.BinomialSum
public import B0169.Restriction

@[expose] public section

namespace B0169

open Finset Function B0055 B0055.Statements B0169.FixedLength Labelling

open scoped Classical

variable {p : ℕ} [hpf : Fact p.Prime] {n : ℕ}

theorem exists_classical_binomialSum {D : ℕ} {bound : ℕ → ℕ}
    (hH : SymmetrisedProductsBound D bound) (hb : Monotone bound) (hD : 1 ≤ D)
    (P : (Fin n → ZMod p) → UnitAddCircle) (T : (Fin D → Fin n → ZMod p) → ZMod p)
    (L₀ : Finset (Module.Dual (ZMod p) (Fin n → ZMod p))) (N : ℕ)
    (hP : IsNonclassicalPoly D P) (hT : ∀ h x, cubeDiff P h x = toCircle p (T h))
    (hTd : DecompOn (kernel L₀) univ T N)
    (hcl : ∀ h : Fin D → Fin n → ZMod p, (∀ i, h i ∈ kernel L₀) → ∀ A : Finset (Fin D),
      A.card = p → (∀ i ∈ A, ∀ j ∈ A, h i = h j) → T h = 0) :
    ∃ (L : Finset (Module.Dual (ZMod p) (Fin n → ZMod p))) (Φ : BinomialSum (Fin n → ZMod p))
      (Lo : (Fin n → ZMod p) → UnitAddCircle),
      L₀ ⊆ L ∧ L.card + Φ.k ≤ L₀.card + bound N ∧ Φ.IsValid p D ∧
      IsNonclassicalPoly (D - 1) Lo ∧ ∀ x ∈ kernel L, P x = Lo x + Φ.toFun p x := by
  have hTm := isMultilinearOn_of_toCircle hT
  have hTs := isSymmetricOn_of_toCircle hT
  obtain ⟨L', Λ, hΛf, g, c, hLL', hcount, hg, hTeq⟩ := exists_decomposition_of_bound hH hb
    (some p) (fun q hq => (Option.some_injective _ hq).symm) T L₀ N hTm hTs
    (fun q hq => by
      obtain rfl : q = p := (Option.some_injective _ hq).symm
      exact hcl) hTd
  choose R hR hRtop using fun x => exists_integral (hg x).2.2.1 (hg x).2.2.2.1
    ((hg x).2.2.2.2 p rfl)
  have htop : ∀ x, topForm p (fun y => circleDiv p 1 (R x y)) (g x).1 = (g x).2 := by
    intro x
    funext h
    refine topForm_eq ((hR x).isNonclassicalPoly hpf.out.pos 0 |>.mono (by simp))
      (by have := (hg x).1; omega) (fun h y => hRtop x h y) h
  let M := (Fintype.piFinset fun _ : Λ => range (D + 1)).filter
    fun μ => ∑ x, μ x * (g x).1 = D
  let Q : (Λ → ℕ) → BinomialTerm (Fin n → ZMod p) := termOfCount R (fun x => (g x).1)
  have hsum2 : ∀ μ ∈ M, 2 ≤ ∑ x, μ x := by
    intro μ hμ
    have hsum := (mem_filter.1 hμ).2
    by_contra hlt
    rw [not_le] at hlt
    have hle : ∑ x, μ x * (g x).1 ≤ ∑ x, μ x * (D - 1) :=
      sum_le_sum fun x _ => Nat.mul_le_mul_left _ (by have := (hg x).2.1; omega)
    rw [← sum_mul] at hle
    have h1 : ∑ x, μ x ≤ 1 := by omega
    have : (∑ x, μ x) * (D - 1) ≤ D - 1 := by nlinarith
    omega
  have hQv : ∀ μ ∈ M, (Q μ).IsValid p ∧ (Q μ).degreeBound p = D := by
    intro μ hμ
    have hsum := (mem_filter.1 hμ).2
    have hbud : ∑ i, (Q μ).m i * (Q μ).s i = D := by
      show ∑ i, μ ((univ.filter fun x => μ x ≠ 0).equivFin.symm i) *
        (g ((univ.filter fun x => μ x ≠ 0).equivFin.symm i)).1 = D
      rw [sum_termOfCount μ (fun x => (g x).1), hsum]
    refine ⟨⟨fun i => hR _, fun i => (hg _).1, fun i => ?_, ?_, le_rfl⟩, ?_⟩
    · have := ((univ.filter fun x => μ x ≠ 0).equivFin.symm i).2
      have := (mem_filter.1 this).2
      show 1 ≤ μ _
      omega
    · have hm : ∑ i, (Q μ).m i = ∑ x, μ x := by
        have := sum_termOfCount μ (fun _ => 1)
        simp only [mul_one] at this
        exact this
      rw [hm]
      exact hsum2 μ hμ
    · show ∑ i, (Q μ).m i * (Q μ).s i + (1 - 1) * (p - 1) = D
      rw [Nat.sub_self, zero_mul, add_zero, hbud]
  have hQtop : ∀ μ ∈ M, ∀ h : Fin D → Fin n → ZMod p, ∀ y,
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
    have hemb := congrFun (symmetrisedProduct_embedding (d := D) e g μ fun x hx => by
      by_contra hne
      exact hx ((univ.filter fun x => μ x ≠ 0).equivFin ⟨x, mem_filter.2 ⟨mem_univ _, hne⟩⟩)
        (by simp [e])) h
    rw [hge]
    exact congrArg (toCircle p) hemb.symm
  obtain ⟨π₂, -, hπ₂0, hπ₂id, -⟩ := exists_projection (K := ZMod p) L'
  let F : (Fin n → ZMod p) → UnitAddCircle := fun x =>
    P x - ∑ μ ∈ M, ((c μ).val : ℤ) • (Q μ).toFun p x
  have hF : ∀ h : Fin D → Fin n → ZMod p, (∀ i, h i ∈ kernel L') →
      ∀ y, cubeDiff F h y = 0 := by
    intro h hh y
    show cubeDiff (fun x => P x - ∑ μ ∈ M, ((c μ).val : ℤ) • (Q μ).toFun p x) h y = 0
    rw [cubeDiff_eq_mixedDiff, mixedDiff_sub, mixedDiff_sum, ← cubeDiff_eq_mixedDiff, hT,
      hTeq h hh]
    have hzs : ∀ μ ∈ M, mixedDiff (fun x => ((c μ).val : ℤ) • (Q μ).toFun p x) h univ y =
        ((c μ).val : ℤ) • toCircle p (symmetrisedProduct g μ h) := fun μ hμ => by
      rw [mixedDiff_zsmul, ← cubeDiff_eq_mixedDiff, hQtop μ hμ h y]
    rw [sum_congr rfl hzs, sub_eq_zero]
    rw [← sum_filter_of_ne (s := Fintype.piFinset fun _ : Λ => range (D + 1))
      (p := fun μ => ∑ x, μ x * (g x).1 = D) fun μ _ hne => by
      by_contra hμ
      exact hne (by rw [symmetrisedProduct_eq_zero g μ hμ h, mul_zero])]
    rw [toCircle_sum]
    refine sum_congr rfl fun μ _ => ?_
    rw [toCircle_mul, natCast_zsmul]
  let Lo : (Fin n → ZMod p) → UnitAddCircle := fun x => F (π₂ x)
  have hπ₂W : ∀ x, π₂ x ∈ kernel L' := fun x ℓ hℓ => hπ₂0 ℓ hℓ x
  have hLo : IsNonclassicalPoly (D - 1) Lo := by
    obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    intro h x
    show cubeDiff (fun y => F (π₂.toAddMonoidHom y)) h x = 0
    rw [cubeDiff_comp_hom]
    exact hF _ (fun i => hπ₂W _) _
  let eΛ : Fin (Fintype.card Λ) ≃ Λ := (Fintype.equivFin Λ).symm
  let eM : Fin M.card ≃ M := M.equivFin.symm
  let Φ : BinomialSum (Fin n → ZMod p) :=
    ⟨Fintype.card Λ, fun i => R (eΛ i), fun i => (g (eΛ i)).1, M.card,
      fun j i => (eM j).1 (eΛ i), fun _ => 1, fun j => ((c (eM j)).val : ℤ)⟩
  have hmono : ∀ (j : Fin M.card) (x : Fin n → ZMod p),
      Φ.monomial p j x = (Q (eM j)).toFun p x := by
    intro j x
    show circleDiv p 1 (∏ i, Ring.choose (R (eΛ i) x) ((eM j).1 (eΛ i))) =
      circleDiv p 1 (∏ a, Ring.choose (R ((univ.filter fun y => (eM j).1 y ≠ 0).equivFin.symm a)
        x) ((eM j).1 ((univ.filter fun y => (eM j).1 y ≠ 0).equivFin.symm a)))
    congr 1
    rw [Equiv.prod_comp eΛ (fun y => Ring.choose (R y x) ((eM j).1 y))]
    refine Eq.symm ((Equiv.prod_comp (univ.filter fun y => (eM j).1 y ≠ 0).equivFin.symm
      (fun y => Ring.choose (R y.1 x) ((eM j).1 y.1))).trans ?_)
    rw [prod_coe_sort (univ.filter fun y => (eM j).1 y ≠ 0)
      (fun y => Ring.choose (R y x) ((eM j).1 y))]
    refine prod_subset (subset_univ _) fun y _ hy => ?_
    have : (eM j).1 y = 0 := by simpa using hy
    rw [this, Ring.choose_zero_right]
  refine ⟨L', Φ, Lo, hLL', hcount, ⟨fun i => hR _, fun i => (hg _).1, fun j => ?_,
    fun _ => le_rfl, fun j => ?_⟩, ?_, fun x hx => ?_⟩
  · show 2 ≤ ∑ i, (eM j).1 (eΛ i)
    rw [Equiv.sum_comp eΛ (fun y => (eM j).1 y)]
    exact hsum2 _ (eM j).2
  · show ∑ i, (eM j).1 (eΛ i) * (g (eΛ i)).1 + (1 - 1) * (p - 1) ≤ D
    rw [Nat.sub_self, zero_mul, add_zero, Equiv.sum_comp eΛ (fun y => (eM j).1 y * (g y).1)]
    exact le_of_eq (mem_filter.1 (eM j).2).2
  · exact hLo
  · have hx' : π₂ x = x := hπ₂id x hx
    show P x = F (π₂ x) + ∑ j, Φ.z j • Φ.monomial p j x
    rw [hx']
    simp only [F, hmono]
    have h1 := Equiv.sum_comp eM (fun μ : M => ((c μ).val : ℤ) • (Q μ).toFun p x)
    rw [show (∑ j, Φ.z j • (Q (eM j)).toFun p x) =
      ∑ j, ((c (eM j)).val : ℤ) • (Q (eM j)).toFun p x from rfl, h1,
      sum_coe_sort M (fun μ => ((c μ).val : ℤ) • (Q μ).toFun p x)]
    abel

end B0169
