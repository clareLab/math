module

public import B0170.Closure.Gluing
public import B0170.Cone.SmallLabels
public import B0170.Transfer.Monogamy

@[expose] public section

namespace B0170

open B0047

section MinCut

variable {L : Type} [Fintype L] [DecidableEq L]

theorem IsMinCutTable.apply_compl {t : Finset L → ℝ} (ht : IsMinCutTable t) (S : Finset L) :
    t Sᶜ = t S := by
  obtain ⟨G, hG⟩ := ht
  have key : ∀ S : Finset L, t Sᶜ ≤ t S := by
    intro S
    obtain ⟨W, hW, hc⟩ := (hG S).1
    have h1 : t Sᶜ ≤ cutWeight G.w Wᶜ := (hG Sᶜ).2 ⟨Wᶜ, fun a => by
      rw [Finset.mem_compl, Finset.mem_compl, hW], rfl⟩
    rwa [cutWeight_compl G.symm, hc] at h1
  refine le_antisymm (key S) ?_
  have := key Sᶜ
  rwa [compl_compl] at this

theorem IsMinCutTable.strongly_subadditive {t : Finset L → ℝ} (ht : IsMinCutTable t)
    (P Q : Finset L) : t (P ∪ Q) + t (P ∩ Q) ≤ t P + t Q := by
  have hc : ∀ x x' : Fin 2 → Bool,
      ∑ j : Fin 2, 1 * (if ![x 0 && x 1, x 0 || x 1] j = ![x' 0 && x' 1, x' 0 || x' 1] j
        then 0 else 1) ≤ ∑ i : Fin 2, 1 * (if x i = x' i then 0 else 1) := by
    decide +kernel
  have hbd : ∀ p, (fun (x : Fin 2 → Bool) => ![x 0 && x 1, x 0 || x 1])
      (fun i => decide (p ∈ ![P, Q] i)) = fun j => decide (p ∈ ![P ∩ Q, P ∪ Q] j) := by
    intro p
    funext j
    fin_cases j <;> by_cases h1 : p ∈ P <;> by_cases h2 : p ∈ Q <;> simp [h1, h2]
  have h := le_of_contraction ![P, Q] ![P ∩ Q, P ∪ Q] (fun _ => 1) (fun _ => 1)
    (fun x => ![x 0 && x 1, x 0 || x 1]) hbd hc ht
  simp only [Fin.sum_univ_two, Nat.cast_one, one_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h
  linarith

omit [Fintype L] [DecidableEq L] in
theorem SatisfiesHolographicEntropyInequalities.eq_zero {t : Finset L → ℝ}
    (ht : SatisfiesHolographicEntropyInequalities t) {F : (Finset L → ℝ) → ℝ}
    (hF : IsLinearMap ℝ F) (h0 : ∀ s, IsMinCutTable s → F s = 0) : F t = 0 := by
  have h1 := ht F ⟨hF, fun s hs => (h0 s hs).ge⟩
  have h2 : 0 ≤ -F t := ht (fun s => -F s) ⟨⟨fun x y => by rw [hF.map_add]; ring,
    fun c x => by rw [hF.map_smul, smul_eq_mul, smul_eq_mul]; ring⟩,
    fun s hs => by show 0 ≤ -F s; rw [h0 s hs, neg_zero]⟩
  linarith

end MinCut

section Groupings

variable {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]

theorem bulk_properties_of_groupings (ι : Fin 4 ↪ L) {h : Finset V → ℝ}
    (hg : ∀ φ : V → L, SatisfiesHolographicEntropyInequalities (grouped h φ)) :
    IsSymTable h ∧ IsStronglySubadditive h ∧ SatisfiesMonogamy h := by
  refine ⟨⟨?_, fun W => ?_⟩, fun X Y => ?_, fun X Y Z hXY hXZ hYZ => ?_⟩
  · have e := SatisfiesHolographicEntropyInequalities.eq_zero (hg fun _ => ι 0)
      (F := fun t => t ∅) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ fun s hs => IsMinCutTable.apply_empty hs
    have e1 : (Finset.univ.filter fun _ : V => ι 0 ∈ (∅ : Finset L)) = ∅ := by
      ext v
      simp
    simp only [grouped, e1] at e
    exact e
  · obtain ⟨φ, hφ⟩ : ∃ φ : V → L, ∀ v, φ v = if v ∈ W then ι 0 else ι 1 := ⟨_, fun _ => rfl⟩
    have e := SatisfiesHolographicEntropyInequalities.eq_zero (hg φ)
      (F := fun t => t {ι 0}ᶜ - t {ι 0})
      ⟨fun _ _ => by simp only [Pi.add_apply]; ring,
        fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring⟩
      fun s hs => by simp only [IsMinCutTable.apply_compl hs, sub_self]
    have e1 : (Finset.univ.filter fun v => φ v ∈ ({ι 0} : Finset L)) = W := by
      ext v
      by_cases hv : v ∈ W <;> simp [hφ, hv]
    have e2 : (Finset.univ.filter fun v => φ v ∈ ({ι 0} : Finset L)ᶜ) = Wᶜ := by
      ext v
      by_cases hv : v ∈ W <;> simp [hφ, hv]
    simp only [grouped, e1, e2] at e
    linarith
  · obtain ⟨φ, hφ⟩ : ∃ φ : V → L, ∀ v, φ v =
        if v ∈ X then (if v ∈ Y then ι 1 else ι 0) else (if v ∈ Y then ι 2 else ι 3) :=
      ⟨_, fun _ => rfl⟩
    have e := hg φ (fun t => t {ι 0, ι 1} + t {ι 1, ι 2} - t ({ι 0, ι 1} ∪ {ι 1, ι 2}) -
        t ({ι 0, ι 1} ∩ {ι 1, ι 2}))
      ⟨⟨fun _ _ => by simp only [Pi.add_apply]; ring,
        fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring⟩,
        fun s hs => by
          have := IsMinCutTable.strongly_subadditive hs {ι 0, ι 1} {ι 1, ι 2}
          beta_reduce
          linarith⟩
    have e1 : (Finset.univ.filter fun v => φ v ∈ ({ι 0, ι 1} : Finset L)) = X := by
      ext v
      by_cases hx : v ∈ X <;> by_cases hy : v ∈ Y <;> simp [hφ, hx, hy]
    have e2 : (Finset.univ.filter fun v => φ v ∈ ({ι 1, ι 2} : Finset L)) = Y := by
      ext v
      by_cases hx : v ∈ X <;> by_cases hy : v ∈ Y <;> simp [hφ, hx, hy]
    have e3 : (Finset.univ.filter fun v => φ v ∈ ({ι 0, ι 1} ∪ {ι 1, ι 2} : Finset L)) =
        X ∪ Y := by
      ext v
      by_cases hx : v ∈ X <;> by_cases hy : v ∈ Y <;> simp [hφ, hx, hy]
    have e4 : (Finset.univ.filter fun v => φ v ∈ ({ι 0, ι 1} ∩ {ι 1, ι 2} : Finset L)) =
        X ∩ Y := by
      ext v
      by_cases hx : v ∈ X <;> by_cases hy : v ∈ Y <;> simp [hφ, hx, hy]
    simp only [grouped, e1, e2, e3, e4] at e
    linarith
  · obtain ⟨φ, hφ⟩ : ∃ φ : V → L, ∀ v, φ v =
        if v ∈ X then ι 0 else if v ∈ Y then ι 1 else if v ∈ Z then ι 2 else ι 3 :=
      ⟨_, fun _ => rfl⟩
    have e := hg φ (fun t => -tripartiteInfo t {ι 0} {ι 1} {ι 2})
      ⟨⟨fun _ _ => by simp only [tripartiteInfo, Pi.add_apply]; ring,
        fun _ _ => by simp only [tripartiteInfo, Pi.smul_apply, smul_eq_mul]; ring⟩,
        fun s hs => by
          have := mmi hs (X := {ι 0}) (Y := {ι 1}) (Z := {ι 2})
            (by simp) (by simp) (by simp)
          show 0 ≤ -tripartiteInfo s {ι 0} {ι 1} {ι 2}
          simp only [tripartiteInfo, Finset.union_assoc] at this ⊢
          linarith⟩
    have dXY := Finset.disjoint_left.mp hXY
    have dXZ := Finset.disjoint_left.mp hXZ
    have dYZ := Finset.disjoint_left.mp hYZ
    have pre : ∀ A B : Finset L, (Finset.univ.filter fun v => φ v ∈ A ∪ B) =
        (Finset.univ.filter fun v => φ v ∈ A) ∪ (Finset.univ.filter fun v => φ v ∈ B) := by
      intro A B
      ext v
      simp
    have p0 : (Finset.univ.filter fun v => φ v ∈ ({ι 0} : Finset L)) = X := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hφ]
      by_cases hx : v ∈ X
      · simp [hx]
      by_cases hy : v ∈ Y
      · simp [hx, hy]
      by_cases hz : v ∈ Z <;> simp [hx, hy, hz]
    have p1 : (Finset.univ.filter fun v => φ v ∈ ({ι 1} : Finset L)) = Y := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hφ]
      by_cases hx : v ∈ X
      · simp [hx, dXY hx]
      by_cases hy : v ∈ Y
      · simp [hx, hy]
      by_cases hz : v ∈ Z <;> simp [hx, hy, hz]
    have p2 : (Finset.univ.filter fun v => φ v ∈ ({ι 2} : Finset L)) = Z := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hφ]
      by_cases hx : v ∈ X
      · simp [hx, dXZ hx]
      by_cases hy : v ∈ Y
      · simp [hx, hy, dYZ hy]
      by_cases hz : v ∈ Z <;> simp [hx, hy, hz]
    simp only [grouped, tripartiteInfo, pre, p0, p1, p2] at e
    simp only [tripartiteInfo]
    linarith

end Groupings

section Props

variable {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]

theorem isMinCutTable_minGeneralizedEntropy_of_card_le_three {w : V ⊕ L → V ⊕ L → ℝ}
    (hL : Fintype.card L ≤ 3) (hs : ∀ u v, w u v = w v u) (hn : ∀ u v, 0 ≤ w u v)
    {h : Finset V → ℝ} (hP : IsSymTable h) (hS : IsStronglySubadditive h) :
    IsMinCutTable (minGeneralizedEntropy w h) := by
  have hH := isSymTable_minGeneralizedEntropy hs hn hP hS
  exact isMinCutTable_of_card_le_five (by omega) hH
    (minGeneralizedEntropy_subadditive hs hn hP hS) (monogamy_of_card_le_three hL hH)

theorem monogamy_transfer {w : V ⊕ L → V ⊕ L → ℝ} (hs : ∀ u v, w u v = w v u)
    (hn : ∀ u v, 0 ≤ w u v) {h : Finset V → ℝ} (hP : IsSymTable h)
    (hS : IsStronglySubadditive h) (hM : SatisfiesMonogamy h) :
    SatisfiesMonogamy (minGeneralizedEntropy w h) ∧
      (Fintype.card L ≤ 5 → IsMinCutTable (minGeneralizedEntropy w h)) := by
  have hM' := minGeneralizedEntropy_monogamy hs hn hP hS hM
  exact ⟨hM', fun hL => isMinCutTable_of_card_le_five hL
    (isSymTable_minGeneralizedEntropy hs hn hP hS)
    (minGeneralizedEntropy_subadditive hs hn hP hS) hM'⟩

theorem isMinCutTable_minGeneralizedEntropy_of_groupings {w : V ⊕ L → V ⊕ L → ℝ}
    (h4 : 4 ≤ Fintype.card L) (h5 : Fintype.card L ≤ 5) (hs : ∀ u v, w u v = w v u)
    (hn : ∀ u v, 0 ≤ w u v) {h : Finset V → ℝ}
    (hg : ∀ φ : V → L, SatisfiesHolographicEntropyInequalities (grouped h φ)) :
    IsMinCutTable (minGeneralizedEntropy w h) := by
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 4) (β := L)
    (by simpa using h4)
  obtain ⟨hP, hS, hM⟩ := bulk_properties_of_groupings ι hg
  exact (monogamy_transfer hs hn hP hS hM).2 h5

end Props

end B0170
