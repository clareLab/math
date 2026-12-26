module

public import B0139.Polarization.Triangular
public import B0139.Polarization.Block
public import B0139.Entropy.Conditional
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace B0139

open Finset Real Matrix B0061

section Weights

variable {J E : Type*} [Fintype J] [DecidableEq J] [Fintype E]

theorem prod_ite_ite {M : Type*} [CommMonoid M] {j₀ l₀ : J} (hne : j₀ ≠ l₀) (a b : J → M) :
    ∏ j, (if j = j₀ then a j else if j = l₀ then b j else 1) = a j₀ * b l₀ := by
  rw [← mul_prod_erase univ _ (mem_univ j₀), ← mul_prod_erase (univ.erase j₀) _
    (mem_erase.2 ⟨hne.symm, mem_univ l₀⟩), prod_eq_one fun j hj => ?_]
  · simp [hne.symm]
  · simp [ne_of_mem_erase hj, ne_of_mem_erase (mem_of_mem_erase hj)]

theorem sum_prod_mul_mul {w : E → ℝ} (hw : ∑ e, w e = 1) {j₀ l₀ : J} (hne : j₀ ≠ l₀)
    (f g : E → ℝ) :
    ∑ δ : J → E, (∏ j, w (δ j)) * (f (δ j₀) * g (δ l₀)) =
      (∑ e, w e * f e) * ∑ e, w e * g e := by
  have h1 : ∀ δ : J → E, (∏ j, w (δ j)) * (f (δ j₀) * g (δ l₀)) =
      ∏ j, w (δ j) * (if j = j₀ then f (δ j) else if j = l₀ then g (δ j) else 1) := by
    intro δ
    rw [prod_mul_distrib, prod_ite_ite hne]
  have h2 : ∀ j : J, ∑ e, w e * (if j = j₀ then f e else if j = l₀ then g e else 1) =
      if j = j₀ then ∑ e, w e * f e else if j = l₀ then ∑ e, w e * g e else 1 := by
    intro j
    split_ifs <;> simp [hw]
  rw [sum_congr rfl fun δ _ => h1 δ]
  rw [← Fintype.prod_sum (fun j e => w e * (if j = j₀ then f e else if j = l₀ then g e else 1))]
  rw [prod_congr rfl fun j _ => h2 j, prod_ite_ite hne]

end Weights

section Gain

variable {p : ℕ} [Fact p.Prime] {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
  {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] {d : ℕ}

def outputPair (Q : Matrix κ κ (ZMod p)) (y : κ) (S : Finset κ) (r : κ → ZMod p × 𝒴) :
    ZMod p × ((↥S → ZMod p) × (κ → 𝒴)) :=
  ((Q *ᵥ fun x => (r x).1) y, (fun x : ↥S => (Q *ᵥ fun x => (r x).1) x, fun x => (r x).2))

theorem sideEntropy_eq_outputPair (μ : ZMod p × 𝒴 → ℝ) (Q : Matrix κ κ (ZMod p)) (y : κ)
    (S : Finset κ) :
    sideEntropy μ Q (insert y S) = entropyNats (prodLaw fun _ : κ => μ) (outputPair Q y S) := by
  unfold sideEntropy setEntropy
  refine entropyNats_congr _ fun r r' => ?_
  rw [restrict_eq_iff]
  simp only [outputPair, Prod.mk.injEq, funext_iff, Subtype.forall]
  constructor
  · intro h
    refine ⟨?_, fun x hx => ?_, fun x => ?_⟩
    · simpa [sourceFamily_inl] using h (Sum.inl y) (by simp)
    · simpa [sourceFamily_inl] using h (Sum.inl x) (by simp [hx])
    · simpa [sourceFamily_inr] using h (Sum.inr x) (by simp)
  · rintro ⟨h1, h2, h3⟩ i hi
    rcases i with x | x
    · simp only [inl_mem_disjSum, mem_insert] at hi
      rcases hi with rfl | hx
      · simp [sourceFamily_inl, h1]
      · simp [sourceFamily_inl, h2 x hx]
    · simp [sourceFamily_inr, h3 x]

theorem sideEntropy_eq_outputPair_snd (μ : ZMod p × 𝒴 → ℝ) (Q : Matrix κ κ (ZMod p)) (y : κ)
    (S : Finset κ) :
    sideEntropy μ Q S =
      entropyNats (prodLaw fun _ : κ => μ) (fun r => (outputPair Q y S r).2) := by
  unfold sideEntropy setEntropy
  refine entropyNats_congr _ fun r r' => ?_
  rw [restrict_eq_iff]
  simp only [outputPair, Prod.mk.injEq, funext_iff, Subtype.forall]
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun x => ?_⟩
    · simpa [sourceFamily_inl] using h (Sum.inl x) (by simp [hx])
    · simpa [sourceFamily_inr] using h (Sum.inr x) (by simp)
  · rintro ⟨h2, h3⟩ i hi
    rcases i with x | x
    · simp only [inl_mem_disjSum] at hi
      simp [sourceFamily_inl, h2 x hi]
    · simp [sourceFamily_inr, h3 x]

omit [Fintype 𝒴] [DecidableEq 𝒴] [DecidableEq ι] in
theorem sourceFamily_block_iff {A : Matrix (Fin d) (Fin d) (ZMod p)} (hA : IsUnit A)
    {Q : Matrix κ κ (ZMod p)} {C : Matrix ι ι (ZMod p)} (e : Fin d × κ ≃ ι)
    (hC : ∀ i j, C (e i) (e j) = A i.1 j.1 * Q i.2 j.2) (y : κ) (S : Finset κ)
    (B : Finset (Fin d)) (η η' : Fin d → κ → ZMod p × 𝒴) :
    (∀ i ∈ ((univ ×ˢ S ∪ B ×ˢ {y}).map e.toEmbedding).disjSum univ,
        sourceFamily C (blockEquiv e _ η) i = sourceFamily C (blockEquiv e _ η') i) ↔
      ((∀ a ∈ B, (A *ᵥ fun j => (Q *ᵥ fun z => (η j z).1) y) a =
          (A *ᵥ fun j => (Q *ᵥ fun z => (η' j z).1) y) a) ∧
        (∀ b, ∀ x ∈ S, (Q *ᵥ fun z => (η b z).1) x = (Q *ᵥ fun z => (η' b z).1) x) ∧
        ∀ b x, (η b x).2 = (η' b x).2) := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA
  have hinj : ∀ v w : Fin d → ZMod p, A *ᵥ v = A *ᵥ w → v = w := fun v w h => by
    have := congrArg (fun u => A⁻¹ *ᵥ u) h
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet] using this
  have hV : ∀ (η : Fin d → κ → ZMod p × 𝒴) (a : Fin d) (x : κ),
      sourceFamily C (blockEquiv e _ η) (Sum.inl (e (a, x))) =
        Sum.inl ((A *ᵥ fun b => (Q *ᵥ fun z => (η b z).1) x) a) := fun η a x => by
    rw [sourceFamily_inl, mulVec_blockEquiv e hC]
    rfl
  have hY : ∀ (η : Fin d → κ → ZMod p × 𝒴) (a : Fin d) (x : κ),
      sourceFamily C (blockEquiv e _ η) (Sum.inr (e (a, x))) = Sum.inr (η a x).2 :=
    fun η a x => by rw [sourceFamily_inr, blockEquiv_apply]
  have hmemS : ∀ a x, x ∈ S →
      (Sum.inl (e (a, x)) : ι ⊕ ι) ∈ ((univ ×ˢ S ∪ B ×ˢ {y}).map e.toEmbedding).disjSum univ :=
    fun a x hx => inl_mem_disjSum.2 (mem_map_equiv.2 (by simp [hx]))
  have hmemB : ∀ a, a ∈ B →
      (Sum.inl (e (a, y)) : ι ⊕ ι) ∈ ((univ ×ˢ S ∪ B ×ˢ {y}).map e.toEmbedding).disjSum univ :=
    fun a ha => inl_mem_disjSum.2 (mem_map_equiv.2 (by simp [ha]))
  have hmemY : ∀ a x,
      (Sum.inr (e (a, x)) : ι ⊕ ι) ∈ ((univ ×ˢ S ∪ B ×ˢ {y}).map e.toEmbedding).disjSum univ :=
    fun a x => inr_mem_disjSum.2 (mem_univ _)
  constructor
  · intro h
    refine ⟨fun a ha => ?_, fun b x hx => ?_, fun b x => ?_⟩
    · have := h _ (hmemB a ha)
      rwa [hV, hV, Sum.inl.injEq] at this
    · have hv := hinj (fun b => (Q *ᵥ fun z => (η b z).1) x)
        (fun b => (Q *ᵥ fun z => (η' b z).1) x) (funext fun a => by
          have := h _ (hmemS a x hx)
          rwa [hV, hV, Sum.inl.injEq] at this)
      exact congrFun hv b
    · have := h _ (hmemY b x)
      rwa [hY, hY, Sum.inr.injEq] at this
  · rintro ⟨h1, h2, h3⟩ i hi
    obtain ⟨⟨a, x⟩, rfl⟩ | ⟨⟨a, x⟩, rfl⟩ :
        (∃ q, i = Sum.inl (e q)) ∨ ∃ q, i = Sum.inr (e q) := by
      rcases i with i | i
      · exact Or.inl ⟨e.symm i, by simp⟩
      · exact Or.inr ⟨e.symm i, by simp⟩
    · rw [hV, hV, Sum.inl.injEq]
      rw [inl_mem_disjSum, mem_map_equiv, Equiv.symm_apply_apply] at hi
      simp only [mem_union, mem_product, mem_univ, true_and, mem_singleton] at hi
      rcases hi with hx | ⟨ha, rfl⟩
      · exact congrArg (fun v => (A *ᵥ v) a) (funext fun b => h2 b x hx)
      · exact h1 a ha
    · rw [hY, hY, h3 a x]

theorem sideEntropy_block_insert (μ : ZMod p × 𝒴 → ℝ) {A : Matrix (Fin d) (Fin d) (ZMod p)}
    (hA : IsUnit A) {Q : Matrix κ κ (ZMod p)} {C : Matrix ι ι (ZMod p)} (e : Fin d × κ ≃ ι)
    (hC : ∀ i j, C (e i) (e j) = A i.1 j.1 * Q i.2 j.2) (y : κ) (S : Finset κ)
    (B : Finset (Fin d)) :
    sideEntropy μ C ((univ ×ˢ S ∪ B ×ˢ {y}).map e.toEmbedding) =
      entropyNats (prodLaw fun _ : Fin d => law (prodLaw fun _ : κ => μ) (outputPair Q y S))
        (fun ω => ((fun i : ↥B => (A *ᵥ fun j => (ω j).1) i), fun j => (ω j).2)) := by
  unfold sideEntropy setEntropy
  have h1 := entropyNats_comp_equiv (blockEquiv e (ZMod p × 𝒴)) (prodLaw fun _ : ι => μ)
    (fun ω => fun i : ↥(((univ ×ˢ S ∪ B ×ˢ {y}).map e.toEmbedding).disjSum univ) =>
      sourceFamily C ω i.1)
  have h2 := entropyNats_comp_eq (prodLaw fun _ : Fin d => prodLaw fun _ : κ => μ)
    (fun η j => outputPair Q y S (η j))
    (prodLaw fun _ : Fin d => law (prodLaw fun _ : κ => μ) (outputPair Q y S))
    (fun z => law_prodLaw (fun _ : Fin d => prodLaw fun _ : κ => μ)
      (fun _ => outputPair Q y S) z)
    (fun ω => ((fun i : ↥B => (A *ᵥ fun j => (ω j).1) i), fun j => (ω j).2))
  rw [← h1, ← h2, funext (prodLaw_blockEquiv e μ)]
  refine entropyNats_congr _ fun η η' => ?_
  rw [restrict_eq_iff, sourceFamily_block_iff hA e hC y S B η η']
  simp only [outputPair, Prod.mk.injEq, funext_iff, Subtype.forall]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun b => ⟨h2 b, h3 b⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun b => (h2 b).1, fun b => (h2 b).2⟩

theorem sideEntropy_block_insert_sub {μ : ZMod p × 𝒴 → ℝ} (hμ : IsLaw μ)
    {A : Matrix (Fin d) (Fin d) (ZMod p)} (hA : IsUnit A) {Q : Matrix κ κ (ZMod p)}
    {C : Matrix ι ι (ZMod p)} (e : Fin d × κ ≃ ι)
    (hC : ∀ i j, C (e i) (e j) = A i.1 j.1 * Q i.2 j.2) (y : κ) (S : Finset κ)
    (B : Finset (Fin d)) :
    sideEntropy μ C ((univ ×ˢ S ∪ B ×ˢ {y}).map e.toEmbedding) =
      sideEntropy μ C ((univ ×ˢ S).map e.toEmbedding) +
        ∑ δ : Fin d → ((↥S → ZMod p) × (κ → 𝒴)),
          (∏ j, marginalLaw (law (prodLaw fun _ : κ => μ) (outputPair Q y S)) (δ j)) *
            rowsEntropy (fun j => conditionalLaw
              (law (prodLaw fun _ : κ => μ) (outputPair Q y S)) (δ j)) A B := by
  set ρ := law (prodLaw fun _ : κ => μ) (outputPair Q y S) with hρdef
  have hρ : IsLaw ρ := isLaw_law (isLaw_prodLaw fun _ => hμ) _
  have h0 := sideEntropy_block_insert μ hA e hC y S ∅
  rw [empty_product, union_empty] at h0
  have h0' : entropyNats (prodLaw fun _ : Fin d => ρ)
      (fun ω => ((fun i : ↥(∅ : Finset (Fin d)) => (A *ᵥ fun j => (ω j).1) i),
        fun j => (ω j).2)) = entropyNats (prodLaw fun _ : Fin d => ρ) (fun ω j => (ω j).2) := by
    refine entropyNats_congr _ fun ω ω' => ?_
    simp only [Prod.mk.injEq, and_iff_right_iff_imp]
    exact fun _ => funext fun i => absurd i.2 (notMem_empty _)
  have h2 := entropyNats_pair_prodLaw hρ (fun u : Fin d → ZMod p => fun i : ↥B => (A *ᵥ u) i)
  rw [sideEntropy_block_insert μ hA e hC y S B, h0, h0']
  unfold rowsEntropy
  linarith

theorem defect_eq_of_add {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {G : Finset (α × β) → ℝ} {φ : Finset α → ℝ} {X : Finset (α × β)} {y : β}
    (h : ∀ B, G (X ∪ B ×ˢ {y}) = G X + φ B) (s : ℝ) :
    defect G s y X = bern s univ φ - s * φ univ := by
  unfold defect
  simp only [h]
  rw [bern_add, bern_const]
  ring

theorem defect_outputEntropy_eq {μ : ZMod p × 𝒴 → ℝ} (hμ : IsLaw μ)
    {A : Matrix (Fin d) (Fin d) (ZMod p)} (hA : IsUnit A) {Q : Matrix κ κ (ZMod p)}
    {C : Matrix ι ι (ZMod p)} (e : Fin d × κ ≃ ι)
    (hC : ∀ i j, C (e i) (e j) = A i.1 j.1 * Q i.2 j.2) (s : ℝ) (y : κ) (S : Finset κ) :
    defect (fun T => outputEntropy μ C (T.map e.toEmbedding)) s y (univ ×ˢ S) =
      (bern s univ (fun B => ∑ δ : Fin d → ((↥S → ZMod p) × (κ → 𝒴)),
          (∏ j, marginalLaw (law (prodLaw fun _ : κ => μ) (outputPair Q y S)) (δ j)) *
            rowsEntropy (fun j => conditionalLaw
              (law (prodLaw fun _ : κ => μ) (outputPair Q y S)) (δ j)) A B) -
        s * ∑ δ : Fin d → ((↥S → ZMod p) × (κ → 𝒴)),
          (∏ j, marginalLaw (law (prodLaw fun _ : κ => μ) (outputPair Q y S)) (δ j)) *
            rowsEntropy (fun j => conditionalLaw
              (law (prodLaw fun _ : κ => μ) (outputPair Q y S)) (δ j)) A univ) /
        Real.log p := by
  have hG : ∀ B : Finset (Fin d),
      outputEntropy μ C ((univ ×ˢ S ∪ B ×ˢ {y}).map e.toEmbedding) =
        outputEntropy μ C ((univ ×ˢ S).map e.toEmbedding) +
          (∑ δ : Fin d → ((↥S → ZMod p) × (κ → 𝒴)),
            (∏ j, marginalLaw (law (prodLaw fun _ : κ => μ) (outputPair Q y S)) (δ j)) *
              rowsEntropy (fun j => conditionalLaw
                (law (prodLaw fun _ : κ => μ) (outputPair Q y S)) (δ j)) A B) / Real.log p := by
    intro B
    unfold outputEntropy
    rw [sideEntropy_block_insert_sub hμ hA e hC y S B]
    ring
  rw [defect_eq_of_add (G := fun T => outputEntropy μ C (T.map e.toEmbedding)) hG s,
    bern_div_const]
  ring

theorem outputEntropy_defect_ge {μ : ZMod p × 𝒴 → ℝ} (hμ : IsLaw μ)
    {A : Matrix (Fin d) (Fin d) (ZMod p)} (hA : IsUnit A) (hlow : ∀ i j, i < j → A i j = 0)
    (hdiag : ∀ i, A i i ≠ 0) {l₀ j₀ : Fin d} (hne : j₀ ≠ l₀) (hA0 : A l₀ j₀ ≠ 0)
    {Q : Matrix κ κ (ZMod p)} (hQ : IsUnit Q) {C : Matrix ι ι (ZMod p)} (e : Fin d × κ ≃ ι)
    (hC : ∀ i j, C (e i) (e j) = A i.1 j.1 * Q i.2 j.2) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {y : κ} {S : Finset κ} (hy : y ∉ S) :
    1 / (256 * (p : ℝ) ^ 5) * (s * (1 - s) ^ (d - 1)) *
        (grad (outputEntropy μ Q) y S ^ 2 * (1 - grad (outputEntropy μ Q) y S)) ≤
      defect (fun T => outputEntropy μ C (T.map e.toEmbedding)) s y (univ ×ˢ S) := by
  rw [defect_outputEntropy_eq hμ hA e hC s y S]
  set ρ := law (prodLaw fun _ : κ => μ) (outputPair Q y S) with hρdef
  have hρ : IsLaw ρ := isLaw_law (isLaw_prodLaw fun _ => hμ) _
  have hL : 0 < Real.log p := log_prime_pos
  have hpoly := isPolymatroid_outputEntropy hμ hQ
  have hz0 : 0 ≤ grad (outputEntropy μ Q) y S := hpoly.grad_nonneg y S
  have hz1 : grad (outputEntropy μ Q) y S ≤ 1 := hpoly.grad_le_one y S
  have hσ : 0 ≤ s * (1 - s) ^ (d - 1) := mul_nonneg hs0 (pow_nonneg (sub_nonneg.2 hs1) _)
  have hmg0 : ∀ e, 0 ≤ marginalLaw ρ e := fun e => sum_nonneg fun u _ => hρ.1 _
  have hmg1 : ∑ e, marginalLaw ρ e = 1 := by
    have h := Fintype.sum_prod_type_right ρ
    rw [hρ.2] at h
    exact h.symm
  have hcdLaw : ∀ e, 0 < marginalLaw ρ e → IsLaw (conditionalLaw ρ e) := fun e he =>
    ⟨fun u => div_nonneg (hρ.1 _) he.le, by
      unfold conditionalLaw
      rw [← sum_div]
      exact div_self he.ne'⟩
  have hcd1 : ∀ e u, conditionalLaw ρ e u ≤ 1 := by
    intro e u
    rcases (hmg0 e).eq_or_lt with h0 | h0
    · rw [conditionalLaw, ← h0, div_zero]
      exact zero_le_one
    · exact le_one_of_isLaw (hcdLaw e h0) u
  have hmax : ∀ e, ∃ a, ∀ u, conditionalLaw ρ e u ≤ conditionalLaw ρ e a := fun e => by
    obtain ⟨a, -, ha⟩ := exists_max_image univ (conditionalLaw ρ e) univ_nonempty
    exact ⟨a, fun u => ha u (mem_univ u)⟩
  choose a₀ ha₀ using hmax
  have hH : ∑ e, marginalLaw ρ e * lawEntropy (conditionalLaw ρ e) =
      Real.log p * grad (outputEntropy μ Q) y S := by
    have h1 := entropyNats_pair_sub_eq hρ.1 Prod.fst Prod.snd
    have h2 : entropyNats ρ (fun ω => (ω.1, ω.2)) = sideEntropy μ Q (insert y S) := by
      rw [sideEntropy_eq_outputPair]
      exact (entropyNats_comp_eq (prodLaw fun _ : κ => μ) (outputPair Q y S) ρ (fun _ => rfl)
        (fun ω => (ω.1, ω.2))).symm
    have h3 : entropyNats ρ Prod.snd = sideEntropy μ Q S := by
      rw [sideEntropy_eq_outputPair_snd μ Q y S]
      exact (entropyNats_comp_eq (prodLaw fun _ : κ => μ) (outputPair Q y S) ρ (fun _ => rfl)
        Prod.snd).symm
    have h4 : Real.log p * grad (outputEntropy μ Q) y S =
        sideEntropy μ Q (insert y S) - sideEntropy μ Q S := by
      have hgrad : grad (outputEntropy μ Q) y S =
          (sideEntropy μ Q (insert y S) - sideEntropy μ Q S) / Real.log p := by
        unfold grad outputEntropy
        rw [erase_eq_of_notMem hy]
        ring
      rw [hgrad, mul_comm, div_mul_cancel₀ _ hL.ne']
    have hlaw : ∀ a b, law ρ (fun ω => (ω.1, ω.2)) (a, b) = ρ (a, b) := fun a b => by
      unfold law
      rw [sum_filter]
      simp
    rw [h4, ← h2, ← h3, h1]
    refine sum_congr rfl fun b _ => ?_
    rw [law_snd_eq_marginalLaw]
    congr 1
    unfold lawEntropy conditionalLaw
    exact sum_congr rfl fun a _ => by rw [hlaw]
  have hsq : Real.log p * grad (outputEntropy μ Q) y S ≤
      2 * p * ∑ e, marginalLaw ρ e * sqrt (1 - conditionalLaw ρ e (a₀ e)) := by
    rw [← hH, mul_sum]
    refine sum_le_sum fun e _ => ?_
    rcases (hmg0 e).eq_or_lt with h0 | h0
    · rw [← h0]
      simp
    · calc marginalLaw ρ e * lawEntropy (conditionalLaw ρ e)
          ≤ marginalLaw ρ e * (2 * p * sqrt (1 - conditionalLaw ρ e (a₀ e))) :=
            mul_le_mul_of_nonneg_left (lawEntropy_le_sqrt (hcdLaw e h0) (a₀ e)) (hmg0 e)
        _ = 2 * p * (marginalLaw ρ e * sqrt (1 - conditionalLaw ρ e (a₀ e))) := by ring
  have hcs : (∑ e, marginalLaw ρ e * sqrt (1 - conditionalLaw ρ e (a₀ e))) ^ 2 ≤
      ∑ e, marginalLaw ρ e * (1 - conditionalLaw ρ e (a₀ e)) := by
    have h := sum_mul_sq_le_sq_mul_sq univ (fun e => sqrt (marginalLaw ρ e))
      (fun e => sqrt (marginalLaw ρ e) * sqrt (1 - conditionalLaw ρ e (a₀ e)))
    have e1 : ∀ e, sqrt (marginalLaw ρ e) * (sqrt (marginalLaw ρ e) *
        sqrt (1 - conditionalLaw ρ e (a₀ e))) =
        marginalLaw ρ e * sqrt (1 - conditionalLaw ρ e (a₀ e)) := fun e => by
      rw [← mul_assoc, mul_self_sqrt (hmg0 e)]
    have e2 : ∀ e, sqrt (marginalLaw ρ e) ^ 2 = marginalLaw ρ e := fun e => sq_sqrt (hmg0 e)
    have e3 : ∀ e, (sqrt (marginalLaw ρ e) * sqrt (1 - conditionalLaw ρ e (a₀ e))) ^ 2 =
        marginalLaw ρ e * (1 - conditionalLaw ρ e (a₀ e)) := fun e => by
      rw [mul_pow, sq_sqrt (hmg0 e), sq_sqrt (sub_nonneg.2 (hcd1 e (a₀ e)))]
    simp only [e1, e2, e3, hmg1, one_mul] at h
    exact h
  have hδ : ∀ δ : Fin d → ((↥S → ZMod p) × (κ → 𝒴)),
      (∏ j, marginalLaw ρ (δ j)) * (s * (1 - s) ^ (d - 1) *
        ((1 - conditionalLaw ρ (δ j₀) (a₀ (δ j₀))) *
          (Real.log p - lawEntropy (conditionalLaw ρ (δ l₀)))) / (16 * (p : ℝ) ^ 3)) ≤
      (∏ j, marginalLaw ρ (δ j)) *
        (bern s univ (rowsEntropy (fun j => conditionalLaw ρ (δ j)) A) -
          s * rowsEntropy (fun j => conditionalLaw ρ (δ j)) A univ) := by
    intro δ
    by_cases hpos : ∀ j, 0 < marginalLaw ρ (δ j)
    · refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun j _ => hmg0 _)
      have hm : ∀ j, IsLaw (conditionalLaw ρ (δ j)) := fun j => hcdLaw _ (hpos j)
      have hrow := entropyNats_row_sub_ge hm (hdiag l₀) hne hA0 (ha₀ (δ j₀)) (hcd1 _ _)
      have hbern := bern_rowsEntropy_sub_ge hm hA hlow hdiag l₀ hs0 hs1
      calc s * (1 - s) ^ (d - 1) * ((1 - conditionalLaw ρ (δ j₀) (a₀ (δ j₀))) *
            (Real.log p - lawEntropy (conditionalLaw ρ (δ l₀)))) / (16 * (p : ℝ) ^ 3)
          = s * (1 - s) ^ (d - 1) * ((1 - conditionalLaw ρ (δ j₀) (a₀ (δ j₀))) *
            (Real.log p - lawEntropy (conditionalLaw ρ (δ l₀))) / (16 * (p : ℝ) ^ 3)) := by
            ring
        _ ≤ s * (1 - s) ^ (d - 1) * (entropyNats (prodLaw fun j => conditionalLaw ρ (δ j))
            (fun x => (A *ᵥ x) l₀) - lawEntropy (conditionalLaw ρ (δ l₀))) :=
            mul_le_mul_of_nonneg_left hrow hσ
        _ ≤ _ := hbern
    · push Not at hpos
      obtain ⟨j, hj⟩ := hpos
      have hz : ∏ j, marginalLaw ρ (δ j) = 0 :=
        prod_eq_zero (mem_univ j) (le_antisymm hj (hmg0 _))
      rw [hz, zero_mul, zero_mul]
  have hsum := sum_le_sum fun δ (_ : δ ∈ univ) => hδ δ
  have hlin : ∑ δ : Fin d → ((↥S → ZMod p) × (κ → 𝒴)), (∏ j, marginalLaw ρ (δ j)) *
      (bern s univ (rowsEntropy (fun j => conditionalLaw ρ (δ j)) A) -
        s * rowsEntropy (fun j => conditionalLaw ρ (δ j)) A univ) =
      bern s univ (fun B => ∑ δ : Fin d → ((↥S → ZMod p) × (κ → 𝒴)),
        (∏ j, marginalLaw ρ (δ j)) * rowsEntropy (fun j => conditionalLaw ρ (δ j)) A B) -
      s * ∑ δ : Fin d → ((↥S → ZMod p) × (κ → 𝒴)),
        (∏ j, marginalLaw ρ (δ j)) * rowsEntropy (fun j => conditionalLaw ρ (δ j)) A univ := by
    rw [bern_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun δ _ => ?_
    rw [bern_const_mul]
    ring
  have hfac : ∑ δ : Fin d → ((↥S → ZMod p) × (κ → 𝒴)),
      (∏ j, marginalLaw ρ (δ j)) * (s * (1 - s) ^ (d - 1) *
        ((1 - conditionalLaw ρ (δ j₀) (a₀ (δ j₀))) *
          (Real.log p - lawEntropy (conditionalLaw ρ (δ l₀)))) / (16 * (p : ℝ) ^ 3)) =
      s * (1 - s) ^ (d - 1) / (16 * (p : ℝ) ^ 3) *
        ((∑ e, marginalLaw ρ e * (1 - conditionalLaw ρ e (a₀ e))) *
          ∑ e, marginalLaw ρ e * (Real.log p - lawEntropy (conditionalLaw ρ e))) := by
    rw [← sum_prod_mul_mul hmg1 hne (fun e => 1 - conditionalLaw ρ e (a₀ e))
      (fun e => Real.log p - lawEntropy (conditionalLaw ρ e)), mul_sum]
    refine sum_congr rfl fun δ _ => ?_
    ring
  have hL2 : Real.log p * (1 - grad (outputEntropy μ Q) y S) =
      ∑ e, marginalLaw ρ e * (Real.log p - lawEntropy (conditionalLaw ρ e)) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hmg1, hH]
    ring
  set X := ∑ e, marginalLaw ρ e * (1 - conditionalLaw ρ e (a₀ e)) with hX
  set T := ∑ e, marginalLaw ρ e * sqrt (1 - conditionalLaw ρ e (a₀ e)) with hT
  set z := grad (outputEntropy μ Q) y S with hz
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log p := by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    have := Real.log_le_log (by norm_num) h2
    linarith [Real.log_two_gt_d9]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hT0 : Real.log p * z / (2 * p) ≤ T := by
    rw [div_le_iff₀ (mul_pos two_pos hp0)]
    linarith
  have hzX : z ^ 2 / (16 * (p : ℝ) ^ 2) ≤ X := by
    have hT0' : 0 ≤ Real.log p * z / (2 * p) :=
      div_nonneg (mul_nonneg hL.le hz0) (mul_pos two_pos hp0).le
    refine le_trans ?_ (le_trans (pow_le_pow_left₀ hT0' hT0 2) hcs)
    rw [div_pow, mul_pow, mul_pow, div_le_div_iff₀ (mul_pos (by norm_num) (pow_pos hp0 2))
      (mul_pos (by norm_num) (pow_pos hp0 2))]
    have h4 : (1 : ℝ) / 4 ≤ Real.log p ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ z ^ 2 * p ^ 2)]
  rw [hlin, hfac, ← hL2] at hsum
  rw [le_div_iff₀ hL]
  have h1z : 0 ≤ 1 - z := sub_nonneg.2 hz1
  calc 1 / (256 * (p : ℝ) ^ 5) * (s * (1 - s) ^ (d - 1)) * (z ^ 2 * (1 - z)) * Real.log p
      = s * (1 - s) ^ (d - 1) / (16 * (p : ℝ) ^ 3) * (1 - z) * Real.log p *
          (z ^ 2 / (16 * (p : ℝ) ^ 2)) := by
        ring
    _ ≤ s * (1 - s) ^ (d - 1) / (16 * (p : ℝ) ^ 3) * (1 - z) * Real.log p * X :=
        mul_le_mul_of_nonneg_left hzX
          (mul_nonneg (mul_nonneg (div_nonneg hσ (by positivity)) h1z) hL.le)
    _ = s * (1 - s) ^ (d - 1) / (16 * (p : ℝ) ^ 3) * (X * (Real.log p * (1 - z))) := by ring
    _ ≤ _ := hsum

end Gain

end B0139
