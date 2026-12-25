module

public import B0117.Basic
public import B0055.Cancellation
public import B0117.SliceSymmetrisation
public import B0117.TwoBlockSum
public import B0117.TopWeight
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import B0117.Statements.Main

@[expose] public section

namespace B0117

open B0055

open Finset Function Statements B0055.Statements B0055.Labelling

open scoped Classical

theorem polyBounded_twoBlock_step (m : ℕ) : PolyBounded fun n =>
    (n + 1 + 2 ^ (2 * m + 2)) ^ ((3 ^ (2 ^ (2 * m + 2))) ^ (2 * m + 3)) +
      (n + 1 + 2 ^ (2 * m + 2)) ^ ((3 ^ (2 ^ (2 * m + 2))) ^ (2 * m + 3)) * 2 ^ (2 * m + 2) *
        (Nat.factorial (2 * m + 2) * 2 ^ (2 ^ (2 * m + 2)) *
          (2 * (n + 1 + 2 ^ (2 * m + 2)) ^ ((3 ^ (2 ^ (2 * m + 2))) ^ (2 * m + 3)) +
            2 ^ (2 * m + 2) + 1) ^ (2 * m + 2) *
          (2 * (n + 1 + 2 ^ (2 * m + 2)) ^ ((3 ^ (2 ^ (2 * m + 2))) ^ (2 * m + 3)) +
            2 ^ (2 * m + 2))) := by
  have hX := ((PolyBounded.id.add (PolyBounded.const 1)).add
    (PolyBounded.const (2 ^ (2 * m + 2)))).pow ((3 ^ (2 ^ (2 * m + 2))) ^ (2 * m + 3))
  have h2X := (PolyBounded.const 2).mul hX
  have hA := ((h2X.add (PolyBounded.const (2 ^ (2 * m + 2)))).add (PolyBounded.const 1)).pow
    (2 * m + 2)
  have hB := h2X.add (PolyBounded.const (2 ^ (2 * m + 2)))
  exact hX.add ((hX.mul (PolyBounded.const (2 ^ (2 * m + 2)))).mul
    (((PolyBounded.const (Nat.factorial (2 * m + 2) * 2 ^ (2 ^ (2 * m + 2)))).mul hA).mul hB))

theorem twoBlock_step (m : ℕ) : ∃ C : ℕ, ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V]
    (σ : (Fin (m + 1) → V) →ₘₗ[K] K), (∀ (π : Equiv.Perm (Fin (m + 1))) h, σ (h ∘ π) = σ h) →
    ∀ (F : (Fin (2 * m + 2) → V) → K), IsMultilinearOn univ F → IsTwoBlockCocycle σ F →
    ∀ w : ℕ, 2 * (2 * m + 3) ^ (m + 1) ≤ w → ∀ {ι : Type} [Fintype ι]
    (t : ι → Term K V (2 * m + 2)), IsExpansion Set.univ F (w + 1) t →
    ∃ (F' : (Fin (2 * m + 2) → V) → K) (κ : Type) (_ : Fintype κ)
      (t' : κ → Term K V (2 * m + 2)), IsMultilinearOn univ F' ∧ IsTwoBlockCocycle σ F' ∧
      Fintype.card κ ≤ polyBound C (Fintype.card ι) ∧ IsExpansion Set.univ F' w t' := by
  obtain ⟨C, hC⟩ := polyBounded_twoBlock_step m
  refine ⟨C, fun K V _ _ _ σ hσ F hFm hF w hw ι _ t ht => ?_⟩
  obtain ⟨κ₁, _, t₁, hc₁, ht₁, hs₁⟩ := symmetrise_blocks_slice Set.univ (2 ^ (2 * m + 2)) (w + 1)
    (fun I hI hIu => hF.sliceProperty hσ hFm hI hIu) (2 * m + 3) t ht
  have hf : ∀ a, ∀ B ∈ (t₁ a).P, IsSymmetricOn B ((t₁ a).f B) :=
    fun a B hB => hs₁ B (by omega) a hB
  have hrelT : ∀ π : Equiv.Perm (Fin (2 * m + 2)), ∃ (ρ : Type) (_ : Fintype ρ)
      (R : ρ → Term K V (2 * m + 2)), Fintype.card ρ ≤ 2 ^ (2 * m + 2) ∧
      (∀ b, (R b).IsValid univ ∧ weight (R b).P ≤ w) ∧
      ∀ h, (∀ i, h i ∈ Set.univ) → F h - F (h ∘ π) = ∑ b, (R b).eval h := by
    intro π
    obtain ⟨ρ, _, R, hc, hR, he⟩ := twoBlockSum_relation σ (π (lastPos m)) (lastPos m)
    exact ⟨ρ, inferInstance, R, hc, fun b => ⟨(hR b).1, by rw [(hR b).2.2]; exact hw⟩,
      fun h _ => by rw [hF π h, he]⟩
  obtain ⟨Λ, _, g, Cl, κ, _, t', -, hκ, hg, hinv, hzero, ht'⟩ :=
    exists_top_weight_reduction_of_relations Set.univ (Set.mem_univ 0) w (2 ^ (2 * m + 2)) hrelT
      t₁ ht₁ hf
  refine ⟨fun h => F h - ∑ L, Cl L * labelEval g L h, κ, inferInstance, t',
    hFm.sub (sum_labelEval_isMultilinearOn (fun x => (hg x).1) Cl hzero),
    hF.sub fun π h => sum_labelEval_comp_perm (fun x => (hg x).2) Cl hinv hzero π h, ?_, ht'⟩
  refine hκ.trans (le_trans ?_ (hC (Fintype.card ι)))
  have hn₁ : Fintype.card κ₁ ≤ (Fintype.card ι + 1 + 2 ^ (2 * m + 2)) ^
      ((3 ^ (2 ^ (2 * m + 2))) ^ (2 * m + 3)) := by
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hc₁)
  dsimp only
  gcongr

theorem twoBlock_reduce (m : ℕ) : ∀ j : ℕ, ∃ C : ℕ, ∀ (K V : Type) [Field K] [AddCommGroup V]
    [Module K V] (σ : (Fin (m + 1) → V) →ₘₗ[K] K),
    (∀ (π : Equiv.Perm (Fin (m + 1))) h, σ (h ∘ π) = σ h) →
    ∀ (F : (Fin (2 * m + 2) → V) → K), IsMultilinearOn univ F → IsTwoBlockCocycle σ F →
    ∀ {ι : Type} [Fintype ι] (t : ι → Term K V (2 * m + 2)),
    IsExpansion Set.univ F (2 * (2 * m + 3) ^ (m + 1) + j) t →
    ∃ (F' : (Fin (2 * m + 2) → V) → K) (κ : Type) (_ : Fintype κ)
      (t' : κ → Term K V (2 * m + 2)), IsMultilinearOn univ F' ∧ IsTwoBlockCocycle σ F' ∧
      Fintype.card κ ≤ polyBound C (Fintype.card ι) ∧
      IsExpansion Set.univ F' (2 * (2 * m + 3) ^ (m + 1)) t' := by
  intro j
  induction j with
  | zero =>
    exact ⟨1, fun K V _ _ _ σ _ F hFm hF ι _ t ht =>
      ⟨F, ι, inferInstance, t, hFm, hF, le_polyBound_one _, ht⟩⟩
  | succ j ih =>
    obtain ⟨C₁, h₁⟩ := twoBlock_step m
    obtain ⟨C₂, h₂⟩ := ih
    refine ⟨C₂ * (1 + C₁) ^ C₂ + C₁ * C₂, fun K V _ _ _ σ hσ F hFm hF ι _ t ht => ?_⟩
    obtain ⟨F₁, κ₁, _, t₁, hF₁m, hF₁, hc₁, ht₁⟩ :=
      h₁ K V σ hσ F hFm hF (2 * (2 * m + 3) ^ (m + 1) + j) (by omega) t ht
    obtain ⟨F₂, κ₂, _, t₂, hF₂m, hF₂, hc₂, ht₂⟩ := h₂ K V σ hσ F₁ hF₁m hF₁ t₁ ht₁
    exact ⟨F₂, κ₂, inferInstance, t₂, hF₂m, hF₂,
      hc₂.trans ((polyBound_mono le_rfl hc₁).trans (polyBound_comp le_rfl)), ht₂⟩

theorem transport_blockEval {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d s : ℕ}
    (S : (Fin s → V) → K) {B : Finset (Fin d)} (hB : B.card = s) :
    transport (B.orderEmbOfFin hB) (blockEval S B) = S := by
  funext z
  simp only [transport, blockEval, hB, ↓reduceDIte]
  congr 1
  funext j
  exact (B.orderEmbOfFin hB).injective.extend_apply _ _ _

noncomputable def blockSwap (m : ℕ) : Fin (2 * m + 2) → Fin (2 * m + 2) := fun i =>
  ⟨if (i : ℕ) < m + 1 then i + (m + 1) else i - (m + 1), by split_ifs <;> omega⟩

theorem blockSwap_val (m : ℕ) (i : Fin (2 * m + 2)) :
    ((blockSwap m i : Fin (2 * m + 2)) : ℕ) =
      if (i : ℕ) < m + 1 then i + (m + 1) else i - (m + 1) := rfl

theorem blockSwap_involutive (m : ℕ) : Involutive (blockSwap m) := by
  intro i
  have hi := i.isLt
  apply Fin.ext
  rw [blockSwap_val, blockSwap_val]
  split_ifs <;> omega

theorem polyBounded_twoBlock_final (m : ℕ) : PolyBounded fun n =>
    (2 * (n + 1 + 2 ^ (2 * m + 2)) ^ ((3 ^ (2 ^ (2 * m + 2))) ^ (2 * m + 3)) +
      2 ^ (2 * m + 2) + 1) ^ (2 * m + 2) *
    (2 * (n + 1 + 2 ^ (2 * m + 2)) ^ ((3 ^ (2 ^ (2 * m + 2))) ^ (2 * m + 3)) +
      2 ^ (2 * m + 2)) := by
  have hX := ((PolyBounded.id.add (PolyBounded.const 1)).add
    (PolyBounded.const (2 ^ (2 * m + 2)))).pow ((3 ^ (2 ^ (2 * m + 2))) ^ (2 * m + 3))
  have h2X := (PolyBounded.const 2).mul hX
  exact (((h2X.add (PolyBounded.const (2 ^ (2 * m + 2)))).add (PolyBounded.const 1)).pow
    (2 * m + 2)).mul (h2X.add (PolyBounded.const (2 ^ (2 * m + 2))))

theorem twoBlock_final (m : ℕ) : ∃ C : ℕ, ∀ (K V : Type) [Field K]
    [AddCommGroup V] [Module K V] (σ : (Fin (m + 1) → V) →ₘₗ[K] K),
    (∀ (π : Equiv.Perm (Fin (m + 1))) h, σ (h ∘ π) = σ h) →
    ∀ (F : (Fin (2 * m + 2) → V) → K), IsMultilinearOn univ F → IsTwoBlockCocycle σ F →
    ∀ {ι : Type} [Fintype ι] (t : ι → Term K V (2 * m + 2)),
    IsExpansion Set.univ F (2 * (2 * m + 3) ^ (m + 1)) t →
    DecompOn (d := m + 1) Set.univ univ (⇑σ) (polyBound C (Fintype.card ι)) := by
  obtain ⟨C, hC⟩ := polyBounded_twoBlock_final m
  refine ⟨C, fun K V _ _ _ σ hσ F hFm hF ι _ t ht => ?_⟩
  obtain ⟨κ₁, _, t₁, hc₁, ht₁, hs₁⟩ := symmetrise_blocks_slice Set.univ (2 ^ (2 * m + 2))
    (2 * (2 * m + 3) ^ (m + 1)) (fun I hI hIu => hF.sliceProperty hσ hFm hI hIu) (2 * m + 3) t ht
  have hf : ∀ a, ∀ B ∈ (t₁ a).P, IsSymmetricOn B ((t₁ a).f B) :=
    fun a B hB => hs₁ B (by omega) a hB
  obtain ⟨hval, hsum⟩ := ht₁
  let gp : Equiv.Perm (Fin (2 * m + 2)) := (blockSwap_involutive m).toPerm (blockSwap m)
  have hgp : ∀ i, gp i = blockSwap m i := fun i => rfl
  have hgsymm : gp.symm = gp := Function.Involutive.toPerm_symm _
  let I1 : Finset (Fin (2 * m + 2)) := univ.filter fun i => (i : ℕ) < m + 1
  let I2 : Finset (Fin (2 * m + 2)) := I1ᶜ
  have hmemI1 : ∀ i, i ∈ I1 ↔ (i : ℕ) < m + 1 := fun i => by simp [I1]
  have hmemI2 : ∀ i, i ∈ I2 ↔ ¬(i : ℕ) < m + 1 := fun i => by simp [I2, hmemI1]
  have hmap1 : I1.map gp.toEmbedding = I2 := by
    ext i
    have hi := i.isLt
    rw [mem_map_equiv, hgsymm, hgp, hmemI1, hmemI2, blockSwap_val]
    split_ifs <;> constructor <;> intro <;> omega
  have hmap2 : I2.map gp.toEmbedding = I1 := by
    show (I1ᶜ).map gp.toEmbedding = I1
    rw [map_compl_perm, hmap1]
    exact compl_compl I1
  have hcard : I1.card = m + 1 := by
    have h1 : I2.card = I1.card := by rw [← hmap1, card_map]
    have h2 : I1.card + I2.card = 2 * m + 2 := by
      show I1.card + I1ᶜ.card = 2 * m + 2
      rw [card_add_card_compl, Fintype.card_fin]
    omega
  have hcard2 : I2.card = m + 1 := card_compl_half hcard
  have hne1 : I1.Nonempty := card_pos.1 (by omega)
  have hne2 : I2.Nonempty := card_pos.1 (by omega)
  have hI12 : I1 ≠ I2 := ne_compl_of_nonempty hne1
  have hlast : lastPos m ∈ I2 := by
    rw [hmemI2]
    show ¬(2 * m + 1 < m + 1)
    omega
  have hglast : gp (lastPos m) ∈ I1 := by
    rw [hmemI1, hgp, blockSwap_val]
    show (if 2 * m + 1 < m + 1 then 2 * m + 1 + (m + 1) else 2 * m + 1 - (m + 1)) < m + 1
    split_ifs <;> omega
  let S := (univ.powersetCard (m + 1)).filter
    (fun J : Finset (Fin (2 * m + 2)) => gp (lastPos m) ∈ J ∧ lastPos m ∉ J)
  have hS : ∀ J ∈ S, J.card = m + 1 := fun J hJ => (mem_powersetCard.1 (mem_filter.1 hJ).1).2
  have hSl : ∀ J ∈ S, lastPos m ∉ J := fun J hJ => (mem_filter.1 hJ).2.2
  let R : S → Term K V (2 * m + 2) := fun J => twoBlockTerm σ J.1
  have hSc : Fintype.card S ≤ 2 ^ (2 * m + 2) := by
    calc Fintype.card S ≤ Fintype.card (Finset (Fin (2 * m + 2))) := Fintype.card_subtype_le _
      _ = 2 ^ (2 * m + 2) := by rw [Fintype.card_finset, Fintype.card_fin]
  have hRe : ∀ h, twoBlockSum σ (gp (lastPos m)) (lastPos m) h = ∑ J, (R J).eval h := by
    intro h
    unfold twoBlockSum
    rw [← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun J _ => (twoBlockTerm_eval σ (hS J.1 J.2) h).symm
  let π₀ : Finset (Finset (Fin (2 * m + 2))) := {I1, I2}
  have hπ₀ : IsPartition univ π₀ := isPartition_pair hne1 hne2
  have hwπ₀ : weight π₀ = 2 * (2 * m + 3) ^ (m + 1) := by
    unfold weight
    rw [sum_pair hI12, hcard, hcard2]
    ring
  let rel : κ₁ ⊕ κ₁ ⊕ S → Term K V (2 * m + 2) :=
    Sum.elim t₁ (Sum.elim (fun a => ((t₁ a).perm gp).withCoeff (-(t₁ a).c))
      fun b => (R b).withCoeff (-(R b).c))
  have hrel_valid : ∀ a, (rel a).IsValid univ := by
    intro a
    rcases a with a | a | b
    · exact (hval a).1
    · exact ((hval a).1.perm_univ gp).withCoeff _
    · exact (twoBlockTerm_isValid σ (hS b.1 b.2)).1.withCoeff _
  have hrel_w : ∀ a, weight (rel a).P ≤ weight π₀ := by
    intro a
    rw [hwπ₀]
    rcases a with a | a | b
    · exact (hval a).2.2
    · show weight ((t₁ a).perm gp).P ≤ _
      rw [Term.weight_perm]; exact (hval a).2.2
    · show weight (twoBlockTerm σ b.1).P ≤ _
      rw [twoBlockTerm_weight σ (hS b.1 b.2)]
  have hrel_zero : ∀ h : Fin (2 * m + 2) → V, (∀ i, h i ∈ Set.univ) →
      ∑ a, (rel a).eval h = 0 := by
    intro h _
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have e2 : ∀ a, (rel (Sum.inr (Sum.inl a))).eval h = -(t₁ a).eval (h ∘ gp) := by
      intro a
      simp only [rel, Sum.elim_inr, Sum.elim_inl, Term.eval_withCoeff]
      rw [← Term.eval_perm gp (t₁ a) h, Term.eval]
      simp only [Term.perm]; ring
    have e3 : ∀ b, (rel (Sum.inr (Sum.inr b))).eval h = -(R b).eval h := by
      intro b
      simp only [rel, Sum.elim_inr, Term.eval_withCoeff]
      rw [Term.eval]; ring
    simp only [e2, e3, Finset.sum_neg_distrib]
    have h1 := hsum h fun _ => Set.mem_univ _
    have h2 := hsum (h ∘ gp) fun _ => Set.mem_univ _
    have h3 := hRe h
    have h4 := hF gp h
    simp only [rel, Sum.elim_inl]
    rw [← h1, ← h2, ← h3, ← h4]
    ring
  obtain ⟨κg, _, gen, hcg, hgv, hψ⟩ := exists_generators Set.univ (Set.mem_univ 0) (2 * m + 2)
    univ (by simp) rel π₀ hrel_valid hπ₀ hrel_w hrel_zero
  let 𝒩 : Submodule K ((Fin (m + 1) → V) → K) :=
    Submodule.span K (Set.range fun j : κg => transportLinear (m + 1) (gen j).1 (gen j).2)
  have hσN : (⇑σ : (Fin (m + 1) → V) → K) ∈ 𝒩 := by
    by_contra hnot
    obtain ⟨ℓ, hℓ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    have hℓN : ∀ z ∈ 𝒩, ℓ z = 0 := by
      intro z hz
      have : ℓ z ∈ 𝒩.map ℓ := Submodule.mem_map_of_mem hz
      rw [hmap] at this
      exact (Submodule.mem_bot K).1 this
    let ψ : Finset (Fin (2 * m + 2)) → Module.Dual K ((Fin (2 * m + 2) → V) → K) :=
      fun B => ℓ.comp (transportLinear (m + 1) B)
    have hψσ : ∀ B : Finset (Fin (2 * m + 2)), B.card = m + 1 →
        ψ B (blockEval (⇑σ) B) = ℓ σ := by
      intro B hB
      simp only [ψ, LinearMap.comp_apply]
      rw [transportLinear_of_card hB, transport_blockEval]
    have hc := hψ ψ fun j => hℓN _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc,
      ← Finset.sum_add_distrib] at hc
    have himπ₀ : π₀.image (fun B => B.map gp.toEmbedding) = π₀ := by
      simp only [π₀, image_insert, image_singleton, hmap1, hmap2]
      exact pair_comm _ _
    have hS12 : ∀ a, ((if (rel (Sum.inl a)).P = π₀ then (rel (Sum.inl a)).c *
        ∏ B ∈ π₀, ψ B ((rel (Sum.inl a)).f B) else 0) +
        if (rel (Sum.inr (Sum.inl a))).P = π₀ then (rel (Sum.inr (Sum.inl a))).c *
        ∏ B ∈ π₀, ψ B ((rel (Sum.inr (Sum.inl a))).f B) else 0) = 0 := by
      intro a
      have hP1 : (rel (Sum.inl a)).P = (t₁ a).P := rfl
      have hPg : (rel (Sum.inr (Sum.inl a))).P = (t₁ a).P.image
          (fun B => B.map gp.toEmbedding) := rfl
      have hiff : (t₁ a).P.image (fun B => B.map gp.toEmbedding) = π₀ ↔ (t₁ a).P = π₀ := by
        constructor
        · intro h
          have := congrArg (Finset.image fun B => B.map gp.symm.toEmbedding) h
          rw [image_map_image_map_symm, hgsymm, himπ₀] at this
          exact this
        · intro h; rw [h, himπ₀]
      by_cases h1 : (rel (Sum.inl a)).P = π₀ <;> by_cases h2 : (rel (Sum.inr (Sum.inl a))).P = π₀
      · simp only [h1, h2, ↓reduceIte]
        have hP : (t₁ a).P = π₀ := h1
        have hI1P : I1 ∈ (t₁ a).P := by rw [hP]; exact mem_insert_self _ _
        have hI2P : I2 ∈ (t₁ a).P := by rw [hP]; exact mem_insert_of_mem (mem_singleton_self _)
        simp only [π₀, prod_pair hI12, rel, Sum.elim_inl, Sum.elim_inr, Term.withCoeff,
          Term.perm]
        have hs1 : ψ I1 (fun h => (t₁ a).f (I1.map gp.symm.toEmbedding) (h ∘ gp)) =
            ψ I2 ((t₁ a).f I2) := by
          rw [hgsymm, hmap1]
          simp only [ψ, LinearMap.comp_apply]
          rw [← transportLinear_perm (hf a I2 hI2P) gp, hmap2]
        have hs2 : ψ I2 (fun h => (t₁ a).f (I2.map gp.symm.toEmbedding) (h ∘ gp)) =
            ψ I1 ((t₁ a).f I1) := by
          rw [hgsymm, hmap2]
          simp only [ψ, LinearMap.comp_apply]
          rw [← transportLinear_perm (hf a I1 hI1P) gp, hmap1]
        rw [hs1, hs2]
        ring
      · exact absurd (hPg.trans (hiff.2 (hP1.symm.trans h1))) h2
      · exact absurd (hP1.trans (hiff.1 (hPg.symm.trans h2))) h1
      · simp only [h1, h2, ↓reduceIte, add_zero]
    simp only [hS12, sum_const_zero, zero_add] at hc
    have hI1S : I1 ∈ S := by
      refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hcard⟩, hglast, fun h => ?_⟩
      exact (mem_compl.1 hlast) h
    rw [Finset.sum_eq_single ⟨I1, hI1S⟩ (fun J _ hJ => ?_) (fun h => absurd (mem_univ _) h)]
      at hc
    · have hP : (rel (Sum.inr (Sum.inr ⟨I1, hI1S⟩))).P = π₀ := rfl
      simp only [hP, ↓reduceIte] at hc
      simp only [rel, Sum.elim_inr, Term.withCoeff, R, twoBlockTerm, π₀] at hc
      rw [prod_pair hI12, hψσ I1 hcard, hψσ I2 hcard2] at hc
      have : ℓ σ * ℓ σ = 0 := by linear_combination -hc
      exact hℓ (mul_self_eq_zero.1 this)
    · have hP : (rel (Sum.inr (Sum.inr J))).P ≠ π₀ := by
        intro h
        have hJ1 : J.1 ∈ π₀ := by
          rw [← h]
          exact mem_insert_self _ _
        rcases mem_insert.1 hJ1 with h1 | h1
        · exact hJ (Subtype.ext h1)
        · exact hSl _ J.2 (by rw [mem_singleton.1 h1]; exact hlast)
      simp only [hP, ↓reduceIte]
  obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hσN
  have hdec : ∀ j, DecompOn (d := m + 1) Set.univ univ
      (transportLinear (m + 1) (gen j).1 (gen j).2) (Fintype.card (κ₁ ⊕ κ₁ ⊕ S)) := by
    intro j
    by_cases hj : (gen j).1.card = m + 1
    · rw [transportLinear_of_card hj]
      exact DecompOn.transport_univ hj (hgv j).2
    · rw [transportLinear_of_card_ne hj]
      exact (DecompOn.zero.mono (Nat.zero_le _)).congr fun _ _ => rfl
  refine ((DecompOn.sum univ fun j _ => (hdec j).const_mul (α j)).congr fun h _ => ?_).mono ?_
  · rw [← hα]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  · have hn₁ : Fintype.card κ₁ ≤ (Fintype.card ι + 1 + 2 ^ (2 * m + 2)) ^
        ((3 ^ (2 ^ (2 * m + 2))) ^ (2 * m + 3)) := by
      exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hc₁)
    have hM : Fintype.card (κ₁ ⊕ κ₁ ⊕ S) ≤ 2 * (Fintype.card ι + 1 + 2 ^ (2 * m + 2)) ^
        ((3 ^ (2 ^ (2 * m + 2))) ^ (2 * m + 3)) + 2 ^ (2 * m + 2) := by
      rw [Fintype.card_sum, Fintype.card_sum]
      omega
    refine le_trans ?_ (hC (Fintype.card ι))
    rw [card_univ]
    calc Fintype.card κg * Fintype.card (κ₁ ⊕ κ₁ ⊕ S) ≤
          (Fintype.card (κ₁ ⊕ κ₁ ⊕ S) + 1) ^ (2 * m + 2) * Fintype.card (κ₁ ⊕ κ₁ ⊕ S) :=
          Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by dsimp only; gcongr

end B0117
