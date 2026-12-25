module

public import B0117.CocycleStep
public import B0117.PartitionRank

@[expose] public section

namespace B0117

open B0055

open Finset Function B0055.Labelling B0055.Statements

open scoped Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

noncomputable def formOfSize (k : ℕ) (F : Form K V) : (Fin k → V) → K :=
  if h : F.1 = k then fun z => F.2 (fun j => z (Fin.cast h j)) else fun _ => 0

omit [AddCommGroup V] [Module K V] in
theorem blockEval_formOfSize {k : ℕ} (F : Form K V) {J : Finset (Fin d)} (hJ : J.card = k)
    (h : Fin d → V) : blockEval (formOfSize k F) J h = blockEval F.2 J h := by
  obtain ⟨s, S⟩ := F
  by_cases hs : s = k
  · subst hs
    unfold formOfSize
    rw [dite_eq_left rfl]
    rfl
  · have hne : J.card ≠ s := by rw [hJ]; exact Ne.symm hs
    unfold formOfSize blockEval
    rw [dite_eq_right hs, dite_eq_right hne, dite_eq_left hJ]

theorem formOfSize_isMultilinearOn {k : ℕ} (F : Form K V) (hF : IsMultilinearOn univ F.2) :
    IsMultilinearOn univ (formOfSize k F) := by
  obtain ⟨s, S⟩ := F
  by_cases hs : s = k
  · subst hs
    unfold formOfSize
    rw [dite_eq_left rfl]
    exact hF
  · unfold formOfSize
    rw [dite_eq_right hs]
    exact IsMultilinearOn.zero

omit [AddCommGroup V] [Module K V] in
theorem formOfSize_isSymmetricOn {k : ℕ} (F : Form K V) (hF : IsSymmetricOn univ F.2) :
    IsSymmetricOn univ (formOfSize k F) := by
  obtain ⟨s, S⟩ := F
  by_cases hs : s = k
  · subst hs
    unfold formOfSize
    rw [dite_eq_left rfl]
    exact hF
  · unfold formOfSize
    rw [dite_eq_right hs]
    exact fun _ _ _ => rfl

noncomputable def _root_.B0055.IsMultilinearOn.toMultilinearMapUniv {s : ℕ} {f : (Fin s → V) → K}
    (hf : IsMultilinearOn (univ : Finset (Fin s)) f) : (Fin s → V) →ₘₗ[K] K where
  toFun := f
  map_update_add' z i x y := by convert hf.map_add z i (mem_univ i) x y
  map_update_smul' z i c x := by
    rw [smul_eq_mul]; convert hf.map_smul z i (mem_univ i) c x

theorem _root_.B0055.IsMultilinearOn.toMultilinearMapUniv_apply {s : ℕ} {f : (Fin s → V) → K}
    (hf : IsMultilinearOn (univ : Finset (Fin s)) f) (z : Fin s → V) :
    hf.toMultilinearMapUniv z = f z := rfl

theorem exists_balanced_block {Λ : Type} {L : Labelling Λ d} (hL : IsBalancedLabelling L)
    (a : Fin d) : ∃ J, L.supp = {J, Jᶜ} ∧ L J = L Jᶜ ∧ J.card = Jᶜ.card ∧ a ∈ J := by
  obtain ⟨J, h1, h2, h3⟩ := hL
  by_cases ha : a ∈ J
  · exact ⟨J, h1, h2, h3, ha⟩
  · refine ⟨Jᶜ, ?_, ?_, ?_, mem_compl.2 ha⟩
    · rw [h1, compl_compl, pair_comm]
    · rw [compl_compl, h2]
    · rw [compl_compl, h3]

omit [AddCommGroup V] [Module K V] in
theorem labelEval_ofFun_pair {Λ : Type} [Fintype Λ] (g : Λ → Form K V) (x : Λ)
    {J : Finset (Fin d)} (hne : J ≠ Jᶜ) (h : Fin d → V) :
    labelEval g (Labelling.ofFun {J, Jᶜ} fun _ => x) h =
      blockEval (g x).2 J h * blockEval (g x).2 Jᶜ h := by
  rw [labelEval_eq, supp_ofFun, prod_pair hne]
  simp [Labelling.ofFun]

theorem exists_perm_fix_two_map {a b : Fin d} {J₀ J : Finset (Fin d)} (hc : J₀.card = J.card)
    (haJ₀ : a ∈ J₀) (hbJ₀ : b ∉ J₀) (haJ : a ∈ J) (hbJ : b ∉ J) :
    ∃ u : Equiv.Perm (Fin d), u a = a ∧ u b = b ∧ J₀.map u.toEmbedding = J := by
  obtain ⟨σ, hσa, hσ⟩ := exists_perm_fix_map hc haJ₀ haJ
  have hσb : σ b ∉ J := fun h => hbJ₀ ((mem_iff_apply_mem_map hσ b).2 h)
  refine ⟨Equiv.swap (σ b) b * σ, ?_, ?_, map_eq_of_forall_mem hc fun i hi => ?_⟩
  · rw [Equiv.Perm.mul_apply, hσa]
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hσb (h ▸ haJ)) (fun h => hbJ (h ▸ haJ))
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  · rw [Equiv.Perm.mul_apply]
    exact swap_apply_mem ((mem_iff_apply_mem_map hσ i).1 hi) (Or.inr ⟨hσb, hbJ⟩)

omit [AddCommGroup V] [Module K V] in
theorem sum_balanced_labelling {m : ℕ} {Λ : Type} [Fintype Λ] (g : Λ → Form K V)
    {a b : Fin (2 * m + 2)} (E : Labelling Λ (2 * m + 2) → K)
    (hE1 : ∀ L, E L ≠ 0 → IsBalancedLabelling L)
    (hE2 : ∀ (u : Equiv.Perm (Fin (2 * m + 2))) L, u a = a → u b = b →
      E (L.permLabel u) = E L)
    (hE3 : ∀ L J, L.supp = {J, Jᶜ} → (a ∈ J ↔ b ∈ J) → E L = 0)
    {J₀ : Finset (Fin (2 * m + 2))} (hJ₀ : J₀.card = m + 1) (haJ₀ : a ∈ J₀) (hbJ₀ : b ∉ J₀)
    (h : Fin (2 * m + 2) → V) :
    ∑ L, E L * labelEval g L h = ∑ x, E (Labelling.ofFun {J₀, J₀ᶜ} fun _ => x) *
      ∑ J ∈ (univ.powersetCard (m + 1)).filter (fun J => a ∈ J ∧ b ∉ J),
        blockEval (g x).2 J h * blockEval (g x).2 Jᶜ h := by
  let S := (univ : Finset (Fin (2 * m + 2))).powersetCard (m + 1) |>.filter
    fun J => a ∈ J ∧ b ∉ J
  let Lof : Λ × Finset (Fin (2 * m + 2)) → Labelling Λ (2 * m + 2) := fun p =>
    Labelling.ofFun {p.2, p.2ᶜ} fun _ => p.1
  have hS : ∀ J ∈ S, J.card = m + 1 ∧ a ∈ J ∧ b ∉ J := fun J hJ => by
    simp only [S, mem_filter, mem_powersetCard, subset_univ, true_and] at hJ
    exact hJ
  have hneS : ∀ J : Finset (Fin (2 * m + 2)), a ∈ J → J ≠ Jᶜ := fun J ha hJ =>
    mem_compl.1 (hJ ▸ ha) ha
  have hinj : Set.InjOn Lof ((univ ×ˢ S : Finset (Λ × Finset (Fin (2 * m + 2)))) : Set _) := by
    intro p hp q hq hpq
    have hp' := (mem_product.1 (mem_coe.1 hp)).2
    have hq' := (mem_product.1 (mem_coe.1 hq)).2
    have hsupp := congrArg Labelling.supp hpq
    simp only [Lof, supp_ofFun] at hsupp
    have hJ : p.2 = q.2 := by
      have : q.2 ∈ ({p.2, p.2ᶜ} : Finset _) := by rw [hsupp]; exact mem_insert_self _ _
      simp only [mem_insert, mem_singleton] at this
      rcases this with h' | h'
      · exact h'.symm
      · exact absurd (hS q.2 hq').2.1
          (by rw [h']; exact fun h'' => mem_compl.1 h'' (hS p.2 hp').2.1)
    have hx := congrFun hpq p.2
    simp only [Lof, Labelling.ofFun, mem_insert_self, ↓reduceDIte, hJ] at hx
    exact Prod.ext (by simpa using hx) hJ
  have step1 : ∑ L, E L * labelEval g L h =
      ∑ p ∈ univ ×ˢ S, E (Lof p) * labelEval g (Lof p) h := by
    rw [← Finset.sum_image (f := fun L => E L * labelEval g L h) hinj]
    refine (Finset.sum_subset (subset_univ _) fun L _ hL => ?_).symm
    by_contra hEL
    have hEL' : E L ≠ 0 := fun h0 => hEL (by rw [h0, zero_mul])
    obtain ⟨J, hsupp, hlab, hcard, haJ⟩ := exists_balanced_block (hE1 L hEL') a
    have hbJ : b ∉ J := fun hb => hEL' (hE3 L J hsupp ⟨fun _ => hb, fun _ => haJ⟩)
    have hcard' : J.card = m + 1 := by
      have := card_add_card_compl J
      rw [Fintype.card_fin] at this
      omega
    have hJs : J ∈ L.supp := by rw [hsupp]; exact mem_insert_self J {Jᶜ}
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_supp.1 hJs)
    apply hL
    refine mem_image.2 ⟨(x, J), mem_product.2 ⟨mem_univ _, ?_⟩, ?_⟩
    · simp only [S, mem_filter, mem_powersetCard, subset_univ, true_and]
      exact ⟨hcard', haJ, hbJ⟩
    · funext B
      simp only [Lof, Labelling.ofFun]
      by_cases hB : B ∈ ({J, Jᶜ} : Finset _)
      · rw [dite_eq_left hB]
        simp only [mem_insert, mem_singleton] at hB
        rcases hB with rfl | rfl
        · exact hx.symm
        · rw [← hlab, hx]
      · rw [dite_eq_right hB]
        rw [← hsupp] at hB
        exact (eq_none_of_notMem_supp hB).symm
  rw [step1, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun J hJ => ?_
  obtain ⟨hcJ, haJ, hbJ⟩ := hS J hJ
  obtain ⟨u, hua, hub, hu⟩ := exists_perm_fix_two_map (hJ₀.trans hcJ.symm) haJ₀ hbJ₀ haJ hbJ
  have hperm : (Lof (x, J₀)).permLabel u = Lof (x, J) := by
    have key : ∀ (B X Y : Finset (Fin (2 * m + 2))), X.map u.toEmbedding = Y →
        (B.map u.symm.toEmbedding = X ↔ B = Y) := by
      intro B X Y hXY
      constructor
      · intro h'
        rw [← hXY, ← h']
        have := Term.map_map_symm B u.symm
        rw [Equiv.symm_symm] at this
        exact this.symm
      · intro h'
        rw [h', ← hXY, Term.map_map_symm]
    have hc : J₀ᶜ.map u.toEmbedding = Jᶜ := by rw [map_compl_perm, hu]
    funext B
    have hB : B.map u.symm.toEmbedding ∈ ({J₀, J₀ᶜ} : Finset _) ↔ B ∈ ({J, Jᶜ} : Finset _) := by
      simp only [mem_insert, mem_singleton, key B J₀ J hu, key B _ _ hc]
    simp only [permLabel, Lof, Labelling.ofFun]
    by_cases h1 : B ∈ ({J, Jᶜ} : Finset _)
    · rw [dite_eq_left (hB.2 h1), dite_eq_left h1]
    · rw [dite_eq_right (fun h' => h1 (hB.1 h')), dite_eq_right h1]
  show E (Lof (x, J)) * labelEval g (Lof (x, J)) h =
    E (Lof (x, J₀)) * (blockEval (g x).2 J h * blockEval (g x).2 Jᶜ h)
  rw [← hperm, hE2 u _ hua hub, hperm]
  exact congrArg _ (labelEval_ofFun_pair g x (hneS J haJ) h)

theorem exists_twoBlockSum {m : ℕ} {Λ : Type} [Fintype Λ] (g : Λ → Form K V)
    (hg : ∀ x, IsMultilinearOn univ (g x).2 ∧ IsSymmetricOn univ (g x).2)
    {a b : Fin (2 * m + 2)} (hab : a ≠ b) (E : Labelling Λ (2 * m + 2) → K)
    (hE1 : ∀ L, E L ≠ 0 → IsBalancedLabelling L)
    (hE2 : ∀ (u : Equiv.Perm (Fin (2 * m + 2))) L, u a = a → u b = b →
      E (L.permLabel u) = E L)
    (hE3 : ∀ L J, L.supp = {J, Jᶜ} → (a ∈ J ↔ b ∈ J) → E L = 0) :
    ∃ (w : Λ → (Fin (m + 1) → V) →ₘₗ[K] K) (c : Λ → K),
      (∀ x (π : Equiv.Perm (Fin (m + 1))) h, w x (h ∘ π) = w x h) ∧
      ((∀ L, E L = 0) → ∀ x, c x = 0) ∧
      ∀ h, ∑ L, E L * labelEval g L h = ∑ x, c x * twoBlockSum (w x) a b h := by
  obtain ⟨J₀, hJ₀, haJ₀, hbJ₀⟩ := exists_set_mem_notMem hab (s := m + 1) (by omega) (by omega)
  refine ⟨fun x => (formOfSize_isMultilinearOn (k := m + 1) (g x) (hg x).1).toMultilinearMapUniv,
    fun x => E (Labelling.ofFun {J₀, J₀ᶜ} fun _ => x), fun x π h => ?_, fun hE x => hE _,
    fun h => ?_⟩
  · exact formOfSize_isSymmetricOn (g x) (hg x).2 π (fun i hi => absurd (mem_univ i) hi) h
  · rw [sum_balanced_labelling g E hE1 hE2 hE3 hJ₀ haJ₀ hbJ₀ h]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    unfold twoBlockSum
    refine Finset.sum_congr rfl fun J hJ => ?_
    have hJc : J.card = m + 1 := (mem_powersetCard.1 (mem_filter.1 hJ).1).2
    rw [blockVal_eq_blockEval, blockVal_eq_blockEval]
    exact (congrArg₂ (· * ·) (blockEval_formOfSize (g x) hJc h)
      (blockEval_formOfSize (g x) (card_compl_half hJc) h)).symm

end B0117
