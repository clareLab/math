module

public import B0117.CocycleTop

@[expose] public section

namespace B0117

open B0055

open Finset Function B0055.Labelling

open scoped Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

theorem permLabel_swap_swap {Λ : Type} (L : Labelling Λ d) (a b : Fin d) :
    (L.permLabel (Equiv.swap a b)).permLabel (Equiv.swap a b) = L := by
  rw [← permLabel_mul, Equiv.swap_mul_self, permLabel_one]

omit [AddCommGroup V] [Module K V] in
theorem sum_labelEval_comp_swap {Λ : Type} [Fintype Λ] {g : Λ → Form K V}
    (hg : ∀ x, IsSymmetricOn univ (g x).2) (A : Labelling Λ d → K) (a b : Fin d)
    (h : Fin d → V) : ∑ L, A L * labelEval g L (h ∘ Equiv.swap a b) =
      ∑ L, A (L.permLabel (Equiv.swap a b)) * labelEval g L h := by
  let e : Labelling Λ d ≃ Labelling Λ d :=
    ⟨fun L => L.permLabel (Equiv.swap a b), fun L => L.permLabel (Equiv.swap a b),
      fun L => permLabel_swap_swap L a b, fun L => permLabel_swap_swap L a b⟩
  refine Fintype.sum_equiv e _ _ fun L => ?_
  simp only [e, Equiv.coe_fn_mk]
  rw [permLabel_swap_swap, labelEval_permLabel hg]

theorem exists_cocycle_top_step {a b c : Fin d} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {T : (Fin d → V) → K} (hT : IsCocycleForm a b c T) (w : ℕ) {ι : Type} [Fintype ι]
    (t : ι → Term K V d) (ht : IsExpansion Set.univ T (w + 1) t)
    (hf : ∀ k, ∀ B ∈ (t k).P, IsSymmetricOn B ((t k).f B)) :
    ∃ (Λ : Type) (_ : Fintype Λ) (g : Λ → Form K V) (A E : Labelling Λ d → K)
      (κ : Type) (_ : Fintype κ) (t' : κ → Term K V d),
      Fintype.card Λ ≤ (d + 1) * (Fintype.card ι * 2 ^ d) ∧
      Fintype.card κ ≤ Fintype.card ι + Fintype.card ι * 2 ^ d *
        ((Nat.factorial d + 2) * 2 ^ (2 ^ d) * (3 * Fintype.card ι + 1) ^ d *
          (3 * Fintype.card ι)) ∧
      (∀ x, IsMultilinearOn univ (g x).2 ∧ IsSymmetricOn univ (g x).2) ∧
      (∀ L, (¬IsPartition univ L.supp ∨ L.supp.card < 2) → A L = 0 ∧ E L = 0) ∧
      (∀ (u : Equiv.Perm (Fin d)) L, u a = a → A (L.permLabel u) = A L) ∧
      (∀ L, E L ≠ 0 → IsBalancedLabelling L ∧ IsPartition univ L.supp ∧ weight L.supp = w + 1) ∧
      (∀ (u : Equiv.Perm (Fin d)) L, u a = a → u b = b → E (L.permLabel u) = E L) ∧
      (∀ L J, L.supp = {J, Jᶜ} → (a ∈ J ↔ b ∈ J) → E L = 0) ∧
      ((2 : K) ≠ 0 → ∀ L, E L = 0) ∧
      IsExpansion Set.univ (fun h => T h - (∑ L, A L * labelEval g L h -
        ∑ L, A L * labelEval g L (h ∘ Equiv.swap a b)) - ∑ L, E L * labelEval g L h) w t' := by
  let ρ := Equiv.swap a c * Equiv.swap a b
  let R := {u : Equiv.Perm (Fin d) // u a = a ∧ u b = b} ⊕ Unit ⊕ Unit
  let ε : R → Fin 3 → K :=
    Sum.elim (fun _ => ![1, -1, 0]) (Sum.elim (fun _ => ![1, 1, 0]) fun _ => ![1, 1, -1])
  let σ : R → Fin 3 → Equiv.Perm (Fin d) :=
    Sum.elim (fun u => ![u.1.symm, 1, 1])
      (Sum.elim (fun _ => ![1, Equiv.swap a b, 1]) fun _ => ![1, ρ.symm, Equiv.swap b c])
  have hrel : ∀ r h, ∑ k, ε r k * T (h ∘ (σ r k).symm) = 0 := by
    intro r h
    rw [Fin.sum_univ_three]
    rcases r with u | _ | _
    · show (1 : K) * T (h ∘ ⇑u.1) + (-1) * T h + 0 * T h = 0
      rw [hT.1 u.1 u.2.1 u.2.2]; ring
    · show (1 : K) * T h + 1 * T (h ∘ ⇑(Equiv.swap a b)) + 0 * T h = 0
      linear_combination hT.2.1 h
    · show (1 : K) * T h + 1 * T (h ∘ ⇑ρ) + (-1) * T (h ∘ ⇑(Equiv.swap b c)) = 0
      linear_combination hT.2.2 h
  obtain ⟨Λ, _, g, C, κ, _, t', hΛ, hκ, hg, hrelC, hzero, hone, hexp⟩ :=
    exists_top_coefficients w ε σ hrel t ht hf
  have hC1 : ∀ u : Equiv.Perm (Fin d), u a = a → u b = b → ∀ L,
      C (L.permLabel u.symm) = C L := by
    intro u hua hub L
    have := hrelC (Sum.inl ⟨u, hua, hub⟩) L
    rw [Fin.sum_univ_three] at this
    change (1 : K) * C (L.permLabel u.symm) + (-1) * C (L.permLabel 1) +
      0 * C (L.permLabel 1) = 0 at this
    rw [permLabel_one] at this
    linear_combination this
  have hC3 : ∀ L, C L + C (L.permLabel (Equiv.swap a b)) = 0 := by
    intro L
    have := hrelC (Sum.inr (Sum.inl ())) L
    rw [Fin.sum_univ_three] at this
    change (1 : K) * C (L.permLabel 1) + 1 * C (L.permLabel (Equiv.swap a b)) +
      0 * C (L.permLabel 1) = 0 at this
    rw [permLabel_one] at this
    linear_combination this
  have hC2 : ∀ L, C L + C (L.permLabel ρ⁻¹) = C (L.permLabel (Equiv.swap b c)) := by
    intro L
    have := hrelC (Sum.inr (Sum.inr ())) L
    rw [Fin.sum_univ_three] at this
    change (1 : K) * C (L.permLabel 1) + 1 * C (L.permLabel ρ⁻¹) +
      (-1) * C (L.permLabel (Equiv.swap b c)) = 0 at this
    rw [permLabel_one] at this
    linear_combination this
  let D : Equiv.Perm (Fin d) → Labelling Λ d → K := fun g L => C (L.permLabel g⁻¹)
  have hDdep : ∀ g g' L, g a = g' a → g b = g' b → D g' L = D g L := by
    intro g g' L ha hb
    have hua : (g⁻¹ * g') a = a := by rw [Equiv.Perm.mul_apply, ← ha, perm_inv_apply]
    have hub : (g⁻¹ * g') b = b := by rw [Equiv.Perm.mul_apply, ← hb, perm_inv_apply]
    have e : g'⁻¹ = (g⁻¹ * g')⁻¹ * g⁻¹ := by
      rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel, mul_one]
    show C (L.permLabel g'⁻¹) = C (L.permLabel g⁻¹)
    rw [e, permLabel_mul]
    exact hC1 _ hua hub _
  have hDanti : ∀ g L, D g L + D (g * Equiv.swap a b) L = 0 := by
    intro g L
    show C (L.permLabel g⁻¹) + C (L.permLabel (g * Equiv.swap a b)⁻¹) = 0
    rw [mul_inv_rev, Equiv.swap_inv, permLabel_mul]
    exact hC3 _
  have hDcoc : ∀ g L, D g L + D (g * ρ) L = D (g * Equiv.swap b c) L := by
    intro g L
    show C (L.permLabel g⁻¹) + C (L.permLabel (g * ρ)⁻¹) =
      C (L.permLabel (g * Equiv.swap b c)⁻¹)
    have e1 : L.permLabel (g * ρ)⁻¹ = (L.permLabel g⁻¹).permLabel ρ⁻¹ := by
      rw [mul_inv_rev, permLabel_mul]
    have e2 : L.permLabel (g * Equiv.swap b c)⁻¹ =
        (L.permLabel g⁻¹).permLabel (Equiv.swap b c) := by
      rw [mul_inv_rev, Equiv.swap_inv, permLabel_mul]
    rw [e1, e2]
    exact hC2 _
  have hDequiv : ∀ h g L, D (h * g) (L.permLabel h) = D g L := by
    intro h g L
    show C ((L.permLabel h).permLabel (h * g)⁻¹) = C (L.permLabel g⁻¹)
    rw [← permLabel_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  let pp : Fin d → Fin d → Equiv.Perm (Fin d) := fun i j =>
    if hij : i = j then 1 else Classical.choose (exists_perm_pair hab hij)
  have hpp : ∀ i j, i ≠ j → pp i j a = i ∧ pp i j b = j := by
    intro i j hij
    simp only [pp, dite_eq_right hij]
    exact Classical.choose_spec (exists_perm_pair hab hij)
  let tab : Fin d → Fin d → Labelling Λ d → K := fun i j L => if i = j then 0 else D (pp i j) L
  have htab : ∀ i j L, i ≠ j → tab i j L = D (pp i j) L := fun i j L h => ite_eq_right h
  have htab0 : ∀ i L, tab i i L = 0 := fun i L => ite_eq_left rfl
  have hT1 : ∀ i j l L, tab i j L + tab j l L = tab i l L := by
    intro i j l L
    by_cases hij : i = j
    · subst hij; rw [htab0, zero_add]
    by_cases hjl : j = l
    · subst hjl; rw [htab0, add_zero]
    by_cases hil : i = l
    · subst hil
      rw [htab0, htab _ _ _ hij, htab _ _ _ hjl]
      obtain ⟨h1, h2⟩ := hpp i j hij
      obtain ⟨h3, h4⟩ := hpp j i hjl
      rw [hDdep (pp i j * Equiv.swap a b) (pp j i) L
        (by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, h2, h3])
        (by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, h1, h4])]
      exact hDanti _ _
    · rw [htab _ _ _ hij, htab _ _ _ hjl, htab _ _ _ hil]
      obtain ⟨g, hga, hgb, hgc⟩ := exists_perm_triple hab hac hbc hij hil hjl
      have hρa : ρ a = b := by
        simp only [ρ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        exact Equiv.swap_apply_of_ne_of_ne hab.symm hbc
      have hρb : ρ b = c := by
        simp only [ρ, Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
      rw [hDdep g (pp i j) L (by rw [hga, (hpp i j hij).1]) (by rw [hgb, (hpp i j hij).2]),
        hDdep (g * ρ) (pp j l) L (by rw [Equiv.Perm.mul_apply, hρa, hgb, (hpp j l hjl).1])
          (by rw [Equiv.Perm.mul_apply, hρb, hgc, (hpp j l hjl).2]),
        hDdep (g * Equiv.swap b c) (pp i l) L
          (by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab hac, hga,
            (hpp i l hil).1])
          (by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hgc, (hpp i l hil).2])]
      exact hDcoc g L
  have hT2 : ∀ (h : Equiv.Perm (Fin d)) i j L, tab (h i) (h j) (L.permLabel h) = tab i j L := by
    intro h i j L
    by_cases hij : i = j
    · subst hij; rw [htab0, htab0]
    · have hij' : h i ≠ h j := fun e => hij (h.injective e)
      rw [htab _ _ _ hij', htab _ _ _ hij, hDdep (h * pp i j) (pp (h i) (h j)) _
        (by rw [Equiv.Perm.mul_apply, (hpp i j hij).1, (hpp _ _ hij').1])
        (by rw [Equiv.Perm.mul_apply, (hpp i j hij).2, (hpp _ _ hij').2]), hDequiv]
  have hCtab : ∀ L, C L = tab a b L := by
    intro L
    rw [htab _ _ _ hab, hDdep 1 (pp a b) L (by simp [(hpp a b hab).1])
      (by simp [(hpp a b hab).2])]
    show C L = C (L.permLabel 1⁻¹)
    rw [inv_one, permLabel_one]
  have hbad : ∀ (L : Labelling Λ d) (g : Equiv.Perm (Fin d)),
      (¬IsPartition univ L.supp ∨ L.supp.card < 2) →
      (¬IsPartition univ (L.permLabel g).supp ∨ (L.permLabel g).supp.card < 2) := by
    intro L g hL
    rcases hL with hL | hL
    · left
      intro h'
      have := isPartition_permLabel h' g.symm
      rw [permLabel_symm] at this
      exact hL this
    · right
      rwa [supp_permLabel, card_image_of_injective _ fun _ _ hh => Finset.map_injective _ hh]
  have hCbad : ∀ L : Labelling Λ d, (¬IsPartition univ L.supp ∨ L.supp.card < 2) → C L = 0 := by
    intro L hL
    rcases hL with hL | hL
    · exact hzero L (Or.inl hL)
    · exact hone L hL
  have hz : ∀ L : Labelling Λ d, (¬IsPartition univ L.supp ∨ L.supp.card < 2) →
      ∀ g i j, tab i j (L.permLabel g) = 0 := by
    intro L hL g i j
    by_cases hij : i = j
    · rw [hij, htab0]
    · rw [htab _ _ _ hij]
      exact hCbad _ (hbad _ _ (hbad L g hL))
  obtain ⟨A, hAinv, hAzero, hAoff, hApot⟩ := exists_cocycle_primitive hT1 hT2 a b
  let P : Labelling Λ d → Prop := fun L => ∀ u, L.permLabel u = L → ∀ j, tab (u j) j L = 0
  let E : Labelling Λ d → K := fun L => if P L then 0 else C L
  have hPbad : ∀ L : Labelling Λ d, (¬IsPartition univ L.supp ∨ L.supp.card < 2) → P L := by
    intro L hL u _ j
    have := hz L hL 1 (u j) j
    rwa [permLabel_one] at this
  have hgood : ∀ L, ¬P L →
      IsPartition univ L.supp ∧ 2 ≤ L.supp.card ∧ IsBalancedLabelling L := by
    intro L hP
    have hpart : IsPartition univ L.supp ∧ 2 ≤ L.supp.card := by
      by_contra hn
      rw [not_and_or, not_le] at hn
      exact hP (hPbad L hn)
    refine ⟨hpart.1, hpart.2, ?_⟩
    by_contra hne
    exact hP fun u hu j => labelCocycle_apply_eq_zero hT1 hT2 hpart.1 hpart.2 hne hu j
  have hPτ : ∀ L, P (L.permLabel (Equiv.swap a b)) → P L := by
    intro L h
    have := labelCocycle_stabilizer_permLabel hT2 h (Equiv.swap a b)
    rwa [permLabel_swap_swap] at this
  have hRcard : Fintype.card R ≤ Nat.factorial d + 2 := by
    have := Fintype.card_subtype_le (fun u : Equiv.Perm (Fin d) => u a = a ∧ u b = b)
    rw [Fintype.card_perm, Fintype.card_fin] at this
    simp only [R, Fintype.card_sum, Fintype.card_unit]
    omega
  refine ⟨Λ, inferInstance, g, A, E, κ, inferInstance, t', hΛ, hκ.trans (by gcongr), hg,
    fun L hL => ⟨hAzero L fun g' i j => hz L hL g' i j,
      ite_eq_left (hPbad L hL)⟩, fun u L hu => hAinv u L hu, fun L hL => ?_,
    fun u L hua hub => ?_, fun L J hLJ hiff => ?_, fun hK L => ?_,
    ⟨hexp.1, fun h hh => ?_⟩⟩
  · have hPL : ¬P L := fun h => hL (ite_eq_left h)
    obtain ⟨hpart, -, hhalf⟩ := hgood L hPL
    refine ⟨hhalf, hpart, ?_⟩
    by_contra hw
    exact hL (by rw [show E L = C L from ite_eq_right hPL]; exact hzero L (Or.inr hw))
  · have hC : C (L.permLabel u) = C L :=
      hC1 u⁻¹ (by rw [Equiv.Perm.inv_eq_iff_eq, hua]) (by rw [Equiv.Perm.inv_eq_iff_eq, hub]) L
    have hPeq : P (L.permLabel u) ↔ P L := ⟨fun h => by
      have := labelCocycle_stabilizer_permLabel hT2 h u⁻¹
      rwa [← permLabel_mul, inv_mul_cancel, permLabel_one] at this,
      fun h => labelCocycle_stabilizer_permLabel hT2 h u⟩
    exact if_congr hPeq rfl hC
  · show (if P L then 0 else C L) = 0
    split_ifs with hPL
    · rfl
    obtain ⟨hpart, -, -⟩ := hgood L hPL
    have hboth : ∀ C' ∈ L.supp, (a ∈ C' ∧ b ∈ C') ∨ (a ∉ C' ∧ b ∉ C') := by
      intro C' hC'
      rw [hLJ] at hC'
      simp only [mem_insert, mem_singleton] at hC'
      rcases hC' with h' | h' <;> rw [h']
      · by_cases ha : a ∈ J
        · exact Or.inl ⟨ha, hiff.1 ha⟩
        · exact Or.inr ⟨ha, fun hb => ha (hiff.2 hb)⟩
      · by_cases ha : a ∈ J
        · exact Or.inr ⟨fun h => mem_compl.1 h ha, fun h => mem_compl.1 h (hiff.1 ha)⟩
        · exact Or.inl ⟨mem_compl.2 ha, mem_compl.2 fun hb => ha (hiff.2 hb)⟩
    have hstab : L.permLabel (Equiv.swap a b) = L := permLabel_eq_self_of_maps fun C' hC' => by
      have : C'.map (Equiv.swap a b).toEmbedding = C' :=
        map_eq_of_forall_mem rfl fun i hi => swap_apply_mem hi (hboth C' hC')
      rw [this]; exact ⟨hC', rfl⟩
    obtain ⟨l, hl⟩ : ∃ l, Equiv.swap a b l = l := by
      by_cases ha : a ∈ J
      · obtain ⟨l, hl⟩ := hpart.nonempty Jᶜ (by rw [hLJ]; simp)
        have hlJ := mem_compl.1 hl
        exact ⟨l, Equiv.swap_apply_of_ne_of_ne (fun h => hlJ (h ▸ ha))
          (fun h => hlJ (h ▸ hiff.1 ha))⟩
      · obtain ⟨l, hl⟩ := hpart.nonempty J (by rw [hLJ]; simp)
        exact ⟨l, Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ hl))
          (fun h => ha (hiff.2 (h ▸ hl)))⟩
    have := labelCocycle_apply_eq_zero_of_fix hT1 hT2 hstab hl b
    rw [Equiv.swap_apply_right, ← hCtab] at this
    exact this
  · have hPL : P L := by
      by_cases hpart : IsPartition univ L.supp ∧ 2 ≤ L.supp.card
      · exact fun u hu j =>
          labelCocycle_apply_eq_zero_of_two_ne_zero hT1 hT2 hpart.1 hpart.2 hK hu j
      · rw [not_and_or, not_le] at hpart
        exact hPbad L hpart
    exact ite_eq_left hPL
  · have hpt : ∀ L, C L = A L - A (L.permLabel (Equiv.swap a b)) + E L := by
      intro L
      by_cases hPL : P L
      · rw [show E L = 0 from ite_eq_left hPL, hApot L hPL, hCtab]; ring
      · rw [show E L = C L from ite_eq_right hPL, hAoff L hPL,
          hAoff _ fun h => hPL (hPτ L h)]
        ring
    beta_reduce
    rw [sum_labelEval_comp_swap (fun x => (hg x).2) A a b h, ← hexp.2 h hh]
    simp only [hpt, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring

end B0117
