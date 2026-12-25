module

public import B0117.CocycleStep
public import B0117.PartialCocycleTop
public import B0117.PartialInnerSymmetrisation
public import B0117.PartialLabelCocycles

@[expose] public section

namespace B0117

open B0055

open Finset Function B0055.Labelling

open scoped Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

theorem sum_labelEvalSdiff_comp_swap {Λ : Type} [Fintype Λ] {S : Finset (Fin d)}
    (hS : IsUpperSet (S : Set (Fin d))) {g : Λ → Form K V} {π : Λ → ℕ}
    (hg : ∀ x, IsSymmetricOn (univ.filter fun j : Fin (g x).1 => π x ≤ j.val) (g x).2)
    (A : Labelling Λ d → K) {a b : Fin d} (haS : a ∈ S) (hbS : b ∈ S) (h : Fin d → V) :
    ∑ L, A L * labelEvalSdiff S g π L (h ∘ Equiv.swap a b) =
      ∑ L, A (L.permLabel (Equiv.swap a b)) * labelEvalSdiff S g π L h := by
  let e : Labelling Λ d ≃ Labelling Λ d :=
    ⟨fun L => L.permLabel (Equiv.swap a b), fun L => L.permLabel (Equiv.swap a b),
      fun L => permLabel_swap_swap L a b, fun L => permLabel_swap_swap L a b⟩
  refine Fintype.sum_equiv e _ _ fun L => ?_
  simp only [e, Equiv.coe_fn_mk]
  rw [permLabel_swap_swap, labelEvalSdiff_permLabel hS hg _ (fix_swap haS hbS)]

theorem exists_partial_cocycle_top_step {S : Finset (Fin d)} (hS : IsUpperSet (S : Set (Fin d)))
    {a b c : Fin d} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (haS : a ∈ S) (hbS : b ∈ S)
    (hcS : c ∈ S) {T : (Fin d → V) → K} (hT : IsPartialCocycleForm S a b c T) (w : ℕ)
    {ι : Type} [Fintype ι] (t : ι → Term K V d) (ht : IsExpansion Set.univ T (w + 1) t)
    (hf : ∀ k, ∀ B ∈ (t k).P, IsSymmetricOn (B ∩ S) ((t k).f B))
    (hno : ∀ k, ∀ B ∈ (t k).P, ¬S ⊆ B) :
    ∃ (Λ : Type) (_ : Fintype Λ) (g : Λ → Form K V) (π : Λ → ℕ) (A E : Labelling Λ d → K)
      (κ : Type) (_ : Fintype κ) (t' : κ → Term K V d),
      Fintype.card Λ ≤ (d + 1) * (d + 1) * (Fintype.card ι * 2 ^ d) ∧
      Fintype.card κ ≤ Fintype.card ι + Fintype.card ι * 2 ^ d *
        ((Nat.factorial d + 2) * 2 ^ (2 ^ d) * (3 * Fintype.card ι + 1) ^ d *
          (3 * Fintype.card ι)) ∧
      (∀ x, IsMultilinearOn univ (g x).2 ∧
        IsSymmetricOn (univ.filter fun j : Fin (g x).1 => π x ≤ j.val) (g x).2) ∧
      (∀ L, (¬IsPartition univ L.supp ∨ L.supp.card < 2) → A L = 0 ∧ E L = 0) ∧
      (∀ u : Equiv.Perm (Fin d), (∀ x, x ∉ S → u x = x) → ∀ L, u a = a →
        A (L.permLabel u) = A L) ∧
      (∀ L, E L ≠ 0 → IsBalancedLabellingOn S L ∧ IsPartition univ L.supp ∧
        weight L.supp = w + 1) ∧
      (∀ u : Equiv.Perm (Fin d), (∀ x, x ∉ S → u x = x) → ∀ L, u a = a → u b = b →
        E (L.permLabel u) = E L) ∧
      (∀ L J, J ⊆ S → J ∈ L.supp → S \ J ∈ L.supp → (a ∈ J ↔ b ∈ J) → E L = 0) ∧
      (∀ L, E L + E (L.permLabel (Equiv.swap a b)) = 0) ∧
      (∀ L, E L + E (L.permLabel (Equiv.swap a c * Equiv.swap a b)⁻¹) =
        E (L.permLabel (Equiv.swap b c))) ∧
      ((2 : K) ≠ 0 → ∀ L, E L = 0) ∧
      (∀ k J, J ∈ (t' k).P → ¬S ⊆ J) ∧
      IsExpansion Set.univ (fun h => T h - (∑ L, A L * labelEvalSdiff S g π L h -
        ∑ L, A L * labelEvalSdiff S g π L (h ∘ Equiv.swap a b)) -
          ∑ L, E L * labelEvalSdiff S g π L h) w t' := by
  let ρ := Equiv.swap a c * Equiv.swap a b
  have hρS : ∀ x, x ∉ S → ρ x = x := fix_mul (fix_swap haS hcS) (fix_swap haS hbS)
  let R := {u : Equiv.Perm (Fin d) // (∀ x, x ∉ S → u x = x) ∧ u a = a ∧ u b = b} ⊕
    Unit ⊕ Unit
  let ε : R → Fin 3 → K :=
    Sum.elim (fun _ => ![1, -1, 0]) (Sum.elim (fun _ => ![1, 1, 0]) fun _ => ![1, 1, -1])
  let σ : R → Fin 3 → Equiv.Perm (Fin d) :=
    Sum.elim (fun u => ![u.1.symm, 1, 1])
      (Sum.elim (fun _ => ![1, Equiv.swap a b, 1]) fun _ => ![1, ρ.symm, Equiv.swap b c])
  have hσS : ∀ r k, ∀ x, x ∉ S → σ r k x = x := by
    intro r k x hx
    rcases r with u | _ | _ <;> fin_cases k
    · exact (Equiv.symm_apply_eq _).2 (u.2.1 x hx).symm
    · rfl
    · rfl
    · rfl
    · exact fix_swap haS hbS x hx
    · rfl
    · rfl
    · exact (Equiv.symm_apply_eq _).2 (hρS x hx).symm
    · exact fix_swap hbS hcS x hx
  have hrel : ∀ r h, ∑ k, ε r k * T (h ∘ (σ r k).symm) = 0 := by
    intro r h
    rw [Fin.sum_univ_three]
    rcases r with u | _ | _
    · show (1 : K) * T (h ∘ ⇑u.1) + (-1) * T h + 0 * T h = 0
      rw [hT.1 u.1 u.2.1 u.2.2.1 u.2.2.2]; ring
    · show (1 : K) * T h + 1 * T (h ∘ ⇑(Equiv.swap a b)) + 0 * T h = 0
      linear_combination hT.2.1 h
    · show (1 : K) * T h + 1 * T (h ∘ ⇑ρ) + (-1) * T (h ∘ ⇑(Equiv.swap b c)) = 0
      linear_combination hT.2.2 h
  obtain ⟨Λ, _, g, π, C, κ, _, t', hΛ, hκ, hg, hrelC, hzero, hone, hSzero, hnot, hexp⟩ :=
    exists_partial_top_coefficients hS w ε σ hσS hrel t ht hf hno
  have hC1 : ∀ u : Equiv.Perm (Fin d), (∀ x, x ∉ S → u x = x) → u a = a → u b = b → ∀ L,
      C (L.permLabel u.symm) = C L := by
    intro u huS hua hub L
    have := hrelC (Sum.inl ⟨u, huS, hua, hub⟩) L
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
  have hDdep : ∀ g g', (∀ x, x ∉ S → g x = x) → (∀ x, x ∉ S → g' x = x) → ∀ L,
      g a = g' a → g b = g' b → D g' L = D g L := by
    intro g g' hgS hg'S L ha hb
    have hua : (g⁻¹ * g') a = a := by rw [Equiv.Perm.mul_apply, ← ha, perm_inv_apply]
    have hub : (g⁻¹ * g') b = b := by rw [Equiv.Perm.mul_apply, ← hb, perm_inv_apply]
    have e : g'⁻¹ = (g⁻¹ * g')⁻¹ * g⁻¹ := by
      rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel, mul_one]
    show C (L.permLabel g'⁻¹) = C (L.permLabel g⁻¹)
    rw [e, permLabel_mul]
    exact hC1 _ (fix_mul (fix_inv hgS) hg'S) hua hub _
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
    if hij : i ≠ j ∧ i ∈ S ∧ j ∈ S then
      Classical.choose (exists_perm_fix_pair hab hij.1 haS hbS hij.2.1 hij.2.2)
    else 1
  have hppS : ∀ i j, ∀ x, x ∉ S → pp i j x = x := by
    intro i j
    by_cases hij : i ≠ j ∧ i ∈ S ∧ j ∈ S
    · simp only [pp, dite_eq_left hij]
      exact (Classical.choose_spec (exists_perm_fix_pair hab hij.1 haS hbS hij.2.1 hij.2.2)).1
    · simp only [pp, dite_eq_right hij]
      exact fun _ _ => rfl
  have hpp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → pp i j a = i ∧ pp i j b = j := by
    intro i hi j hj hij
    have h' : i ≠ j ∧ i ∈ S ∧ j ∈ S := ⟨hij, hi, hj⟩
    simp only [pp, dite_eq_left h']
    exact (Classical.choose_spec (exists_perm_fix_pair hab hij haS hbS hi hj)).2
  let tab : Fin d → Fin d → Labelling Λ d → K := fun i j L => if i = j then 0 else D (pp i j) L
  have htab : ∀ i j L, i ≠ j → tab i j L = D (pp i j) L := fun i j L h => ite_eq_right h
  have htab0 : ∀ i L, tab i i L = 0 := fun i L => ite_eq_left rfl
  have hT1 : ∀ i ∈ S, ∀ j ∈ S, ∀ l ∈ S, ∀ L, tab i j L + tab j l L = tab i l L := by
    intro i hi j hj l hl L
    by_cases hij : i = j
    · subst hij; rw [htab0, zero_add]
    by_cases hjl : j = l
    · subst hjl; rw [htab0, add_zero]
    by_cases hil : i = l
    · subst hil
      rw [htab0, htab _ _ _ hij, htab _ _ _ hjl]
      obtain ⟨h1, h2⟩ := hpp i hi j hj hij
      obtain ⟨h3, h4⟩ := hpp j hj i hi hjl
      rw [hDdep (pp i j * Equiv.swap a b) (pp j i) (fix_mul (hppS i j) (fix_swap haS hbS))
        (hppS j i) L (by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, h2, h3])
        (by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, h1, h4])]
      exact hDanti _ _
    · rw [htab _ _ _ hij, htab _ _ _ hjl, htab _ _ _ hil]
      obtain ⟨g, hgS, hga, hgb, hgc⟩ :=
        exists_perm_fix_triple hab hac hbc hij hil hjl haS hbS hcS hi hj hl
      have hρa : ρ a = b := by
        simp only [ρ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        exact Equiv.swap_apply_of_ne_of_ne hab.symm hbc
      have hρb : ρ b = c := by
        simp only [ρ, Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
      rw [hDdep g (pp i j) hgS (hppS i j) L (by rw [hga, (hpp i hi j hj hij).1])
          (by rw [hgb, (hpp i hi j hj hij).2]),
        hDdep (g * ρ) (pp j l) (fix_mul hgS hρS) (hppS j l) L
          (by rw [Equiv.Perm.mul_apply, hρa, hgb, (hpp j hj l hl hjl).1])
          (by rw [Equiv.Perm.mul_apply, hρb, hgc, (hpp j hj l hl hjl).2]),
        hDdep (g * Equiv.swap b c) (pp i l) (fix_mul hgS (fix_swap hbS hcS)) (hppS i l) L
          (by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab hac, hga,
            (hpp i hi l hl hil).1])
          (by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hgc, (hpp i hi l hl hil).2])]
      exact hDcoc g L
  have hT2 : ∀ h : Equiv.Perm (Fin d), (∀ x, x ∉ S → h x = x) → ∀ i ∈ S, ∀ j ∈ S, ∀ L,
      tab (h i) (h j) (L.permLabel h) = tab i j L := by
    intro h hhS i hi j hj L
    by_cases hij : i = j
    · subst hij; rw [htab0, htab0]
    · have hij' : h i ≠ h j := fun e => hij (h.injective e)
      rw [htab _ _ _ hij', htab _ _ _ hij, hDdep (h * pp i j) (pp (h i) (h j))
        (fix_mul hhS (hppS i j)) (hppS _ _) _
        (by rw [Equiv.Perm.mul_apply, (hpp i hi j hj hij).1,
          (hpp _ (perm_mem_of_fix hhS hi) _ (perm_mem_of_fix hhS hj) hij').1])
        (by rw [Equiv.Perm.mul_apply, (hpp i hi j hj hij).2,
          (hpp _ (perm_mem_of_fix hhS hi) _ (perm_mem_of_fix hhS hj) hij').2]), hDequiv]
  have hCtab : ∀ L, C L = tab a b L := by
    intro L
    rw [htab _ _ _ hab, hDdep 1 (pp a b) (fun _ _ => rfl) (hppS a b) L
      (by simp [(hpp a haS b hbS hab).1]) (by simp [(hpp a haS b hbS hab).2])]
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
      ∀ g : Equiv.Perm (Fin d), (∀ x, x ∉ S → g x = x) → ∀ i ∈ S, ∀ j ∈ S,
        tab i j (L.permLabel g) = 0 := by
    intro L hL g _ i _ j _
    by_cases hij : i = j
    · rw [hij, htab0]
    · rw [htab _ _ _ hij]
      exact hCbad _ (hbad _ _ (hbad L g hL))
  obtain ⟨A, hAinv, hAzero, hAoff, hApot⟩ := exists_cocycle_primitive_on hT1 hT2 haS hbS
  let P : Labelling Λ d → Prop := fun L =>
    ∀ u : Equiv.Perm (Fin d), (∀ x, x ∉ S → u x = x) → L.permLabel u = L →
      ∀ j ∈ S, tab (u j) j L = 0
  let E : Labelling Λ d → K := fun L => if P L then 0 else C L
  have hPbad : ∀ L : Labelling Λ d, (¬IsPartition univ L.supp ∨ L.supp.card < 2) → P L := by
    intro L hL u huS _ j hj
    have := hz L hL 1 (fun _ _ => rfl) (u j) (perm_mem_of_fix huS hj) j hj
    rwa [permLabel_one] at this
  have hPS : ∀ L : Labelling Λ d, (∃ B ∈ L.supp, S ⊆ B) → P L := by
    intro L ⟨B, hB, hSB⟩ u _ _ j _
    by_cases hj : u j = j
    · rw [hj, htab0]
    · rw [htab _ _ _ hj]
      show C (L.permLabel (pp (u j) j)⁻¹) = 0
      refine hSzero _ ⟨B.map (pp (u j) j)⁻¹.toEmbedding, ?_,
        subset_map_of_fix (fix_inv (hppS (u j) j)) hSB⟩
      rw [supp_permLabel]
      exact mem_image_of_mem _ hB
  have hgood : ∀ L, ¬P L →
      IsPartition univ L.supp ∧ 2 ≤ L.supp.card ∧ IsBalancedLabellingOn S L := by
    intro L hP
    have hpart : IsPartition univ L.supp ∧ 2 ≤ L.supp.card := by
      by_contra hn
      rw [not_and_or, not_le] at hn
      exact hP (hPbad L hn)
    have hnoL : ∀ B ∈ L.supp, ¬S ⊆ B := fun B hB hSB => hP (hPS L ⟨B, hB, hSB⟩)
    refine ⟨hpart.1, hpart.2, ?_⟩
    by_contra hne
    exact hP fun u huS hu j hj => labelCocycle_apply_eq_zero_of_factors_on hT1 hT2
      (exists_fixing_factors_on ⟨a, haS⟩ hpart.1 hnoL hne huS hu) hj
  have hPτ : ∀ L, P (L.permLabel (Equiv.swap a b)) → P L := by
    intro L h
    have := labelCocycle_stabilizer_permLabel_on hT2 h (fix_swap haS hbS)
    rwa [permLabel_swap_swap] at this
  have hPperm : ∀ u : Equiv.Perm (Fin d), (∀ x, x ∉ S → u x = x) → ∀ L,
      (P (L.permLabel u) ↔ P L) := fun u huS L => ⟨fun h => by
    have := labelCocycle_stabilizer_permLabel_on hT2 h (fix_inv huS)
    rwa [← permLabel_mul, inv_mul_cancel, permLabel_one] at this,
    fun h => labelCocycle_stabilizer_permLabel_on hT2 h huS⟩
  have hRcard : Fintype.card R ≤ Nat.factorial d + 2 := by
    have := Fintype.card_subtype_le
      (fun u : Equiv.Perm (Fin d) => (∀ x, x ∉ S → u x = x) ∧ u a = a ∧ u b = b)
    rw [Fintype.card_perm, Fintype.card_fin] at this
    simp only [R, Fintype.card_sum, Fintype.card_unit]
    omega
  refine ⟨Λ, inferInstance, g, π, A, E, κ, inferInstance, t', hΛ, hκ.trans (by gcongr), hg,
    fun L hL => ⟨hAzero L fun g' hg' i hi j hj => hz L hL g' hg' i hi j hj,
      ite_eq_left (hPbad L hL)⟩, fun u hu L hua => hAinv u hu L hua, fun L hL => ?_,
    fun u huS L hua hub => ?_, fun L J hJS hJ hJc hiff => ?_, fun L => ?_, fun L => ?_,
    fun hK L => ?_, hnot, ⟨hexp.1, fun h hh => ?_⟩⟩
  · have hPL : ¬P L := fun h => hL (ite_eq_left h)
    obtain ⟨hpart, -, hhalf⟩ := hgood L hPL
    refine ⟨hhalf, hpart, ?_⟩
    by_contra hw
    exact hL (by rw [show E L = C L from ite_eq_right hPL]; exact hzero L (Or.inr hw))
  · have hC : C (L.permLabel u) = C L :=
      hC1 u⁻¹ (fix_inv huS) (by rw [Equiv.Perm.inv_eq_iff_eq, hua])
        (by rw [Equiv.Perm.inv_eq_iff_eq, hub]) L
    have hPeq : P (L.permLabel u) ↔ P L := ⟨fun h => by
      have := labelCocycle_stabilizer_permLabel_on hT2 h (fix_inv huS)
      rwa [← permLabel_mul, inv_mul_cancel, permLabel_one] at this,
      fun h => labelCocycle_stabilizer_permLabel_on hT2 h huS⟩
    exact if_congr hPeq rfl hC
  · show (if P L then 0 else C L) = 0
    split_ifs with hPL
    · rfl
    obtain ⟨hpart, -, -⟩ := hgood L hPL
    have hdisj : ∀ B ∈ L.supp, ∀ C' ∈ L.supp, B ≠ C' → ∀ i ∈ C', i ∉ B :=
      fun B hB C' hC' hBC i hi hiB => disjoint_left.1 (hpart.disjoint B hB C' hC' hBC) hiB hi
    have hSmem : ∀ x ∈ S, x ∈ J ∨ x ∈ S \ J := fun x hx => by
      by_cases hxJ : x ∈ J
      · exact Or.inl hxJ
      · exact Or.inr (mem_sdiff.2 ⟨hx, hxJ⟩)
    have hboth : ∀ C' ∈ L.supp, (a ∈ C' ∧ b ∈ C') ∨ (a ∉ C' ∧ b ∉ C') := by
      intro C' hC'
      by_cases h1 : C' = J
      · rw [h1]
        by_cases ha : a ∈ J
        · exact Or.inl ⟨ha, hiff.1 ha⟩
        · exact Or.inr ⟨ha, fun hb => ha (hiff.2 hb)⟩
      by_cases h2 : C' = S \ J
      · rw [h2]
        by_cases ha : a ∈ J
        · exact Or.inr ⟨fun h => (mem_sdiff.1 h).2 ha, fun h => (mem_sdiff.1 h).2 (hiff.1 ha)⟩
        · exact Or.inl ⟨mem_sdiff.2 ⟨haS, ha⟩, mem_sdiff.2 ⟨hbS, fun hb => ha (hiff.2 hb)⟩⟩
      have hout : ∀ x ∈ S, x ∉ C' := fun x hx => by
        rcases hSmem x hx with h | h
        · exact hdisj C' hC' J hJ h1 x h
        · exact hdisj C' hC' (S \ J) hJc h2 x h
      exact Or.inr ⟨hout a haS, hout b hbS⟩
    have hstab : L.permLabel (Equiv.swap a b) = L := permLabel_eq_self_of_maps fun C' hC' => by
      have : C'.map (Equiv.swap a b).toEmbedding = C' :=
        map_eq_of_forall_mem rfl fun i hi => swap_apply_mem hi (hboth C' hC')
      rw [this]; exact ⟨hC', rfl⟩
    obtain ⟨l, hlS, hl⟩ : ∃ l ∈ S, Equiv.swap a b l = l := by
      by_cases ha : a ∈ J
      · obtain ⟨l, hl⟩ := hpart.nonempty (S \ J) hJc
        obtain ⟨hlS, hlJ⟩ := mem_sdiff.1 hl
        exact ⟨l, hlS, Equiv.swap_apply_of_ne_of_ne (fun h => hlJ (h ▸ ha))
          (fun h => hlJ (h ▸ hiff.1 ha))⟩
      · obtain ⟨l, hl⟩ := hpart.nonempty J hJ
        exact ⟨l, hJS hl, Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ hl))
          (fun h => ha (hiff.2 (h ▸ hl)))⟩
    have := labelCocycle_apply_eq_zero_of_fix_on hT1 hT2 (fix_swap haS hbS) hstab hlS hl hbS
    rw [Equiv.swap_apply_right, ← hCtab] at this
    exact this
  · have h1 := hPperm _ (fix_swap haS hbS) L
    show (if P L then 0 else C L) + (if P (L.permLabel (Equiv.swap a b)) then 0
      else C (L.permLabel (Equiv.swap a b))) = 0
    by_cases hPL : P L
    · rw [ite_eq_left hPL, ite_eq_left (h1.2 hPL), add_zero]
    · rw [ite_eq_right hPL, ite_eq_right (mt h1.1 hPL)]
      exact hC3 L
  · have h1 := hPperm _ (fix_inv hρS) L
    have h2 := hPperm _ (fix_swap hbS hcS) L
    show (if P L then 0 else C L) + (if P (L.permLabel ρ⁻¹) then 0
      else C (L.permLabel ρ⁻¹)) = (if P (L.permLabel (Equiv.swap b c)) then 0
      else C (L.permLabel (Equiv.swap b c)))
    by_cases hPL : P L
    · rw [ite_eq_left hPL, ite_eq_left (h1.2 hPL), ite_eq_left (h2.2 hPL), add_zero]
    · rw [ite_eq_right hPL, ite_eq_right (mt h1.1 hPL), ite_eq_right (mt h2.1 hPL)]
      exact hC2 L
  · have hPL : P L := by
      by_cases hSB : ∃ B ∈ L.supp, S ⊆ B
      · exact hPS L hSB
      have hnoL : ∀ B ∈ L.supp, ¬S ⊆ B := fun B hB h => hSB ⟨B, hB, h⟩
      by_cases hpart : IsPartition univ L.supp ∧ 2 ≤ L.supp.card
      · exact fun u huS hu j hj => labelCocycle_apply_eq_zero_of_two_ne_zero_on hT1 hT2 ⟨a, haS⟩
          hpart.1 hnoL hK huS hu hj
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
    rw [sum_labelEvalSdiff_comp_swap hS (fun x => (hg x).2) A haS hbS h, ← hexp.2 h hh]
    simp only [hpt, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring

end B0117
