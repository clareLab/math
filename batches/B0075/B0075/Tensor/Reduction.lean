module

public import B0075.Multilinear.Span
public import B0075.Tensor.Increment
public import B0075.Tensor.SpanDecomposition
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace B0075

open Finset Module
open scoped Pointwise

theorem mass_le_mass_and_add {β : Type*} [Fintype β] {w : β → ℝ} (hw : ∀ b, 0 ≤ w b)
    (P Q : β → Prop) : mass w P ≤ mass w (fun b => P b ∧ ¬ Q b) + mass w Q := by
  classical
  rw [mass_eq, mass_eq, mass_eq, ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  by_cases hP : P b <;> by_cases hQ : Q b <;> simp [hP, hQ, hw b]

variable {α : Type*} [LinearOrder α] [Fintype α]

theorem exists_reduction_step {S : Finset α} {e : α} (he : e ∈ S) {𝒥 : Finset (Finset α)}
    (h𝒥 : 𝒥 ⊆ (S.erase e).powerset.erase ∅)
    (hup : ∀ J ∈ 𝒥, ∀ J' ∈ (S.erase e).powerset.erase ∅, J ⊆ J' → J' ∈ 𝒥)
    {I : Finset α} (hI : I ∈ 𝒥) (hmin : ∀ J ∈ 𝒥, ¬ J ⊂ I) (k K₁ K₂ : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (K : ℕ) (ε' : ℝ), 0 < ε' ∧ ∀ (F : Type) [Field F] [Fintype F] (V : Type)
      [AddCommGroup V] [Module F V] [Fintype V] (Wt : Submodule F ((α → V) → F))
      (Wl Wr : Finset α → Submodule F ((α → V) → F)), Wt ≤ forms S → finrank F Wt ≤ k →
      (∀ J, Wl J ≤ forms J ∧ finrank F (Wl J) ≤ k) →
      (∀ J, Wr J ≤ forms (S \ J) ∧ finrank F (Wr J) ≤ k) →
      ∀ (w₀ : (α → V) → ℝ) (ws : (α → V) → (α → V) → ℝ), IsProbability w₀ →
      (∀ s, w₀ s ≠ 0 → ∀ J ∈ I.powerset.erase ∅, ∀ g ∈ Wl J * forms (I \ J), g s = 0) →
      VanishingImpliesLowRank (F := F) I w₀ K₁ (1 - ε) →
      (∀ s, w₀ s ≠ 0 → IsProbability (ws s) ∧
        VanishingImpliesLowRank (F := F) (S \ I) (ws s) K₂ (1 - ε)) →
      ∃ (Wt' : Submodule F ((α → V) → F)) (Wl' Wr' : Finset α → Submodule F ((α → V) → F)),
        Wt' ≤ forms S ∧ finrank F Wt' ≤ K ∧ (∀ J, Wl' J ≤ forms J ∧ finrank F (Wl' J) ≤ K) ∧
        (∀ J, Wr' J ≤ forms (S \ J) ∧ finrank F (Wr' J) ≤ K) ∧
        ∀ r ∈ forms S, InReducedSpan S e 𝒥 Wt Wl Wr k r →
          1 - ε' ≤ ∑ s, w₀ s * vanishingProb (ws s) (contract I s r) →
            InReducedSpan S e (𝒥.erase I) Wt' Wl' Wr' K r := by
  set g₃ := ε / 4
  set tb := K₂ + (2 ^ I.card + 1) * k
  set g₄ := 2 ^ S.card * K₂ + 2 ^ S.card * (2 * k)
  set g₅ := (tb + 1) * g₄
  set zb := ⌊(k * tb : ℝ) / g₃⌋₊
  have hg₃ : 0 < g₃ := by positivity
  refine ⟨k + K₁ + zb + k * g₅, ε * g₃, by positivity, ?_⟩
  intro F _ _ V _ _ _ Wt Wl Wr hWt hWtk hWl hWr w₀ ws hw₀ h1 h2 h3
  classical
  set P := (S.erase e).powerset.erase ∅
  set Ic := S \ I
  have hIP : I ∈ P := h𝒥 hI
  have hIS' : I ⊆ S.erase e := mem_powerset.1 (mem_erase.1 hIP).2
  have hIS : I ⊆ S := hIS'.trans (erase_subset e S)
  have heI : e ∉ I := fun h => (mem_erase.1 (hIS' h)).1 rfl
  have heIc : e ∈ Ic := mem_sdiff.2 ⟨he, heI⟩
  obtain ⟨L, hL, hLf⟩ := h2
  have hVs : ∀ s, ∃ Vs : Finset α → Submodule F ((α → V) → F), w₀ s ≠ 0 →
      (∀ J, Vs J ≤ forms J ∧ finrank F (Vs J) ≤ K₂) ∧ ∀ x ∈ forms Ic,
        1 - ε ≤ vanishingProb (ws s) x → x ∈ ⨆ J ∈ Ic.powerset.erase ∅, Vs J * forms (Ic \ J) := by
    intro s
    by_cases hs : w₀ s = 0
    · exact ⟨fun _ => ⊥, fun h => absurd hs h⟩
    · obtain ⟨Vs, hVs1, hVs2⟩ := (h3 s hs).2
      exact ⟨Vs, fun _ => ⟨hVs1, hVs2⟩⟩
  choose Vs hVs using hVs
  let T : (α → V) → Submodule F ((α → V) → F) := fun s => Vs s Ic ⊔
    (Wt.map (contract I s).toLinearMap ⊔
      ⨆ J ∈ (I.powerset.erase ∅).erase I, (Wr J).map (contract I s).toLinearMap)
  have hTfin : ∀ s, w₀ s ≠ 0 → finrank F (T s) ≤ tb := by
    intro s hs
    have h1' := Submodule.finrank_add_le_finrank_add_finrank (Vs s Ic)
      (Wt.map (contract I s).toLinearMap ⊔
        ⨆ J ∈ (I.powerset.erase ∅).erase I, (Wr J).map (contract I s).toLinearMap)
    have h2' := Submodule.finrank_add_le_finrank_add_finrank (Wt.map (contract I s).toLinearMap)
      (⨆ J ∈ (I.powerset.erase ∅).erase I, (Wr J).map (contract I s).toLinearMap)
    have h3' := finrank_iSup_le_mul ((I.powerset.erase ∅).erase I)
      (fun J => (Wr J).map (contract I s).toLinearMap) (k := k)
      fun J _ => (Submodule.finrank_map_le _ _).trans (hWr J).2
    have h4' : ((I.powerset.erase ∅).erase I).card ≤ 2 ^ I.card :=
      (card_erase_le.trans card_erase_le).trans (card_powerset I).le
    have h5' := (Submodule.finrank_map_le (contract I s).toLinearMap Wt).trans hWtk
    have h6' := ((hVs s hs).1 Ic).2
    have h7' := Nat.mul_le_mul_right k h4'
    simp only [T, tb]
    nlinarith
  let Good : ((α → V) → F) → Prop := fun r => r ∈ forms S ∧ InReducedSpan S e 𝒥 Wt Wl Wr k r ∧
    1 - ε * g₃ ≤ ∑ s, w₀ s * vanishingProb (ws s) (contract I s r)
  have hdec : ∀ r, ∃ (H : Finset α → Submodule F ((α → V) → F)) (r₁ r₂ r₃ r₄ : (α → V) → F),
      Good r → (∀ J, H J ≤ forms (S \ J) ∧ finrank F (H J) ≤ k) ∧ r₁ ∈ lowerPart S I Wl ∧
        r₂ ∈ crossPart S e 𝒥 I Wl Wr H ∧ r₃ ∈ upperPart I Wt Wr ∧ r₄ ∈ forms I * H I ∧
        r = r₁ + r₂ + r₃ + r₄ := by
    intro r
    by_cases hr : Good r
    · obtain ⟨H, hH, hrH⟩ := hr.2.1
      have h := fixedPart_sup_le h𝒥 hI hmin Wt Wl Wr H hrH
      obtain ⟨y, hy, r₄, hr₄, hy4⟩ := Submodule.mem_sup.1 h
      obtain ⟨y', hy', r₃, hr₃, hy3⟩ := Submodule.mem_sup.1 hy
      obtain ⟨r₁, hr₁, r₂, hr₂, hy2⟩ := Submodule.mem_sup.1 hy'
      exact ⟨H, r₁, r₂, r₃, r₄, fun _ => ⟨hH, hr₁, hr₂, hr₃, hr₄, by rw [← hy4, ← hy3, ← hy2]⟩⟩
    · exact ⟨fun _ => ⊥, 0, 0, 0, 0, fun h => absurd h hr⟩
  choose H r₁ r₂ r₃ r₄ hdec using hdec
  have hcs : ∀ r, Good r → ∀ s, contract I s r = contract I s (r₁ r) + contract I s (r₂ r) +
      contract I s (r₃ r) + contract I s (r₄ r) := fun r hr s => by
    conv_lhs => rw [(hdec r hr).2.2.2.2.2]
    simp only [map_add]
  have ht : ∀ r s, ∃ t : (α → V) → F, Good r → w₀ s ≠ 0 →
      1 - ε ≤ vanishingProb (ws s) (contract I s r) →
        t ∈ T s ∧ IsDegenerate Ic e g₄ (contract I s (r₄ r) - t) := by
    intro r s
    by_cases hc : Good r ∧ w₀ s ≠ 0 ∧ 1 - ε ≤ vanishingProb (ws s) (contract I s r)
    · obtain ⟨hr, hs, hz⟩ := hc
      have hmem := (hVs s hs).2 (contract I s r) (contract_mem_forms s hr.1) hz
      have hIcQ : Ic ∈ Ic.powerset.erase ∅ :=
        mem_erase.2 ⟨nonempty_iff_ne_empty.1 ⟨e, heIc⟩, mem_powerset_self Ic⟩
      rw [← insert_erase hIcQ, Finset.iSup_insert] at hmem
      obtain ⟨v₀, hv₀, y₀, hy₀, hsum⟩ := Submodule.mem_sup.1 hmem
      have hv₀' : v₀ ∈ Vs s Ic := by
        rw [sdiff_self, bot_eq_empty, forms_empty, Submodule.mul_one] at hv₀
        exact hv₀
      have hy₀' : IsDegenerate Ic e (2 ^ S.card * K₂) y₀ := by
        refine (isDegenerate_of_mem_iSup ((Ic.powerset.erase ∅).erase Ic) _ (k := K₂)
          (fun J hJ x hx => ?_) hy₀).mono ?_
        · have hJQ := mem_erase.1 hJ
          have hJIc : J ⊆ Ic := mem_powerset.1 (mem_erase.1 hJQ.2).2
          exact isDegenerate_of_mem_mul hJIc (nonempty_iff_ne_empty.2 (mem_erase.1 hJQ.2).1)
            hJQ.1 ((hVs s hs).1 J).1 le_rfl (Or.inl ((hVs s hs).1 J).2) hx
        · refine Nat.mul_le_mul_right _ ?_
          calc ((Ic.powerset.erase ∅).erase Ic).card ≤ (Ic.powerset.erase ∅).card :=
                card_erase_le
            _ ≤ Ic.powerset.card := card_erase_le
            _ = 2 ^ Ic.card := card_powerset _
            _ ≤ 2 ^ S.card := Nat.pow_le_pow_right (by norm_num) (card_le_card sdiff_subset)
      have h3m := contract_upperPart_mem s (hdec r hr).2.2.2.1
      have hc₁ := contract_lowerPart_eq_zero hIS (fun J => (hWl J).1) (h1 s hs) (hdec r hr).2.1
      have hc₂ := isDegenerate_contract_crossPart he hIS' hWl hWr (hdec r hr).1 s
        (hdec r hr).2.2.1
      refine ⟨v₀ - contract I s (r₃ r), fun _ _ _ =>
        ⟨Submodule.sub_mem _ (Submodule.mem_sup_left hv₀') (Submodule.mem_sup_right h3m), ?_⟩⟩
      have heq : contract I s (r₄ r) - (v₀ - contract I s (r₃ r)) =
          y₀ - contract I s (r₂ r) := by
        have h := hcs r hr s
        rw [hc₁, ← hsum] at h
        linear_combination -h
      rw [heq]
      exact hy₀'.sub hc₂
    · exact ⟨0, fun hr hs hz => absurd ⟨hr, hs, hz⟩ hc⟩
  choose t ht using ht
  have hbad : ∀ r, Good r →
      mass w₀ (fun s => vanishingProb (ws s) (contract I s r) ≤ 1 - ε) ≤ g₃ := by
    intro r hr
    have hm := mass_mul_le hw₀ (fun s => vanishingProb (ws s) (contract I s r))
      (fun s hs => mass_le_one (h3 s hs).1 _) (ε := ε) (η := ε * g₃) hr.2.2
    have h' : mass w₀ (fun s => vanishingProb (ws s) (contract I s r) ≤ 1 - ε) * ε ≤ g₃ * ε := by
      linarith
    exact le_of_mul_le_mul_right h' hε
  let Close : Submodule F ((α → V) → F) → ((α → V) → F) → (α → V) → Prop := fun Z r s =>
    ∃ z ∈ Z, IsDegenerate Ic e g₅ (contract I s (r₄ r) - z)
  let G : Submodule F ((α → V) → F) → (α → V) → Set ((α → V) → F) := fun Z s =>
    {x | x ∈ T s ∧ ∃ z ∈ Z, IsDegenerate Ic e g₄ (z - x)}
  let Φ : Submodule F ((α → V) → F) → ℝ := fun Z =>
    ∑ s, w₀ s * (finrank F (Submodule.span F (G Z s)) : ℝ)
  let Pz : Submodule F ((α → V) → F) → Prop := fun Z =>
    ∀ r, Good r → mass w₀ (fun s => ¬ Close Z r s) ≤ 2 * g₃
  have hΦB : ∀ Z, Z ≤ forms Ic → Φ Z ≤ tb := by
    intro Z _
    calc Φ Z ≤ ∑ s, w₀ s * (tb : ℝ) := sum_le_sum fun s _ => by
          by_cases hs : w₀ s = 0
          · simp [hs]
          · refine mul_le_mul_of_nonneg_left ?_ (hw₀.1 s)
            have h' : finrank F (Submodule.span F (G Z s)) ≤ tb :=
              (Submodule.finrank_mono (Submodule.span_le.2 fun x (hx : x ∈ G Z s) => hx.1)).trans
                (hTfin s hs)
            exact_mod_cast h'
      _ = tb := by rw [← sum_mul, hw₀.2, one_mul]
  have hstep : ∀ Z, Z ≤ forms Ic → ¬ Pz Z → ∃ Z', Z' ≤ forms Ic ∧
      finrank F Z' ≤ finrank F Z + k ∧ Φ Z + g₃ ≤ Φ Z' := by
    intro Z hZ hnP
    simp only [Pz] at hnP
    push Not at hnP
    obtain ⟨r, hr, hlt⟩ := hnP
    have hHr := (hdec r hr).1 I
    refine ⟨Z ⊔ H r I, sup_le hZ hHr.1, (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      (Nat.add_le_add_left hHr.2 _), ?_⟩
    have hgood : 2 * g₃ - g₃ ≤ mass w₀ (fun s => ¬ Close Z r s ∧
        ¬ vanishingProb (ws s) (contract I s r) ≤ 1 - ε) := by
      have h' := mass_le_mass_and_add hw₀.1 (fun s => ¬ Close Z r s)
        (fun s => vanishingProb (ws s) (contract I s r) ≤ 1 - ε)
      linarith [hbad r hr]
    have hterm : ∀ s, w₀ s * (finrank F (Submodule.span F (G Z s)) : ℝ) +
        (if ¬ Close Z r s ∧ ¬ vanishingProb (ws s) (contract I s r) ≤ 1 - ε then w₀ s else 0) ≤
          w₀ s * (finrank F (Submodule.span F (G (Z ⊔ H r I) s)) : ℝ) := by
      intro s
      have hmono : Submodule.span F (G Z s) ≤ Submodule.span F (G (Z ⊔ H r I) s) :=
        Submodule.span_mono fun x hx => ⟨hx.1, hx.2.elim fun z hz =>
          ⟨z, Submodule.mem_sup_left hz.1, hz.2⟩⟩
      by_cases hs : w₀ s = 0
      · simp [hs]
      split_ifs with hg
      · have hz : 1 - ε ≤ vanishingProb (ws s) (contract I s r) := le_of_lt (not_le.1 hg.2)
        obtain ⟨htT, htdeg⟩ := ht r s hr hs hz
        have hin : t r s ∈ Submodule.span F (G (Z ⊔ H r I) s) :=
          Submodule.subset_span ⟨htT, contract I s (r₄ r), Submodule.mem_sup_right
            (contract_mem_of_mem_mul_forms hHr.1 s (hdec r hr).2.2.2.2.1), htdeg⟩
        have hnot : t r s ∉ Submodule.span F (G Z s) := by
          intro hmem
          obtain ⟨n, g, hn, hgG, hspan⟩ := exists_fin_spanning (F := F) (G Z s)
          rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at hmem
          obtain ⟨c, hc⟩ := hmem
          choose z hzZ hzdeg using fun i => (hgG i).2
          refine hg.1 ⟨∑ i, c i • z i, sum_mem fun i _ => Z.smul_mem _ (hzZ i), ?_⟩
          have hdeg := isDegenerate_sum univ (fun i => c i • (g i - z i))
            fun i _ => by
              have h' := ((hzdeg i).neg).smul (c i)
              rwa [neg_sub] at h'
          have hsum' := htdeg.add hdeg
          have hn' : n ≤ tb := hn.trans ((Submodule.finrank_mono
            (Submodule.span_le.2 fun x (hx : x ∈ G Z s) => hx.1)).trans (hTfin s hs))
          have heq : contract I s (r₄ r) - ∑ i, c i • z i =
              contract I s (r₄ r) - t r s + ∑ i, c i • (g i - z i) := by
            rw [← hc]
            simp only [smul_sub, sum_sub_distrib]
            abel
          rw [heq]
          refine hsum'.mono ?_
          rw [card_univ, Fintype.card_fin]
          calc g₄ + n * g₄ ≤ g₄ + tb * g₄ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hn') _
            _ = g₅ := by simp only [g₅]; ring
        have hlt' := Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_of_ne hmono fun h => hnot (h ▸ hin))
        have h' : (finrank F (Submodule.span F (G Z s)) : ℝ) + 1 ≤
            finrank F (Submodule.span F (G (Z ⊔ H r I) s)) := by exact_mod_cast hlt'
        nlinarith [hw₀.1 s]
      · rw [add_zero]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast Submodule.finrank_mono hmono)
          (hw₀.1 s)
    have hsum := sum_le_sum fun s (_ : s ∈ univ) => hterm s
    have hmeq : mass w₀ (fun s => ¬ Close Z r s ∧ ¬ vanishingProb (ws s) (contract I s r) ≤ 1 - ε) =
        ∑ s, (if ¬ Close Z r s ∧ ¬ vanishingProb (ws s) (contract I s r) ≤ 1 - ε then w₀ s
          else 0) := by
      rw [mass_eq]
      exact sum_congr rfl fun s _ => by split_ifs <;> rfl
    rw [sum_add_distrib, ← hmeq] at hsum
    simp only [Φ]
    linarith
  obtain ⟨Z, hZ, hZP, hZfin⟩ := exists_of_energy_increment (F := F) (fun Z => Z ≤ forms Ic) Pz Φ
    (B := tb) (c := g₃) k hg₃ hΦB bot_le
    (sum_nonneg fun s _ => mul_nonneg (hw₀.1 s) (Nat.cast_nonneg _)) hstep
  have hZb : finrank F Z ≤ zb := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hg₃]
    linarith
  let Wl' : Finset α → Submodule F ((α → V) → F) := fun J => if J ⊆ I then Wl J ⊔ L J else Wl J
  let Wr' : Finset α → Submodule F ((α → V) → F) := fun J => if J = I then Wr J ⊔ Z else Wr J
  have hWl'ge : ∀ J, Wl J ≤ Wl' J := fun J => by
    by_cases h : J ⊆ I <;> simp [Wl', h]
  have hLle : ∀ J, J ⊆ I → L J ≤ Wl' J := fun J h => by simp [Wl', h]
  have hWr'ge : ∀ J, Wr J ≤ Wr' J := fun J => by
    by_cases h : J = I <;> simp [Wr', h]
  have hZle : Z ≤ Wr' I := by simp [Wr']
  have hPI : ∀ J ∈ I.powerset.erase ∅, J ∈ P \ 𝒥.erase I := by
    intro J hJ
    have hJI : J ⊆ I := mem_powerset.1 (mem_erase.1 hJ).2
    refine mem_sdiff.2 ⟨mem_erase.2 ⟨(mem_erase.1 hJ).1, mem_powerset.2 (hJI.trans hIS')⟩,
      fun h => ?_⟩
    have h' := mem_erase.1 h
    exact hmin J h'.2 (Finset.ssubset_iff_subset_ne.2 ⟨hJI, h'.1⟩)
  have hfixJ : ∀ J ∈ P \ 𝒥.erase I, Wl' J * forms (S \ J) ⊔ forms J * Wr' J ≤
      fixedPart S e (𝒥.erase I) Wt Wl' Wr' := fun J hJ =>
    (le_biSup (fun J => Wl' J * forms (S \ J) ⊔ forms J * Wr' J) (mem_coe.2 hJ)).trans
      le_sup_right
  have hlow : lowerPart S I Wl ≤ fixedPart S e (𝒥.erase I) Wt Wl' Wr' :=
    iSup₂_le fun J hJ => (mul_le_mul' (hWl'ge J) le_rfl).trans
      (le_sup_left.trans (hfixJ J (hPI J (mem_erase.1 hJ).2)))
  have hupp : upperPart I Wt Wr ≤ fixedPart S e (𝒥.erase I) Wt Wl' Wr' :=
    sup_le le_sup_left (iSup₂_le fun J hJ => (mul_le_mul' le_rfl (hWr'ge J)).trans
      (le_sup_right.trans (hfixJ J (hPI J (mem_erase.1 hJ).2))))
  have hbpart : (⨆ J ∈ I.powerset.erase ∅, L J * forms (S \ J)) ≤
      fixedPart S e (𝒥.erase I) Wt Wl' Wr' :=
    iSup₂_le fun J hJ => (mul_le_mul' (hLle J (mem_powerset.1 (mem_erase.1 hJ).2))
      le_rfl).trans (le_sup_left.trans (hfixJ J (hPI J hJ)))
  have hIfix : forms I * Z ≤ fixedPart S e (𝒥.erase I) Wt Wl' Wr' :=
    (mul_le_mul' le_rfl hZle).trans (le_sup_right.trans (hfixJ I (hPI I
      (mem_erase.2 ⟨(mem_erase.1 hIP).1,
        mem_powerset_self I⟩))))
  refine ⟨Wt, Wl', Wr', hWt, hWtk.trans (by omega), fun J => ?_, fun J => ?_,
    fun r hr hrC hrz => ?_⟩
  · by_cases h : J ⊆ I
    · have e1 : Wl' J = Wl J ⊔ L J := by simp [Wl', h]
      rw [e1]
      exact ⟨sup_le (hWl J).1 (hL J).1, (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
        (by have := (hWl J).2; have := (hL J).2; omega)⟩
    · have e1 : Wl' J = Wl J := by simp [Wl', h]
      rw [e1]
      exact ⟨(hWl J).1, (hWl J).2.trans (by omega)⟩
  · by_cases h : J = I
    · subst h
      have e1 : Wr' J = Wr J ⊔ Z := by simp [Wr']
      rw [e1]
      exact ⟨sup_le (hWr J).1 hZ, (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
        (by have := (hWr J).2; omega)⟩
    · have e1 : Wr' J = Wr J := by simp [Wr', h]
      rw [e1]
      exact ⟨(hWr J).1, (hWr J).2.trans (by omega)⟩
  have hG : Good r := ⟨hr, hrC, hrz⟩
  obtain ⟨hH, hr₁, hr₂, hr₃, hr₄, hreq⟩ := hdec r hG
  set Hr := H r I
  have hHrIc : Hr ≤ forms Ic := (hH I).1
  let X : Set ((α → V) → F) := {x | x ∈ Hr ∧ ∃ z ∈ Z, IsDegenerate Ic e g₅ (x - z)}
  set Y := Submodule.span F X
  have hYH : Y ≤ Hr := Submodule.span_le.2 fun x (hx : x ∈ X) => hx.1
  obtain ⟨Y'', hY''⟩ := Submodule.exists_isCompl Y
  set Y' := Y'' ⊓ Hr
  have hsup : Y ⊔ Y' = Hr := by
    rw [← sup_inf_assoc_of_le Y'' hYH, hY''.sup_eq_top, top_inf_eq]
  have hinf : Y ⊓ Y' = ⊥ :=
    eq_bot_iff.2 ((inf_le_inf_left Y inf_le_left).trans hY''.inf_eq_bot.le)
  have hY'Ic : Y' ≤ forms Ic := inf_le_right.trans hHrIc
  have hr₄' : r₄ r ∈ forms I * Y ⊔ forms I * Y' := by
    rw [← Submodule.mul_sup, hsup]
    exact hr₄
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hr₄'
  obtain ⟨sb, hsb, hbsum⟩ := exists_eq_sum_mul_of_mem_mul hb
  set β := Module.finBasis F Y'
  have hzero : ∀ s, w₀ s ≠ 0 → Close Z r s → ∀ j, sb j s = 0 := by
    intro s _ hcl j
    have h4 : contract I s (r₄ r) ∈ Y :=
      Submodule.subset_span ⟨contract_mem_of_mem_mul_forms hHrIc s hr₄, hcl⟩
    have ha' : contract I s a ∈ Y := contract_mem_of_mem_mul_forms (hYH.trans hHrIc) s ha
    have hb' : contract I s b ∈ Y' := contract_mem_of_mem_mul_forms hY'Ic s hb
    have hbY : contract I s b ∈ Y := by
      have h' : contract I s b = contract I s (r₄ r) - contract I s a := by
        rw [← hab, map_add]
        abel
      rw [h']
      exact Y.sub_mem h4 ha'
    have hb0 : contract I s b = 0 := by
      have h' := Submodule.mem_inf.2 ⟨hbY, hb'⟩
      rwa [hinf, Submodule.mem_bot] at h'
    have hexp : contract I s b = ∑ j, sb j s • ((β j : Y') : (α → V) → F) := by
      rw [hbsum, map_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [map_mul, contract_eq_of_subset s (hsb j) subset_rfl,
        contract_eq_self s (hY'Ic (β j).2) disjoint_sdiff]
      funext u
      simp
    rw [hexp] at hb0
    have hb0' : ∑ j, sb j s • β j = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simpa using hb0
    exact Fintype.linearIndependent_iff.1 β.linearIndependent _ hb0' j
  have hbmass : ∀ j, 1 - ε ≤ vanishingProb w₀ (sb j) := by
    intro j
    have h1' := one_sub_mass_le hw₀ (P := fun s => sb j s = 0) (Q := fun s => ¬ Close Z r s)
      fun s hs hne hcl => hne (hzero s hs hcl j)
    have h2' := hZP r hG
    unfold vanishingProb
    have hg₃e : g₃ = ε / 4 := rfl
    linarith
  have hbmem : b ∈ ⨆ J ∈ I.powerset.erase ∅, L J * forms (S \ J) := by
    rw [hbsum]
    refine sum_mem fun j _ => ?_
    have hsj := hLf (sb j) (hsb j) (hbmass j)
    have hle : (⨆ J ∈ I.powerset.erase ∅, L J * forms (I \ J)) * forms Ic ≤
        ⨆ J ∈ I.powerset.erase ∅, L J * forms (S \ J) := by
      rw [Submodule.iSup_mul]
      refine iSup_mono fun J => ?_
      rw [Submodule.iSup_mul]
      refine iSup_mono fun hJ => ?_
      have hJI : J ⊆ I := mem_powerset.1 (mem_erase.1 hJ).2
      rw [mul_assoc]
      refine mul_le_mul' le_rfl ?_
      have hdisj : Disjoint (I \ J) Ic :=
        disjoint_left.2 fun x hx hx' => (mem_sdiff.1 hx').2 (mem_sdiff.1 hx).1
      have hset : I \ J ∪ Ic = S \ J := by
        ext x
        simp only [mem_union, mem_sdiff, Ic]
        constructor
        · rintro (⟨hxI, hxJ⟩ | ⟨hxS, hxI⟩)
          · exact ⟨hIS hxI, hxJ⟩
          · exact ⟨hxS, fun h => hxI (hJI h)⟩
        · rintro ⟨hxS, hxJ⟩
          by_cases hxI : x ∈ I
          · exact Or.inl ⟨hxI, hxJ⟩
          · exact Or.inr ⟨hxS, hxI⟩
      have h' := forms_mul_le (F := F) (V := V) hdisj
      rwa [hset] at h'
    exact hle (Submodule.mul_mem_mul hsj (hY'Ic (β j).2))
  obtain ⟨n, g, hn, hgX, hspan⟩ := exists_fin_spanning (F := F) X
  have hnk : n ≤ k := hn.trans ((Submodule.finrank_mono hYH).trans (hH I).2)
  choose z hzZ hzdeg using fun i => (hgX i).2
  choose Yi hYi hYimem using fun i => (hzdeg i).exists_right
  let H' : Finset α → Submodule F ((α → V) → F) := fun J =>
    if I ⊆ J then H r J ⊔ ⨆ i ∈ (univ : Finset (Fin n)), Yi i (J \ I) else H r J
  have hH'ge : ∀ J, H r J ≤ H' J := fun J => by
    by_cases h : I ⊆ J <;> simp [H', h]
  have hH' : ∀ J, H' J ≤ forms (S \ J) ∧ finrank F (H' J) ≤ k + K₁ + zb + k * g₅ := by
    intro J
    by_cases hIJ : I ⊆ J
    · have e1 : H' J = H r J ⊔ ⨆ i ∈ (univ : Finset (Fin n)), Yi i (J \ I) := by
        simp [H', hIJ]
      rw [e1]
      have hset : Ic \ (J \ I) = S \ J := by
        ext x
        simp only [mem_sdiff, Ic]
        constructor
        · rintro ⟨⟨hxS, hxI⟩, hxJ⟩
          exact ⟨hxS, fun h => hxJ ⟨h, hxI⟩⟩
        · rintro ⟨hxS, hxJ⟩
          exact ⟨⟨hxS, fun h => hxJ (hIJ h)⟩, fun h => hxJ h.1⟩
      refine ⟨sup_le (hH J).1 (iSup₂_le fun i _ => ?_), ?_⟩
      · rw [← hset]
        exact (hYi i (J \ I)).1
      · have h1' := finrank_iSup_le_mul (univ : Finset (Fin n)) (fun i => Yi i (J \ I))
          (k := g₅) fun i _ => (hYi i (J \ I)).2
        rw [card_univ, Fintype.card_fin] at h1'
        have h2' := Nat.mul_le_mul_right g₅ hnk
        have h3' := (hH J).2
        exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (by omega)
    · have e1 : H' J = H r J := by simp [H', hIJ]
      rw [e1]
      exact ⟨(hH J).1, (hH J).2.trans (by omega)⟩
  have hamem : a ∈ forms I * Z ⊔ ⨆ J ∈ 𝒥.erase I, forms J * H' J := by
    have hle : forms I * Y ≤ forms I * Z ⊔ ⨆ J ∈ 𝒥.erase I, forms J * H' J := by
      rw [show Y = Submodule.span F (Set.range g) from hspan.symm]
      have hspan2 : forms I * Submodule.span F (Set.range g) =
          Submodule.span F ((forms (F := F) (V := V) I : Set ((α → V) → F)) * Set.range g) := by
        rw [← Submodule.span_mul_span, Submodule.span_eq]
      rw [hspan2, Submodule.span_le]
      rintro _ ⟨p, hp, x, ⟨i, rfl⟩, rfl⟩
      show p * g i ∈ forms I * Z ⊔ ⨆ J ∈ 𝒥.erase I, forms J * H' J
      have hsplit : p * g i = p * z i + p * (g i - z i) := by ring
      rw [hsplit]
      refine Submodule.add_mem_sup (Submodule.mul_mem_mul hp (hzZ i)) ?_
      obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 (hYimem i)
      rw [← hμ, mul_sum]
      refine sum_mem fun J' hJ' => ?_
      have hJ'sub : J' ⊆ Ic.erase e := mem_powerset.1 (mem_erase.1 hJ').2
      have hJ'ne : J' ≠ ∅ := (mem_erase.1 hJ').1
      have hJ'Ic : ∀ x ∈ J', x ∈ Ic := fun x hx => mem_of_mem_erase (hJ'sub hx)
      have hdisj : Disjoint I J' := disjoint_right.2 fun x hx hxI =>
        (mem_sdiff.1 (hJ'Ic x hx)).2 hxI
      have hJS : I ∪ J' ⊆ S := union_subset hIS fun x hx => (mem_sdiff.1 (hJ'Ic x hx)).1
      have heJ : e ∉ I ∪ J' := fun h => (mem_union.1 h).elim heI
        fun h' => (mem_erase.1 (hJ'sub h')).1 rfl
      have hJP : I ∪ J' ∈ P :=
        mem_erase_powerset_of hJS heJ ((nonempty_iff_ne_empty.2 (mem_erase.1 hIP).1).mono
          subset_union_left)
      obtain ⟨x₀, hx₀⟩ := nonempty_iff_ne_empty.2 hJ'ne
      have hJne : I ∪ J' ≠ I := fun h => disjoint_right.1 hdisj hx₀
        (h ▸ mem_union_right I hx₀)
      have hJ𝒥 : I ∪ J' ∈ 𝒥.erase I := mem_erase.2 ⟨hJne, hup I hI _ hJP subset_union_left⟩
      have hJI : (I ∪ J') \ I = J' := by
        ext x
        simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨h | h, hxI⟩
          · exact absurd h hxI
          · exact h
        · intro h
          exact ⟨Or.inr h, fun hxI => disjoint_right.1 hdisj h hxI⟩
      have hYle : Yi i J' ≤ H' (I ∪ J') := by
        have e1 : H' (I ∪ J') = H r (I ∪ J') ⊔
            ⨆ i ∈ (univ : Finset (Fin n)), Yi i ((I ∪ J') \ I) := by
          simp [H']
        rw [e1, hJI]
        exact (le_biSup (fun i => Yi i J') (mem_coe.2 (mem_univ i))).trans le_sup_right
      have h1' : p * (μ J' : (α → V) → F) ∈ forms I * (forms J' * Yi i J') :=
        Submodule.mul_mem_mul hp (μ J').2
      rw [← mul_assoc] at h1'
      exact mem_biSup_of_mem (M := fun J => forms J * H' J) hJ𝒥
        (mul_le_mul' (forms_mul_le hdisj) hYle h1')
    exact hle ha
  refine ⟨H', hH', ?_⟩
  have hcross : crossPart S e 𝒥 I Wl Wr (H r) ≤
      fixedPart S e (𝒥.erase I) Wt Wl' Wr' ⊔ ⨆ J ∈ 𝒥.erase I, forms J * H' J := by
    refine iSup₂_le fun J hJ => ?_
    have hJP := (mem_filter.1 hJ).1
    have hJI := (mem_filter.1 hJ).2
    split_ifs with h𝒥J
    · exact (mul_le_mul' le_rfl (hH'ge J)).trans ((le_biSup
        (fun J => forms J * H' J)
        (mem_coe.2 (mem_erase.2 ⟨fun h => hJI (subset_of_eq h), h𝒥J⟩))).trans
          le_sup_right)
    · have hJ' : J ∈ P \ 𝒥.erase I := mem_sdiff.2 ⟨hJP, fun h => h𝒥J (mem_erase.1 h).2⟩
      exact (sup_le_sup (mul_le_mul' (hWl'ge J) le_rfl)
        (mul_le_mul' le_rfl (hWr'ge J))).trans ((hfixJ J hJ').trans le_sup_left)
  rw [hreq, ← hab]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_)
    (Submodule.add_mem _ ?_ ?_)
  · exact Submodule.mem_sup_left (hlow hr₁)
  · exact hcross hr₂
  · exact Submodule.mem_sup_left (hupp hr₃)
  · exact (sup_le (hIfix.trans le_sup_left) le_sup_right) hamem
  · exact Submodule.mem_sup_left (hbpart hbmem)

end B0075
