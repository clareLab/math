module

public import B0178.Flock.Valuation

@[expose] public section

noncomputable section

namespace B0178

open Module

variable {K α : Type} [Field K] [Fintype α] [DecidableEq α]

theorem exists_bijective_insert_erase {W : Submodule K (α → K)} {B : Finset α}
    (hB : Function.Bijective (restrictTo W ↑B)) {j : α} (hj : j ∉ B) {w : α → K}
    (hw : w ∈ W) (hwj : w j ≠ 0) :
    ∃ i ∈ B, Function.Bijective (restrictTo W ↑(insert j (B.erase i))) := by
  choose x hx using fun i : α => hB.2 fun k : (B : Set α) => if (k : α) = i then (1 : K) else 0
  have hxk : ∀ i k, k ∈ B → (x i : α → K) k = if k = i then 1 else 0 := fun i k hk =>
    congr_fun (hx i) ⟨k, hk⟩
  obtain ⟨i, hi, hxj⟩ : ∃ i ∈ B, (x i : α → K) j ≠ 0 := by
    by_contra hc
    push Not at hc
    have hy : (⟨w, hw⟩ : W) = ∑ i ∈ B, w i • x i := by
      refine hB.1 (funext fun k => ?_)
      change w k = ((∑ i ∈ B, w i • x i : W) : α → K) k
      rw [Submodule.coe_sum, Finset.sum_apply,
        Finset.sum_eq_single_of_mem (k : α) k.2 fun i _ hik => ?_]
      · simp [hxk _ _ k.2]
      · simp [hxk i k k.2, Ne.symm hik]
    have := congr_arg (fun v : W => (v : α → K) j) hy
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul] at this
    have h0 : ∑ i ∈ B, w i * (x i : α → K) j = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hc i hi, mul_zero]
    rw [h0] at this
    exact hwj this
  refine ⟨i, hi, ?_⟩
  have hinj : Function.Injective (restrictTo W ↑(insert j (B.erase i))) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    have huB : ∀ k ∈ insert j (B.erase i), (u : α → K) k = 0 := fun k hk => congr_fun hu ⟨k, hk⟩
    have hu' : u = (u : α → K) i • x i := by
      refine hB.1 (funext fun k => ?_)
      change (u : α → K) k = ((u : α → K) i • (x i : α → K)) k
      rw [Pi.smul_apply, hxk i k k.2, smul_eq_mul]
      by_cases hki : (k : α) = i
      · rw [hki]
        simp
      · rw [huB k (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hki, k.2⟩))]
        simp [hki]
    have hui : (u : α → K) i = 0 := by
      have h₁ := huB j (Finset.mem_insert_self j _)
      rw [hu'] at h₁
      change (u : α → K) i * (x i : α → K) j = 0 at h₁
      exact (mul_eq_zero.1 h₁).resolve_right hxj
    rw [hu', hui, zero_smul]
  refine ⟨hinj, ?_⟩
  have hcard : (insert j (B.erase i)).card = B.card := by
    rw [Finset.card_insert_of_notMem (fun h => hj (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hi]
    have : 0 < B.card := Finset.card_pos.2 ⟨i, hi⟩
    omega
  have hdim : finrank K W = finrank K (↥(↑(insert j (B.erase i)) : Set α) → K) := by
    rw [(LinearEquiv.ofBijective _ hB).finrank_eq, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
      Set.ncard_coe_finset, Set.ncard_coe_finset, hcard]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj

omit [Fintype α] in
theorem sum_insert_erase {f : α → ℤ} {B : Finset α} {i j : α} (hi : i ∈ B) (hj : j ∉ B) :
    ∑ k ∈ insert j (B.erase i), f k = ∑ k ∈ B, f k - f i + f j := by
  rw [Finset.sum_insert (fun h => hj (Finset.mem_of_mem_erase h)), Finset.sum_erase_eq_sub hi]
  ring

variable {V : (α → ℤ) → Submodule K (α → K)} {r : ℕ}

theorem exists_ne_zero_of_projectionRank_ne_zero {a : α → ℤ} {i : α}
    (h : projectionRank V a {i} ≠ 0) : ∃ w ∈ V a, w i ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  rw [projectionRank_singleton, Submodule.finrank_eq_zero, eq_bot_iff]
  rintro _ ⟨w, hw, rfl⟩
  exact (Submodule.mem_bot K).2 (hc w hw)

theorem induction_of_le {P : (α → ℤ) → Prop} {a b : α → ℤ} (hab : a ≤ b)
    (ha : P a) (hstep : ∀ c i, a ≤ c → c + Pi.single i 1 ≤ b → P c → P (c + Pi.single i 1)) :
    P b := by
  have inner : ∀ (j : α) (n : ℕ) (c : α → ℤ), a ≤ c → c + Pi.single j (n : ℤ) ≤ b → P c →
      P (c + Pi.single j (n : ℤ)) := by
    intro j n
    induction n with
    | zero =>
      intro c _ _ hc
      simpa using hc
    | succ n ih =>
      intro c hac hcb hc
      have e : c + Pi.single j ((n + 1 : ℕ) : ℤ) = c + Pi.single j (n : ℤ) + Pi.single j 1 := by
        rw [add_assoc, ← Pi.single_add, Nat.cast_succ]
      have hle : c + Pi.single j (n : ℤ) ≤ c + Pi.single j ((n + 1 : ℕ) : ℤ) := by
        refine Pi.le_def.2 fun e' => ?_
        by_cases he : e' = j
        · subst he
          simp only [Pi.add_apply, Pi.single_eq_same]
          push_cast
          omega
        · simp only [Pi.add_apply, Pi.single_apply, he, ↓reduceIte, le_refl]
      have h₁ := ih c hac (hle.trans hcb) hc
      rw [e] at hcb ⊢
      refine hstep _ j ?_ hcb h₁
      refine Pi.le_def.2 fun e' => ?_
      have h : a e' ≤ c e' := hac e'
      by_cases he : e' = j
      · subst he
        simp only [Pi.add_apply, Pi.single_eq_same]
        omega
      · simp only [Pi.add_apply, Pi.single_apply, he, ↓reduceIte, add_zero]
        exact h
  set d : α → ℕ := fun e => (b e - a e).toNat with hd
  have hd' : ∀ e, ((d e : ℕ) : ℤ) = b e - a e := fun e =>
    Int.toNat_of_nonneg (sub_nonneg.2 (hab e))
  have key : ∀ s : Finset α, P (a + ∑ i ∈ s, Pi.single i (d i : ℤ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using ha
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, add_comm (Pi.single _ _) _, ← add_assoc]
      refine inner j (d j) _ ?_ ?_ ih
      · refine Pi.le_def.2 fun e => ?_
        rw [Pi.add_apply, sum_single_apply]
        have h₁ := hd' e
        have h₂ : a e ≤ b e := hab e
        split_ifs <;> omega
      · refine Pi.le_def.2 fun e => ?_
        rw [Pi.add_apply, Pi.add_apply, sum_single_apply]
        have h₁ := hd' e
        have h₂ : a e ≤ b e := hab e
        by_cases he : e = j
        · subst he
          simp only [hj, ↓reduceIte, Pi.single_eq_same]
          omega
        · simp only [Pi.single_apply, he, ↓reduceIte, add_zero]
          split_ifs <;> omega
  have hb : a + ∑ i ∈ Finset.univ, Pi.single i (d i : ℤ) = b := by
    funext e
    rw [Pi.add_apply, sum_single_apply]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [hd' e]
    ring
  have := key Finset.univ
  rwa [hb] at this

theorem bijective_add_single_of_forall (hV : IsFlock K r V) {B : Finset α}
    {δ target : α → ℤ} (hδ : Function.Bijective (restrictTo (V δ) ↑B))
    (hcond : ∀ i ∈ B, ∀ j ∉ B, (∃ c, Function.Bijective (restrictTo (V c) ↑(insert j (B.erase i))))
      → target j - target i ≤ flockValuation V r (insert j (B.erase i)) - flockValuation V r B)
    (hB : ∀ i ∈ B, δ i = target i) {j : α} (hj : j ∉ B) (hlt : δ j < target j) :
    Function.Bijective (restrictTo (V (δ + Pi.single j 1)) ↑B) := by
  by_contra hn
  have hpot := potential_add_single hV δ j
  have hval : ∑ i ∈ B, (δ + Pi.single j 1 : α → ℤ) i = ∑ i ∈ B, δ i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    simp [hij]
  have hδv := flockValuation_eq hV hδ
  have hR : projectionRank V δ {j} ≠ 0 := by
    intro h0
    apply hn
    refine bijective_of_potential_le hV hδ ?_
    rw [hpot, h0, hval]
    push_cast
    linarith
  obtain ⟨w, hw, hwj⟩ := exists_ne_zero_of_projectionRank_ne_zero hR
  obtain ⟨i, hi, hbij⟩ := exists_bijective_insert_erase hδ hj hw hwj
  have h₁ := flockValuation_eq hV hbij
  have h₂ := sum_insert_erase (f := δ) hi hj
  have h₃ := hcond i hi j hj ⟨δ, hbij⟩
  have h₄ := hB i hi
  linarith

theorem bijective_of_forall_exchange (hV : IsFlock K r V) {B : Finset α}
    (hB : ∃ c, Function.Bijective (restrictTo (V c) ↑B)) (target : α → ℤ)
    (hcond : ∀ i ∈ B, ∀ j ∉ B, (∃ c, Function.Bijective (restrictTo (V c) ↑(insert j (B.erase i))))
      → target j - target i ≤ flockValuation V r (insert j (B.erase i)) - flockValuation V r B) :
    Function.Bijective (restrictTo (V target) ↑B) := by
  obtain ⟨b, hb⟩ := hB
  have hcard := card_eq_of_bijective hV hb
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ e, b e ≤ target e + N := by
    refine ⟨∑ e, (b e - target e).toNat, fun e => ?_⟩
    have h₁ : (b e - target e).toNat ≤ ∑ e, (b e - target e).toNat :=
      Finset.single_le_sum (f := fun e => (b e - target e).toNat) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ e)
    have h₂ := Int.self_le_toNat (b e - target e)
    have h₃ : ((b e - target e).toNat : ℤ) ≤ ((∑ e, (b e - target e).toNat : ℕ) : ℤ) := by
      exact_mod_cast h₁
    linarith
  obtain ⟨b', hb'⟩ : ∃ b' : α → ℤ, b' = b - fun _ => (N : ℤ) := ⟨_, rfl⟩
  have hbb : b = b' + fun _ => (N : ℤ) := by rw [hb', sub_add_cancel]
  have hb'e : ∀ e, b' e = b e - N := fun e => by rw [hb']; rfl
  have hbij' : Function.Bijective (restrictTo (V b') ↑B) := by
    refine bijective_of_potential_le hV hb ?_
    have h₁ := flockValuation_eq hV hb
    have h₂ : potential V r b = potential V r b' + N * r := by
      rw [hbb, potential_add_const hV]
    have h₃ : ∑ i ∈ B, b' i = ∑ i ∈ B, b i - N * B.card := by
      rw [Finset.sum_congr rfl fun i _ => hb'e i, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul]
      ring
    rw [h₃, hcard]
    linarith
  set d : α → ℕ := fun e => (target e - b' e).toNat with hd
  have hd' : ∀ e, ((d e : ℕ) : ℤ) = target e - b' e := fun e =>
    Int.toNat_of_nonneg (by have := hN e; have := hb'e e; omega)
  obtain ⟨hγ, -⟩ := bijective_add_sum_single hV hbij' d B le_rfl
  set γ : α → ℤ := b' + ∑ i ∈ B, Pi.single i (d i : ℤ) with hγdef
  have hγe : ∀ e, γ e = if e ∈ B then target e else b' e := by
    intro e
    rw [hγdef, Pi.add_apply, sum_single_apply]
    split_ifs
    · rw [hd' e]
      ring
    · ring
  have hγt : γ ≤ target := by
    refine Pi.le_def.2 fun e => ?_
    rw [hγe e]
    split_ifs
    · exact le_rfl
    · have := hN e
      have := hb'e e
      omega
  refine induction_of_le (P := fun c => Function.Bijective (restrictTo (V c) ↑B)) hγt hγ ?_
  intro c j hγc hct hc
  have hcB : ∀ i ∈ B, c i = target i := by
    intro i hi
    have h₁ : γ i ≤ c i := hγc i
    have h₂ : (c + Pi.single j 1 : α → ℤ) i ≤ target i := hct i
    rw [hγe i, ite_eq_left hi] at h₁
    by_cases hij : i = j
    · subst hij
      simp only [Pi.add_apply, Pi.single_eq_same] at h₂
      omega
    · simp only [Pi.add_apply, Pi.single_apply, hij, ↓reduceIte, add_zero] at h₂
      omega
  have hjt : c j + 1 ≤ target j := by
    have h : (c + Pi.single j 1 : α → ℤ) j ≤ target j := hct j
    simpa using h
  have hjB : j ∉ B := fun h => by have := hcB j h; omega
  exact bijective_add_single_of_forall hV hc hcond hcB hjB (by omega)

end B0178
