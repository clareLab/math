import B0004.Base

namespace B0004

open Finset Statements

section Flips

variable {S : Type}

def gateFlip {G : ℕ} (g : Fin G) (δ : Fin 9 → Bool) (y : Base S G → Bool) : Base S G → Bool :=
  fun b => y b ^^ Sum.elim (fun _ => false) (fun p : Fin G × Fin 9 => decide (p.1 = g) && δ p.2) b

variable [DecidableEq S]

def shareFlip {G : ℕ} (s : S) (k1 k2 : Fin 3) (y : Base S G → Bool) : Base S G → Bool :=
  fun b => y b ^^ decide (b = .inl (s, k1) ∨ b = .inl (s, k2))

lemma lam_shareFlip {G : ℕ} (s : S) (k1 k2 : Fin 3) (h : k1 ≠ k2) (y : Base S G → Bool) :
    lam (shareFlip s k1 k2 y) = lam y := by
  funext s'
  by_cases hs : s' = s
  · subst hs
    simp only [lam, shareFlip, par3, Sum.inl.injEq, Prod.mk.injEq, true_and]
    fin_cases k1 <;> fin_cases k2 <;> simp_all
  · simp [lam, shareFlip, hs]

lemma gz_shareFlip {G : ℕ} (s : S) (k1 k2 : Fin 3) (y : Base S G → Bool) (g : Fin G) :
    gz (shareFlip s k1 k2 y) g = gz y g := by funext k; simp [gz, shareFlip]

end Flips

section Sums

variable {S : Type} [DecidableEq S] [Fintype S] (sys : System S)

theorem sum_share_zero (T : Finset (Base S sys.gates.length)) (s : S) (k1 k2 : Fin 3)
    (h1 : (Sum.inl (s, k1)) ∈ T) (h2 : (Sum.inl (s, k2)) ∉ T) :
    ∑ y ∈ BSol sys, chi T y = 0 := by
  have hk : k1 ≠ k2 := by rintro rfl; exact h2 h1
  refine sum_eq_zero_of_flip _ _ (shareFlip s k1 k2) (fun y hy => ?_) (fun y _ => ?_) fun y _ => ?_
  · rw [mem_BSol] at hy ⊢
    rw [lam_shareFlip s k1 k2 hk]
    exact ⟨hy.1, fun g => by rw [gz_shareFlip]; exact hy.2 g⟩
  · funext b
    simp [shareFlip]
  · unfold shareFlip
    rw [chi_xor, mul_comm, chi_single_flip T _ h1 ?_ ?_, neg_one_mul]
    · simp
    · simp only [decide_eq_true_eq]
      rintro b hb (rfl | rfl)
      exacts [rfl, absurd hb h2]

theorem sum_gate_bound (T : Finset (Base S sys.gates.length)) (g : Fin sys.gates.length)
    (a b : Fin 9) (ha : (Sum.inr (g, a)) ∈ T) (hcut : ∀ k, (Sum.inr (g, k)) ∈ T → k = a ∨ k = b) :
    |∑ y ∈ BSol sys, chi T y| ≤
      (((BSol sys).filter fun y => lam y (sys.gates.get g).act = true).card : ℝ) := by
  obtain ⟨δ, hK, hδa, hδb⟩ := kern_exists a b
  have hl : ∀ y : Base S sys.gates.length → Bool, lam (gateFlip g δ y) = lam y := fun y => by
    funext s; simp [lam, gateFlip]
  rw [← sum_filter_not_add_sum_filter (BSol sys) (fun y => lam y (sys.gates.get g).act = true),
    sum_eq_zero_of_flip _ _ (gateFlip g δ) (fun y hy => ?_) (fun y _ => ?_) (fun y _ => ?_),
    zero_add]
  · exact (abs_sum_le_sum_abs _ _).trans (by simp [abs_chi])
  · simp only [mem_filter, mem_BSol, hl] at hy ⊢
    refine ⟨⟨hy.1.1, fun g' => ?_⟩, hy.2⟩
    by_cases hg : g' = g
    · subst hg
      have hf : lam y (sys.gates.get g').act = false := by simpa using hy.2
      have e : gz (gateFlip g' δ y) g' = fun k => gz y g' k ^^ δ k := by
        funext k; simp [gz, gateFlip]
      rw [e, hf]
      exact gateLocal_flip (hf ▸ hy.1.2 g') hK
    · have e : gz (gateFlip g δ y) g' = gz y g' := by funext k; simp [gz, gateFlip, hg]
      rw [e]; exact hy.1.2 g'
  · funext c
    simp [gateFlip]
  · unfold gateFlip
    rw [chi_xor, mul_comm, chi_single_flip T _ ha ?_ fun c hc hd => ?_, neg_one_mul]
    · simp [hδa]
    · rcases c with c | ⟨g', k⟩
      · simp at hd
      · simp only [Sum.elim_inr, Bool.and_eq_true, decide_eq_true_eq] at hd
        obtain ⟨rfl, hk⟩ := hd
        rcases hcut k hc with rfl | rfl
        · rfl
        · grind

def LogSol : Finset (S → Bool) := univ.filter fun l => LogOK sys l ∧ GateOK sys l

lemma logSol_of_bsol {y : Base S sys.gates.length → Bool} (hy : y ∈ BSol sys) :
    lam y ∈ LogSol sys := by
  rw [mem_BSol] at hy
  refine mem_filter.2 ⟨mem_univ _, hy.1, fun γ hγ hact => ?_⟩
  obtain ⟨g, rfl⟩ := List.get_of_mem hγ
  have h := hy.2 g
  rw [hact] at h
  cases hc : xorL (lam y) (sys.gates.get g).rhs
  · rfl
  · rw [hc] at h
    exact (gateLocal_true_true _ h).elim

theorem card_fiber (l : S → Bool) (hl : LogOK sys l) :
    ((BSol sys).filter (fun y => lam y = l)).card = pcnt false ^ Fintype.card S *
      ∏ g : Fin sys.gates.length, cnt (l (sys.gates.get g).act) (xorL l (sys.gates.get g).rhs) := by
  rw [card_equiv ((Equiv.sumArrowEquivProdArrow _ _ _).trans
    (Equiv.prodCongr (Equiv.curry _ _ _) (Equiv.curry _ _ _))) (t := Fintype.piFinset
      (fun s => univ.filter fun f : Fin 3 → Bool => par3 f = l s) ×ˢ Fintype.piFinset (fun g =>
        univ.filter fun z => GateLocal z (l (sys.gates.get g).act) (xorL l (sys.gates.get g).rhs)))
      fun y => ?_, card_product, Fintype.card_piFinset, Fintype.card_piFinset]
  · change (∏ s, pcnt (l s)) * _ = _
    congr 1
    simp [pcnt_eq]
  · simp only [mem_filter, mem_BSol, mem_product, Fintype.mem_piFinset, mem_univ, true_and]
    constructor
    · rintro ⟨⟨-, h2⟩, rfl⟩
      exact ⟨fun s => rfl, h2⟩
    · rintro ⟨h1, h2⟩
      obtain rfl : lam y = l := funext h1
      exact ⟨⟨hl, h2⟩, rfl⟩

theorem card_BSol_filter (K : ℕ)
    (hK : ∀ l, LogOK sys l → GateOK sys l → pcnt false ^ Fintype.card S *
      ∏ g : Fin sys.gates.length, cnt (l (sys.gates.get g).act) (xorL l (sys.gates.get g).rhs) = K)
    (P : (S → Bool) → Prop) [DecidablePred P] :
    ((BSol sys).filter (fun y => P (lam y))).card = K * ((LogSol sys).filter P).card := by
  rw [card_eq_sum_card_fiberwise (f := lam) (t := (LogSol sys).filter P) fun y hy => ?_,
    mul_comm, ← smul_eq_mul, ← sum_const]
  · refine sum_congr rfl fun l hl => ?_
    simp only [LogSol, mem_filter, mem_univ, true_and] at hl
    rw [← hK l hl.1.1 hl.1.2, ← card_fiber sys l hl.1.1, filter_filter]
    congr 1
    ext y
    simp only [mem_filter]
    grind
  · simp only [coe_filter] at hy ⊢
    exact ⟨logSol_of_bsol sys hy.1, hy.2⟩

end Sums

end B0004
