module

public import B0001.CookLevin.Out

@[expose] public section

noncomputable section

namespace B0001.CL

open Turing Computability B0001.Statements.PNP B0001.Statements.Logic Classical B0001.TM2Block
open B0001.TM2Block.Cmd

attribute [local instance] Turing.FinTM2.kFin Turing.FinTM2.ΛFin Turing.FinTM2.σFin
  Turing.FinTM2.Γk₀Fin

section CLCost

variable {V : List Bool × List Bool → Bool}
  (M : TM2ComputableInPolyTime (encodingProd (encodingList Bool) (encodingList Bool)).encode
    encodingBoolBool.encode V) (q : Polynomial ℕ)

def cc_E : Cmd GR → ℕ
  | .emit bs => bs.length
  | .seq c₁ c₂ => max (cc_E c₁) (cc_E c₂)
  | .rep _ b => cc_E b
  | .eachBit c₀ c₁ => max (cc_E c₀) (cc_E c₁)
  | _ => 0

theorem cc_inp : ∀ (c : Cmd GR) (s : St GR), (eval c s).inp.length ≤ s.inp.length
  | .emit _, _ => le_rfl
  | .tick _, _ => le_rfl
  | .clr _, _ => le_rfl
  | .addC _ _, _ => le_rfl
  | .subC _ _, _ => le_rfl
  | .add _ _, _ => le_rfl
  | .seq c₁ c₂, s => (cc_inp c₂ (eval c₁ s)).trans (cc_inp c₁ s)
  | .rep r b, s => by
      show (repSem (eval b) r (s.regs r) s).inp.length ≤ s.inp.length
      generalize s.regs r = n
      induction n generalizing s with
      | zero => exact le_rfl
      | succ n ih =>
          exact (ih (eval b ⟨Function.update s.regs r n, s.inp, s.outr⟩)).trans (cc_inp b _)
  | .eachBit c₀ c₁, s => by
      show (bitSem (eval c₀) (eval c₁) s.inp s).inp.length ≤ s.inp.length
      have key : ∀ (l : List Bool) (t : St GR), t.inp.length ≤ l.length →
          (bitSem (eval c₀) (eval c₁) l t).inp.length ≤ l.length := by
        intro l
        induction l with
        | nil => intro t h; exact h
        | cons b bs ih =>
            intro t _
            have h2 : ((if b then eval c₁ else eval c₀) ⟨t.regs, bs, t.outr⟩).inp.length ≤
                bs.length := by
              cases b
              · exact cc_inp c₀ _
              · exact cc_inp c₁ _
            exact (ih _ h2).trans (Nat.le_succ _)
      exact key _ s le_rfl

theorem cc_out : ∀ (c : Cmd GR) (E : ℕ), cc_E c ≤ E → ∀ s : St GR,
    (eval c s).outr.length ≤ s.outr.length + (E + 1) * cost c s
  | .emit bs, E, h, s => by
      simp only [cc_E] at h
      show (bs.reverse ++ s.outr).length ≤ s.outr.length + (E + 1) * 1
      grind
  | .tick r, E, _, s => by
      show (u (2 * s.regs r) ++ s.outr).length ≤ s.outr.length + (E + 1) * (4 * s.regs r + 2)
      grind
  | .clr _, _, _, _ => Nat.le_add_right _ _
  | .addC _ _, _, _, _ => Nat.le_add_right _ _
  | .subC _ _, _, _, _ => Nat.le_add_right _ _
  | .add _ _, _, _, _ => Nat.le_add_right _ _
  | .seq c₁ c₂, E, h, s => by
      simp only [cc_E, max_le_iff] at h
      have h1 := cc_out c₁ E h.1 s
      have h2 := cc_out c₂ E h.2 (eval c₁ s)
      show (eval c₂ (eval c₁ s)).outr.length ≤
        s.outr.length + (E + 1) * (cost c₁ s + cost c₂ (eval c₁ s))
      nlinarith [h1, h2]
  | .rep r b, E, h, s => by
      simp only [cc_E] at h
      show (repSem (eval b) r (s.regs r) s).outr.length ≤
        s.outr.length + (E + 1) * repCost (eval b) (cost b) r (s.regs r) s
      generalize s.regs r = n
      induction n generalizing s with
      | zero =>
          show s.outr.length ≤ s.outr.length + (E + 1) * 1
          omega
      | succ n ih =>
          have h1 := ih (eval b ⟨Function.update s.regs r n, s.inp, s.outr⟩)
          have h2 : (eval b ⟨Function.update s.regs r n, s.inp, s.outr⟩).outr.length ≤
              s.outr.length + (E + 1) * cost b ⟨Function.update s.regs r n, s.inp, s.outr⟩ :=
            cc_out b E h _
          show (repSem (eval b) r n
              (eval b ⟨Function.update s.regs r n, s.inp, s.outr⟩)).outr.length ≤
            s.outr.length + (E + 1) * (repCost (eval b) (cost b) r n
              (eval b ⟨Function.update s.regs r n, s.inp, s.outr⟩) +
              cost b ⟨Function.update s.regs r n, s.inp, s.outr⟩ + 1)
          nlinarith [h1, h2]
  | .eachBit c₀ c₁, E, h, s => by
      simp only [cc_E, max_le_iff] at h
      show (bitSem (eval c₀) (eval c₁) s.inp s).outr.length ≤
        s.outr.length + (E + 1) * bitCost (eval c₀) (eval c₁) (cost c₀) (cost c₁) s.inp s
      generalize s.inp = l
      induction l generalizing s with
      | nil =>
          show s.outr.length ≤ s.outr.length + (E + 1) * 1
          omega
      | cons b bs ih =>
          have h2 : ((if b then eval c₁ else eval c₀) ⟨s.regs, bs, s.outr⟩).outr.length ≤
              s.outr.length + (E + 1) * (if b then cost c₁ else cost c₀) ⟨s.regs, bs, s.outr⟩ := by
            cases b
            · exact cc_out c₀ E h.1 _
            · exact cc_out c₁ E h.2 _
          have h1 := ih ((if b then eval c₁ else eval c₀) ⟨s.regs, bs, s.outr⟩)
          show (bitSem (eval c₀) (eval c₁) bs
              ((if b then eval c₁ else eval c₀) ⟨s.regs, bs, s.outr⟩)).outr.length ≤
            s.outr.length + (E + 1) * (bitCost (eval c₀) (eval c₁) (cost c₀) (cost c₁) bs
              ((if b then eval c₁ else eval c₀) ⟨s.regs, bs, s.outr⟩) +
              ((if b then cost c₁ else cost c₀) ⟨s.regs, bs, s.outr⟩ + 1) + 1)
          nlinarith [h1, h2]

theorem cc_sum_le (l : List GR) (f : GR → ℕ) (b : ℕ) (h : ∀ r, f r ≤ b) :
    (l.map f).sum ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons r l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      grind

def cc_PB (c : Cmd GR) (K D : ℕ) : Prop :=
  ∀ (s : St GR) (B : ℕ), (∀ r, s.regs r ≤ B) →
    cost c s ≤ K * (B + 1) ^ D ∧ ∀ r, (eval c s).regs r ≤ K * (B + 1) ^ D

def cc_PBe (c : Cmd GR) : Prop := ∃ K D : ℕ, 1 ≤ D ∧ cc_PB c K D

theorem cc_PB_seq {c₁ c₂ : Cmd GR} {K₁ D₁ K₂ D₂ : ℕ} (h₁ : cc_PB c₁ K₁ D₁)
    (h₂ : cc_PB c₂ K₂ D₂) (hD : 1 ≤ D₂) :
    cc_PB (Cmd.seq c₁ c₂) (K₁ + K₂ * (K₁ + 1) ^ D₂) (D₁ * D₂) := by
  intro s B hB
  obtain ⟨a1, a2⟩ := h₁ s B hB
  obtain ⟨b1, b2⟩ := h₂ (eval c₁ s) (K₁ * (B + 1) ^ D₁) a2
  have hB1 : 0 < (B + 1) ^ D₁ := pow_pos (by omega) _
  have e1 : K₁ * (B + 1) ^ D₁ + 1 ≤ (K₁ + 1) * (B + 1) ^ D₁ := by simp
  have e2 : (K₁ * (B + 1) ^ D₁ + 1) ^ D₂ ≤ (K₁ + 1) ^ D₂ * (B + 1) ^ (D₁ * D₂) := by
    calc (K₁ * (B + 1) ^ D₁ + 1) ^ D₂ ≤ ((K₁ + 1) * (B + 1) ^ D₁) ^ D₂ :=
          Nat.pow_le_pow_left e1 _
      _ = (K₁ + 1) ^ D₂ * (B + 1) ^ (D₁ * D₂) := by rw [mul_pow, ← pow_mul]
  have e3 : (B + 1) ^ D₁ ≤ (B + 1) ^ (D₁ * D₂) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ hD)
  refine ⟨?_, fun r => ?_⟩
  · show cost c₁ s + cost c₂ (eval c₁ s) ≤ _
    calc cost c₁ s + cost c₂ (eval c₁ s) ≤
          K₁ * (B + 1) ^ D₁ + K₂ * (K₁ * (B + 1) ^ D₁ + 1) ^ D₂ := Nat.add_le_add a1 b1
      _ ≤ K₁ * (B + 1) ^ (D₁ * D₂) + K₂ * ((K₁ + 1) ^ D₂ * (B + 1) ^ (D₁ * D₂)) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ e3) (Nat.mul_le_mul_left _ e2)
      _ = (K₁ + K₂ * (K₁ + 1) ^ D₂) * (B + 1) ^ (D₁ * D₂) := by ring
  · show (eval c₂ (eval c₁ s)).regs r ≤ _
    calc (eval c₂ (eval c₁ s)).regs r ≤ K₂ * (K₁ * (B + 1) ^ D₁ + 1) ^ D₂ := b2 r
      _ ≤ K₂ * ((K₁ + 1) ^ D₂ * (B + 1) ^ (D₁ * D₂)) := Nat.mul_le_mul_left _ e2
      _ = K₂ * (K₁ + 1) ^ D₂ * (B + 1) ^ (D₁ * D₂) := by ring
      _ ≤ (K₁ + K₂ * (K₁ + 1) ^ D₂) * (B + 1) ^ (D₁ * D₂) :=
          Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

theorem cc_PBe_seq {c₁ c₂ : Cmd GR} (h₁ : cc_PBe c₁) (h₂ : cc_PBe c₂) :
    cc_PBe (Cmd.seq c₁ c₂) := by
  obtain ⟨K₁, D₁, hD₁, h₁⟩ := h₁
  obtain ⟨K₂, D₂, hD₂, h₂⟩ := h₂
  refine ⟨_, _, ?_, cc_PB_seq h₁ h₂ hD₂⟩
  have := Nat.mul_le_mul hD₁ hD₂
  omega

theorem cc_PB_emit (bs : List Bool) : cc_PB (.emit bs) 1 1 := by
  intro s B hB
  refine ⟨?_, fun r => ?_⟩
  · show 1 ≤ 1 * (B + 1) ^ 1
    rw [pow_one]; omega
  · show s.regs r ≤ 1 * (B + 1) ^ 1
    grind

theorem cc_PB_clr (r₀ : GR) : cc_PB (.clr r₀) 2 1 := by
  intro s B hB
  refine ⟨?_, fun r => ?_⟩
  · show 2 * s.regs r₀ + 1 ≤ 2 * (B + 1) ^ 1
    simp_all
  · show Function.update s.regs r₀ 0 r ≤ 2 * (B + 1) ^ 1
    grind

theorem cc_PB_addC (r₀ : GR) (k : ℕ) : cc_PB (.addC r₀ k) (k + 1) 1 := by
  intro s B hB
  refine ⟨?_, fun r => ?_⟩
  · show 1 ≤ (k + 1) * (B + 1) ^ 1
    rw [pow_one]; nlinarith
  · show Function.update s.regs r₀ (s.regs r₀ + k) r ≤ (k + 1) * (B + 1) ^ 1
    grind

theorem cc_PB_subC (r₀ : GR) (k : ℕ) : cc_PB (.subC r₀ k) 1 1 := by
  intro s B hB
  refine ⟨?_, fun r => ?_⟩
  · show 1 ≤ 1 * (B + 1) ^ 1
    rw [pow_one]; omega
  · show Function.update s.regs r₀ (s.regs r₀ - k) r ≤ 1 * (B + 1) ^ 1
    grind

theorem cc_PB_add (r₀ r₁ : GR) : cc_PB (.add r₀ r₁) 4 1 := by
  intro s B hB
  refine ⟨?_, fun r => ?_⟩
  · show 4 * s.regs r₁ + 2 ≤ 4 * (B + 1) ^ 1
    grind
  · show Function.update s.regs r₀ (s.regs r₀ + s.regs r₁) r ≤ 4 * (B + 1) ^ 1
    grind

theorem cc_PB_repAdd {r₀ d s₀ : GR} (h1 : r₀ ≠ d) (h2 : r₀ ≠ s₀) (h3 : d ≠ s₀) :
    cc_PB (.rep r₀ (.add d s₀)) 5 2 := by
  have hb : ¬ touches r₀ (Cmd.add d s₀ : Cmd GR) := by
    simp only [touches, not_or]; exact ⟨Ne.symm h1, Ne.symm h2⟩
  have key : ∀ (j : ℕ) (st : St GR), (eval (Cmd.add d s₀))^[j] st =
      ⟨Function.update st.regs d (st.regs d + j * st.regs s₀), st.inp, st.outr⟩ := by
    intro j
    induction j with
    | zero => intro st; simp
    | succ j ih =>
        intro st
        rw [Function.iterate_succ_apply', ih]
        simp only [eval, Function.update_self, Function.update_idem,
          Function.update_of_ne (Ne.symm h3), St.mk.injEq, and_true]
        congr 1; ring
  intro s B hB
  refine ⟨?_, fun r => ?_⟩
  · rw [cost_rep r₀ _ hb]
    have e : ∀ j ∈ Finset.range (s.regs r₀),
        cost (Cmd.add d s₀) ((eval (Cmd.add d s₀))^[j] s) = 4 * s.regs s₀ + 2 := by
      intro j _
      rw [key]
      show 4 * Function.update s.regs d (s.regs d + j * s.regs s₀) s₀ + 2 = _
      rw [Function.update_of_ne (Ne.symm h3)]
    rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have ha := hB r₀
    have hb' := hB s₀
    have hab := Nat.mul_le_mul ha hb'
    nlinarith
  · rw [eval_rep r₀ _ hb, key]
    show Function.update (Function.update s.regs d (s.regs d + s.regs r₀ * s.regs s₀)) r₀ 0 r ≤ _
    have h1' := hB r
    have h2' := hB d
    have h3' := hB r₀
    have h4' := hB s₀
    have hab := Nat.mul_le_mul h3' h4'
    rw [Function.update_apply, Function.update_apply]
    split_ifs <;> nlinarith

theorem cc_PBe_cseq : ∀ (cs : List (Cmd GR)), (∀ c ∈ cs, cc_PBe c) → cc_PBe (cseq cs)
  | [], _ => ⟨1, 1, le_rfl, cc_PB_emit []⟩
  | c :: cs, h => cc_PBe_seq (h c List.mem_cons_self)
      (cc_PBe_cseq cs fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))

theorem cc_PBe_add (r₀ r₁ : GR) : cc_PBe (.add r₀ r₁) := ⟨4, 1, le_rfl, cc_PB_add r₀ r₁⟩

theorem cc_PBe_clr (r₀ : GR) : cc_PBe (.clr r₀) := ⟨2, 1, le_rfl, cc_PB_clr r₀⟩

theorem cc_PBe_addC (r₀ : GR) (k : ℕ) : cc_PBe (.addC r₀ k) := ⟨k + 1, 1, le_rfl, cc_PB_addC r₀ k⟩

theorem cc_PBe_subC (r₀ : GR) (k : ℕ) : cc_PBe (.subC r₀ k) := ⟨1, 1, le_rfl, cc_PB_subC r₀ k⟩

theorem cc_PBe_copyR (d s₀ : GR) : cc_PBe (copyR d s₀) :=
  cc_PBe_seq (cc_PBe_clr d) (cc_PBe_add d s₀)

theorem cc_PBe_mulC (d s₀ : GR) (k : ℕ) : cc_PBe (mulC d s₀ k) :=
  cc_PBe_cseq _ (fun c hc => by rw [(List.mem_replicate.1 hc).2]; exact cc_PBe_add d s₀)

theorem cc_PBe_mulStep {s₀ : GR} (h1 : s₀ ≠ .nw) (h2 : s₀ ≠ .pc) : cc_PBe (mulStep s₀) := by
  refine cc_PBe_cseq _ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro c (rfl | rfl | rfl | rfl)
  · exact cc_PBe_clr _
  · exact cc_PBe_copyR _ _
  · exact ⟨5, 2, by norm_num, cc_PB_repAdd (by decide) (Ne.symm h2) (Ne.symm h1)⟩
  · exact cc_PBe_copyR _ _

theorem cc_PBe_polyP (P : Polynomial ℕ) {s₀ : GR} (d : GR) (h1 : s₀ ≠ .nw) (h2 : s₀ ≠ .pc) :
    cc_PBe (polyP P s₀ d) := by
  refine cc_PBe_cseq _ ?_
  intro c hc
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_range] at hc
  rcases hc with (rfl | rfl) | ⟨i, -, rfl⟩
  · exact cc_PBe_clr _
  · exact cc_PBe_addC _ _
  · refine cc_PBe_cseq _ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro c (rfl | rfl)
    · exact cc_PBe_mulC _ _ _
    · exact cc_PBe_mulStep h1 h2

theorem cc_PBe_compPrm : cc_PBe (compPrm M q) := by
  refine cc_PBe_cseq _ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro c (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact cc_PBe_polyP _ _ (by decide) (by decide)
  · exact cc_PBe_copyR _ _
  · exact cc_PBe_add _ _
  · exact cc_PBe_polyP _ _ (by decide) (by decide)
  · exact cc_PBe_copyR _ _
  · exact cc_PBe_add _ _
  · exact cc_PBe_mulC _ _ _
  · exact cc_PBe_addC _ _
  · exact cc_PBe_clr _
  · exact cc_PBe_addC _ _
  · exact cc_PBe_mulC _ _ _
  · exact cc_PBe_copyR _ _
  · exact cc_PBe_subC _ _
  · exact cc_PBe_clr _
  · exact cc_PBe_mulC _ _ _

theorem cc_PBe_of_phase {c : Cmd GR} (h : PhaseBound c) : cc_PBe c := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, 4, by norm_num, hK⟩

def cc_cl : Cmd GR := clause [([], idxC M.tm (some M.tm.main, M.tm.initialState), true)]

def cc_rest : Cmd GR :=
  cseq [compPrm M q, initW M, initR M, initO M, boundaryP M, transP M, finalP M]

theorem cc_PBe_rest (hW : PhaseBound (initW M)) (hR : PhaseBound (initR M))
    (hO : PhaseBound (initO M)) (hD : PhaseBound (boundaryP M)) (hT : PhaseBound (transP M))
    (hF : PhaseBound (finalP M)) : cc_PBe (cc_rest M q) := by
  refine cc_PBe_cseq _ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro c (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact cc_PBe_compPrm M q
  · exact cc_PBe_of_phase hW
  · exact cc_PBe_of_phase hR
  · exact cc_PBe_of_phase hO
  · exact cc_PBe_of_phase hD
  · exact cc_PBe_of_phase hT
  · exact cc_PBe_of_phase hF

theorem cc_cost_initXbit (b : Bool) (s : St GR) : cost (initXbit M b) s = 4 * s.regs .cg + 9 := by
  rfl

theorem cc_bit : ∀ (l : List Bool) (s : St GR),
    bitCost (eval (initXbit M false)) (eval (initXbit M true)) (cost (initXbit M false))
      (cost (initXbit M true)) l s ≤ l.length * (4 * (s.regs .cg + l.length * cK M.tm) + 11) + 1
  | [], s => by simp [bitCost]
  | b :: bs, s => by
      have e1 : (if b then eval (initXbit M true) else eval (initXbit M false)) =
          eval (initXbit M b) := by cases b <;> rfl
      have e2 : (if b then cost (initXbit M true) else cost (initXbit M false)) =
          cost (initXbit M b) := by cases b <;> rfl
      have hcg : (eval (initXbit M b) ⟨s.regs, bs, s.outr⟩).regs .cg = s.regs .cg + cK M.tm := by
        rfl
      have ih := cc_bit bs (eval (initXbit M b) ⟨s.regs, bs, s.outr⟩)
      rw [hcg] at ih
      simp only [bitCost, e1, e2]
      rw [cc_cost_initXbit]
      dsimp only
      simp only [List.length_cons]
      nlinarith [ih, Nat.zero_le (bs.length * cK M.tm), Nat.zero_le (cK M.tm)]

theorem cc_cost_initX (s : St GR) :
    cost (initX M) s ≤ s.inp.length * (4 * (s.regs .cg + s.inp.length * cK M.tm) + 11) + 1 :=
  cc_bit M s.inp s

theorem cc_main {K D : ℕ} (hK : cc_PB (cc_rest M q) K D) (x : List Bool) :
    cost (genP M q) ⟨fun _ => 0, x, []⟩ ≤
        (4 * cK M.tm + 16 + K * (cK M.tm + 2) ^ D) * (x.length + 1) ^ (D + 2) ∧
      ∀ r, (eval (genP M q) ⟨fun _ => 0, x, []⟩).regs r ≤
        K * (cK M.tm + 2) ^ D * (x.length + 1) ^ (D + 2) := by
  have h1r : ∀ r, (eval (cc_cl M) ⟨fun _ => 0, x, []⟩).regs r = 0 := by aesop
  have h1i : (eval (cc_cl M) ⟨fun _ => 0, x, []⟩).inp = x := by simp [cc_cl, eval_clause]
  have h2r : ∀ r, (eval (initX M) (eval (cc_cl M) ⟨fun _ => 0, x, []⟩)).regs r ≤
      (cK M.tm + 1) * (x.length + 1) := by
    intro r
    rw [eval_initX, h1i]
    grind
  have hc0 : cost (cc_cl M) ⟨fun _ => 0, x, []⟩ = 4 := by rfl
  have hc1 : cost (initX M) (eval (cc_cl M) ⟨fun _ => 0, x, []⟩) ≤
      x.length * (4 * (0 + x.length * cK M.tm) + 11) + 1 := by
    have h := cc_cost_initX M (eval (cc_cl M) ⟨fun _ => 0, x, []⟩)
    simp_all
  obtain ⟨hc2, hr2⟩ := hK _ _ h2r
  have hpow : ((cK M.tm + 1) * (x.length + 1) + 1) ^ D ≤
      (cK M.tm + 2) ^ D * (x.length + 1) ^ (D + 2) := by
    calc ((cK M.tm + 1) * (x.length + 1) + 1) ^ D ≤ ((cK M.tm + 2) * (x.length + 1)) ^ D :=
          Nat.pow_le_pow_left (by nlinarith) _
      _ = (cK M.tm + 2) ^ D * (x.length + 1) ^ D := mul_pow _ _ _
      _ ≤ (cK M.tm + 2) ^ D * (x.length + 1) ^ (D + 2) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hZ2 : (x.length + 1) ^ 2 ≤ (x.length + 1) ^ (D + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hg : genP M q = Cmd.seq (cc_cl M) (Cmd.seq (initX M) (cc_rest M q)) := rfl
  refine ⟨?_, fun r => ?_⟩
  · rw [hg]
    show cost (cc_cl M) ⟨fun _ => 0, x, []⟩ +
      (cost (initX M) (eval (cc_cl M) ⟨fun _ => 0, x, []⟩) +
        cost (cc_rest M q) (eval (initX M) (eval (cc_cl M) ⟨fun _ => 0, x, []⟩))) ≤ _
    rw [hc0]
    have e3 := hc2.trans (Nat.mul_le_mul_left K hpow)
    have e4 : x.length * (4 * (0 + x.length * cK M.tm) + 11) + 1 + 4 ≤
        (4 * cK M.tm + 16) * (x.length + 1) ^ 2 := by
      nlinarith [Nat.zero_le (x.length * cK M.tm), Nat.zero_le (x.length * x.length),
        Nat.zero_le (cK M.tm), Nat.zero_le x.length]
    have e5 := Nat.mul_le_mul_left (4 * cK M.tm + 16) hZ2
    grind
  · rw [hg]
    show (eval (cc_rest M q) (eval (initX M) (eval (cc_cl M) ⟨fun _ => 0, x, []⟩))).regs r ≤ _
    calc _ ≤ K * ((cK M.tm + 1) * (x.length + 1) + 1) ^ D := hr2 r
      _ ≤ K * ((cK M.tm + 2) ^ D * (x.length + 1) ^ (D + 2)) := Nat.mul_le_mul_left _ hpow
      _ = K * (cK M.tm + 2) ^ D * (x.length + 1) ^ (D + 2) := by ring

theorem cc_arith (a i o sm Z C1 C2 E NR : ℕ) (hZ : 1 ≤ Z) (ha : a ≤ C1 * Z) (hi : i ≤ Z)
    (ho : o ≤ 0 + (E + 1) * a) (hs : sm ≤ NR * (2 * (C2 * Z) + 1)) :
    a + ((2 * i + 1) + ((2 * o + 1) + (sm + 1))) ≤
      (C1 + 2 * (E + 1) * C1 + 2 * NR * C2 + NR + 5) * Z := by
  have h1 : (E + 1) * a ≤ (E + 1) * (C1 * Z) := Nat.mul_le_mul_left _ ha
  have h2 : NR ≤ NR * Z := Nat.le_mul_of_pos_right _ hZ
  nlinarith [h1, h2]

theorem genP_cost (hW : PhaseBound (initW M)) (hR : PhaseBound (initR M))
    (hO : PhaseBound (initO M)) (hD : PhaseBound (boundaryP M)) (hT : PhaseBound (transP M))
    (hF : PhaseBound (finalP M)) :
    ∃ P : Polynomial ℕ, ∀ x : List Bool,
      cost (genP M q) ⟨fun _ => 0, x, []⟩ + tail (genP M q) x ≤ P.eval x.length := by
  obtain ⟨K, D, -, hK⟩ := cc_PBe_rest M q hW hR hO hD hT hF
  refine ⟨Polynomial.C ((4 * cK M.tm + 16 + K * (cK M.tm + 2) ^ D) +
      2 * (cc_E (genP M q) + 1) * (4 * cK M.tm + 16 + K * (cK M.tm + 2) ^ D) +
      2 * (Finset.univ : Finset GR).toList.length * (K * (cK M.tm + 2) ^ D) +
      (Finset.univ : Finset GR).toList.length + 5) * (Polynomial.X + 1) ^ (D + 2), fun x => ?_⟩
  obtain ⟨hc, hr⟩ := cc_main M q hK x
  have hi : (eval (genP M q) ⟨fun _ => 0, x, []⟩).inp.length ≤ x.length := cc_inp _ _
  have ho : (eval (genP M q) ⟨fun _ => 0, x, []⟩).outr.length ≤
      0 + (cc_E (genP M q) + 1) * cost (genP M q) ⟨fun _ => 0, x, []⟩ := cc_out _ _ le_rfl _
  have hs := cc_sum_le (Finset.univ : Finset GR).toList
    (fun r => 2 * (eval (genP M q) ⟨fun _ => 0, x, []⟩).regs r + 1)
    (2 * (K * (cK M.tm + 2) ^ D * (x.length + 1) ^ (D + 2)) + 1)
    (fun r => by show 2 * _ + 1 ≤ _; have := hr r; omega)
  have hZ : 1 ≤ (x.length + 1) ^ (D + 2) := Nat.one_le_pow _ _ (by omega)
  have hn : x.length ≤ (x.length + 1) ^ (D + 2) :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)
  simp only [tail, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  exact cc_arith _ _ _ _ _ _ _ _ _ hZ hc (hi.trans hn) ho hs

end CLCost

end B0001.CL
