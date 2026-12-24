module

public import B0094.TestRuns.Families
public import B0094.Statements.Main

@[expose] public section

namespace B0094

open B0053

theorem testRun_sub {n k : ℕ} {T₀ T : Family n} {q f : ℕ} (h : TestRun k T₀ T q f) :
    Subfamily T T₀ := by
  induction h with
  | start => exact fun _ _ h => h
  | pass _ _ _ _ _ ih => exact ih
  | fail _ _ _ _ _ ih => exact fun U u hu => ih U u (closure_sub k _ U u hu).1

theorem testRun_eq_of_zero {n k : ℕ} {T₀ T : Family n} {q f : ℕ} (h : TestRun k T₀ T q f)
    (hf : f = 0) : T = T₀ := by
  induction h with
  | start => rfl
  | pass _ _ _ _ _ ih => exact ih hf
  | fail _ _ _ _ _ _ => omega

variable {t N : ℕ}

theorem layerFamily_nonempty_all {G : CycleUnion N} {m : ℕ}
    {B : Fin m → Finset (Fin (numVars t G))} {f : Fin m → (Fin (numVars t G) → Bool) → Bool}
    {b k H : ℕ} (hB : ∀ j, (B j).card ≤ b) (hb : 1 ≤ b) (hH : k * (6 * b) ≤ H)
    (hG : Robust G (2 * H)) (hN : 4 * H ≤ N) (i : Fin t) : ∃ U s, layerFamily G B f k i U s := by
  have key : ∀ (d : ℕ) (i : Fin t), i.val + d + 1 = t → ∃ U s, layerFamily G B f k i U s := by
    intro d
    induction d with
    | zero => exact fun i hi => layerFamily_nonempty k (by omega)
    | succ d ih =>
      intro i hi
      obtain ⟨U, s, hs⟩ := ih ⟨i.val + 1, by omega⟩ (by simp only; omega)
      exact ⟨U, s, layerFamily_nest hB hb hH hG hN (i := i) (i' := ⟨i.val + 1, by omega⟩) rfl
        U s hs⟩
  exact key (t - 1 - i.val) i (by omega)

theorem two_le_quotient {k b N : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b) (hbN : b ≤ N / (1200 * k)) :
    2 ≤ N / 100 / (6 * k * b) := by
  have hkb : 1 ≤ k * b := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hbk : b * (1200 * k) ≤ N := (Nat.le_div_iff_mul_le (by omega)).1 hbN
  have e1 : b * (1200 * k) = 1200 * (k * b) := by ring
  have e2 : 6 * k * b = 6 * (k * b) := by ring
  have hpos : 0 < 6 * k * b := Nat.mul_pos (Nat.mul_pos (by norm_num) hk) hb
  refine (Nat.le_div_iff_mul_le hpos).2 ((Nat.le_div_iff_mul_le (by norm_num)).2 ?_)
  rw [e2]
  omega

theorem failures_ge (G : CycleUnion N)
    {k b m : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b) (hbN : b ≤ N / (1200 * k))
    (hG : Robust G (N / 100)) (ht : 1 ≤ t) (Γ : CNF (numVars t G + m))
    (hdef : BoundedDefinitions (numVars t G) m b Γ) {T : Family (numVars t G + m)} {q g : ℕ}
    (hrun : TestRun k (rounds (extend (formula t G) Γ) k 0) T q g) (hv : Vanishes T) :
    (t - 1) * (N / 100 / (6 * k * b) - 1) + 1 ≤ g := by
  obtain ⟨B, f, hB, hf, hsat⟩ := hdef
  have hq := two_le_quotient hk hb hbN
  have hHpos : 0 < 6 * k * b := Nat.mul_pos (Nat.mul_pos (by norm_num) hk) hb
  have h2H := (Nat.le_div_iff_mul_le hHpos).1 hq
  have hhH : (N / 100 / (6 * k * b) - 1 + 1) * (6 * k * b) ≤ N / 100 := by
    rw [Nat.sub_add_cancel (by omega)]
    exact Nat.div_mul_le_self _ _
  have hh1 : 1 ≤ N / 100 / (6 * k * b) - 1 := by omega
  have hR2 : 2 * (N / 100) ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hH : k * (6 * b) ≤ 6 * k * b := le_of_eq (by ring)
  have h4H : 4 * (6 * k * b) ≤ N := by omega
  have hG2 : Robust G (2 * (6 * k * b)) := fun D hD => hG D (hD.trans h2H)
  generalize N / 100 / (6 * k * b) - 1 = h at hhH hh1 ⊢
  generalize N / 100 = R at hG h2H hhH hR2
  generalize 6 * k * b = H at hH h2H hhH h4H hG2 hHpos
  set T₀ := rounds (extend (formula t G) Γ) k 0 with hT₀
  have hstart : ∀ i : Fin t, Subfamily (layerFamily G B f k i) T₀ := fun i =>
    sub_rounds_zero (layerFamily_start hsat hf hN2 k i) (layerFamily_consistent hf hB hb hH hG2 i)
  have hT₀k : ∀ U s, T₀ U s → U.card ≤ k := fun U s hs =>
    (closure_sub k _ U s hs).1
  have hne := layerFamily_nonempty_all (G := G) (f := f) hB hb hH hG2 h4H
  by_contra hlt
  have hg : g ≤ (t - 1) * h := by omega
  rcases Nat.lt_or_ge t 2 with ht2 | ht2
  · have hg0 : g = 0 := by
      have : t - 1 = 0 := by omega
      rw [this, zero_mul] at hg
      omega
    have hT := testRun_eq_of_zero hrun hg0
    obtain ⟨U, s, hs⟩ := hne ⟨0, by omega⟩
    exact hv U s (hT ▸ hstart _ U s hs)
  have key : ∀ T q g, TestRun k T₀ T q g → g ≤ (t - 1) * h →
      ∃ (ν c : ℕ) (D : Finset (FlowVar t N)) (hν : ν + 1 < t), g = ν * h + c ∧ c ≤ h ∧
        D.card ≤ c * H ∧ Subfamily (layerFamilyFixing G B f k ⟨ν, by omega⟩ ⟨ν + 1, hν⟩ D) T := by
    intro T q g hr
    induction hr with
    | start =>
      intro _
      exact ⟨0, 0, ∅, by omega, by simp, Nat.zero_le _, by simp,
        fun U s hs => hstart _ U s (layerFamilyFixing_subset_layerFamily k _ _ ∅ U s hs)⟩
    | pass _ _ _ _ _ ih => exact ih
    | @fail T' q' g' C s hr' hmem hfail ih =>
      intro hg'
      obtain ⟨ν, c, D, hν, hgc, hch, hD, hsub⟩ := ih (by omega)
      have hCk : C.card ≤ k := hT₀k C s (testRun_sub hr' C s hmem)
      have hcard := card_union_scopeDep (G := G) hB hb hH D hCk
      rcases Nat.lt_or_ge c h with hc | hc
      · have hcH : (c + 2) * H ≤ (h + 1) * H := Nat.mul_le_mul_right _ (by omega)
        have e3 : (c + 2) * H = c * H + 2 * H := by ring
        have e4 : (c + 1) * H = c * H + H := by ring
        refine ⟨ν, c + 1, D ∪ scopeDep G B C, hν, by omega, by omega, by omega,
          layerFamilyFixing_failure hf hB hb hH hG hR2 rfl (by omega) hsub hCk hfail⟩
      · have hch' : c = h := le_antisymm hch hc
        have e3 : (ν + 1) * h = ν * h + h := by ring
        have e4 : (h + 1) * H = h * H + H := by ring
        have hcH : c * H ≤ h * H := Nat.mul_le_mul_right _ hch
        have hlt' : (ν + 1) * h < (t - 1) * h := by omega
        have hν2 : ν + 1 + 1 < t := by
          have := Nat.lt_of_mul_lt_mul_right hlt'
          omega
        have hP : Subfamily (layerFamily G B f k ⟨ν + 1, hν⟩) T' := fun U u hu =>
          hsub U u (layerFamily_succ_subset_layerFamilyFixing hf hB hb hH hG hR2 rfl (by omega)
            U u hu)
        have hsub' : Subfamily (layerFamilyFixing G B f k ⟨ν + 1, hν⟩ ⟨ν + 1 + 1, hν2⟩ ∅) T' :=
          fun U u hu => hP U u (layerFamilyFixing_subset_layerFamily k _ _ ∅ U u hu)
        have hcard' := card_union_scopeDep (G := G) hB hb hH ∅ hCk
        simp only [Finset.card_empty, zero_add] at hcard'
        refine ⟨ν + 1, 1, ∅ ∪ scopeDep G B C, hν2, by omega, hh1, by omega,
          layerFamilyFixing_failure hf hB hb hH hG hR2 rfl
            (by simp only [Finset.card_empty, zero_add]; omega) hsub' hCk hfail⟩
  obtain ⟨ν, c, D, hν, -, hch, hD, hsub⟩ := key T q g hrun hg
  have hcH : c * H ≤ h * H := Nat.mul_le_mul_right _ hch
  have e3 : (h + 1) * H = h * H + H := by ring
  obtain ⟨U, s, hs⟩ := hne ⟨ν + 1, hν⟩
  exact hv U s (hsub U s (layerFamily_succ_subset_layerFamilyFixing hf hB hb hH hG hR2 rfl
    (by omega) U s hs))

end B0094
