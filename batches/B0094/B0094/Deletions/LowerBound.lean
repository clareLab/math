module

public import B0094.Deletions.Runs
public import B0094.TestRuns.LowerBound

@[expose] public section

namespace B0094

open B0053

variable {t N : ℕ}

section Layers

variable {G : CycleUnion N} {m : ℕ} {B : Fin m → Finset (Fin (numVars t G))}
  {f : Fin m → (Fin (numVars t G) → Bool) → Bool}

theorem layerFamilyFixing_erase
    (hf : ∀ j (x x' : Fin (numVars t G) → Bool), (∀ i ∈ B j, x i = x' i) → f j x = f j x')
    {b k H R : ℕ} (hB : ∀ j, (B j).card ≤ b) (hb : 1 ≤ b) (hH : k * (6 * b) ≤ H)
    (hG : Robust G R) (hR : 2 * R ≤ N) {i i' : Fin t} (hi : i'.val = i.val + 1)
    {D : Finset (FlowVar t N)} (hD : D.card + 2 * H ≤ R) {T : Family (numVars t G + m)}
    (hT : Subfamily (layerFamilyFixing G B f k i i' D) T)
    {C : Finset (Fin (numVars t G + m))} {s : Partial C}
    (hfail : ¬ IntegerExtendable k T C s) :
    Subfamily (layerFamilyFixing G B f k i i' (D ∪ scopeDep G B C))
      (fun U u => T U u ∧ (⟨U, u⟩ : Σ V, Partial V) ≠ ⟨C, s⟩) := by
  have hC : ¬ layerFamily G B f k i' C s := fun hs =>
    hfail (integerExtendable_mono hT
      (layerFamilyFixing_ext hf hB hb hH hG hR hi hD C s hs))
  rintro U u ⟨hU, a, ha, ha', rfl⟩
  refine ⟨hT U _ ⟨hU, a, locallyAdmissible_mono
    (Finset.union_subset_union Finset.subset_union_left (Finset.Subset.refl _)) ha,
    locallyAdmissible_mono Finset.subset_union_left ha', rfl⟩, fun e => ?_⟩
  cases e
  exact hC ⟨hU, a, locallyAdmissible_mono Finset.subset_union_right ha', rfl⟩

variable (G B f) in
def ContainsLayerFamily (k h H : ℕ) (T : Family (numVars t G + m)) (g : ℕ) : Prop :=
  ∃ (ν c : ℕ) (D : Finset (FlowVar t N)) (hν : ν + 1 < t), g = ν * h + c ∧ c ≤ h ∧
    D.card ≤ c * H ∧
      Subfamily (layerFamilyFixing G B f k ⟨ν, by omega⟩ ⟨ν + 1, hν⟩ D) T

variable {b k h H R : ℕ}

theorem containsLayerFamily_erase_of_extendable
    (hf : ∀ j (x x' : Fin (numVars t G) → Bool), (∀ i ∈ B j, x i = x' i) → f j x = f j x')
    (hB : ∀ j, (B j).card ≤ b) (hb : 1 ≤ b) (hH : k * (6 * b) ≤ H) (hG : Robust G R)
    (hhH : (h + 1) * H ≤ R) {T : Family (numVars t G + m)} {g : ℕ}
    (hT : ContainsLayerFamily G B f k h H T g) {C : Finset (Fin (numVars t G + m))}
    {s : Partial C} (hs : T C s) (he : IntegerExtendable k T C s)
    (hop : ¬ operator k T C s) :
    ContainsLayerFamily G B f k h H
      (fun U u => T U u ∧ (⟨U, u⟩ : Σ V, Partial V) ≠ ⟨C, s⟩) g := by
  obtain ⟨ν, c, D, hν, hgc, hch, hD, hsub⟩ := hT
  have hcH : c * H ≤ h * H := Nat.mul_le_mul_right _ hch
  have e4 : (h + 1) * H = h * H + H := by ring
  have hS := layerFamilyFixing_consistent hf hB hb hH hG ⟨ν, by omega⟩ ⟨ν + 1, hν⟩
    (D := D) (by omega)
  exact ⟨ν, c, D, hν, hgc, hch, hD,
    subfamily_erase hsub (not_mem_of_not_operator hs he hop hsub hS)⟩

theorem containsLayerFamily_erase
    (hf : ∀ j (x x' : Fin (numVars t G) → Bool), (∀ i ∈ B j, x i = x' i) → f j x = f j x')
    (hB : ∀ j, (B j).card ≤ b) (hb : 1 ≤ b) (hH : k * (6 * b) ≤ H) (hG : Robust G R)
    (hR : 2 * R ≤ N) (h2H : 2 * H ≤ R) (hhH : (h + 1) * H ≤ R) (hh1 : 1 ≤ h)
    {T : Family (numVars t G + m)} {g : ℕ} (hT : ContainsLayerFamily G B f k h H T g)
    {C : Finset (Fin (numVars t G + m))} {s : Partial C} (hCk : C.card ≤ k)
    (hfail : ¬ IntegerExtendable k T C s) (hg : g + 1 ≤ (t - 1) * h) :
    ContainsLayerFamily G B f k h H
      (fun U u => T U u ∧ (⟨U, u⟩ : Σ V, Partial V) ≠ ⟨C, s⟩) (g + 1) := by
  obtain ⟨ν, c, D, hν, hgc, hch, hD, hsub⟩ := hT
  have hcard := card_union_scopeDep (G := G) hB hb hH D hCk
  rcases Nat.lt_or_ge c h with hc | hc
  · have hcH : (c + 2) * H ≤ (h + 1) * H := Nat.mul_le_mul_right _ (by omega)
    have e3 : (c + 2) * H = c * H + 2 * H := by ring
    have e4 : (c + 1) * H = c * H + H := by ring
    exact ⟨ν, c + 1, D ∪ scopeDep G B C, hν, by omega, by omega, by omega,
      layerFamilyFixing_erase hf hB hb hH hG hR rfl (by omega) hsub hfail⟩
  · have hch' : c = h := le_antisymm hch hc
    have e3 : (ν + 1) * h = ν * h + h := by ring
    have e4 : (h + 1) * H = h * H + H := by ring
    have hcH : c * H ≤ h * H := Nat.mul_le_mul_right _ hch
    have hlt' : (ν + 1) * h < (t - 1) * h := by omega
    have hν2 : ν + 1 + 1 < t := by
      have := Nat.lt_of_mul_lt_mul_right hlt'
      omega
    have hP : Subfamily (layerFamily G B f k ⟨ν + 1, hν⟩) T := fun U u hu =>
      hsub U u (layerFamily_succ_subset_layerFamilyFixing hf hB hb hH hG hR rfl
        (by omega) U u hu)
    have hsub' : Subfamily
        (layerFamilyFixing G B f k ⟨ν + 1, hν⟩ ⟨ν + 1 + 1, hν2⟩ ∅) T :=
      fun U u hu => hP U u (layerFamilyFixing_subset_layerFamily k _ _ ∅ U u hu)
    have hcard' := card_union_scopeDep (G := G) hB hb hH ∅ hCk
    simp only [Finset.card_empty, zero_add] at hcard'
    exact ⟨ν + 1, 1, ∅ ∪ scopeDep G B C, hν2, by omega, hh1, by omega,
      layerFamilyFixing_erase hf hB hb hH hG hR rfl
        (by simp only [Finset.card_empty, zero_add]; omega) hsub' hfail⟩

theorem containsLayerFamily_nonempty
    (hf : ∀ j (x x' : Fin (numVars t G) → Bool), (∀ i ∈ B j, x i = x' i) → f j x = f j x')
    (hB : ∀ j, (B j).card ≤ b) (hb : 1 ≤ b) (hH : k * (6 * b) ≤ H) (hG : Robust G R)
    (hR : 2 * R ≤ N) (hhH : (h + 1) * H ≤ R)
    (hne : ∀ i : Fin t, ∃ U s, layerFamily G B f k i U s) {T : Family (numVars t G + m)}
    {g : ℕ} (hT : ContainsLayerFamily G B f k h H T g) : ∃ U s, T U s := by
  obtain ⟨ν, c, D, hν, -, hch, hD, hsub⟩ := hT
  have hcH : c * H ≤ h * H := Nat.mul_le_mul_right _ hch
  have e4 : (h + 1) * H = h * H + H := by ring
  obtain ⟨U, s, hs⟩ := hne ⟨ν + 1, hν⟩
  exact ⟨U, s, hsub U s (layerFamily_succ_subset_layerFamilyFixing hf hB hb hH hG hR rfl
    (by omega) U s hs)⟩

end Layers

theorem removals_ge (G : CycleUnion N) {k b m : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b)
    (hbN : b ≤ N / (1200 * k)) (hG : Robust G (N / 100)) (ht : 1 ≤ t)
    (Γ : CNF (numVars t G + m)) (hdef : BoundedDefinitions (numVars t G) m b Γ)
    (T : Family (numVars t G + m)) (g : ℕ)
    (hrun : DeletionRun k (partialSolutions (extend (formula t G) Γ) k) T g)
    (hv : Vanishes T) : (t - 1) * (N / 100 / (6 * k * b) - 1) + 1 ≤ g := by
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
  have hloc : ∀ i : Fin t,
      Subfamily (layerFamily G B f k i) (partialSolutions (extend (formula t G) Γ) k) :=
    fun i => layerFamily_start hsat hf hN2 k i
  have hcons : ∀ i : Fin t, Consistent k (layerFamily G B f k i) :=
    fun i => layerFamily_consistent hf hB hb hH hG2 i
  have hne := layerFamily_nonempty_all (G := G) (f := f) hB hb hH hG2 h4H
  have hT₀k : ∀ U s, partialSolutions (extend (formula t G) Γ) k U s → U.card ≤ k :=
    fun U s hs => hs.1
  by_contra hlt
  have hg : g ≤ (t - 1) * h := by omega
  rcases Nat.lt_or_ge t 2 with ht2 | ht2
  · have hg0 : g = 0 := by
      have : t - 1 = 0 := by omega
      rw [this, zero_mul] at hg
      omega
    have key : ∀ T g, DeletionRun k (partialSolutions (extend (formula t G) Γ) k) T g →
        g = 0 → Subfamily (layerFamily G B f k ⟨0, by omega⟩) T := by
      intro T g hr
      induction hr with
      | start => exact fun _ => hloc _
      | @delete T' g' C s _ hmem hop ih =>
        intro hg0
        by_cases he : IntegerExtendable k T' C s
        · rw [ite_eq_left he] at hg0
          have hsub := ih hg0
          exact subfamily_erase hsub (not_mem_of_not_operator hmem he hop hsub (hcons _))
        · rw [ite_eq_right he] at hg0
          omega
    obtain ⟨U, s, hs⟩ := hne ⟨0, by omega⟩
    exact hv U s (key T g hrun hg0 U s hs)
  have key : ∀ T g, DeletionRun k (partialSolutions (extend (formula t G) Γ) k) T g →
      g ≤ (t - 1) * h → ContainsLayerFamily G B f k h H T g := by
    intro T g hr
    induction hr with
    | start =>
      exact fun _ => ⟨0, 0, ∅, by omega, by simp, Nat.zero_le _, by simp,
        fun U s hs => hloc _ U s (layerFamilyFixing_subset_layerFamily k _ _ ∅ U s hs)⟩
    | @delete T' g' C s hr' hmem hop ih =>
      intro hg'
      by_cases he : IntegerExtendable k T' C s
      · rw [ite_eq_left he] at hg' ⊢
        exact containsLayerFamily_erase_of_extendable hf hB hb hH hG hhH (ih hg') hmem he hop
      · rw [ite_eq_right he] at hg' ⊢
        exact containsLayerFamily_erase hf hB hb hH hG hR2 h2H hhH hh1 (ih (by omega))
          (hT₀k C s (deletionRun_sub hr' C s hmem)) he hg'
  obtain ⟨U, s, hs⟩ := containsLayerFamily_nonempty hf hB hb hH hG hR2 hhH hne
    (key T g hrun hg)
  exact hv U s hs

end B0094
