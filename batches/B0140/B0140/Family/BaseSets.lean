module

public import B0047.Bits
public import B0140.Family.BaseData
public import B0140.Family.FourSets

@[expose] public section

namespace B0140

open B0047

def listWeight (l : List ℕ) (x : Label 0) : ℕ := l.getD x.val 0

def listSet (l : List ℕ) : Finset (Label 0) := Finset.univ.filter fun x => x.val ∈ l

def zipStarValue (cs : List ℤ) (ws : List (List ℕ)) (X : Finset (Label 0)) : ℤ :=
  (List.zipWith (fun a w => a * (starCutNat (listWeight w) X : ℤ)) cs ws).sum

abbrev IsBaseCertificate (c : List ℕ × ℕ × ℤ × List ℤ) : Prop :=
  c.2.1 ≠ 0 ∧ ∀ X : Finset (Label 0),
    (c.2.1 : ℤ) * (((X ∩ listSet c.1).card % 2 : ℕ) : ℤ) =
      c.2.2.1 * (((X ∩ labelSet 0 {1, 2, 3, 4}).card % 2 : ℕ) : ℤ) +
        zipStarValue c.2.2.2 baseStars X

theorem baseStars_saturating : ∀ w ∈ baseStars, (∀ x, listWeight w x ≤ 7) ∧
    familyFInt 0 (fun X => (starCutNat (listWeight w) X : ℤ)) = 0 := by
  decide +kernel

def starMask (w : List ℕ) (x : ℕ) : ℕ :=
  min (maskSum 7 x fun i => w.getD i 0) (maskSum 7 (x ^^^ (2 ^ 7 - 1)) fun i => w.getD i 0)

def zipMaskValue (cs : List ℤ) (ws : List (List ℕ)) (x : ℕ) : ℤ :=
  (List.zipWith (fun a w => a * (starMask w x : ℤ)) cs ws).sum

def baseCheck (c : List ℕ × ℕ × ℤ × List ℤ) : Bool :=
  c.2.1 != 0 && allBelow (fun x => decide ((c.2.1 : ℤ) *
      ((bitCount 7 (x &&& finsetMask (listSet c.1)) % 2 : ℕ) : ℤ) =
    c.2.2.1 * ((bitCount 7 (x &&& finsetMask (labelSet 0 {1, 2, 3, 4})) % 2 : ℕ) : ℤ) +
      zipMaskValue c.2.2.2 baseStars x)) 128

theorem sum_bitSet (n x : ℕ) (f : Fin n → ℕ) (g : ℕ → ℕ) (hfg : ∀ y, f y = g y.val) :
    ∑ y ∈ bitSet n x, f y = maskSum n x g := by
  rw [bitSet, Finset.sum_filter]
  simp only [hfg]
  rw [Fin.sum_univ_eq_sum_range (fun i => if x.testBit i = true then g i else 0)]
  clear hfg f
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, maskSum_succ, bitValue_eq]
    split_ifs <;> simp

theorem starCutNat_listWeight (w : List ℕ) (X : Finset (Label 0)) :
    starCutNat (listWeight w) X = starMask w (finsetMask X) := by
  conv_lhs => rw [← bitSet_finsetMask X]
  rw [starCutNat, bitSet_compl, sum_bitSet _ _ (listWeight w) (fun i => w.getD i 0) fun _ => rfl,
    sum_bitSet _ _ (listWeight w) (fun i => w.getD i 0) fun _ => rfl]
  rfl

theorem zipStarValue_eq (cs : List ℤ) (ws : List (List ℕ)) (X : Finset (Label 0)) :
    zipStarValue cs ws X = zipMaskValue cs ws (finsetMask X) := by
  simp only [zipStarValue, zipMaskValue, starCutNat_listWeight]

theorem isBaseCertificate_of_baseCheck {c : List ℕ × ℕ × ℤ × List ℤ} (h : baseCheck c = true) :
    IsBaseCertificate c := by
  rw [baseCheck, Bool.and_eq_true, bne_iff_ne] at h
  refine ⟨h.1, fun X => ?_⟩
  have hx := of_allBelow h.2 (finsetMask X) (lt_of_lt_of_eq (finsetMask_lt X) (by norm_num))
  beta_reduce at hx
  rw [decide_eq_true_eq, ← card_inter_bitSet, ← card_inter_bitSet, bitSet_finsetMask] at hx
  rw [zipStarValue_eq]
  exact hx

set_option maxHeartbeats 0 in
theorem baseChecks_true : baseCertificates.all baseCheck = true := by
  decide +kernel

theorem baseCertificates_valid : ∀ c ∈ baseCertificates, IsBaseCertificate c :=
  fun c hc => isBaseCertificate_of_baseCheck (List.all_eq_true.mp baseChecks_true c hc)

theorem baseCertificates_cover : ∀ E : Finset (Label 0), 4 ≤ E.card → E.card % 2 = 0 →
    ∃ c ∈ baseCertificates, listSet c.1 = E := by
  decide +kernel

theorem zipStarValue_mem {S : Submodule ℝ (Finset (Label 0) → ℝ)} :
    ∀ (cs : List ℤ) (ws : List (List ℕ)), (∀ w ∈ ws, starCut (listWeight w) ∈ S) →
      (fun X => (zipStarValue cs ws X : ℝ)) ∈ S
  | [], ws, _ => by
    have h : (fun X => (zipStarValue [] ws X : ℝ)) = 0 := by
      funext X
      simp [zipStarValue]
    rw [h]
    exact S.zero_mem
  | a :: cs, [], _ => by
    have h : (fun X => (zipStarValue (a :: cs) [] X : ℝ)) = 0 := by
      funext X
      simp [zipStarValue]
    rw [h]
    exact S.zero_mem
  | a :: cs, w :: ws, hw => by
    have h : (fun X => (zipStarValue (a :: cs) (w :: ws) X : ℝ)) =
        (a : ℝ) • starCut (listWeight w) + fun X => (zipStarValue cs ws X : ℝ) := by
      funext X
      simp only [zipStarValue, List.zipWith_cons_cons, List.sum_cons, Int.cast_add,
        Int.cast_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, starCut_eq_intCast,
        Int.cast_natCast]
    rw [h]
    exact S.add_mem (S.smul_mem _ (hw w (List.mem_cons_self ..)))
      (zipStarValue_mem cs ws fun w' hw' => hw w' (List.mem_cons_of_mem _ hw'))

theorem parityTable_mem_coverSpan_baseFour (E : Finset (Label 0)) (h4 : 4 ≤ E.card)
    (heven : E.card % 2 = 0) : parityTable E ∈ coverSpan 0 := by
  obtain ⟨c, hc, rfl⟩ := baseCertificates_cover E h4 heven
  obtain ⟨hD, hid⟩ := baseCertificates_valid c hc
  have hstars : (fun X => (zipStarValue c.2.2.2 baseStars X : ℝ)) ∈ coverSpan 0 := by
    refine zipStarValue_mem _ _ fun w hw => ?_
    obtain ⟨hle, hF⟩ := baseStars_saturating w hw
    refine starCut_mem_coverSpan (fun x => hle x) ?_
    rw [familyF_starCut, hF, Int.cast_zero]
  have hsq : parity1234 0 ∈ coverSpan 0 :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have heq : parityTable (listSet c.1) = ((c.2.1 : ℝ)⁻¹ * c.2.2.1) • parity1234 0 +
      (c.2.1 : ℝ)⁻¹ • fun X => (zipStarValue c.2.2.2 baseStars X : ℝ) := by
    funext X
    have h := congrArg (fun z : ℤ => (z : ℝ)) (hid X)
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_add] at h
    have hD' : (c.2.1 : ℝ) ≠ 0 := by exact_mod_cast hD
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, parity1234, parityTable_eq_natCast,
      Int.cast_natCast]
    field_simp
    linarith
  rw [heq]
  exact (coverSpan 0).add_mem ((coverSpan 0).smul_mem _ hsq) ((coverSpan 0).smul_mem _ hstars)

theorem parityTable_mem_coverSpan_base (k : ℕ) (E : Finset (Label k)) (heven : E.card % 2 = 0)
    (hb : IsBaseSet E) : parityTable E ∈ coverSpan k := by
  rcases Nat.lt_or_ge E.card 4 with h | h
  · rcases E.eq_empty_or_nonempty with rfl | hne
    · rw [parityTable_empty]
      exact (coverSpan k).zero_mem
    · have h1 := hne.card_pos
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (show E.card = 2 by omega)
      exact parityTable_pair_mem_coverSpan hab
  · have he := isTailEmbedding_baseLabel k
    have hE := map_preimageSet he E (fun x hx => ⟨⟨x.val, hb x hx⟩, Fin.ext rfl⟩)
    have hc : (preimageSet (baseLabel k) E).card = E.card := by
      conv_rhs => rw [← hE]
      rw [Finset.card_map]
    rw [← hE]
    exact parityTable_mem_coverSpan_of_map he
      (parityTable_mem_coverSpan_baseFour _ (by omega) (by omega))

end B0140
