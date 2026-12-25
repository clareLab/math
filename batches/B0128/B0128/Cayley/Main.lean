module

public import B0128.Cayley.Contraction
public import B0128.Cayley.Network
public import B0128.Cayley.Order
public import B0082.Main.Separation
public import B0082.Network.Restriction

@[expose] public section

universe u

namespace B0128

open B0082 hiding Network
open B0073 hiding Network
open B0082.Network B0073.Network

open Matrix

section Level

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m : ℕ} [Fact (1 < m)] {h : ℕ}
  (hfrob : ∀ a b : F, (a + b) ^ h = a ^ h + b ^ h) (hh : 0 < h)
  (hinv : ∀ a : F, (a ^ h) ^ h = a) {n : ℕ} (hc : Fintype.card (NonzeroPair F) = n + 1)

noncomputable def cayleySubgroup : Subgroup (CongruenceElement F m) :=
  Subgroup.closure (Set.range fun i : Fin n => levelHom h hc (FreeGroup.of i.succ))

include hinv in
theorem cayleySubgroup_le : cayleySubgroup (m := m) (h := h) hc ≤ kernelSubgroup hfrob hh :=
  (Subgroup.closure_le _).2 (Set.range_subset_iff.2 fun _ => levelHom_mem hfrob hh hinv hc _)

theorem kernelNetwork_closed (e : (kernelNetwork (m := m) hfrob hh hinv hc).E) :
    ((kernelNetwork (m := m) hfrob hh hinv hc).ends e).1.1 ∈ cayleySubgroup (h := h) hc ↔
      ((kernelNetwork (m := m) hfrob hh hinv hc).ends e).2.1 ∈ cayleySubgroup (h := h) hc := by
  obtain ⟨x, i⟩ := e
  exact (Subgroup.mul_mem_cancel_right _ (Subgroup.subset_closure (Set.mem_range_self i))).symm

include hfrob hh hinv in
theorem generator_mem (hC : (tannerNetwork F m h).CertifiesRate F 1 1) :
    levelHom (m := m) h hc (FreeGroup.of 0) ∈ cayleySubgroup (h := h) hc := by
  have hN := kernelNetwork_certifiesRate hfrob hh hinv hc hC
  have key := (kernelNetwork (m := m) hfrob hh hinv hc).src_mem_iff_snk_mem
    (Q := {x | x.1 ∈ cayleySubgroup (m := m) (h := h) hc})
    (kernelNetwork_closed hfrob hh hinv hc) hN
    one_pos (show (kernelNetwork (m := m) hfrob hh hinv hc).S from
      (1 : kernelSubgroup (m := m) hfrob hh))
  have h1 := key.1 (show ((1 : kernelSubgroup (m := m) hfrob hh) : CongruenceElement F m) ∈
    cayleySubgroup (m := m) (h := h) hc from Subgroup.one_mem _)
  have h2 : ((1 : kernelSubgroup (m := m) hfrob hh) *
      ⟨levelHom h hc (FreeGroup.of 0), levelHom_mem hfrob hh hinv hc _⟩ :
        kernelSubgroup (m := m) hfrob hh).1 ∈ cayleySubgroup (m := m) (h := h) hc := h1
  rwa [one_mul] at h2

include hfrob hh hinv in
theorem levelHom_mem_cayley (hC : (tannerNetwork F m h).CertifiesRate F 1 1)
    (w : FreeGroup (Fin (n + 1))) : levelHom (m := m) h hc w ∈ cayleySubgroup (h := h) hc := by
  have hgen : ∀ i, levelHom (m := m) h hc (FreeGroup.of i) ∈ cayleySubgroup (h := h) hc := fun i =>
    Fin.cases (generator_mem hfrob hh hinv hc hC) (fun j => Subgroup.subset_closure ⟨j, rfl⟩) i
  have key : (cayleySubgroup (m := m) (h := h) hc).subtype.comp
      (FreeGroup.lift fun i => (⟨levelHom h hc (FreeGroup.of i), hgen i⟩ :
        cayleySubgroup (m := m) (h := h) hc)) = levelHom h hc :=
    FreeGroup.ext_hom _ _ fun i => by
      simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, Subgroup.subtype_apply]
  rw [← key]
  exact Subtype.property _

noncomputable def cayleyHom (hC : (tannerNetwork F m h).CertifiesRate F 1 1) :
    FreeGroup (Fin (n + 1)) →* cayleySubgroup (m := m) (h := h) hc :=
  (levelHom h hc).codRestrict _ (levelHom_mem_cayley hfrob hh hinv hc hC)

variable (hC : (tannerNetwork F m h).CertifiesRate F 1 1)

theorem cayleyHom_eq_one_iff (w : FreeGroup (Fin (n + 1))) :
    cayleyHom hfrob hh hinv hc hC w = 1 ↔ levelHom (m := m) h hc w = 1 :=
  ⟨fun h1 => congrArg Subtype.val h1, fun h1 => Subtype.ext h1⟩

theorem cayleyHom_surjective : Function.Surjective (cayleyHom hfrob hh hinv hc hC) := by
  intro y
  have key : ∀ x ∈ cayleySubgroup (m := m) (h := h) hc, ∃ w, levelHom h hc w = x := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨FreeGroup.of i.succ, rfl⟩
    | one => exact ⟨1, map_one _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨w₁, rfl⟩ := hx
      obtain ⟨w₂, rfl⟩ := hy
      exact ⟨w₁ * w₂, map_mul _ _ _⟩
    | inv x _ hx =>
      obtain ⟨w, rfl⟩ := hx
      exact ⟨w⁻¹, map_inv _ _⟩
  obtain ⟨w, hw⟩ := key y.1 y.2
  exact ⟨w, Subtype.ext hw⟩

theorem closure_cayleyHom :
    Subgroup.closure (Set.range fun i : Fin n => cayleyHom hfrob hh hinv hc hC
      (FreeGroup.of i.succ)) = ⊤ := by
  have e : (Set.range fun i : Fin n => cayleyHom hfrob hh hinv hc hC (FreeGroup.of i.succ)) =
      ((↑) : cayleySubgroup (m := m) (h := h) hc → CongruenceElement F m) ⁻¹'
        (Set.range fun i : Fin n => levelHom h hc (FreeGroup.of i.succ)) := by
    ext y
    simp only [Set.mem_range, Set.mem_preimage]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, Subtype.ext hi⟩
  rw [e]
  exact Subgroup.closure_closure_coe_preimage

theorem translationNetwork_cayleyHom_certifiesRate [Fintype (cayleySubgroup (m := m) (h := h) hc)]
    [DecidableEq (cayleySubgroup (m := m) (h := h) hc)] :
    (translationNetwork (cayleyHom hfrob hh hinv hc hC)).CertifiesRate F 1 1 := by
  classical
  set N' := kernelNetwork (m := m) hfrob hh hinv hc with hN'
  have hN := kernelNetwork_certifiesRate hfrob hh hinv hc hC
  let Q : Set N'.V := {x | x.1 ∈ cayleySubgroup (m := m) (h := h) hc}
  have hQ : ∀ e, (N'.ends e).1 ∈ Q ↔ (N'.ends e).2 ∈ Q := kernelNetwork_closed hfrob hh hinv hc
  have hS : ∀ i, N'.src i ∈ Q ↔ N'.snk i ∈ Q := N'.src_mem_iff_snk_mem hQ hN one_pos
  have hR := Network.certifiesRate_restrict (Q := Q) (hQ := hQ) (hS := hS) hN
  have hle := cayleySubgroup_le hfrob hh hinv (m := m) hc
  refine Network.certifiesRate_of_relabel (N := N'.restrict Q hQ hS)
    (fun x => ⟨x.1.1, x.2⟩)
    (fun e => ⟨(⟨e.1.1, hle e.1.2⟩, e.2), e.1.2⟩) ?_
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, hle y.2⟩, y.2⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl } ?_ (fun _ => rfl) ?_ (fun _ => rfl) (fun _ => rfl) hR
  · rintro ⟨y₁, i₁⟩ ⟨y₂, i₂⟩ he
    have h1 := Prod.ext_iff.1 (congrArg Subtype.val he)
    have h2 : (y₁ : CongruenceElement F m) = y₂ :=
      congrArg (fun z : kernelSubgroup (m := m) hfrob hh => (z : CongruenceElement F m)) h1.1
    exact Prod.ext (Subtype.ext h2) h1.2
  · intro e
    exact ⟨rfl, rfl⟩
  · intro e he
    exact absurd rfl (he (⟨e.1.1.1, e.2⟩, e.1.2))

theorem cayley_girth [Fintype (cayleySubgroup (m := m) (h := h) hc)]
    [DecidableEq (cayleySubgroup (m := m) (h := h) hc)] {k : ℕ}
    {c : Fin (k + 1) → (translationNetwork (cayleyHom hfrob hh hinv hc hC)).E ⊕
      (translationNetwork (cayleyHom hfrob hh hinv hc hC)).S}
    {v : Fin (k + 1) → (translationNetwork (cayleyHom hfrob hh hinv hc hC)).V}
    (hcv : IsCycle (translationNetwork (cayleyHom hfrob hh hinv hc hC)).augmentedEnds c v) :
    m ≤ 8 * (k + 1) := by
  obtain ⟨W, hlen, hred, h1⟩ := exists_word_of_isCycle (cayleyHom hfrob hh hinv hc hC) hcv
  have h2 := (cayleyHom_eq_one_iff hfrob hh hinv hc hC _).1 h1
  have hW : W ≠ [] := by
    intro h0
    rw [h0] at hlen
    simp at hlen
  have := le_of_levelHom_eq_one hc hfrob hh W hred hW h2
  rw [hlen] at this
  exact this

end Level

instance levelFact (j : ℕ) : Fact (1 < 8 * j + 24) := ⟨by omega⟩

theorem card_nonzeroPair (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card (NonzeroPair F) = (Fintype.card F - 1) ^ 2 := by
  rw [show Fintype.card (NonzeroPair F) = Fintype.card ({a : F // a ≠ 0} × {b : F // b ≠ 0})
    from Fintype.card_congr (Equiv.subtypeProdEquivProd (p := fun a : F => a ≠ 0)
      (q := fun b : F => b ≠ 0)), Fintype.card_prod]
  have : Fintype.card {a : F // a ≠ 0} = Fintype.card F - 1 := by
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card,
      ← Nat.card_congr (unitsEquivNeZero (G₀ := F)), Nat.card_units F]
  rw [this, sq]

theorem div_le_logarithmic_bound {s q : ℝ} {j Qc : ℕ} (hs : 0 ≤ s) (hq : 1 < q)
    (h3 : 3 ≤ Qc) (hQ : (Qc : ℝ) ≤ q ^ (32 * (j + 3))) :
    s / (j + 2) ≤ 64 * s * Real.log q / Real.log Qc := by
  have hlq : 0 < Real.log q := Real.log_pos hq
  have hQ1 : (1 : ℝ) < Qc := by
    have : (3 : ℝ) ≤ Qc := by exact_mod_cast h3
    linarith
  have hlQ : 0 < Real.log Qc := Real.log_pos hQ1
  have hle : Real.log Qc ≤ (32 * (j + 3) : ℕ) * Real.log q := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by linarith) hQ
  push_cast at hle
  have hj : (0 : ℝ) < j + 2 := by positivity
  rw [div_le_div_iff₀ hj hlQ]
  have h1 : s * Real.log Qc ≤ s * ((32 * (j + 3)) * Real.log q) :=
    mul_le_mul_of_nonneg_left hle hs
  have h2 : (0 : ℝ) ≤ s * Real.log q := mul_nonneg hs hlq.le
  have hjr : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

theorem cayley_translation_certificate_gap :
    Statements.CayleyTranslationLogarithmicGap.{u} := by
  intro p hp
  have := Fact.mk hp
  set c := Nat.clog p 5 with hcdef
  set h := p ^ c with hhdef
  have hp1 : 1 < p := hp.one_lt
  have hh5 : 5 ≤ h := Nat.le_pow_clog hp1 5
  have hc0 : c ≠ 0 := by
    intro hc
    rw [hhdef, hc, pow_zero] at hh5
    omega
  have hh : 0 < h := by omega
  let : Fintype (GaloisField p (2 * c)) := Fintype.ofFinite _
  let : DecidableEq (GaloisField p (2 * c)) := Classical.decEq _
  set F := GaloisField p (2 * c)
  have hcardp : Fintype.card F = p ^ (2 * c) := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p (2 * c) (by omega)]
  have hcard : Fintype.card F = h * h := by
    rw [hcardp, hhdef, ← pow_add]
    ring_nf
  have hfrobF : ∀ a b : F, (a + b) ^ h = a ^ h + b ^ h := fun a b =>
    add_pow_char_pow (x := a) (y := b) (p := p) (n := c)
  have hfrob : ∀ a b : MvPolynomial (Fin 2) F, (a + b) ^ h = a ^ h + b ^ h := fun a b =>
    add_pow_char_pow (x := a) (y := b) (p := p) (n := c)
  have hfrobQ : ∀ k (a b : MvPolynomial (Fin 2) F), (a + b) ^ Fintype.card F ^ k =
      a ^ Fintype.card F ^ k + b ^ Fintype.card F ^ k := fun k a b => by
    rw [hcard, hhdef, ← pow_add, ← pow_mul]
    exact add_pow_char_pow (x := a) (y := b) (p := p) (n := (c + c) * k)
  have hinv : ∀ a : F, (a ^ h) ^ h = a := fun a => by
    rw [← pow_mul, ← hcard, FiniteField.pow_card]
  have hq : h * h = Fintype.card F := hcard.symm
  have hd : 2 * (2 * h) < Fintype.card F - 1 := by
    rw [hcard]
    have : 5 * h ≤ h * h := Nat.mul_le_mul_right h hh5
    omega
  have hqF : certificateFieldSize p = Fintype.card F := by
    rw [hcardp, certificateFieldSize, ← pow_mul, mul_comm]
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  set n := cayleyRank p with hn
  have hcN : Fintype.card (NonzeroPair F) = n + 1 := by
    rw [card_nonzeroPair, hn, cayleyRank, hqF]
    have : 1 ≤ (Fintype.card F - 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  have hC : ∀ j, (tannerNetwork F (8 * j + 24) h).CertifiesRate F 1 1 := fun j =>
    tannerNetwork_certifiesRate ⟨hh, hq, hfrobF, hfrob, hfrobQ, hinv⟩ hd
  let H : ∀ j, Subgroup (CongruenceElement F (8 * j + 24)) := fun j => cayleySubgroup (h := h) hcN
  let instF : ∀ j, Fintype (H j) := fun j => Fintype.ofFinite _
  let instD : ∀ j, DecidableEq (H j) := fun j => Classical.decEq _
  let φ : ∀ j, FreeGroup (Fin (n + 1)) →* H j := fun j => cayleyHom hfrobF hh hinv hcN (hC j)
  have hφ1 : ∀ j w, φ j w = 1 ↔ ∀ k < 8 * j + 24, ∀ a b,
      (letterProduct ((wordHom hcN w).toWord.flatMap (letters h)) a b).coeff k =
        ((1 : Matrix (Fin 2) (Fin 2) (Polynomial F)) a b).coeff k := fun j w =>
    (cayleyHom_eq_one_iff hfrobF hh hinv hcN (hC j) w).trans
      (levelHom_eq_one_iff hcN hfrobF hh w)
  refine ⟨fun j => H j, fun j => inferInstance, fun j => instF j, fun j => instD j, φ,
    fun j => cayleyHom_surjective hfrobF hh hinv hcN (hC j), fun j => ?_, fun j w hw => ?_,
    fun w hw => ?_, fun j => ?_⟩
  · have hpg : IsPGroup p (CongruenceElement F (8 * j + 24)) := isPGroup_congruenceElement p
    obtain ⟨e, he⟩ := IsPGroup.iff_card.1 (hpg.to_subgroup (H j))
    exact ⟨e, by rw [Fintype.card_eq_nat_card]; exact he⟩
  · rw [MonoidHom.mem_ker] at hw ⊢
    exact (hφ1 j w).2 fun k hk => (hφ1 (j + 1) w).1 hw k (by omega)
  · by_contra hw1
    obtain ⟨W, hWw⟩ : ∃ W, W = w.toWord := ⟨_, rfl⟩
    have hW : W ≠ [] := by rw [hWw]; exact FreeGroup.toWord_eq_nil_iff.not.2 hw1
    have hred : FreeGroup.IsReduced W := by rw [hWw]; exact FreeGroup.isReduced_toWord
    have hmk : FreeGroup.mk W = w := by rw [hWw]; exact FreeGroup.mk_toWord
    have h1 := (cayleyHom_eq_one_iff hfrobF hh hinv hcN (hC W.length) w).1 (hw W.length)
    rw [← hmk] at h1
    have := le_of_levelHom_eq_one hcN hfrobF hh W hred hW h1
    omega
  · set N := translationNetwork (φ j) with hN
    have hcyc : ∀ (k : ℕ) (c : Fin (k + 1) → N.E ⊕ N.S) (v : Fin (k + 1) → N.V),
        IsCycle N.augmentedEnds c v → j + 3 ≤ k + 1 := by
      intro k c v hcv
      have := cayley_girth hfrobF hh hinv hcN (hC j) hcv
      omega
    have hsimple : N.IsSimple :=
      Network.isSimple_of_girth N fun k c v hcv => (hcyc k c v hcv).trans' (by omega)
    have hne : ∀ i : Fin n, φ j (FreeGroup.of i.succ) ≠ 1 := by
      intro i hi
      apply hsimple.1 ((1 : H j), i)
      show (1 : H j) = 1 * φ j (FreeGroup.of i.succ)
      rw [hi, mul_one]
    have hconn : N.underlyingGraph.Connected :=
      cayleyNetwork_connected (Q := H j) (fun i => φ j (FreeGroup.of i.succ))
        (φ j (FreeGroup.of 0)) hne (closure_cayleyHom hfrobF hh hinv hcN (hC j))
    have hSpos : 0 < Fintype.card N.S := Fintype.card_pos_iff.2 ⟨(1 : H j)⟩
    have hge : j + 3 ≤ Fintype.card (H j) :=
      N.girth_le_card hconn hcyc (show N.S from (1 : H j))
    have hle : Fintype.card (H j) ≤ certificateFieldSize p ^ (32 * (j + 3)) := by
      have : Fintype (CongruenceElement F (8 * j + 24)) := Fintype.ofFinite _
      have h1 : Fintype.card (H j) ≤ Fintype.card (CongruenceElement F (8 * j + 24)) :=
        Fintype.card_le_of_injective _ Subtype.val_injective
      have h2 := card_congruenceElement_le_pow (F := F) (m := 8 * j + 24)
      rw [hqF, show 32 * (j + 3) = 4 * (8 * j + 24) by ring]
      exact h1.trans h2
    have hE : Fintype.card N.E ≤ n * Fintype.card N.S := by
      show Fintype.card (H j × Fin n) ≤ n * Fintype.card (H j)
      rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
    have hr := N.rates_le hconn (g := j + 3) (by omega) hcyc (lam := n) hE (fun _ => rfl) hSpos
    have he3 : ((n : ℕ) : ℝ) / (((j + 3 : ℕ) : ℝ) - 1) = (cayleyRank p : ℝ) / (j + 2) := by
      rw [hn]
      push_cast
      ring_nf
    rw [he3] at hr
    have hlog : (cayleyRank p : ℝ) / (j + 2) ≤ 64 * cayleyRank p *
        Real.log (certificateFieldSize p) / Real.log (Fintype.card (H j)) := by
      refine div_le_logarithmic_bound (Nat.cast_nonneg _) ?_ (by omega) ?_
      · rw [hqF]
        exact_mod_cast hq2
      · exact_mod_cast hle
    refine ⟨closure_cayleyHom hfrobF hh hinv hcN (hC j), hge, hsimple, hconn,
      cayleyNetwork_degree (Q := H j) (fun i => φ j (FreeGroup.of i.succ)) (φ j (FreeGroup.of 0))
        hne,
      hcyc, hle,
      ⟨F, inferInstance, inferInstance, hqF.symm,
        translationNetwork_cayleyHom_certifiesRate hfrobF hh hinv hcN (hC j)⟩,
      hr.1, hr.2, hr.1.trans (ENNReal.ofReal_le_ofReal hlog),
      fun K _ _ => (hr.2 K).trans (ENNReal.ofReal_le_ofReal hlog)⟩

end B0128
