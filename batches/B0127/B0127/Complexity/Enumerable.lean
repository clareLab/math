module

public import B0060.CommGap.Main
public import B0127.Complexity.Enumeration
public import B0127.Complexity.Ideal
public import B0127.Complexity.PiTwo

@[expose] public section

namespace B0127

open B0060 B0060.Statements FreeStarAlgebra Primrec

universe u

instance : Denumerable RelDescExt :=
  inferInstanceAs (Denumerable (RelDesc ⊕ (List ℕ × ℕ × ℕ) ⊕ (ℕ × List (List ℕ) × List ℕ)))

instance : Primcodable RelDescExt :=
  inferInstanceAs (Primcodable (RelDesc ⊕ (List ℕ × ℕ × ℕ) ⊕ (ℕ × List (List ℕ) × List ℕ)))

instance : Denumerable SquareTerm :=
  inferInstanceAs (Denumerable (ℕ × List Gen × (Gen × Gen) × List Gen × (Gen × Gen) × List Gen))

instance : Primcodable SquareTerm :=
  inferInstanceAs (Primcodable (ℕ × List Gen × (Gen × Gen) × List Gen × (Gen × Gen) × List Gen))

instance : Denumerable IdealTerm :=
  inferInstanceAs (Denumerable (ℕ × List Gen × RelDescExt × List Gen))

instance : Primcodable IdealTerm :=
  inferInstanceAs (Primcodable (ℕ × List Gen × RelDescExt × List Gen))

instance : Denumerable Witness := inferInstanceAs (Denumerable (List (SquareTerm ⊕ IdealTerm)))

instance : Primcodable Witness := inferInstanceAs (Primcodable (List (SquareTerm ⊕ IdealTerm)))

theorem rePred_of_primrec {α : Type} [Primcodable α] {P : α → Prop} {f : α × ℕ → Bool}
    (hf : Primrec f) (h : ∀ a, P a ↔ ∃ k, f (a, k) = true) : REPred P := by
  have hp : Partrec₂ fun (a : α) (k : ℕ) => (Part.some (f (a, k)) : Part Bool) :=
    hf.to_comp.partrec
  refine (Partrec.rfind hp).dom_re.of_eq fun a => ?_
  rw [h a]
  constructor
  · intro hd
    obtain ⟨k, hk⟩ := Part.dom_iff_mem.mp hd
    exact ⟨k, (Part.mem_some_iff.mp (Nat.rfind_spec hk)).symm⟩
  · rintro ⟨k, hk⟩
    obtain ⟨n, hn, -⟩ := Nat.rfind_min' (p := fun k => f (a, k)) hk
    exact Part.dom_iff_mem.mpr ⟨n, hn⟩

theorem norm_le_mul_sq_of_le {b L h : ℝ} (hb : 0 ≤ b) (h1 : b ≤ L * b ^ 2) (h2 : b ^ 2 ≤ 1 / h)
    (hL : L * L < h) (hL0 : 0 ≤ L) : b = 0 := by
  by_contra hne
  have hpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hne)
  have hh : 0 < h := lt_of_le_of_lt (mul_nonneg hL0 hL0) hL
  have h3 : 1 ≤ L * b := by
    have : b * 1 ≤ b * (L * b) := by nlinarith
    exact le_of_mul_le_mul_left this hpos
  rw [le_div_iff₀ hh] at h2
  nlinarith [mul_le_mul h3 h3 zero_le_one (by positivity)]

namespace Statements.StructCode

variable (c : StructCode)

def squareTermPoly (t : SquareTerm) : Poly Gen :=
  Poly.unit t.1 (Poly.mul (Poly.mul (Poly.mul (Poly.mul (Poly.ofWord t.2.1)
    (commPoly t.2.2.1.1 t.2.2.1.2)) (Poly.ofWord t.2.2.2.1))
      (commPoly t.2.2.2.2.1.1 t.2.2.2.2.1.2)) (Poly.ofWord t.2.2.2.2.2))

def idealTermPoly (t : IdealTerm) : Poly Gen :=
  Poly.unit t.1 (Poly.mul (Poly.mul (Poly.ofWord t.2.1) (c.relPolyExt t.2.2.1))
    (Poly.ofWord t.2.2.2))

def witnessTermPoly : SquareTerm ⊕ IdealTerm → Poly Gen := Sum.elim squareTermPoly c.idealTermPoly

def witnessPoly (W : Witness) : Poly Gen := W.flatMap c.witnessTermPoly

theorem val_witnessTermPoly (t : SquareTerm ⊕ IdealTerm) :
    (c.witnessTermPoly t).val = c.termVal t := by
  rcases t with ⟨u, s, ⟨g₁, g₂⟩, s', ⟨g₃, g₄⟩, s''⟩ | ⟨u, s, d, s'⟩
  · simp only [witnessTermPoly, squareTermPoly, termVal, squareTermVal, Sum.elim_inl,
      Poly.val_unit, Poly.val_mul, Poly.val_ofWord, val_commPoly, commutator]
  · simp only [witnessTermPoly, idealTermPoly, termVal, idealTermVal, Sum.elim_inr,
      Poly.val_unit, Poly.val_mul, Poly.val_ofWord]

theorem val_witnessPoly (W : Witness) : (c.witnessPoly W).val = c.witnessVal W := by
  induction W with
  | nil => rfl
  | cons t W ih =>
    rw [witnessPoly, List.flatMap_cons, Poly.val_append, ← witnessPoly, ih,
      val_witnessTermPoly, witnessVal, witnessVal, List.map_cons, List.sum_cons]

def validDescExtB (orac : Bool) : RelDescExt → Bool :=
  Sum.elim (c.validDescB orac) (Sum.elim (fun x : List ℕ × ℕ × ℕ => c.isEltCodeB x.1 &&
    decide (x.2.1 < c.size) && decide (x.2.2 < c.size) && !decide (x.2.1 = x.2.2))
      c.validForbidB)

theorem validDescExtB_iff (orac : Bool) (d : RelDescExt) :
    c.validDescExtB orac d = true ↔ c.ValidDescExt orac d := by
  rcases d with d | ⟨l, a, b⟩ | ⟨R, ts, ss⟩
  · exact c.validDescB_iff orac d
  · simp [validDescExtB, ValidDescExt, isEltCodeB_iff, and_assoc]
  · exact c.validDescB_iff orac (.inr (.inr (.inl (R, ts, ss))))

def validWitnessTermB (orac : Bool) : SquareTerm ⊕ IdealTerm → Bool :=
  Sum.elim (fun t => c.isGenCodeB t.2.2.1.1 && c.isGenCodeB t.2.2.1.2 &&
    c.isGenCodeB t.2.2.2.2.1.1 && c.isGenCodeB t.2.2.2.2.1.2)
      (fun t => c.validDescExtB orac t.2.2.1)

theorem validWitnessTermB_iff (orac : Bool) (t : SquareTerm ⊕ IdealTerm) :
    c.validWitnessTermB orac t = true ↔ c.ValidWitnessTerm orac t := by
  rcases t with ⟨u, s, ⟨g₁, g₂⟩, s', ⟨g₃, g₄⟩, s''⟩ | ⟨u, s, d, s'⟩
  · simp [validWitnessTermB, ValidWitnessTerm, isGenCodeB_iff, and_assoc]
  · exact c.validDescExtB_iff orac d

def witnessOK (orac : Bool) (h : ℕ) (g g' : Gen) (w : Gen × Gen × Witness) : Bool :=
  decide (w.1 = g) && decide (w.2.1 = g') && w.2.2.all (c.validWitnessTermB orac) &&
    Poly.Eqv (commPoly g g') (c.witnessPoly w.2.2) && decide (w.2.2.length * w.2.2.length < h)

def certOK (orac : Bool) (h : ℕ) (g g' : Gen) (e : Gen × Gen × Certificate) : Bool :=
  decide (e.1 = g) && decide (e.2.1 = g') && c.checkB orac false h g g' e.2.2

abbrev EnumData : Type := ℕ × List (Gen × Gen × Witness) × List (Gen × Gen × Certificate)

instance : Denumerable EnumData :=
  inferInstanceAs (Denumerable (ℕ × List (Gen × Gen × Witness) × List (Gen × Gen × Certificate)))

instance : Primcodable EnumData :=
  inferInstanceAs (Primcodable (ℕ × List (Gen × Gen × Witness) × List (Gen × Gen × Certificate)))

def enumTest (orac : Bool) (x : EnumData) : Bool :=
  decide (c.size = 0) || c.genCodes.all fun g => c.genCodes.all fun g' =>
    (x.2.1.any (c.witnessOK orac x.1 g g')) && (x.2.2.any (c.certOK orac x.1 g g'))

theorem enumTest_iff (orac : Bool) (D : EnumData) : c.enumTest orac D = true ↔ c.size = 0 ∨
    ∀ g, c.IsGenCode g → ∀ g', c.IsGenCode g' →
      (∃ w ∈ D.2.1, w.1 = g ∧ w.2.1 = g' ∧ (∀ t ∈ w.2.2, c.ValidWitnessTerm orac t) ∧
        (commPoly g g').val = c.witnessVal w.2.2 ∧ w.2.2.length * w.2.2.length < D.1) ∧
      ∃ e ∈ D.2.2, e.1 = g ∧ e.2.1 = g' ∧ c.IsCertificate orac false D.1 g g' e.2.2 := by
  simp only [enumTest, witnessOK, certOK, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    mem_genCodes, Bool.and_eq_true, List.any_eq_true, validWitnessTermB_iff, Poly.eqv_iff,
    checkB_iff, val_witnessPoly, and_assoc]

section Norm

variable {c} {𝒜 : Type*} [CStarAlgebra 𝒜] {orac : Bool} {p : c.power.Dom → Fin c.size → 𝒜}
  (hp : IsQHom orac c.power c.toStruct p)

include hp in
theorem norm_genValue_le (g : Gen) : ‖c.genValue p g‖ ≤ 1 := by
  unfold genValue
  split_ifs with h
  · exact IsStarProjection.norm_le _ (hp.proj _ _)
  · rw [norm_zero]
    exact zero_le_one

theorem norm_liftQHom_word_le (s : List Gen) : ‖c.liftQHom hp (word s)‖ ≤ 1 := by
  induction s with
  | nil =>
    rw [word_nil, map_one]
    rcases subsingleton_or_nontrivial 𝒜 with h | h
    · rw [Subsingleton.elim (1 : 𝒜) 0, norm_zero]
      exact zero_le_one
    · rw [norm_one]
  | cons g s ih =>
    rw [word_cons, map_mul, liftQHom_gen]
    calc _ ≤ ‖c.genValue p g‖ * ‖c.liftQHom hp (word s)‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul (norm_genValue_le hp g) ih (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

theorem liftQHom_relPolyExt {d : RelDescExt} (hd : c.ValidDescExt orac d) :
    c.liftQHom hp (c.relPolyExt d).val = 0 := by
  rcases d with d | ⟨l, a, b⟩ | ⟨R, ts, ss⟩
  · exact c.liftQHom_relations hp _ ⟨d, hd, rfl⟩
  · obtain ⟨hl, ha, hb, hab⟩ := hd
    have e : (c.relPolyExt (.inr (.inl (l, a, b)))).val = gen (l, a) * gen (l, b) := by
      simp [relPolyExt, Poly.val_cons, Poly.val_nil, word_cons, word_nil]
    have h1 : c.IsGenCode (l, a) := ⟨hl, ha⟩
    have h2 : c.IsGenCode (l, b) := ⟨hl, hb⟩
    rw [e, map_mul, liftQHom_gen, liftQHom_gen]
    unfold genValue
    rw [dite_eq_left h1, dite_eq_left h2]
    exact hp.orth _ fun h => hab (congrArg Fin.val h)
  · have e : (c.relPolyExt (.inr (.inr (R, ts, ss)))).val =
        star (c.relPoly (.inr (.inr (.inl (R, ts, ss))))).val := by
      rw [val_relPoly_forbid, star_word]
      simp [relPolyExt, Poly.val_cons, Poly.val_nil]
    rw [e, map_star, c.liftQHom_relations hp _ ⟨.inr (.inr (.inl (R, ts, ss))), hd, rfl⟩,
      star_zero]

theorem norm_termVal_le {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ g g', c.IsGenCode g → c.IsGenCode g' →
    ‖c.liftQHom hp (commutator g g')‖ ≤ b) {t : SquareTerm ⊕ IdealTerm}
    (ht : c.ValidWitnessTerm orac t) : ‖c.liftQHom hp (c.termVal t)‖ ≤ b ^ 2 := by
  rcases t with ⟨u, s, ⟨g₁, g₂⟩, s', ⟨g₃, g₄⟩, s''⟩ | ⟨u, s, d, s'⟩
  · obtain ⟨h1, h2, h3, h4⟩ := ht
    simp only [termVal, squareTermVal, Sum.elim_inl, map_smul, map_mul, norm_smul, norm_pow,
      Complex.norm_I, one_pow, one_mul]
    have w1 := norm_liftQHom_word_le hp s
    have w2 := norm_liftQHom_word_le hp s'
    have w3 := norm_liftQHom_word_le hp s''
    have c1 := hb _ _ h1 h2
    have c2 := hb _ _ h3 h4
    set ψ := c.liftQHom hp
    calc _ ≤ ‖ψ (word s)‖ * ‖ψ (commutator g₁ g₂)‖ * ‖ψ (word s')‖ *
          ‖ψ (commutator g₃ g₄)‖ * ‖ψ (word s'')‖ := by
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          exact norm_mul_le _ _
      _ ≤ 1 * b * 1 * b * 1 := by gcongr
      _ = b ^ 2 := by ring
  · simp only [termVal, idealTermVal, Sum.elim_inr, map_smul, map_mul,
      c.liftQHom_relPolyExt hp ht, mul_zero, zero_mul, smul_zero, norm_zero]
    positivity

theorem norm_witnessVal_le {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ g g', c.IsGenCode g →
    c.IsGenCode g' → ‖c.liftQHom hp (commutator g g')‖ ≤ b) {W : Witness}
    (hW : ∀ t ∈ W, c.ValidWitnessTerm orac t) :
    ‖c.liftQHom hp (c.witnessVal W)‖ ≤ W.length * b ^ 2 := by
  induction W with
  | nil => simp [witnessVal]
  | cons t W ih =>
    have h1 := norm_termVal_le hp hb0 hb (hW t List.mem_cons_self)
    have h2 := ih fun t' ht' => hW t' (List.mem_cons_of_mem _ ht')
    rw [witnessVal] at h2 ⊢
    rw [List.map_cons, List.sum_cons, map_add, List.length_cons]
    push_cast
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ b ^ 2 + W.length * b ^ 2 := add_le_add h1 h2
      _ = _ := by ring

end Norm

theorem hasGadget_of_enumTest {orac : Bool} {D : EnumData} (h : c.enumTest orac D = true) :
    HasGadget cstarModel.{u} orac c.toStruct := by
  rcases (c.enumTest_iff orac D).mp h with h0 | H
  · exact c.hasGadget_of_size_eq_zero cstarModel.{u} pointAlg_mem.2.2.2 orac h0
  have : DecidableEq c.toStruct.Dom := inferInstanceAs (DecidableEq (Fin c.size))
  refine hasGadget_of_classical cstarModel.{u} pointAlg_mem.2.2.2 fun 𝒜 _ _ p hp => ?_
  by_cases hn : c.size = 0
  · intro x a
    exact absurd (Fin.isLt a) (by omega)
  have hn' : 0 < c.size := Nat.pos_of_ne_zero hn
  set ψ := c.liftQHom hp
  let S : Finset (Gen × Gen) := (c.genCodes ×ˢ c.genCodes).toFinset
  have hmemS : ∀ q : Gen × Gen, q ∈ S ↔ c.IsGenCode q.1 ∧ c.IsGenCode q.2 := fun q => by
    obtain ⟨g, g'⟩ := q
    simp [S, mem_genCodes]
  have g0 : c.IsGenCode (c.encodeElt fun _ => ⟨0, hn'⟩, 0) :=
    ⟨c.isEltCode_encodeElt (fun _ => ⟨0, hn'⟩), hn'⟩
  have hne : S.Nonempty := ⟨(_, _), (hmemS (_, _)).mpr ⟨g0, g0⟩⟩
  obtain ⟨q, hqS, hmax⟩ := S.exists_max_image (fun q => ‖ψ (commutator q.1 q.2)‖) hne
  obtain ⟨hq1, hq2⟩ := (hmemS q).mp hqS
  have hb : ∀ g g', c.IsGenCode g → c.IsGenCode g' →
      ‖ψ (commutator g g')‖ ≤ ‖ψ (commutator q.1 q.2)‖ := fun g g' hg hg' =>
    hmax (g, g') ((hmemS _).mpr ⟨hg, hg'⟩)
  obtain ⟨⟨w, -, -, -, hW, heq, hlen⟩, ⟨e, -, -, -, hcert⟩⟩ := H q.1 hq1 q.2 hq2
  have ec : (commPoly q.1 q.2).val = commutator q.1 q.2 := val_commPoly _ _
  have h1 : ‖ψ (commutator q.1 q.2)‖ ≤ w.2.2.length * ‖ψ (commutator q.1 q.2)‖ ^ 2 := by
    have := norm_witnessVal_le hp (norm_nonneg _) hb hW
    rwa [← heq, ec] at this
  have hD : 1 ≤ D.1 := lt_of_le_of_lt (Nat.zero_le _) hlen
  have h2 : ‖ψ (commutator q.1 q.2)‖ ^ 2 ≤ 1 / D.1 := by
    have := c.norm_sq_le_of_isCertificate hcert hD ψ (c.liftQHom_relations hp)
    rwa [ec] at this
  have hb0 := norm_le_mul_sq_of_le (norm_nonneg _) h1 h2 (by exact_mod_cast hlen)
    (Nat.cast_nonneg _)
  intro x a y b
  have hz := hb (c.encodeElt x, Fin.val a) (c.encodeElt y, Fin.val b)
    ⟨c.isEltCode_encodeElt x, Fin.isLt a⟩ ⟨c.isEltCode_encodeElt y, Fin.isLt b⟩
  rw [hb0, norm_le_zero_iff] at hz
  have e1 : ψ (gen (c.encodeElt x, Fin.val a)) = p x a :=
    (c.liftQHom_gen hp _).trans (c.genValue_encodeElt p x a)
  have e2 : ψ (gen (c.encodeElt y, Fin.val b)) = p y b :=
    (c.liftQHom_gen hp _).trans (c.genValue_encodeElt p y b)
  simp only [commutator, map_sub, map_mul, e1, e2] at hz
  exact sub_eq_zero.mp hz

theorem exists_enumTest {orac : Bool} (hG : HasGadget cstarModel.{u} orac c.toStruct)
    (har : orac = false → ∀ R, c.sig.arity R ≤ 2) : ∃ D, c.enumTest orac D = true := by
  by_cases hn : c.size = 0
  · exact ⟨(0, [], []), (c.enumTest_iff orac _).mpr (Or.inl hn)⟩
  have hn' := Nat.pos_of_ne_zero hn
  have hcl : ∀ (𝒜 : Type u) [CStarAlgebra 𝒜] (p : c.power.Dom → Fin c.size → 𝒜),
      IsQHom orac c.power c.toStruct p → IsClassical p := fun 𝒜 _ p hp =>
    classical_of_hasGadget hG (Fin c.size × Fin c.size) 𝒜 p hp
  have hbound : ∀ (𝒜 : Type u) [CStarAlgebra 𝒜] (p : c.power.Dom → c.toStruct.Dom → 𝒜),
      IsQHom orac c.power c.toStruct p → maxComm p ≤ 1 * maxComm p ^ 2 := fun 𝒜 _ p hp => by
    have h0 : maxComm p ≤ 0 := maxComm_le p le_rfl fun x a y b => by
      rw [(hcl 𝒜 p hp x a y b).eq, sub_self, norm_zero]
    have := maxComm_nonneg p
    nlinarith
  have hT := commGapStatement.{u} c.sig c.power c.toStruct orac har
  have hL := hT.1.mp (hT.2.1.2 ⟨1, le_rfl, hbound⟩)
  have hw : ∀ q : Gen × Gen, ∃ W : Witness, (c.IsGenCode q.1 ∧ c.IsGenCode q.2) →
      (∀ t ∈ W, c.ValidWitnessTerm orac t) ∧ c.witnessVal W = commutator q.1 q.2 := fun q => by
    by_cases hq : c.IsGenCode q.1 ∧ c.IsGenCode q.2
    · obtain ⟨W, hW, he⟩ := c.isWitnessValue_commutator hL hq.1 hq.2
      exact ⟨W, fun _ => ⟨hW, he⟩⟩
    · exact ⟨[], fun h => absurd h hq⟩
  choose Wf hWf using hw
  let pairs : List (Gen × Gen) := c.genCodes ×ˢ c.genCodes
  let N := (pairs.map fun q => (Wf q).length * (Wf q).length).sum + 1
  have hN : ∀ q ∈ pairs, (Wf q).length * (Wf q).length < N := fun q hq =>
    Nat.lt_succ_of_le (List.le_sum_of_mem (List.mem_map_of_mem hq))
  have hcert : ∀ q : Gen × Gen, ∃ cert : Certificate, (c.IsGenCode q.1 ∧ c.IsGenCode q.2) →
      c.IsCertificate orac false N q.1 q.2 cert := fun q => by
    by_cases hq : c.IsGenCode q.1 ∧ c.IsGenCode q.2
    · obtain ⟨cert, h⟩ := c.exists_certificate hn' orac hcl (Nat.succ_pos _) hq.1 hq.2
      exact ⟨cert, fun _ => h⟩
    · exact ⟨(1, []), fun h => absurd h hq⟩
  choose Cf hCf using hcert
  refine ⟨(N, pairs.map fun q => (q.1, q.2, Wf q), pairs.map fun q => (q.1, q.2, Cf q)),
    (c.enumTest_iff orac _).mpr (Or.inr fun g hg g' hg' => ?_)⟩
  have hq : (g, g') ∈ pairs := List.pair_mem_product.mpr ⟨c.mem_genCodes.mpr hg,
    c.mem_genCodes.mpr hg'⟩
  obtain ⟨hW, he⟩ := hWf (g, g') ⟨hg, hg'⟩
  refine ⟨⟨(g, g', Wf (g, g')), List.mem_map_of_mem hq, rfl, rfl, hW, ?_, hN _ hq⟩,
    ⟨(g, g', Cf (g, g')), List.mem_map_of_mem hq, rfl, rfl, hCf _ ⟨hg, hg'⟩⟩⟩
  rw [he]
  exact val_commPoly g g'

def arityB : Bool := c.rels.all fun r => decide (r.1 ≤ 2)

theorem arityB_iff : c.arityB = true ↔ c.ArityAtMostTwo := by
  simp [arityB, ArityAtMostTwo]

theorem arity_le_of_arityAtMostTwo (h : c.ArityAtMostTwo) (R : c.sig.Sym) :
    c.sig.arity R ≤ 2 :=
  h _ (List.get_mem _ _)

theorem hasGadget_iff_enumTest (c : StructCode) :
    HasGadgetCode cstarModel.{u} true c ↔ ∃ D, c.enumTest true D = true :=
  ⟨fun h => c.exists_enumTest h (fun h => absurd h (by decide)),
    fun ⟨_, hD⟩ => c.hasGadget_of_enumTest hD⟩

theorem arity_hasGadget_iff_enumTest (c : StructCode) :
    (c.ArityAtMostTwo ∧ HasGadgetCode cstarModel.{u} false c) ↔
      ∃ D, c.arityB && c.enumTest false D = true := by
  simp only [Bool.and_eq_true, arityB_iff]
  constructor
  · rintro ⟨ha, h⟩
    obtain ⟨D, hD⟩ := c.exists_enumTest h fun _ => c.arity_le_of_arityAtMostTwo ha
    exact ⟨D, ha, hD⟩
  · rintro ⟨D, ha, hD⟩
    exact ⟨ha, c.hasGadget_of_enumTest hD⟩

theorem primrec_relPolyExt : Primrec₂ relPolyExt := by
  have horth : Primrec fun x : List ℕ × ℕ × ℕ =>
      ([(0, [(x.1, x.2.1), (x.1, x.2.2)])] : Poly Gen) :=
    list_cons.comp (Primrec.pair (const 0) (primrec_pairList (Primrec.pair fst (fst.comp snd))
      (Primrec.pair fst (snd.comp snd)))) (const [])
  have hrev : Primrec fun x : ℕ × List (List ℕ) × List ℕ =>
      ([(0, (x.2.1.zip x.2.2).reverse)] : Poly Gen) :=
    list_cons.comp (Primrec.pair (const 0) (list_reverse.comp (primrec_zip.comp (fst.comp snd)
      (snd.comp snd)))) (const [])
  have h2 : Primrec₂ fun (_ : StructCode)
      (y : (List ℕ × ℕ × ℕ) ⊕ (ℕ × List (List ℕ) × List ℕ)) =>
        Sum.elim (fun x : List ℕ × ℕ × ℕ => ([(0, [(x.1, x.2.1), (x.1, x.2.2)])] : Poly Gen))
          (fun x : ℕ × List (List ℕ) × List ℕ => ([(0, (x.2.1.zip x.2.2).reverse)] : Poly Gen))
          y :=
    (sumCasesOn snd (horth.comp snd).to₂ (hrev.comp snd).to₂).of_eq fun p => by
      rcases p with ⟨c, y | y⟩ <;> rfl
  exact (sumCasesOn snd (primrec_relPoly.comp (fst.comp fst) snd).to₂
    (h2.comp (fst.comp fst) snd).to₂).of_eq fun p => by
      rcases p with ⟨c, d | ⟨l, a, b⟩ | ⟨R, ts, ss⟩⟩ <;> rfl

theorem primrec_squareTermPoly : Primrec squareTermPoly := by
  have h2 := (snd : Primrec fun t : SquareTerm => t.2)
  have hq := fst.comp (snd.comp h2)
  have hq' := fst.comp (snd.comp (snd.comp (snd.comp h2)))
  exact (Poly.primrec_unit.comp fst (Poly.primrec_mul.comp (Poly.primrec_mul.comp
    (Poly.primrec_mul.comp (Poly.primrec_mul.comp (Poly.primrec_ofWord.comp (fst.comp h2))
      (primrec_commPoly.comp (fst.comp hq) (snd.comp hq)))
      (Poly.primrec_ofWord.comp (fst.comp (snd.comp (snd.comp h2)))))
      (primrec_commPoly.comp (fst.comp hq') (snd.comp hq')))
    (Poly.primrec_ofWord.comp (snd.comp (snd.comp (snd.comp (snd.comp h2))))))).of_eq
    fun _ => rfl

theorem primrec_idealTermPoly : Primrec₂ idealTermPoly :=
  (Poly.primrec_unit.comp (fst.comp snd) (Poly.primrec_mul.comp (Poly.primrec_mul.comp
    (Poly.primrec_ofWord.comp (fst.comp (snd.comp snd)))
    (primrec_relPolyExt.comp fst (fst.comp (snd.comp (snd.comp snd)))))
    (Poly.primrec_ofWord.comp (snd.comp (snd.comp (snd.comp snd)))))).of_eq fun _ => rfl

theorem primrec_witnessTermPoly : Primrec₂ witnessTermPoly :=
  (sumCasesOn snd (primrec_squareTermPoly.comp snd).to₂
    (primrec_idealTermPoly.comp (fst.comp fst) snd).to₂).of_eq fun p => by
      rcases p with ⟨c, t | t⟩ <;> rfl

theorem primrec_witnessPoly : Primrec₂ witnessPoly :=
  (list_flatMap snd (primrec_witnessTermPoly.comp (fst.comp fst) snd).to₂).of_eq fun _ => rfl

theorem primrec_validDescExtB (orac : Bool) :
    Primrec₂ fun (c : StructCode) d => c.validDescExtB orac d := by
  have ho : Primrec₂ fun (c : StructCode) (x : List ℕ × ℕ × ℕ) => c.isEltCodeB x.1 &&
      decide (x.2.1 < c.size) && decide (x.2.2 < c.size) && !decide (x.2.1 = x.2.2) :=
    Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
      (primrec_isEltCodeB.comp fst (fst.comp snd))
      (primrec_decide_lt (fst.comp (snd.comp snd)) (primrec_size.comp fst)))
      (primrec_decide_lt (snd.comp (snd.comp snd)) (primrec_size.comp fst)))
      (Primrec.not.comp (primrec_decide_eq (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))))
  have h2 : Primrec₂ fun (c : StructCode)
      (y : (List ℕ × ℕ × ℕ) ⊕ (ℕ × List (List ℕ) × List ℕ)) =>
        Sum.elim (fun x : List ℕ × ℕ × ℕ => c.isEltCodeB x.1 && decide (x.2.1 < c.size) &&
          decide (x.2.2 < c.size) && !decide (x.2.1 = x.2.2)) c.validForbidB y :=
    (sumCasesOn snd (ho.comp (fst.comp fst) snd).to₂
      (primrec_validForbidB.comp (fst.comp fst) snd).to₂).of_eq fun p => by
        rcases p with ⟨c, y | y⟩ <;> rfl
  exact (sumCasesOn snd ((primrec_validDescB orac).comp (fst.comp fst) snd).to₂
    (h2.comp (fst.comp fst) snd).to₂).of_eq fun p => by
      rcases p with ⟨c, d | d | d⟩ <;> rfl

theorem primrec_validWitnessTermB (orac : Bool) :
    Primrec₂ fun (c : StructCode) t => c.validWitnessTermB orac t := by
  have hq := fst.comp (snd.comp (snd.comp (snd : Primrec fun p : StructCode × SquareTerm =>
    p.2)))
  have hq' := fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd :
    Primrec fun p : StructCode × SquareTerm => p.2)))))
  have hs : Primrec₂ fun (c : StructCode) (t : SquareTerm) => c.isGenCodeB t.2.2.1.1 &&
      c.isGenCodeB t.2.2.1.2 && c.isGenCodeB t.2.2.2.2.1.1 && c.isGenCodeB t.2.2.2.2.1.2 :=
    Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
      (primrec_isGenCodeB.comp fst (fst.comp hq)) (primrec_isGenCodeB.comp fst (snd.comp hq)))
      (primrec_isGenCodeB.comp fst (fst.comp hq'))) (primrec_isGenCodeB.comp fst (snd.comp hq'))
  have hi : Primrec₂ fun (c : StructCode) (t : IdealTerm) => c.validDescExtB orac t.2.2.1 :=
    (primrec_validDescExtB orac).comp fst (fst.comp (snd.comp (snd.comp snd)))
  exact (sumCasesOn snd (hs.comp (fst.comp fst) snd).to₂ (hi.comp (fst.comp fst) snd).to₂).of_eq
    fun p => by rcases p with ⟨c, t | t⟩ <;> rfl

theorem primrec_witnessOK (orac : Bool) : Primrec fun y : (StructCode × ℕ × Gen × Gen) ×
    (Gen × Gen × Witness) => y.1.1.witnessOK orac y.1.2.1 y.1.2.2.1 y.1.2.2.2 y.2 := by
  have hc := fst.comp (fst : Primrec fun y : (StructCode × ℕ × Gen × Gen) ×
    (Gen × Gen × Witness) => y.1)
  have hh := fst.comp (snd.comp (fst : Primrec fun y : (StructCode × ℕ × Gen × Gen) ×
    (Gen × Gen × Witness) => y.1))
  have hg := fst.comp (snd.comp (snd.comp (fst : Primrec fun y : (StructCode × ℕ × Gen × Gen) ×
    (Gen × Gen × Witness) => y.1)))
  have hg' := snd.comp (snd.comp (snd.comp (fst : Primrec fun y : (StructCode × ℕ × Gen × Gen) ×
    (Gen × Gen × Witness) => y.1)))
  have hW := snd.comp (snd.comp (snd : Primrec fun y : (StructCode × ℕ × Gen × Gen) ×
    (Gen × Gen × Witness) => y.2))
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (primrec_decide_eq (fst.comp snd) hg) (primrec_decide_eq (fst.comp (snd.comp snd)) hg'))
    (list_all hW ((primrec_validWitnessTermB orac).comp (hc.comp fst) snd).to₂))
    (Poly.primrec_eqv.comp (primrec_commPoly.comp hg hg') (primrec_witnessPoly.comp hc hW)))
    (primrec_decide_lt (nat_mul.comp (list_length.comp hW) (list_length.comp hW)) hh)).of_eq
    fun _ => rfl

theorem primrec_certOK (orac : Bool) : Primrec fun y : (StructCode × ℕ × Gen × Gen) ×
    (Gen × Gen × Certificate) => y.1.1.certOK orac y.1.2.1 y.1.2.2.1 y.1.2.2.2 y.2 := by
  have hc := fst.comp (fst : Primrec fun y : (StructCode × ℕ × Gen × Gen) ×
    (Gen × Gen × Certificate) => y.1)
  have hh := fst.comp (snd.comp (fst : Primrec fun y : (StructCode × ℕ × Gen × Gen) ×
    (Gen × Gen × Certificate) => y.1))
  have hg := fst.comp (snd.comp (snd.comp (fst : Primrec fun y : (StructCode × ℕ × Gen × Gen) ×
    (Gen × Gen × Certificate) => y.1)))
  have hg' := snd.comp (snd.comp (snd.comp (fst : Primrec fun y : (StructCode × ℕ × Gen × Gen) ×
    (Gen × Gen × Certificate) => y.1)))
  exact (Primrec.and.comp (Primrec.and.comp (primrec_decide_eq (fst.comp snd) hg)
    (primrec_decide_eq (fst.comp (snd.comp snd)) hg'))
    ((primrec_checkB orac false).comp (Primrec.pair hc (Primrec.pair
      (Primrec.pair hh (Primrec.pair hg hg')) (snd.comp (snd.comp snd)))))).of_eq fun _ => rfl

theorem primrec_enumTest (orac : Bool) :
    Primrec fun x : StructCode × EnumData => x.1.enumTest orac x.2 := by
  have hx := fst.comp (fst : Primrec fun z : ((StructCode × EnumData) × Gen) × Gen => z.1)
  have hcz := fst.comp hx
  have hD := snd.comp hx
  have tup : Primrec fun z : ((StructCode × EnumData) × Gen) × Gen =>
      (z.1.1.1, z.1.1.2.1, z.1.2, z.2) :=
    Primrec.pair hcz (Primrec.pair (fst.comp hD) (Primrec.pair (snd.comp fst) snd))
  have hin : Primrec fun z : ((StructCode × EnumData) × Gen) × Gen =>
      (z.1.1.2.2.1.any (z.1.1.1.witnessOK orac z.1.1.2.1 z.1.2 z.2)) &&
        (z.1.1.2.2.2.any (z.1.1.1.certOK orac z.1.1.2.1 z.1.2 z.2)) :=
    Primrec.and.comp
      (list_any (fst.comp (snd.comp hD)) ((primrec_witnessOK orac).comp
        (Primrec.pair (tup.comp fst) snd)).to₂)
      (list_any (snd.comp (snd.comp hD)) ((primrec_certOK orac).comp
        (Primrec.pair (tup.comp fst) snd)).to₂)
  exact (Primrec.or.comp (primrec_decide_eq (primrec_size.comp fst) (const 0))
    (list_all (primrec_genCodes.comp fst)
      (list_all (primrec_genCodes.comp (fst.comp fst)) hin.to₂).to₂)).of_eq fun _ => rfl

theorem primrec_arityB : Primrec arityB :=
  (list_all primrec_rels (primrec_decide_le (fst.comp snd) (const 2)).to₂).of_eq fun _ => rfl

end Statements.StructCode

open Statements Statements.StructCode in
theorem rePred_hasGadget_oracular : REPred (HasGadgetCode cstarModel.{u} true) :=
  rePred_of_primrec (f := fun x : StructCode × ℕ =>
      x.1.enumTest true (Denumerable.ofNat EnumData x.2))
    ((primrec_enumTest true).comp (Primrec.pair fst ((Primrec.ofNat EnumData).comp snd)))
    fun c => by
      rw [c.hasGadget_iff_enumTest]
      exact ⟨fun ⟨D, hD⟩ => ⟨Encodable.encode D, by rwa [Denumerable.ofNat_encode]⟩,
        fun ⟨_, hk⟩ => ⟨_, hk⟩⟩

open Statements Statements.StructCode in
theorem rePred_hasGadget_arity :
    REPred fun c : StructCode => c.ArityAtMostTwo ∧ HasGadgetCode cstarModel.{u} false c :=
  rePred_of_primrec (f := fun x : StructCode × ℕ =>
      x.1.arityB && x.1.enumTest false (Denumerable.ofNat EnumData x.2))
    (Primrec.and.comp (primrec_arityB.comp fst)
      ((primrec_enumTest false).comp (Primrec.pair fst ((Primrec.ofNat EnumData).comp snd))))
    fun c => by
      rw [c.arity_hasGadget_iff_enumTest]
      exact ⟨fun ⟨D, hD⟩ => ⟨Encodable.encode D, by rwa [Denumerable.ofNat_encode]⟩,
        fun ⟨_, hk⟩ => ⟨_, hk⟩⟩

end B0127
