module

public import B0060.Gadget.Criterion
public import B0127.Complexity.Relations
public import B0127.Positivity.State
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

@[expose] public section

namespace B0127

open B0060 B0060.Statements FreeStarAlgebra
open scoped ComplexOrder InnerProductSpace

universe u

abbrev Term : Type :=
  Poly Gen ⊕ (ℕ × List Gen × RelDesc × List Gen) ⊕ (ℕ × List Gen × List Gen)

abbrev Certificate : Type := ℕ × List (ℕ × Term)

def commPoly (g g' : Gen) : Poly Gen := [(0, [g, g']), (2, [g', g])]

theorem val_commPoly (g g' : Gen) :
    (commPoly g g').val = gen g * gen g' - gen g' * gen g := by
  simp [commPoly, Poly.val_cons, Poly.val_nil, gen, ← word_append, sub_eq_add_neg]

def boundPoly (h : ℕ) (g g' : Gen) : Poly Gen :=
  Poly.one ++ Poly.unit 2 (Poly.rep h (Poly.mul (Poly.star (commPoly g g')) (commPoly g g')))

theorem val_boundPoly (h : ℕ) (g g' : Gen) : (boundPoly h g g').val =
    1 - (h : ℂ) • (star (commPoly g g').val * (commPoly g g').val) := by
  rw [boundPoly, Poly.val_append, Poly.val_one, Poly.val_unit, Poly.val_rep, Poly.val_mul,
    Poly.val_star, Complex.I_sq, neg_one_smul, sub_eq_add_neg]

namespace Statements.StructCode

variable (c : StructCode)

def ValidTerm (orac tr : Bool) : Term → Prop
  | .inl _ => True
  | .inr (.inl (_, _, d, _)) => c.ValidDesc orac d
  | .inr (.inr _) => tr = true

def commTermPoly (x : ℕ × List Gen × List Gen) : Poly Gen :=
  Poly.unit x.1 (Poly.mul (Poly.ofWord x.2.1) (Poly.ofWord x.2.2) ++
      Poly.unit 2 (Poly.mul (Poly.ofWord x.2.2) (Poly.ofWord x.2.1))) ++
    Poly.star (Poly.unit x.1 (Poly.mul (Poly.ofWord x.2.1) (Poly.ofWord x.2.2) ++
      Poly.unit 2 (Poly.mul (Poly.ofWord x.2.2) (Poly.ofWord x.2.1))))

theorem val_commTermPoly (u : ℕ) (s s' : List Gen) : (commTermPoly (u, s, s')).val =
    Complex.I ^ u • (word s * word s' - word s' * word s) +
      star (Complex.I ^ u • (word s * word s' - word s' * word s)) := by
  have e : Poly.val (Poly.unit u (Poly.mul (Poly.ofWord s) (Poly.ofWord s') ++
      Poly.unit 2 (Poly.mul (Poly.ofWord s') (Poly.ofWord s)))) =
        Complex.I ^ u • (word s * word s' - word s' * word s) := by
    simp only [Poly.val_unit, Poly.val_append, Poly.val_mul, Poly.val_ofWord,
      Complex.I_sq, neg_one_smul, sub_eq_add_neg]
  rw [commTermPoly, Poly.val_append, Poly.val_star, e]

def termPoly : Term → Poly Gen
  | .inl b => Poly.mul (Poly.star b) b
  | .inr (.inl (u, s, d, s')) =>
      Poly.unit u (Poly.mul (Poly.mul (Poly.ofWord s) (c.relPoly d)) (Poly.ofWord s')) ++
        Poly.star (Poly.unit u (Poly.mul (Poly.mul (Poly.ofWord s) (c.relPoly d))
          (Poly.ofWord s')))
  | .inr (.inr x) => commTermPoly x

def IsCertificate (orac tr : Bool) (h : ℕ) (g g' : Gen) (cert : Certificate) : Prop :=
  1 ≤ cert.1 ∧ (∀ t ∈ cert.2, c.ValidTerm orac tr t.2) ∧
    (Poly.rep cert.1 (boundPoly h g g')).val =
      Poly.val (cert.2.flatMap fun t => Poly.rep t.1 (c.termPoly t.2))

theorem isGenerator_termPoly {orac tr : Bool} {t : Term} (ht : c.ValidTerm orac tr t) :
    IsGenerator (c.relations orac) tr (c.termPoly t).val := by
  rcases t with b | ⟨u, s, d, s'⟩ | ⟨u, s, s'⟩
  · exact Or.inl ⟨b, by rw [termPoly, Poly.val_mul, Poly.val_star]⟩
  · refine Or.inr (Or.inl ⟨u, s, s', _, ⟨d, ht, rfl⟩, ?_⟩)
    rw [termPoly, Poly.val_append, Poly.val_star, Poly.val_unit, Poly.val_mul, Poly.val_mul,
      Poly.val_ofWord, Poly.val_ofWord]
  · exact Or.inr (Or.inr ⟨ht, u, s, s', val_commTermPoly u s s'⟩)

theorem exists_term_of_isGenerator {orac tr : Bool} {x : FreeStarAlgebra Gen}
    (hx : IsGenerator (c.relations orac) tr x) :
    ∃ t : Term, c.ValidTerm orac tr t ∧ (c.termPoly t).val = x := by
  rcases hx with ⟨b, rfl⟩ | ⟨u, s, s', ρ, ⟨d, hd, rfl⟩, rfl⟩ | ⟨h, u, s, s', rfl⟩
  · exact ⟨.inl b, trivial, by rw [termPoly, Poly.val_mul, Poly.val_star]⟩
  · refine ⟨.inr (.inl (u, s, d, s')), hd, ?_⟩
    rw [termPoly, Poly.val_append, Poly.val_star, Poly.val_unit, Poly.val_mul, Poly.val_mul,
      Poly.val_ofWord, Poly.val_ofWord]
  · exact ⟨.inr (.inr (u, s, s')), h, val_commTermPoly u s s'⟩

theorem val_flatMap_rep (T : List (ℕ × Term)) :
    Poly.val (T.flatMap fun t => Poly.rep t.1 (c.termPoly t.2)) =
      (T.map fun t => (t.1 : ℂ) • (c.termPoly t.2).val).sum := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    rw [List.flatMap_cons, Poly.val_append, Poly.val_rep, ih, List.map_cons, List.sum_cons]

theorem norm_sq_le_of_isCertificate {orac : Bool} {h : ℕ} {g g' : Gen} {cert : Certificate}
    (hc : c.IsCertificate orac false h g g' cert) (hh : 1 ≤ h) {𝒜 : Type*} [CStarAlgebra 𝒜]
    (ψ : FreeStarAlgebra Gen →⋆ₐ[ℂ] 𝒜) (hψ : ∀ ρ ∈ c.relations orac, ψ ρ = 0) :
    ‖ψ (commPoly g g').val‖ ^ 2 ≤ 1 / h := by
  let _ := CStarAlgebra.spectralOrder 𝒜
  let _ := CStarAlgebra.spectralOrderedRing 𝒜
  obtain ⟨hN, hT, heq⟩ := hc
  set C := ψ (commPoly g g').val
  have hnonneg : ∀ t ∈ cert.2, 0 ≤ ψ ((t.1 : ℂ) • (c.termPoly t.2).val) := fun t ht => by
    have h0 : 0 ≤ ψ (c.termPoly t.2).val := by
      rcases c.isGenerator_termPoly (hT t ht) with ⟨b, hb⟩ | ⟨u, s, s', ρ, hρ, hx⟩ | ⟨h', -⟩
      · rw [hb, map_mul, map_star]
        exact star_mul_self_nonneg _
      · rw [hx, map_add, map_star, map_smul, map_mul, map_mul, hψ ρ hρ]
        simp
      · exact absurd h' (by simp)
    rw [map_smul, Nat.cast_smul_eq_nsmul]
    exact nsmul_nonneg h0 _
  have hsum : 0 ≤ ψ (Poly.rep cert.1 (boundPoly h g g')).val := by
    rw [heq, val_flatMap_rep, map_list_sum, List.map_map]
    refine List.sum_nonneg fun z hz => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
    exact hnonneg t ht
  rw [Poly.val_rep, val_boundPoly, map_smul, map_sub, map_one, map_smul, map_mul, map_star,
    Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, smul_sub, smul_smul, sub_nonneg] at hsum
  have hA : 0 ≤ star C * C := star_mul_self_nonneg C
  have hle := CStarAlgebra.norm_le_norm_of_le_of_nonneg hsum (nsmul_nonneg hA _)
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, norm_smul,
    Real.norm_natCast, Real.norm_natCast, Nat.cast_mul] at hle
  have h1 : ‖(1 : 𝒜)‖ ≤ 1 := by
    rcases subsingleton_or_nontrivial 𝒜 with h | h
    · rw [Subsingleton.elim (1 : 𝒜) 0, norm_zero]
      exact zero_le_one
    · rw [norm_one]
  have hN' : (1 : ℝ) ≤ cert.1 := by exact_mod_cast hN
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  rw [sq, ← CStarRing.norm_star_mul_self, le_div_iff₀ (by linarith)]
  nlinarith [norm_nonneg (star C * C)]

open Classical in
noncomputable def coordQHom (hn : 0 < c.size) : c.power.Dom → Fin c.size → ℂ :=
  fun x a => if x (⟨0, hn⟩, ⟨0, hn⟩) = a then 1 else 0

theorem isQHom_coordQHom (hn : 0 < c.size) (orac : Bool) :
    IsQHom orac c.power c.toStruct (c.coordQHom hn) := by
  classical
  refine ⟨fun w a => ?_, fun w => ?_, fun R t ht s hs => ?_, fun _ R t _ i k a b => ?_⟩
  · unfold coordQHom
    split_ifs
    · exact IsStarProjection.one _
    · exact IsStarProjection.zero _
  · unfold coordQHom
    rw [Finset.sum_ite_eq]
    simp
  · obtain ⟨i, hi⟩ : ∃ i, t i (⟨0, hn⟩, ⟨0, hn⟩) ≠ s i := by
      by_contra hcon
      push Not at hcon
      exact hs (by
        have : (fun i => t i (⟨0, hn⟩, ⟨0, hn⟩)) = s := funext hcon
        exact this ▸ ht (⟨0, hn⟩, ⟨0, hn⟩))
    refine List.prod_eq_zero ((List.mem_ofFn' _ _).mpr ⟨i, ?_⟩)
    unfold coordQHom
    simp [hi]
  · exact Commute.all _ _

theorem exists_terms {orac tr : Bool} {x : FreeStarAlgebra Gen}
    (hx : x ∈ quadraticModule ratSubfield (c.relations orac) tr) :
    ∃ (D : ℕ) (T : List (ℕ × Term)), 1 ≤ D ∧ (∀ t ∈ T, c.ValidTerm orac tr t.2) ∧
      (D : ℂ) • x = (T.map fun t => (t.1 : ℂ) • (c.termPoly t.2).val).sum := by
  obtain ⟨l, hl, rfl⟩ := hx
  induction l with
  | nil => exact ⟨1, [], le_rfl, by simp, by simp⟩
  | cons q l ih =>
    obtain ⟨D, T, hD, hT, hDT⟩ := ih fun q' hq' => hl q' (List.mem_cons_of_mem _ hq')
    obtain ⟨hqS, hq0, hgen⟩ := hl q List.mem_cons_self
    obtain ⟨r, hr⟩ := RingHom.mem_fieldRange.mp hqS
    obtain ⟨t, ht, htv⟩ := c.exists_term_of_isGenerator hgen
    have hr' : (r : ℝ) = q.1 := hr
    have hr0 : 0 ≤ r := by exact_mod_cast hr'.symm ▸ hq0
    have hnum : ((r.num.toNat : ℕ) : ℝ) = (r.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hr0)
    have hq : (q.1 : ℂ) = ((r.num.toNat : ℕ) : ℂ) / (r.den : ℂ) := by
      have h1 : q.1 = ((r.num.toNat : ℕ) : ℝ) / (r.den : ℝ) := by
        rw [← hr', hnum, Rat.cast_def]
      rw [h1]
      push_cast
      rfl
    have hden : (r.den : ℂ) ≠ 0 := by exact_mod_cast r.den_nz
    refine ⟨D * r.den, (r.num.toNat * D, t) :: T.map fun s => (s.1 * r.den, s.2),
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) r.den_nz), fun s hs => ?_, ?_⟩
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact ht
      · obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
        exact hT s' hs'
    · have hsumT : (T.map fun s => ((s.1 * r.den : ℕ) : ℂ) • (c.termPoly s.2).val).sum =
          (r.den : ℂ) • (T.map fun t => (t.1 : ℂ) • (c.termPoly t.2).val).sum := by
        rw [List.smul_sum, List.map_map]
        congr 1
        refine List.map_congr_left fun s _ => ?_
        simp only [Function.comp_apply]
        push_cast
        rw [mul_comm, mul_smul]
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_map]
      show _ = ((r.num.toNat * D : ℕ) : ℂ) • (c.termPoly t).val +
        (T.map fun s => ((s.1 * r.den : ℕ) : ℂ) • (c.termPoly s.2).val).sum
      rw [hsumT, ← hDT, htv, hq, smul_add, smul_smul, smul_smul]
      congr 1
      · congr 1
        push_cast
        field_simp
      · congr 1
        push_cast
        ring

theorem exists_certificate (hn : 0 < c.size) (orac : Bool)
    (hcl : ∀ (𝒜 : Type u) [CStarAlgebra 𝒜] (p : c.power.Dom → Fin c.size → 𝒜),
      IsQHom orac c.power c.toStruct p → IsClassical p)
    {h : ℕ} (hh : 1 ≤ h) {g g' : Gen} (hg : c.IsGenCode g) (hg' : c.IsGenCode g') :
    ∃ cert, c.IsCertificate orac false h g g' cert := by
  have hidem := c.gen_mul_gen_sub_mem orac
  have hρ := c.relations_poly orac
  have hA : ArchimedeanCone (quadraticModule ⊤ (c.relations orac) false) :=
    quadraticModule.archimedean hidem (c.liftQHom (c.isQHom_coordQHom hn orac))
      (c.liftQHom_relations _)
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  set C := (commPoly g g').val
  set f : FreeStarAlgebra Gen := ((1 / h : ℝ) : ℂ) • 1 - star C * C
  set ε : ℝ := 1 / (2 * h)
  have hmem : f - (ε : ℂ) • 1 ∈ quadraticModule ⊤ (c.relations orac) false := by
    by_contra hnot
    have hsa : IsSelfAdjoint (f - (ε : ℂ) • 1) := by
      have h1 : IsSelfAdjoint (((1 / h : ℝ) : ℂ) • (1 : FreeStarAlgebra Gen)) :=
        (show IsSelfAdjoint ((1 / h : ℝ) : ℂ) from Complex.conj_ofReal _).smul (IsSelfAdjoint.one _)
      have h2 : IsSelfAdjoint ((ε : ℂ) • (1 : FreeStarAlgebra Gen)) :=
        (show IsSelfAdjoint (ε : ℂ) from Complex.conj_ofReal _).smul (IsSelfAdjoint.one _)
      exact (h1.sub (IsSelfAdjoint.star_mul_self C)).sub h2
    obtain ⟨φ, hφ1, hφC, hφf, hφstar⟩ := hA.exists_state hsa hnot
    let s := State.toBoundedState φ hφC hφstar hidem
    let π := s.rep.{u, 0}
    have hπ : ∀ ρ ∈ c.relations orac, π ρ = 0 := fun ρ hρ' =>
      State.rep_eq_zero φ hφC hφstar hidem hρ'
    have hcls := hcl (s.GNS →L[ℂ] s.GNS) _ (c.isQHom_qHomOf π hπ)
    have eg : π (gen g) = c.qHomOf π (c.decodeElt g.1) ⟨g.2, hg.2⟩ := by
      simp only [qHomOf, hg.1.encodeElt_decodeElt]
    have eg' : π (gen g') = c.qHomOf π (c.decodeElt g'.1) ⟨g'.2, hg'.2⟩ := by
      simp only [qHomOf, hg'.1.encodeElt_decodeElt]
    have hC : π C = 0 := by
      rw [show C = gen g * gen g' - gen g' * gen g from val_commPoly g g', map_sub, map_mul,
        map_mul, eg, eg', (hcls _ _ _ _).eq, sub_self]
    have hφCC : φ (star C * C) = 0 := by
      have e := s.inner_cyclicVector.{u, 0} (star C * C)
      rw [map_mul, hC, mul_zero, zero_apply, inner_zero_right] at e
      exact e.symm
    have hval : φ (f - (ε : ℂ) • 1) = ((1 / (2 * h) : ℝ) : ℂ) := by
      simp only [f, ε, map_sub, map_smul, hφ1, hφCC, smul_eq_mul, mul_one, sub_zero]
      push_cast
      field_simp
      ring
    rw [hval] at hφf
    have : (1 / (2 * h) : ℝ) ≤ 0 := by exact_mod_cast hφf
    have : (0 : ℝ) < 1 / (2 * h) := by positivity
    linarith
  have hεS : ε ∈ ratSubfield := by
    have := ratCast_mem_ratSubfield ((1 : ℚ) / (2 * h))
    push_cast at this
    exact this
  have hcoef : CoeffIn ratSubfield (f - (ε : ℂ) • 1) := by
    have e : f - (ε : ℂ) • 1 = ((((1 / h : ℝ) - ε : ℝ)) : ℂ) • (Poly.one : Poly Gen).val -
        (Poly.mul (Poly.star (commPoly g g')) (commPoly g g')).val := by
      rw [Poly.val_one, Poly.val_mul, Poly.val_star]
      simp only [f]
      push_cast
      module
    rw [e]
    refine (CoeffIn.smul (CoeffIn.val _) (ratSubfield.sub_mem ?_ hεS)).sub (CoeffIn.val _)
    have := ratCast_mem_ratSubfield ((1 : ℚ) / h)
    push_cast at this
    exact this
  have hf : f ∈ quadraticModule ratSubfield (c.relations orac) false := by
    have := quadraticModule.add_mem_ratSubfield hidem hρ hmem hcoef hεS (by positivity)
    rwa [sub_add_cancel] at this
  obtain ⟨D, T, hD, hT, hDT⟩ := c.exists_terms hf
  refine ⟨(D, T.map fun t => (t.1 * h, t.2)), hD, fun t ht => ?_, ?_⟩
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    exact hT t' ht'
  · show (Poly.rep D (boundPoly h g g')).val =
      Poly.val ((T.map fun t => (t.1 * h, t.2)).flatMap fun t => Poly.rep t.1 (c.termPoly t.2))
    rw [Poly.val_rep, val_boundPoly, val_flatMap_rep, List.map_map]
    have e1 : (1 : FreeStarAlgebra Gen) - (h : ℂ) • (star C * C) = (h : ℂ) • f := by
      simp only [f]
      rw [smul_sub, smul_smul]
      push_cast
      rw [mul_one_div_cancel (by exact_mod_cast hh'.ne'), one_smul]
    rw [e1, smul_smul, mul_comm, ← smul_smul, hDT, List.smul_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply]
    push_cast
    rw [smul_smul, mul_comm]

theorem hasGadget_of_size_eq_zero (Q : Model.{u}) (hQ : Q PointAlg.{u}) (orac : Bool)
    (hc : c.size = 0) : HasGadget Q orac c.toStruct := by
  have : DecidableEq c.toStruct.Dom := inferInstanceAs (DecidableEq (Fin c.size))
  exact hasGadget_of_classical Q hQ fun _ _ _ _ _ _ a => absurd (Fin.isLt a) (by omega)

theorem hasGadget_iff_certificates (orac : Bool) (hn : 0 < c.size) :
    HasGadget cstarModel.{u} orac c.toStruct ↔ ∀ h, 1 ≤ h → ∀ g g', c.IsGenCode g →
      c.IsGenCode g' → ∃ cert, c.IsCertificate orac false h g g' cert := by
  constructor
  · intro hG h hh g g' hg hg'
    exact c.exists_certificate hn orac (fun 𝒜 _ p hp =>
      classical_of_hasGadget hG (Fin c.size × Fin c.size) 𝒜 p hp) hh hg hg'
  · intro H
    have : DecidableEq c.toStruct.Dom := inferInstanceAs (DecidableEq (Fin c.size))
    refine hasGadget_of_classical cstarModel.{u} pointAlg_mem.2.2.2 fun 𝒜 _ _ p hp => ?_
    intro x a y b
    let ψ := c.liftQHom (p := p) hp
    set z := ψ (commPoly (c.encodeElt x, Fin.val a) (c.encodeElt y, Fin.val b)).val
    have key : ∀ h : ℕ, 1 ≤ h → ‖z‖ ^ 2 ≤ 1 / h := fun h hh => by
      obtain ⟨cert, hc⟩ := H h hh (c.encodeElt x, Fin.val a) (c.encodeElt y, Fin.val b)
        ⟨c.isEltCode_encodeElt x, Fin.isLt a⟩
        ⟨c.isEltCode_encodeElt y, Fin.isLt b⟩
      exact c.norm_sq_le_of_isCertificate hc hh ψ (c.liftQHom_relations hp)
    have h0 : z = 0 := by
      by_contra hne
      have hpos : 0 < ‖z‖ ^ 2 := by positivity
      obtain ⟨h, hh⟩ := exists_nat_gt (1 / ‖z‖ ^ 2)
      have h1 : 1 ≤ h := by
        have : (0 : ℝ) < h := lt_of_le_of_lt (by positivity) hh
        exact_mod_cast this
      have := key h h1
      rw [div_lt_iff₀ hpos] at hh
      have hh2 : (0 : ℝ) < h := by exact_mod_cast h1
      rw [le_div_iff₀ hh2] at this
      linarith
    have e1 : c.liftQHom hp (gen (c.encodeElt x, Fin.val a)) = p x a :=
      (c.liftQHom_gen hp _).trans (c.genValue_encodeElt p x a)
    have e2 : c.liftQHom hp (gen (c.encodeElt y, Fin.val b)) = p y b :=
      (c.liftQHom_gen hp _).trans (c.genValue_encodeElt p y b)
    simp only [z, ψ, val_commPoly, map_sub, map_mul] at h0
    rw [e1, e2] at h0
    exact sub_eq_zero.mp h0

end Statements.StructCode

end B0127
