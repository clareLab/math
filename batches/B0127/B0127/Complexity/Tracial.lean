module

public import B0127.Complexity.PiTwo
public import B0127.Gadget.Faithful
public import B0127.Positivity.Trace

@[expose] public section

namespace B0127

open B0060 B0060.Statements FreeStarAlgebra
open scoped ComplexOrder InnerProductSpace

universe u

theorem trace_commutator_eq_zero {𝒜 : Type*} [CStarAlgebra 𝒜] {τ : 𝒜 →ₗ[ℂ] ℂ}
    (hτ : IsTracialState τ) (x y : 𝒜) : τ (x * y - y * x) = 0 := by
  rw [map_sub, hτ.2.2, sub_self]

theorem trace_commutator_term_eq_zero {𝒜 : Type*} [CStarAlgebra 𝒜] {τ : 𝒜 →ₗ[ℂ] ℂ}
    (hτ : IsTracialState τ) (u : ℕ) (x y : 𝒜) :
    τ (Complex.I ^ u • (x * y - y * x) + star (Complex.I ^ u • (x * y - y * x))) = 0 := by
  rw [map_add, map_smul, trace_commutator_eq_zero hτ, star_smul, star_sub, star_mul, star_mul,
    map_smul, trace_commutator_eq_zero hτ]
  simp

namespace Statements.StructCode

variable (c : StructCode)

theorem trace_le_of_isCertificate {orac : Bool} {h : ℕ} {g g' : Gen} {cert : Certificate}
    (hc : c.IsCertificate orac true h g g' cert) (hh : 1 ≤ h) {𝒜 : Type*} [CStarAlgebra 𝒜]
    {τ : 𝒜 →ₗ[ℂ] ℂ} (hτ : IsTracialState τ) (ψ : FreeStarAlgebra Gen →⋆ₐ[ℂ] 𝒜)
    (hψ : ∀ ρ ∈ c.relations orac, ψ ρ = 0) :
    (τ (star (ψ (commPoly g g').val) * ψ (commPoly g g').val)).re ≤ 1 / h := by
  obtain ⟨hN, hT, heq⟩ := hc
  set C := ψ (commPoly g g').val
  have hnonneg : ∀ t ∈ cert.2, 0 ≤ τ (ψ ((t.1 : ℂ) • (c.termPoly t.2).val)) := fun t ht => by
    have h0 : 0 ≤ τ (ψ (c.termPoly t.2).val) := by
      rcases c.isGenerator_termPoly (hT t ht) with ⟨b, hb⟩ | ⟨u, s, s', ρ, hρ, hx⟩ |
          ⟨-, u, s, s', hx⟩
      · rw [hb, map_mul, map_star]
        exact hτ.2.1 _
      · rw [hx, map_add, map_star, map_smul, map_mul, map_mul, hψ ρ hρ]
        simp
      · rw [hx, map_add, map_star, map_smul, map_sub, map_mul, map_mul,
          trace_commutator_term_eq_zero hτ]
    rw [map_smul, map_smul, smul_eq_mul]
    exact mul_nonneg (by exact_mod_cast Nat.zero_le _) h0
  have hsum : 0 ≤ τ (ψ (Poly.rep cert.1 (boundPoly h g g')).val) := by
    rw [heq, val_flatMap_rep, map_list_sum, map_list_sum, List.map_map, List.map_map]
    refine List.sum_nonneg fun z hz => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
    exact hnonneg t ht
  rw [Poly.val_rep, val_boundPoly] at hsum
  simp only [map_smul, map_sub, map_one, map_mul, map_star] at hsum
  rw [hτ.1, smul_eq_mul, smul_eq_mul] at hsum
  have hre := (Complex.le_def.mp hsum).1
  simp only [Complex.zero_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, Complex.mul_im, zero_mul,
    sub_zero, zero_sub] at hre
  have hN' : (1 : ℝ) ≤ cert.1 := by exact_mod_cast hN
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  rw [le_div_iff₀ (by linarith)]
  nlinarith

theorem exists_certificate_faithful (hn : 0 < c.size) (orac : Bool)
    (hcl : ∀ (𝒜 : Type u) [CStarAlgebra 𝒜], faithfulTraceModel 𝒜 →
      ∀ p : c.power.Dom → Fin c.size → 𝒜,
      IsQHom orac c.power c.toStruct p → IsClassical p)
    {h : ℕ} (hh : 1 ≤ h) {g g' : Gen} (hg : c.IsGenCode g) (hg' : c.IsGenCode g') :
    ∃ cert, c.IsCertificate orac true h g g' cert := by
  have hidem := c.gen_mul_gen_sub_mem orac
  have hρ := c.relations_poly orac
  have hA : ArchimedeanCone (quadraticModule ⊤ (c.relations orac) true) :=
    quadraticModule.archimedean hidem (c.liftQHom (c.isQHom_coordQHom hn orac))
      (c.liftQHom_relations _)
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  set C := (commPoly g g').val
  set f : FreeStarAlgebra Gen := ((1 / h : ℝ) : ℂ) • 1 - star C * C
  set ε : ℝ := 1 / (2 * h)
  have hmem : f - (ε : ℂ) • 1 ∈ quadraticModule ⊤ (c.relations orac) true := by
    by_contra hnot
    have hsa : IsSelfAdjoint (f - (ε : ℂ) • 1) := by
      have h1 : IsSelfAdjoint (((1 / h : ℝ) : ℂ) • (1 : FreeStarAlgebra Gen)) :=
        (show IsSelfAdjoint ((1 / h : ℝ) : ℂ) from Complex.conj_ofReal _).smul (IsSelfAdjoint.one _)
      have h2 : IsSelfAdjoint ((ε : ℂ) • (1 : FreeStarAlgebra Gen)) :=
        (show IsSelfAdjoint (ε : ℂ) from Complex.conj_ofReal _).smul (IsSelfAdjoint.one _)
      exact (h1.sub (IsSelfAdjoint.star_mul_self C)).sub h2
    obtain ⟨φ, hφ1, hφC, hφf, hφstar⟩ := hA.exists_state hsa hnot
    let π := State.traceRep.{u} φ hφC hφstar hidem
    have hπ : ∀ ρ ∈ c.relations orac, π ρ = 0 := fun ρ hρ' =>
      Subtype.ext (State.rep_eq_zero φ hφC hφstar hidem hρ')
    have hcls := hcl _ (State.faithfulTraceModel_traceAlg φ hφC hφstar hidem hφ1) _
      (c.isQHom_qHomOf π hπ)
    have eg : π (gen g) = c.qHomOf π (c.decodeElt g.1) ⟨g.2, hg.2⟩ := by
      simp only [qHomOf, hg.1.encodeElt_decodeElt]
    have eg' : π (gen g') = c.qHomOf π (c.decodeElt g'.1) ⟨g'.2, hg'.2⟩ := by
      simp only [qHomOf, hg'.1.encodeElt_decodeElt]
    have hC : π C = 0 := by
      rw [show C = gen g * gen g' - gen g' * gen g from val_commPoly g g', map_sub, map_mul,
        map_mul, eg, eg', (hcls _ _ _ _).eq, sub_self]
    have hφCC : φ (star C * C) = 0 := by
      rw [← State.vectorTrace_traceRep.{u} φ hφC hφstar hidem, map_mul, hC, mul_zero, map_zero]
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
  have hf : f ∈ quadraticModule ratSubfield (c.relations orac) true := by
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


theorem hasGadget_iff_certificates_faithful (orac : Bool) (hn : 0 < c.size) :
    HasGadget faithfulTraceModel.{u} orac c.toStruct ↔ ∀ h, 1 ≤ h → ∀ g g', c.IsGenCode g →
      c.IsGenCode g' → ∃ cert, c.IsCertificate orac true h g g' cert := by
  constructor
  · intro hG h hh g g' hg hg'
    exact c.exists_certificate_faithful hn orac (fun 𝒜 _ h𝒜 p hp =>
      classical_of_hasGadget_faithful hG (Fin c.size × Fin c.size) 𝒜 h𝒜 p hp) hh hg hg'
  · intro H
    have : DecidableEq c.toStruct.Dom := inferInstanceAs (DecidableEq (Fin c.size))
    refine hasGadget_of_classical faithfulTraceModel.{u} pointAlg_mem.2.1
      fun 𝒜 _ h𝒜 p hp => ?_
    obtain ⟨-, τ, hτ, hτf⟩ := h𝒜
    intro x a y b
    let ψ := c.liftQHom (p := p) hp
    set z := ψ (commPoly (c.encodeElt x, Fin.val a) (c.encodeElt y, Fin.val b)).val
    have key : ∀ h : ℕ, 1 ≤ h → (τ (star z * z)).re ≤ 1 / h := fun h hh => by
      obtain ⟨cert, hc⟩ := H h hh (c.encodeElt x, Fin.val a) (c.encodeElt y, Fin.val b)
        ⟨c.isEltCode_encodeElt x, Fin.isLt a⟩ ⟨c.isEltCode_encodeElt y, Fin.isLt b⟩
      exact c.trace_le_of_isCertificate hc hh hτ ψ (c.liftQHom_relations hp)
    have hpos := Complex.le_def.mp (hτ.2.1 z)
    have hre : (τ (star z * z)).re = 0 := by
      refine le_antisymm ?_ (by simpa using hpos.1)
      by_contra hne
      push Not at hne
      obtain ⟨h, hh⟩ := exists_nat_gt (1 / (τ (star z * z)).re)
      have h1 : 1 ≤ h := by
        have : (0 : ℝ) < h := lt_of_le_of_lt (by positivity) hh
        exact_mod_cast this
      have := key h h1
      rw [div_lt_iff₀ hne] at hh
      have hh2 : (0 : ℝ) < h := by exact_mod_cast h1
      rw [le_div_iff₀ hh2] at this
      linarith
    have h0 : τ (star z * z) = 0 := Complex.ext hre (by simpa using hpos.2.symm)
    have hz : z = 0 := hτf z h0
    have e1 : c.liftQHom hp (gen (c.encodeElt x, Fin.val a)) = p x a :=
      (c.liftQHom_gen hp _).trans (c.genValue_encodeElt p x a)
    have e2 : c.liftQHom hp (gen (c.encodeElt y, Fin.val b)) = p y b :=
      (c.liftQHom_gen hp _).trans (c.genValue_encodeElt p y b)
    simp only [z, ψ, val_commPoly, map_sub, map_mul] at hz
    rw [e1, e2] at hz
    exact sub_eq_zero.mp hz

end Statements.StructCode

theorem isPiTwo_faithfulTraceModel (orac : Bool) :
    Statements.IsPiTwo (Statements.HasGadgetCode faithfulTraceModel.{u} orac) := by
  refine ⟨Statements.StructCode.piTwoTest orac true,
    (Statements.StructCode.primrec_piTwoTest orac true).to_comp, fun c => ?_⟩
  by_cases hc : c.size = 0
  · exact ⟨fun _ n => ⟨0, (Statements.StructCode.piTwoTest_iff orac true c n 0).mpr
      (Or.inl hc)⟩, fun _ => c.hasGadget_of_size_eq_zero faithfulTraceModel.{u}
        pointAlg_mem.2.1 orac hc⟩
  · exact (c.hasGadget_iff_certificates_faithful orac (Nat.pos_of_ne_zero hc)).trans
      (Statements.StructCode.forall_exists_piTwoTest_iff orac true c hc).symm

end B0127
