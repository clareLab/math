module

public import B0143.Certificate.SelfOrthogonal
public import B0143.BravermanHe.Facts
public import B0143.BravermanHe.Girth
public import B0073.BravermanHe.Field
public import B0073.BravermanHe.Facts
public import Mathlib.Data.List.GetD

@[expose] public section

namespace B0143.BravermanHe

open B0073 B0073.BravermanHe

open Finset

theorem sum_add_sum_mul_eq_zero {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (c : ι → ι → R) (x y : ι → R)
    (hc : ∀ r' r'', (if r' = r'' then 1 else 0) + ∑ r, c r r' * c r r'' = 0) :
    ∑ r, x r * y r + ∑ r, (∑ r', c r r' * x r') * (∑ r'', c r r'' * y r'') = 0 := by
  have h1 : ∑ r, x r * y r = ∑ r', ∑ r'', (if r' = r'' then 1 else 0) * (x r' * y r'') := by
    refine Finset.sum_congr rfl fun r' _ => ?_
    simp [ite_mul]
  have h2 : ∑ r, (∑ r', c r r' * x r') * (∑ r'', c r r'' * y r'') =
      ∑ r', ∑ r'', (∑ r, c r r' * c r r'') * (x r' * y r'') := by
    calc ∑ r, (∑ r', c r r' * x r') * (∑ r'', c r r'' * y r'')
        = ∑ r, ∑ r', ∑ r'', c r r' * x r' * (c r r'' * y r'') := by
          simp only [Finset.sum_mul_sum]
      _ = ∑ r', ∑ r, ∑ r'', c r r' * x r' * (c r r'' * y r'') := Finset.sum_comm
      _ = ∑ r', ∑ r'', ∑ r, c r r' * x r' * (c r r'' * y r'') :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r', ∑ r'', (∑ r, c r r' * c r r'') * (x r' * y r'') := by
          refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun r'' _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun r' _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun r'' _ => ?_
  rw [← add_mul, hc, zero_mul]

theorem galoisElement_sum9_five (f : ℕ → ℕ) :
    galoisElement (sum9 (List.range 5) f) = ∑ r : Fin 5, galoisElement (f r) := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] from rfl,
    ← Finset.sum_range (fun r => galoisElement (f r))]
  simp only [sum9, List.foldr_cons, List.foldr_nil, galoisElement_add9, galoisElement_zero,
    Finset.sum_range_succ, Finset.sum_range_zero]
  ring

theorem relation (v : Fin 182) (r : Fin 5) (p : ℕ) (hp : p < 166) :
    galoisElement (witnessDigit (localEdge v (5 + r)) p) =
      ∑ r' : Fin 5, galoisElement (lambdaEntry v r r') *
        galoisElement (witnessDigit (localEdge v r') p) := by
  have hc := relationCheck_all v v.isLt
  simp only [relationCheck, List.all_eq_true, List.mem_range, beq_iff_eq] at hc
  rw [hc r r.isLt p hp, galoisElement_sum9_five]
  simp only [galoisElement_mul9]

theorem orthogonality (v : Fin 182) (r' r'' : Fin 5) :
    (if r' = r'' then (1 : GaloisField 3 2) else 0) +
      ∑ r : Fin 5, galoisElement (lambdaEntry v r r') * galoisElement (lambdaEntry v r r'') =
      0 := by
  have hc := all_range_apply orthogonalityCheck_range v.isLt
  simp only [orthogonalityCheck, List.all_eq_true, List.mem_range, beq_iff_eq] at hc
  have h := congrArg galoisElement (hc r' r'.isLt r'' r''.isLt)
  rw [galoisElement_add9, galoisElement_sum9_five, galoisElement_zero] at h
  simp only [galoisElement_mul9] at h
  refine Eq.trans ?_ h
  congr 1
  by_cases hr : r' = r''
  · subst hr
    simp [galoisElement_one]
  · have hr' : (r' : ℕ) ≠ r'' := fun h => hr (Fin.ext h)
    simp [hr, hr', galoisElement_zero]

theorem unit_digit {p p' : ℕ} (hp : p < 166) (hp' : p' < 166) :
    witnessDigit (sessionIncidences.getD p 0) p' = if p = p' then 1 else 0 := by
  have hc := all_range_apply unitCheck_range hp
  simp only [unitCheck, List.all_eq_true, List.mem_range, beq_iff_eq] at hc
  exact hc p' hp'

def arcOfNat (q : ℕ) : certificateNetwork.E ⊕ certificateNetwork.S :=
  arcOf ⟨q % 910, Nat.mod_lt _ (by norm_num)⟩

theorem certificateArc_arcOfNat {q : ℕ} (hq : q < 910) : (certificateArc (arcOfNat q)).val = q := by
  rw [arcOfNat, certificateArc_arcOf]
  exact Nat.mod_eq_of_lt hq

theorem certificateIncidence_eq_table (a : certificateNetwork.E ⊕ certificateNetwork.S) :
    certificateIncidence a = incidenceTable.getD (certificateArc a).val (0, 0) := by
  rw [certificateIncidence, incidences_eq]

instance (v : Fin 182) (a : certificateNetwork.E ⊕ certificateNetwork.S) :
    Decidable (certificateNetwork.IsIncident v a) :=
  Network.instDecidableIsIncident certificateNetwork v a

theorem isIncident_iff (v : Fin 182) (a : certificateNetwork.E ⊕ certificateNetwork.S) :
    certificateNetwork.IsIncident v a ↔ (certificateArc a).val ∈ localEdgeTable.getD v.val [] := by
  obtain ⟨h1, h2⟩ := augmentedEnds_certificate_val a
  have e : certificateNetwork.IsIncident v a ↔
      (certificateIncidence a).1 = v.val ∨ (certificateIncidence a).2 = v.val := by
    unfold Network.IsIncident
    constructor
    · rintro (h | h)
      · exact Or.inl (h1.symm.trans (congrArg Fin.val h))
      · exact Or.inr (h2.symm.trans (congrArg Fin.val h))
    · rintro (h | h)
      · exact Or.inl (Fin.ext (h1.trans h))
      · exact Or.inr (Fin.ext (h2.trans h))
  rw [e, certificateIncidence_eq_table]
  constructor
  · intro h
    have hc := all_range_apply incidenceCheck_range (certificateArc a).isLt
    simp only [incidenceCheck, Bool.and_eq_true, List.contains_iff_mem] at hc
    rcases h with h | h
    · rw [h] at hc
      exact hc.1
    · rw [h] at hc
      exact hc.2
  · intro h
    have hc := all_range_apply localEdgeCheck_range v.isLt
    simp only [localEdgeCheck, Bool.and_eq_true, List.all_eq_true] at hc
    have h' := (hc.2 _ h).2
    simpa using h'

theorem localEdge_spec (v : Fin 182) :
    (localEdgeTable.getD v.val []).length = 10 ∧ (localEdgeTable.getD v.val []).Nodup ∧
      ∀ q ∈ localEdgeTable.getD v.val [], q < 910 := by
  have hc := all_range_apply localEdgeCheck_range v.isLt
  simp only [localEdgeCheck, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hc
  exact ⟨hc.1.1, hc.1.2, fun q hq => (hc.2 q hq).1⟩

theorem localEdge_eq_getElem (v : Fin 182) {r : ℕ} (hr : r < 10) :
    localEdge v r =
      (localEdgeTable.getD v.val [])[r]'(by rw [(localEdge_spec v).1]; exact hr) := by
  rw [localEdge, List.getD_eq_getElem]

theorem localEdge_mem (v : Fin 182) {r : ℕ} (hr : r < 10) :
    localEdge v r ∈ localEdgeTable.getD v.val [] := by
  rw [localEdge_eq_getElem v hr]
  exact List.getElem_mem _

theorem localEdge_lt (v : Fin 182) {r : ℕ} (hr : r < 10) : localEdge v r < 910 :=
  (localEdge_spec v).2.2 _ (localEdge_mem v hr)

def localArc (v : Fin 182) (r : ℕ) : certificateNetwork.E ⊕ certificateNetwork.S :=
  arcOfNat (localEdge v r)

theorem isIncident_localArc (v : Fin 182) {r : ℕ} (hr : r < 10) :
    certificateNetwork.IsIncident v (localArc v r) := by
  rw [isIncident_iff, localArc, certificateArc_arcOfNat (localEdge_lt v hr)]
  exact localEdge_mem v hr

theorem localArc_injective (v : Fin 182) :
    Function.Injective fun r : Fin 10 => localArc v r.val := by
  intro r r' h
  have h1 := congrArg (fun a => (certificateArc a).val) h
  simp only [localArc, certificateArc_arcOfNat (localEdge_lt v r.isLt),
    certificateArc_arcOfNat (localEdge_lt v r'.isLt)] at h1
  rw [localEdge_eq_getElem v r.isLt, localEdge_eq_getElem v r'.isLt] at h1
  exact Fin.ext ((List.Nodup.getElem_inj_iff (localEdge_spec v).2.1).1 h1)

theorem exists_localArc (v : Fin 182) {a : certificateNetwork.E ⊕ certificateNetwork.S}
    (h : certificateNetwork.IsIncident v a) : ∃ r : Fin 10, localArc v r.val = a := by
  rw [isIncident_iff] at h
  obtain ⟨i, hi, hia⟩ := List.mem_iff_getElem.1 h
  have hi' : i < 10 := by have := (localEdge_spec v).1; omega
  refine ⟨⟨i, hi'⟩, ?_⟩
  rw [← arcOf_certificateArc a, localArc, arcOfNat]
  congr 1
  ext
  show localEdge v i % 910 = (certificateArc a).val
  rw [localEdge_eq_getElem v hi', hia, Nat.mod_eq_of_lt (certificateArc a).isLt]

theorem sum_incident {M : Type*} [AddCommMonoid M] (v : Fin 182)
    (f : certificateNetwork.E ⊕ certificateNetwork.S → M) :
    ∑ a, (if certificateNetwork.IsIncident v a then f a else 0) =
      ∑ r : Fin 10, f (localArc v r.val) := by
  rw [← Finset.sum_filter]
  have hset : univ.filter (certificateNetwork.IsIncident v) =
      univ.image fun r : Fin 10 => localArc v r.val := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · exact exists_localArc v
    · rintro ⟨r, rfl⟩
      exact isIncident_localArc v r.isLt
  rw [hset, Finset.sum_image (by intro r _ r' _ h; exact localArc_injective v h)]

noncomputable def coordinate (a : certificateNetwork.E ⊕ certificateNetwork.S) :
    (certificateNetwork.E ⊕ certificateNetwork.S → GaloisField 3 2) →ₗ[GaloisField 3 2]
      GaloisField 3 2 :=
  LinearMap.proj a

noncomputable def localCode (v : Fin 182) :
    Submodule (GaloisField 3 2) (certificateNetwork.E ⊕ certificateNetwork.S → GaloisField 3 2) :=
  (⨅ a : {a // ¬ certificateNetwork.IsIncident v a}, LinearMap.ker (coordinate a.1)) ⊓
    ⨅ r : Fin 5, LinearMap.ker (coordinate (localArc v (5 + r)) -
      ∑ r' : Fin 5, galoisElement (lambdaEntry v r r') • coordinate (localArc v r'))

theorem mem_localCode (v : Fin 182)
    (u : certificateNetwork.E ⊕ certificateNetwork.S → GaloisField 3 2) :
    u ∈ localCode v ↔ (∀ a, ¬ certificateNetwork.IsIncident v a → u a = 0) ∧
      ∀ r : Fin 5, u (localArc v (5 + r)) =
        ∑ r' : Fin 5, galoisElement (lambdaEntry v r r') * u (localArc v r') := by
  simp only [localCode, coordinate, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul, sub_eq_zero, Subtype.forall]

theorem localCode_orthogonal (v : Fin 182)
    (u : certificateNetwork.E ⊕ certificateNetwork.S → GaloisField 3 2)
    (hu : u ∈ localCode v) (u' : certificateNetwork.E ⊕ certificateNetwork.S → GaloisField 3 2)
    (hu' : u' ∈ localCode v) : ∑ a, u a * u' a = 0 := by
  rw [mem_localCode] at hu hu'
  have hsupp : ∑ a, u a * u' a =
      ∑ a, (if certificateNetwork.IsIncident v a then u a * u' a else 0) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : certificateNetwork.IsIncident v a
    · rw [ite_eq_left ha]
    · rw [ite_eq_right ha, hu.1 a ha, zero_mul]
  rw [hsupp, sum_incident v (fun a => u a * u' a),
    ← Finset.sum_range (fun r => u (localArc v r) * u' (localArc v r)),
    show (10 : ℕ) = 5 + 5 from rfl, Finset.sum_range_add, Finset.sum_range, Finset.sum_range]
  simp only [hu.2, hu'.2]
  exact sum_add_sum_mul_eq_zero (fun r r' : Fin 5 => galoisElement (lambdaEntry v r r'))
    (fun r : Fin 5 => u (localArc v r)) (fun r : Fin 5 => u' (localArc v r)) (orthogonality v)

def sessionIndex (i : certificateNetwork.S) : ℕ :=
  sessionIncidences.idxOf i.val.val

theorem sessionIndex_lt (i : certificateNetwork.S) : sessionIndex i < 166 := by
  rw [← length_sessionIncidences]
  exact List.idxOf_lt_length_of_mem i.2

theorem getD_sessionIndex (i : certificateNetwork.S) :
    sessionIncidences.getD (sessionIndex i) 0 = i.val.val := by
  have h := sessionIndex_lt i
  rw [← length_sessionIncidences] at h
  rw [List.getD_eq_getElem (hn := h)]
  exact List.getElem_idxOf h

noncomputable def witnessVector (i : certificateNetwork.S)
    (a : certificateNetwork.E ⊕ certificateNetwork.S) :
    GaloisField 3 2 :=
  galoisElement (witnessDigit (certificateArc a).val (sessionIndex i))

theorem witnessVector_session (i i' : certificateNetwork.S) :
    witnessVector i (.inr i') = if i' = i then 1 else 0 := by
  have e : (certificateArc (.inr i')).val = sessionIncidences.getD (sessionIndex i') 0 :=
    (getD_sessionIndex i').symm
  rw [witnessVector, e, unit_digit (sessionIndex_lt i') (sessionIndex_lt i)]
  by_cases h : i' = i
  · subst h
    simp [galoisElement_one]
  · have h' : sessionIndex i' ≠ sessionIndex i := by
      intro hs
      apply h
      have := congrArg (fun p => sessionIncidences.getD p 0) hs
      simp only [getD_sessionIndex] at this
      exact Subtype.ext (Fin.ext this)
    simp [h, h', galoisElement_zero]

theorem witnessVector_localArc (i : certificateNetwork.S) (v : Fin 182) {r : ℕ} (hr : r < 10) :
    witnessVector i (localArc v r) =
      galoisElement (witnessDigit (localEdge v r) (sessionIndex i)) := by
  rw [witnessVector, localArc, certificateArc_arcOfNat (localEdge_lt v hr)]

theorem witnessVector_mem (i : certificateNetwork.S) (v : Fin 182) :
    (fun a => if certificateNetwork.IsIncident v a then witnessVector i a else 0) ∈
      localCode v := by
  rw [mem_localCode]
  refine ⟨fun a ha => ite_eq_right ha, fun r => ?_⟩
  have hB : 5 + (r : ℕ) < 10 := by have := r.isLt; omega
  simp only [ite_eq_left (isIncident_localArc v hB),
    witnessVector_localArc i v hB]
  rw [relation v r _ (sessionIndex_lt i)]
  refine Finset.sum_congr rfl fun r' _ => ?_
  have hA : (r' : ℕ) < 10 := by have := r'.isLt; omega
  rw [ite_eq_left (isIncident_localArc v hA), witnessVector_localArc i v hA]

theorem certificate_side (a : certificateNetwork.E ⊕ certificateNetwork.S) :
    decide ((certificateNetwork.augmentedEnds a).1.val < 91) = true ∧
      decide ((certificateNetwork.augmentedEnds a).2.val < 91) = false := by
  obtain ⟨h1, h2⟩ := augmentedEnds_certificate_val a
  have hm := mem_incidences.1 (certificateIncidence_mem a)
  rw [h1, h2]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
  exact ⟨hm.1, hm.2.1⟩

theorem certificate_certifiesRate : certificateNetwork.CertifiesRate (GaloisField 3 2) 1 1 :=
  Network.certifiesRate_of_selfOrthogonal (fun _ => Nat.one_pos)
    (fun v : Fin 182 => decide (v.val < 91)) certificate_side localCode localCode_orthogonal
    witnessVector witnessVector_session witnessVector_mem

end B0143.BravermanHe
