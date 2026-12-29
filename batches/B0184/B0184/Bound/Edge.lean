module

public import B0184.Bound.Overlap

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A : Type} [Fintype A] {P : Table A A} (r : Extension P)

def edgeRatio (e : A × A) (c d : ℕ) : ℝ :=
  min (vertexRef r e.1 c d) (vertexRef r e.2 c d) / cellRef r e c d

def edgeOverlap (e : A × A) : ℝ :=
  ∑ c ∈ supportImage r.μ r.C, ∑ d ∈ supportImage r.μ r.D,
    min (vertexRef r e.1 c d) (vertexRef r e.2 c d)

omit [Fintype A] in
theorem condLaw_cell (e : A × A) (ω : r.Ω) :
    condLaw r.μ (fun i => (r.X i, r.Y i) = e) ω =
      if (r.X ω, r.Y ω) = e then r.μ ω / P e else 0 := by
  unfold condLaw
  rw [show prob r.μ (fun i => (r.X i, r.Y i) = e) = P e from congrFun r.marginal e]
  by_cases h : (r.X ω, r.Y ω) = e <;> simp [h]

omit [Fintype A] in
theorem law_cell_sum (e : A × A) :
    P e = ∑ ω, if (r.X ω, r.Y ω) = e then r.μ ω else 0 := by
  rw [← congrFun r.marginal e, law_def, sum_filter]
  exact sum_congr rfl fun ω _ => by by_cases h : (r.X ω, r.Y ω) = e <;> simp [h]

omit [Fintype A] in
theorem isLaw_condLaw_cell (e : A × A) (he : 0 < P e) :
    IsLaw (condLaw r.μ (fun i => (r.X i, r.Y i) = e)) := by
  refine ⟨fun ω => ?_, ?_⟩
  · rw [condLaw_cell r e]
    split_ifs
    · exact div_nonneg (r.isLaw.1 ω) he.le
    · exact le_refl 0
  · simp only [condLaw_cell r e]
    have h := law_cell_sum r e
    have : ∑ ω, (if (r.X ω, r.Y ω) = e then r.μ ω / P e else 0) =
        (∑ ω, if (r.X ω, r.Y ω) = e then r.μ ω else 0) / P e := by
      rw [sum_div]
      exact sum_congr rfl fun ω _ => by split_ifs <;> simp
    rw [this, ← h, div_self he.ne']

omit [Fintype A] in
theorem law_condLaw_cell (e : A × A) (R : r.Ω → ℕ) (c : ℕ) :
    law (condLaw r.μ (fun i => (r.X i, r.Y i) = e)) R c = recMass r R e c / P e := by
  rw [law_def, recMass, law_def, sum_filter, sum_filter, sum_div]
  refine sum_congr rfl fun ω _ => ?_
  rw [condLaw_cell r e]
  by_cases h1 : (r.X ω, r.Y ω) = e <;> by_cases h2 : R ω = c <;> simp [h1, h2]

omit [Fintype A] in
theorem sum_cell_eq (e : A × A) (he : 0 < P e) (g : r.Ω → ℝ) :
    ∑ ω, (if (r.X ω, r.Y ω) = e then r.μ ω * g ω else 0) =
      P e * ∑ ω, condLaw r.μ (fun i => (r.X i, r.Y i) = e) ω * g ω := by
  rw [mul_sum]
  refine sum_congr rfl fun ω _ => ?_
  rw [condLaw_cell r e]
  split_ifs
  · field_simp
  · ring


theorem edgeRatio_eq {e : A × A} (hw : 0 < P e) {c d : ℕ} (hc : 0 < recMass r r.C e c)
    (hd : 0 < recMass r r.D e d) (hb1 : 0 < incidentMass P e.1) (hb2 : 0 < incidentMass P e.2) :
    edgeRatio r e c d = min
      (recIncident r r.C e.1 c / recMass r r.C e c * (recIncident r r.D e.1 d / recMass r r.D e d) /
        (incidentMass P e.1 / P e))
      (recIncident r r.C e.2 c / recMass r r.C e c * (recIncident r r.D e.2 d / recMass r r.D e d) /
        (incidentMass P e.2 / P e)) := by
  have hG : 0 < cellRef r e c d := by unfold cellRef; positivity
  unfold edgeRatio
  rw [← min_div_div_right hG.le]
  congr 1 <;> unfold vertexRef cellRef <;> field_simp

theorem abs_floor_le (t : ℝ) : |((⌊t⌋ : ℤ) : ℝ)| ≤ |t| + 1 := by
  have h1 := Int.floor_le t
  have h2 := Int.lt_floor_add_one t
  rw [abs_le]
  constructor <;> cases abs_cases t <;> linarith

theorem edge_bound (hP : IsLaw P) (hdiag : ∀ i, 0 < P (i, i)) [Nonempty A] {e : A × A}
    (he : e ∈ offDiagonal P) {a : ℝ}
    (ha : max (incidentMass P e.1) (incidentMass P e.2) ≤ a * P e) :
    ∑ ω, (if (r.X ω, r.Y ω) = e then r.μ ω * log (edgeRatio r e (r.C ω) (r.D ω)) else 0) ≤
      P e * (min (r.condInfoAt e) (4 + log (1 + log a)) + log (edgeOverlap r e / P e)) := by
  have hw : 0 < P e := (mem_offDiagonal.1 he).2
  have hν := isLaw_condLaw_cell r e hw
  rw [sum_cell_eq r e hw]
  refine mul_le_mul_of_nonneg_left ?_ hw.le
  set ν := condLaw r.μ (fun i => (r.X i, r.Y i) = e) with hνdef
  have hb1 : 0 < incidentMass P e.1 :=
    lt_of_lt_of_le (hdiag _) (le_add_of_nonneg_right (sum_nonneg fun _ _ => hP.1 _))
  have hb2 : 0 < incidentMass P e.2 :=
    lt_of_lt_of_le (hdiag _) (le_add_of_nonneg_right (sum_nonneg fun _ _ => hP.1 _))
  have hsupp : ∀ ω, 0 < ν ω → 0 < r.μ ω ∧ (r.X ω, r.Y ω) = e := by
    intro ω h
    rw [hνdef, condLaw_cell r e] at h
    split_ifs at h with h1
    · exact ⟨(div_pos_iff_of_pos_right hw).1 h, h1⟩
    · exact absurd h (lt_irrefl 0)
  have hmC : ∀ ω, 0 < ν ω → 0 < recMass r r.C e (r.C ω) := by
    intro ω h
    obtain ⟨h1, h2⟩ := hsupp ω h
    rw [← h2]
    exact law_pos r.isLaw.1 (fun ω => ((r.X ω, r.Y ω), r.C ω)) h1
  have hmD : ∀ ω, 0 < ν ω → 0 < recMass r r.D e (r.D ω) := by
    intro ω h
    obtain ⟨h1, h2⟩ := hsupp ω h
    rw [← h2]
    exact law_pos r.isLaw.1 (fun ω => ((r.X ω, r.Y ω), r.D ω)) h1
  have hsubC : supportImage ν r.C ⊆ supportImage r.μ r.C := by
    intro c hc
    obtain ⟨ω, hω, rfl⟩ := mem_supportImage.1 hc
    exact mem_supportImage.2 ⟨ω, (hsupp ω hω).1, rfl⟩
  have hsubD : supportImage ν r.D ⊆ supportImage r.μ r.D := by
    intro c hc
    obtain ⟨ω, hω, rfl⟩ := mem_supportImage.1 hc
    exact mem_supportImage.2 ⟨ω, (hsupp ω hω).1, rfl⟩
  have hcpos : ∀ c ∈ supportImage ν r.C, 0 < recMass r r.C e c := by
    intro c hc
    obtain ⟨ω, hω, rfl⟩ := mem_supportImage.1 hc
    exact hmC ω hω
  have hdpos : ∀ d ∈ supportImage ν r.D, 0 < recMass r r.D e d := by
    intro d hd
    obtain ⟨ω, hω, rfl⟩ := mem_supportImage.1 hd
    exact hmD ω hω
  have hinc1C : ∀ c, recMass r r.C e c ≤ recIncident r r.C e.1 c :=
    fun c => recMass_le_incident_left r r.C he c
  have hinc2C : ∀ c, recMass r r.C e c ≤ recIncident r r.C e.2 c :=
    fun c => recMass_le_incident_right r r.C he c
  have hinc1D : ∀ d, recMass r r.D e d ≤ recIncident r r.D e.1 d :=
    fun d => recMass_le_incident_left r r.D he d
  have hinc2D : ∀ d, recMass r r.D e d ≤ recIncident r r.D e.2 d :=
    fun d => recMass_le_incident_right r r.D he d
  have hW0 : ∀ c d, 0 ≤ edgeRatio r e c d := fun c d =>
    div_nonneg (le_min (vertexRef_nonneg r hP _ c d) (vertexRef_nonneg r hP _ c d))
      (cellRef_nonneg r hP e c d)
  have hWpos : ∀ ω, 0 < ν ω → 0 < edgeRatio r e (r.C ω) (r.D ω) := by
    intro ω h
    have h1 := hmC ω h
    have h2 := hmD ω h
    have h3 := h1.trans_le (hinc1C (r.C ω))
    have h4 := h1.trans_le (hinc2C (r.C ω))
    have h5 := h2.trans_le (hinc1D (r.D ω))
    have h6 := h2.trans_le (hinc2D (r.D ω))
    rw [edgeRatio_eq r hw h1 h2 hb1 hb2]
    exact lt_min (by positivity) (by positivity)
  set S := ∑ c ∈ supportImage ν r.C, ∑ d ∈ supportImage ν r.D,
    law ν r.C c * law ν r.D d * edgeRatio r e c d with hSdef
  have hg0 : ∀ c d, 0 ≤ min (vertexRef r e.1 c d) (vertexRef r e.2 c d) / P e := fun c d =>
    div_nonneg (le_min (vertexRef_nonneg r hP _ c d) (vertexRef_nonneg r hP _ c d)) hw.le
  have hSle : S ≤ edgeOverlap r e / P e := by
    have e1 : S = ∑ c ∈ supportImage ν r.C, ∑ d ∈ supportImage ν r.D,
        min (vertexRef r e.1 c d) (vertexRef r e.2 c d) / P e := by
      refine sum_congr rfl fun c hc => sum_congr rfl fun d hd => ?_
      rw [law_condLaw_cell, law_condLaw_cell]
      have := hcpos c hc
      have := hdpos d hd
      unfold edgeRatio cellRef
      field_simp
    rw [e1, edgeOverlap, sum_div]
    calc ∑ c ∈ supportImage ν r.C, ∑ d ∈ supportImage ν r.D,
          min (vertexRef r e.1 c d) (vertexRef r e.2 c d) / P e
        ≤ ∑ c ∈ supportImage ν r.C, ∑ d ∈ supportImage r.μ r.D,
          min (vertexRef r e.1 c d) (vertexRef r e.2 c d) / P e :=
          sum_le_sum fun c _ => sum_le_sum_of_subset_of_nonneg hsubD fun d _ _ => hg0 c d
      _ ≤ ∑ c ∈ supportImage r.μ r.C, ∑ d ∈ supportImage r.μ r.D,
          min (vertexRef r e.1 c d) (vertexRef r e.2 c d) / P e :=
          sum_le_sum_of_subset_of_nonneg hsubC fun c _ _ => sum_nonneg fun d _ => hg0 c d
      _ = _ := by simp_rw [sum_div]
  have hSpos : 0 < S := by
    obtain ⟨ω, hω⟩ := exists_pos_of_isLaw hν
    have hc : r.C ω ∈ supportImage ν r.C := mem_supportImage.2 ⟨ω, hω, rfl⟩
    have hd : r.D ω ∈ supportImage ν r.D := mem_supportImage.2 ⟨ω, hω, rfl⟩
    have hnn : ∀ c d, 0 ≤ law ν r.C c * law ν r.D d * edgeRatio r e c d := fun c d =>
      mul_nonneg (mul_nonneg (law_nonneg hν.1 _ _) (law_nonneg hν.1 _ _)) (hW0 c d)
    refine sum_pos' (fun c _ => sum_nonneg fun d _ => hnn c d) ⟨r.C ω, hc, ?_⟩
    refine sum_pos' (fun d _ => hnn _ d) ⟨r.D ω, hd, ?_⟩
    have := law_pos hν.1 r.C hω
    have := law_pos hν.1 r.D hω
    have := hWpos ω hω
    positivity
  have hlogS : log S ≤ log (edgeOverlap r e / P e) := Real.log_le_log hSpos hSle
  have hA := sum_log_le_mutualInfo hν r.C r.D (edgeRatio r e) hWpos hW0
  rw [← hSdef] at hA
  have hI : mutualInfo ν r.C r.D = r.condInfoAt e := rfl
  rw [hI] at hA
  set x : ℕ → ℝ := fun c => recIncident r r.C e.1 c / recMass r r.C e c with hx
  set y : ℕ → ℝ := fun c => recIncident r r.C e.2 c / recMass r r.C e c with hy
  set u : ℕ → ℝ := fun d => recIncident r r.D e.1 d / recMass r r.D e d with hu
  set v : ℕ → ℝ := fun d => recIncident r r.D e.2 d / recMass r r.D e d with hv
  set ai := incidentMass P e.1 / P e with hai
  set aj := incidentMass P e.2 / P e with haj
  have hai0 : 0 < ai := div_pos hb1 hw
  have haj0 : 0 < aj := div_pos hb2 hw
  have haia : ai ≤ a := by
    rw [hai, div_le_iff₀ hw]
    exact (le_max_left _ _).trans ha
  have haja : aj ≤ a := by
    rw [haj, div_le_iff₀ hw]
    exact (le_max_right _ _).trans ha
  have hai1 : 1 ≤ ai := by
    rw [hai, le_div_iff₀ hw, one_mul, incidentMass_eq]
    have : P e ≤ ∑ z ∈ incidentCells P e.1, P z :=
      single_le_sum (fun z _ => hP.1 z) (by simp [incidentCells, he])
    linarith [hP.1 (e.1, e.1)]
  have haj1 : 1 ≤ aj := by
    rw [haj, le_div_iff₀ hw, one_mul, incidentMass_eq]
    have : P e ≤ ∑ z ∈ incidentCells P e.2, P z :=
      single_le_sum (fun z _ => hP.1 z) (by simp [incidentCells, he])
    linarith [hP.1 (e.2, e.2)]
  set J : ℕ → ℤ := fun c => ⌊log (x c / y c)⌋ with hJ
  set f : ℤ → ℕ → ℝ := fun t d => min (exp t * u d / ai) (v d / aj) with hf
  have hx0 : ∀ c, 0 ≤ x c := fun c => div_nonneg (recIncident_nonneg r r.C _ c)
    (recMass_nonneg r r.C e c)
  have hy0 : ∀ c, 0 ≤ y c := fun c => div_nonneg (recIncident_nonneg r r.C _ c)
    (recMass_nonneg r r.C e c)
  have hu0 : ∀ d, 0 ≤ u d := fun d => div_nonneg (recIncident_nonneg r r.D _ d)
    (recMass_nonneg r r.D e d)
  have hv0 : ∀ d, 0 ≤ v d := fun d => div_nonneg (recIncident_nonneg r r.D _ d)
    (recMass_nonneg r r.D e d)
  have hf0 : ∀ t d, 0 ≤ f t d := fun t d => le_min (by have := hu0 d; positivity)
    (by have := hv0 d; positivity)
  have hx1 : ∀ c, 0 < recMass r r.C e c → 1 ≤ x c := fun c h => by
    rw [hx]; exact (one_le_div h).2 (hinc1C c)
  have hy1 : ∀ c, 0 < recMass r r.C e c → 1 ≤ y c := fun c h => by
    rw [hy]; exact (one_le_div h).2 (hinc2C c)
  have hu1 : ∀ d, 0 < recMass r r.D e d → 1 ≤ u d := fun d h => by
    rw [hu]; exact (one_le_div h).2 (hinc1D d)
  have hv1 : ∀ d, 0 < recMass r r.D e d → 1 ≤ v d := fun d h => by
    rw [hv]; exact (one_le_div h).2 (hinc2D d)
  have hWeq : ∀ c d, 0 < recMass r r.C e c → 0 < recMass r r.D e d →
      edgeRatio r e c d = min (x c * u d / ai) (y c * v d / aj) := fun c d hc hd =>
    edgeRatio_eq r hw hc hd hb1 hb2
  have hlow : ∀ c d, y c * f (J c) d ≤ edgeRatio r e c d := by
    intro c d
    rcases (recMass_nonneg r r.C e c).eq_or_lt with hc | hc
    · have : y c = 0 := by rw [hy]; simp [← hc]
      rw [this, zero_mul]
      exact hW0 c d
    rcases (recMass_nonneg r r.D e d).eq_or_lt with hd | hd
    · have h1 : u d = 0 := by rw [hu]; simp [← hd]
      have h2 : v d = 0 := by rw [hv]; simp [← hd]
      have : f (J c) d = 0 := by rw [hf]; simp [h1, h2]
      rw [this, mul_zero]
      exact hW0 c d
    rw [hWeq c d hc hd]
    have hxp := (zero_lt_one.trans_le (hx1 c hc))
    have hyp := (zero_lt_one.trans_le (hy1 c hc))
    have hexp : exp (J c : ℝ) ≤ x c / y c := by
      calc exp (J c : ℝ) ≤ exp (log (x c / y c)) := exp_le_exp.2 (Int.floor_le _)
        _ = x c / y c := exp_log (div_pos hxp hyp)
    have hyexp : y c * exp (J c : ℝ) ≤ x c := by
      rw [le_div_iff₀ hyp] at hexp
      linarith
    rw [hf]
    simp only
    rw [mul_min_of_nonneg _ _ (hy0 c)]
    refine min_le_min ?_ (by rw [mul_div_assoc])
    have hre : y c * (exp (J c : ℝ) * u d / ai) = (y c * exp (J c : ℝ)) * u d / ai := by ring
    rw [hre]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hyexp (hu0 d)) hai0.le
  have hup : ∀ ω, 0 < ν ω → edgeRatio r e (r.C ω) (r.D ω) ≤
      exp 1 * (y (r.C ω) * f (J (r.C ω)) (r.D ω)) := by
    intro ω hω
    have hc := hmC ω hω
    have hd := hmD ω hω
    rw [hWeq _ _ hc hd]
    have hxp := (zero_lt_one.trans_le (hx1 _ hc))
    have hyp := (zero_lt_one.trans_le (hy1 _ hc))
    have hup1 : x (r.C ω) / y (r.C ω) < exp ((J (r.C ω) : ℝ) + 1) := by
      calc x (r.C ω) / y (r.C ω) = exp (log (x (r.C ω) / y (r.C ω))) :=
            (exp_log (div_pos hxp hyp)).symm
        _ < exp ((J (r.C ω) : ℝ) + 1) := exp_lt_exp.2 (Int.lt_floor_add_one _)
    rw [exp_add, div_lt_iff₀ hyp] at hup1
    rw [hf]
    simp only
    rw [mul_min_of_nonneg _ _ (hy0 _), mul_min_of_nonneg _ _ (by positivity)]
    refine min_le_min ?_ ?_
    · have hu' := hu0 (r.D ω)
      have : x (r.C ω) * u (r.D ω) ≤ exp 1 * (y (r.C ω) * (exp (J (r.C ω) : ℝ) * u (r.D ω))) := by
        nlinarith [mul_le_mul_of_nonneg_right hup1.le hu']
      calc x (r.C ω) * u (r.D ω) / ai
          ≤ exp 1 * (y (r.C ω) * (exp (J (r.C ω) : ℝ) * u (r.D ω))) / ai :=
            div_le_div_of_nonneg_right this hai0.le
        _ = _ := by ring
    · have h1 : (1 : ℝ) ≤ exp 1 := Real.one_le_exp zero_le_one
      have : 0 ≤ y (r.C ω) * v (r.D ω) / aj := by have := hv0 (r.D ω); positivity
      calc y (r.C ω) * v (r.D ω) / aj ≤ exp 1 * (y (r.C ω) * v (r.D ω) / aj) :=
            le_mul_of_one_le_left this h1
        _ = _ := by ring
  have hB := sum_log_le_classes hν r.C r.D (edgeRatio r e) y f J
    (fun ω h => zero_lt_one.trans_le (hy1 _ (hmC ω h)))
    (fun ω h t => lt_min (by have := hu1 _ (hmD ω h); positivity)
      (by have := hv1 _ (hmD ω h); positivity)) hy0 hf0 hlow hup
  rw [← hSdef] at hB
  have hent := entropy_int_le hν (fun ω => J (r.C ω))
  have hEJ : ∑ ω, ν ω * |((J (r.C ω) : ℤ) : ℝ)| ≤ 1 + log ai + log aj := by
    have hpt : ∀ ω, ν ω * |((J (r.C ω) : ℤ) : ℝ)| ≤
        ν ω * (log (x (r.C ω)) + log (y (r.C ω)) + 1) := by
      intro ω
      rcases (hν.1 ω).eq_or_lt with h0 | h0
      · rw [← h0]
        simp
      · refine mul_le_mul_of_nonneg_left ?_ h0.le
        have hc := hmC ω h0
        have hxp := (zero_lt_one.trans_le (hx1 _ hc))
        have hyp := (zero_lt_one.trans_le (hy1 _ hc))
        have hl1 := Real.log_nonneg (hx1 _ hc)
        have hl2 := Real.log_nonneg (hy1 _ hc)
        have := abs_floor_le (log (x (r.C ω) / y (r.C ω)))
        rw [Real.log_div hxp.ne' hyp.ne'] at this
        have habs : |log (x (r.C ω)) - log (y (r.C ω))| ≤ log (x (r.C ω)) + log (y (r.C ω)) := by
          rw [abs_le]
          constructor <;> linarith
        simp only [hJ]
        rw [Real.log_div hxp.ne' hyp.ne']
        linarith
    have hJx : ∑ ω, ν ω * log (x (r.C ω)) ≤ log ai := by
      refine (sum_mul_log_le_log hν _ fun ω h =>
        zero_lt_one.trans_le (hx1 _ (hmC ω h))).trans (Real.log_le_log ?_ ?_)
      · obtain ⟨ω, hω⟩ := exists_pos_of_isLaw hν
        refine lt_of_lt_of_le (mul_pos hω (zero_lt_one.trans_le (hx1 _ (hmC ω hω)))) ?_
        exact single_le_sum (f := fun ω => ν ω * x (r.C ω)) (fun ω _ =>
          mul_nonneg (hν.1 ω) (hx0 _)) (mem_univ ω)
      · rw [sum_mul_comp hν.1 r.C x]
        calc ∑ c ∈ supportImage ν r.C, law ν r.C c * x c
            = ∑ c ∈ supportImage ν r.C, recIncident r r.C e.1 c / P e := by
              refine sum_congr rfl fun c hc => ?_
              rw [law_condLaw_cell, hx]
              have := hcpos c hc
              field_simp
          _ ≤ ∑ c ∈ supportImage r.μ r.C, recIncident r r.C e.1 c / P e :=
              sum_le_sum_of_subset_of_nonneg hsubC fun c _ _ =>
                div_nonneg (recIncident_nonneg r r.C _ c) hw.le
          _ = ai := by rw [← sum_div, sum_recIncident, hai]
    have hJy : ∑ ω, ν ω * log (y (r.C ω)) ≤ log aj := by
      refine (sum_mul_log_le_log hν _ fun ω h =>
        zero_lt_one.trans_le (hy1 _ (hmC ω h))).trans (Real.log_le_log ?_ ?_)
      · obtain ⟨ω, hω⟩ := exists_pos_of_isLaw hν
        refine lt_of_lt_of_le (mul_pos hω (zero_lt_one.trans_le (hy1 _ (hmC ω hω)))) ?_
        exact single_le_sum (f := fun ω => ν ω * y (r.C ω)) (fun ω _ =>
          mul_nonneg (hν.1 ω) (hy0 _)) (mem_univ ω)
      · rw [sum_mul_comp hν.1 r.C y]
        calc ∑ c ∈ supportImage ν r.C, law ν r.C c * y c
            = ∑ c ∈ supportImage ν r.C, recIncident r r.C e.2 c / P e := by
              refine sum_congr rfl fun c hc => ?_
              rw [law_condLaw_cell, hy]
              have := hcpos c hc
              field_simp
          _ ≤ ∑ c ∈ supportImage r.μ r.C, recIncident r r.C e.2 c / P e :=
              sum_le_sum_of_subset_of_nonneg hsubC fun c _ _ =>
                div_nonneg (recIncident_nonneg r r.C _ c) hw.le
          _ = aj := by rw [← sum_div, sum_recIncident, haj]
    have := sum_le_sum fun ω (_ : ω ∈ univ) => hpt ω
    simp only [mul_add, mul_one, sum_add_distrib, hν.2] at this
    linarith
  have hla : log (1 + (1 + log ai + log aj)) ≤ log 2 + log (1 + log a) := by
    have h1 : 0 ≤ log ai := Real.log_nonneg hai1
    have h2 : 0 ≤ log aj := Real.log_nonneg haj1
    have h3 : log ai ≤ log a := Real.log_le_log hai0 haia
    have h4 : log aj ≤ log a := Real.log_le_log haj0 haja
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hlogmono : log (1 + ∑ ω, ν ω * |((J (r.C ω) : ℤ) : ℝ)|) ≤
      log (1 + (1 + log ai + log aj)) := by
    refine Real.log_le_log ?_ (by linarith)
    have : 0 ≤ ∑ ω, ν ω * |((J (r.C ω) : ℤ) : ℝ)| :=
      sum_nonneg fun ω _ => mul_nonneg (hν.1 ω) (abs_nonneg _)
    linarith
  have hl2 := Real.log_two_lt_d9
  have hBfinal : ∑ ω, ν ω * log (edgeRatio r e (r.C ω) (r.D ω)) ≤
      4 + log (1 + log a) + log S := by linarith
  have hAfinal : ∑ ω, ν ω * log (edgeRatio r e (r.C ω) (r.D ω)) ≤
      r.condInfoAt e + log S := hA
  rcases le_total (r.condInfoAt e) (4 + log (1 + log a)) with h | h
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right h]
    linarith

end B0184
