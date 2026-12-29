module

public import B0184.Cost.Product

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {Ω α β γ α' β' γ' : Type} [Fintype Ω]

theorem entropy_congr_support {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {f g : Ω → α}
    (h : ∀ ω, 0 < μ ω → f ω = g ω) : entropy μ f = entropy μ g :=
  entropy_congr hμ fun ω ω' h1 h2 => by rw [h ω h1, h ω' h2]

theorem condMutualInfo_congr_support {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {f f' : Ω → α}
    {g g' : Ω → β} {h h' : Ω → γ} (hf : ∀ ω, 0 < μ ω → f ω = f' ω)
    (hg : ∀ ω, 0 < μ ω → g ω = g' ω) (hh : ∀ ω, 0 < μ ω → h ω = h' ω) :
    condMutualInfo μ f g h = condMutualInfo μ f' g' h' := by
  simp only [condMutualInfo]
  rw [entropy_congr_support hμ (f := fun ω => (f ω, h ω)) (g := fun ω => (f' ω, h' ω))
      fun ω hω => by rw [hf ω hω, hh ω hω],
    entropy_congr_support hμ (f := fun ω => (g ω, h ω)) (g := fun ω => (g' ω, h' ω))
      fun ω hω => by rw [hg ω hω, hh ω hω],
    entropy_congr_support hμ (f := h) (g := h') hh,
    entropy_congr_support hμ (f := fun ω => (f ω, g ω, h ω)) (g := fun ω => (f' ω, g' ω, h' ω))
      fun ω hω => by rw [hf ω hω, hg ω hω, hh ω hω]]

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

theorem Extension.law_source (r : Extension P) (φ : A × B → γ) (c : γ) :
    law r.μ (fun i => φ (r.X i, r.Y i)) c = law P φ c := by
  rw [law_comp_fintype r.μ (fun i => (r.X i, r.Y i)) φ c, r.marginal, law_def]

theorem Extension.entropy_source (r : Extension P) (hP : IsLaw P) (φ : A × B → γ) :
    entropy r.μ (fun i => φ (r.X i, r.Y i)) = entropy P φ :=
  entropy_eq_of_law_eq r.isLaw.1 hP.1 _ _ (r.law_source φ)

theorem Extension.mutualInfo_source (r : Extension P) (hP : IsLaw P) :
    mutualInfo r.μ r.X r.Y = M P := by
  simp only [mutualInfo, M]
  rw [r.entropy_source hP Prod.fst, r.entropy_source hP Prod.snd,
    r.entropy_source hP (fun z => (z.1, z.2))]

def coupleWeight (r s : Extension P) (ω : r.Ω × s.Ω) : ℝ :=
  if (r.X ω.1, r.Y ω.1) = (s.X ω.2, s.Y ω.2) then
    r.μ ω.1 * s.μ ω.2 / P (r.X ω.1, r.Y ω.1) else 0

section Couple

variable (r s : Extension P)

omit [Fintype A] [Fintype B] in
theorem law_couple (F : r.Ω → α) (G : s.Ω → β) (f : α) (g : β) (z : A × B) :
    law (coupleWeight r s) (fun ω => (F ω.1, G ω.2, (r.X ω.1, r.Y ω.1))) (f, g, z) =
      law r.μ (fun i => (F i, (r.X i, r.Y i))) (f, z) *
        law s.μ (fun j => (G j, (s.X j, s.Y j))) (g, z) / P z := by
  simp only [law_def, sum_filter, Fintype.sum_prod_type, coupleWeight]
  rw [sum_mul_sum, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun j _ => ?_
  generalize (r.X i, r.Y i) = zr
  generalize (s.X j, s.Y j) = zs
  split_ifs <;> simp_all

omit [Fintype A] [Fintype B] in
theorem law_couple_fst_pair (F : r.Ω → α) (f : α) (z : A × B) :
    law (coupleWeight r s) (fun ω => (F ω.1, (r.X ω.1, r.Y ω.1))) (f, z) =
      law r.μ (fun i => (F i, (r.X i, r.Y i))) (f, z) := by
  have h := law_couple r s F (fun _ => ()) f () z
  have e1 : law (coupleWeight r s) (fun ω => (F ω.1, (r.X ω.1, r.Y ω.1))) (f, z) =
      law (coupleWeight r s) (fun ω => (F ω.1, (), (r.X ω.1, r.Y ω.1))) (f, (), z) := by
    rw [law_def, law_def]
    refine sum_congr ?_ fun _ _ => rfl
    ext ω
    simp
  have e2 : law s.μ (fun j => ((), (s.X j, s.Y j))) ((), z) = P z := by
    rw [← congrFun s.marginal z, law_def, law_def]
    refine sum_congr ?_ fun _ _ => rfl
    ext ω
    simp
  rw [e1, h, e2]
  have hPz : 0 ≤ P z := by
    rw [← congrFun s.marginal z]
    exact law_nonneg s.isLaw.1 _ _
  rcases hPz.eq_or_lt with hz | hz
  · have : law r.μ (fun i => (F i, (r.X i, r.Y i))) (f, z) = 0 := by
      refine le_antisymm ?_ (law_nonneg r.isLaw.1 _ _)
      calc law r.μ (fun i => (F i, (r.X i, r.Y i))) (f, z)
          ≤ law r.μ (fun i => (r.X i, r.Y i)) z :=
            law_le_law r.isLaw.1 fun ω h => (Prod.mk.inj h).2
        _ = 0 := by rw [r.marginal, ← hz]
    rw [this]
    simp
  · rw [mul_div_assoc, div_self hz.ne', mul_one]

omit [Fintype A] [Fintype B] in
theorem law_couple_snd_pair (G : s.Ω → β) (g : β) (z : A × B) :
    law (coupleWeight r s) (fun ω => (G ω.2, (r.X ω.1, r.Y ω.1))) (g, z) =
      law s.μ (fun j => (G j, (s.X j, s.Y j))) (g, z) := by
  have h := law_couple r s (fun _ => ()) G () g z
  have e1 : law (coupleWeight r s) (fun ω => (G ω.2, (r.X ω.1, r.Y ω.1))) (g, z) =
      law (coupleWeight r s) (fun ω => ((), G ω.2, (r.X ω.1, r.Y ω.1))) ((), g, z) := by
    rw [law_def, law_def]
    refine sum_congr ?_ fun _ _ => rfl
    ext ω
    simp
  have e2 : law r.μ (fun i => ((), (r.X i, r.Y i))) ((), z) = P z := by
    rw [← congrFun r.marginal z, law_def, law_def]
    refine sum_congr ?_ fun _ _ => rfl
    ext ω
    simp
  rw [e1, h, e2]
  have hPz : 0 ≤ P z := by
    rw [← congrFun r.marginal z]
    exact law_nonneg r.isLaw.1 _ _
  rcases hPz.eq_or_lt with hz | hz
  · have : law s.μ (fun j => (G j, (s.X j, s.Y j))) (g, z) = 0 := by
      refine le_antisymm ?_ (law_nonneg s.isLaw.1 _ _)
      calc law s.μ (fun j => (G j, (s.X j, s.Y j))) (g, z)
          ≤ law s.μ (fun j => (s.X j, s.Y j)) z :=
            law_le_law s.isLaw.1 fun ω h => (Prod.mk.inj h).2
        _ = 0 := by rw [s.marginal, ← hz]
    rw [this]
    simp
  · have hne := hz.ne'
    field_simp

theorem law_couple_fst (F : r.Ω → α) (f : α) :
    law (coupleWeight r s) (fun ω => F ω.1) f = law r.μ F f := by
  rw [law_eq_sum_pair (coupleWeight r s) (fun ω => F ω.1) (fun ω => (r.X ω.1, r.Y ω.1)) f,
    law_eq_sum_pair r.μ F (fun i => (r.X i, r.Y i)) f]
  exact sum_congr rfl fun z _ => law_couple_fst_pair r s F f z

theorem law_couple_snd (G : s.Ω → β) (g : β) :
    law (coupleWeight r s) (fun ω => G ω.2) g = law s.μ G g := by
  rw [law_eq_sum_pair (coupleWeight r s) (fun ω => G ω.2) (fun ω => (r.X ω.1, r.Y ω.1)) g,
    law_eq_sum_pair s.μ G (fun j => (s.X j, s.Y j)) g]
  exact sum_congr rfl fun z _ => law_couple_snd_pair r s G g z

omit [Fintype A] [Fintype B] in
theorem coupleWeight_nonneg (ω : r.Ω × s.Ω) : 0 ≤ coupleWeight r s ω := by
  unfold coupleWeight
  split_ifs
  · refine div_nonneg (mul_nonneg (r.isLaw.1 _) (s.isLaw.1 _)) ?_
    rw [← congrFun r.marginal _]
    exact law_nonneg r.isLaw.1 _ _
  · exact le_refl 0

theorem isLaw_coupleWeight : IsLaw (coupleWeight r s) := by
  refine ⟨coupleWeight_nonneg r s, ?_⟩
  have h := law_couple_fst r s (fun _ => ()) ()
  simp only [law_def] at h
  simpa [r.isLaw.2] using h

omit [Fintype A] [Fintype B] in
theorem coupleWeight_support {ω : r.Ω × s.Ω} (h : 0 < coupleWeight r s ω) :
    (r.X ω.1, r.Y ω.1) = (s.X ω.2, s.Y ω.2) := by
  unfold coupleWeight at h
  split_ifs at h with h'
  · exact h'
  · exact absurd h (lt_irrefl 0)

theorem entropy_couple_fst (F : r.Ω → α) :
    entropy (coupleWeight r s) (fun ω => F ω.1) = entropy r.μ F :=
  entropy_eq_of_law_eq (coupleWeight_nonneg r s) r.isLaw.1 _ _ (law_couple_fst r s F)

theorem entropy_couple_snd (G : s.Ω → β) :
    entropy (coupleWeight r s) (fun ω => G ω.2) = entropy s.μ G :=
  entropy_eq_of_law_eq (coupleWeight_nonneg r s) s.isLaw.1 _ _ (law_couple_snd r s G)

theorem condMutualInfo_couple_fst (f : r.Ω → α) (g : r.Ω → β) (h : r.Ω → γ) :
    condMutualInfo (coupleWeight r s) (fun ω => f ω.1) (fun ω => g ω.1) (fun ω => h ω.1) =
      condMutualInfo r.μ f g h := by
  simp only [condMutualInfo]
  rw [entropy_couple_fst r s (fun i => (f i, h i)), entropy_couple_fst r s (fun i => (g i, h i)),
    entropy_couple_fst r s h, entropy_couple_fst r s (fun i => (f i, g i, h i))]

theorem condMutualInfo_couple_snd (f : s.Ω → α) (g : s.Ω → β) (h : s.Ω → γ) :
    condMutualInfo (coupleWeight r s) (fun ω => f ω.2) (fun ω => g ω.2) (fun ω => h ω.2) =
      condMutualInfo s.μ f g h := by
  simp only [condMutualInfo]
  rw [entropy_couple_snd r s (fun i => (f i, h i)), entropy_couple_snd r s (fun i => (g i, h i)),
    entropy_couple_snd r s h, entropy_couple_snd r s (fun i => (f i, g i, h i))]

theorem mutualInfo_couple_fst (f : r.Ω → α) (g : r.Ω → β) :
    mutualInfo (coupleWeight r s) (fun ω => f ω.1) (fun ω => g ω.1) = mutualInfo r.μ f g := by
  simp only [mutualInfo]
  rw [entropy_couple_fst r s f, entropy_couple_fst r s g,
    entropy_couple_fst r s (fun i => (f i, g i))]

theorem mutualInfo_couple_snd (f : s.Ω → α) (g : s.Ω → β) :
    mutualInfo (coupleWeight r s) (fun ω => f ω.2) (fun ω => g ω.2) = mutualInfo s.μ f g := by
  simp only [mutualInfo]
  rw [entropy_couple_snd r s f, entropy_couple_snd r s g,
    entropy_couple_snd r s (fun i => (f i, g i))]

theorem condMutualInfo_couple_markov (F : r.Ω → α) (G : s.Ω → β) :
    condMutualInfo (coupleWeight r s) (fun ω => F ω.1) (fun ω => G ω.2)
      (fun ω => (r.X ω.1, r.Y ω.1)) = 0 := by
  rw [condMutualInfo_eq (coupleWeight_nonneg r s)]
  refine sum_eq_zero fun ω _ => ?_
  rcases (coupleWeight_nonneg r s ω).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
  · have hz := coupleWeight_support r s h0
    have hzr : law (coupleWeight r s) (fun ω => (r.X ω.1, r.Y ω.1)) (r.X ω.1, r.Y ω.1) =
        P (r.X ω.1, r.Y ω.1) := by
      rw [law_couple_fst r s (fun i => (r.X i, r.Y i)), r.marginal]
    have hp1 := law_pos (coupleWeight_nonneg r s) (fun ω => (F ω.1, (r.X ω.1, r.Y ω.1))) h0
    have hp2 := law_pos (coupleWeight_nonneg r s) (fun ω => (G ω.2, (r.X ω.1, r.Y ω.1))) h0
    have hp3 := law_pos (coupleWeight_nonneg r s) (fun ω => (r.X ω.1, r.Y ω.1)) h0
    rw [law_couple_fst_pair r s F] at hp1
    rw [law_couple_snd_pair r s G] at hp2
    rw [hzr] at hp3
    rw [law_couple r s F G, law_couple_fst_pair r s F, law_couple_snd_pair r s G, hzr]
    have key : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → x * y / z * z / (x * y) = 1 :=
      fun x y z hx hy hz => by rw [div_mul_cancel₀ _ hz.ne', div_self (mul_pos hx hy).ne']
    rw [key _ _ _ hp1 hp2 hp3, Real.log_one, mul_zero]

end Couple

theorem costE_add_costT_ge (hP : IsLaw P) (r s : Extension P) :
    M P ≤ r.costE + s.costT := by
  let ν := coupleWeight r s
  have hν : IsLaw ν := isLaw_coupleWeight r s
  let X' : r.Ω × s.Ω → A := fun ω => r.X ω.1
  let Y' : r.Ω × s.Ω → B := fun ω => r.Y ω.1
  let W' : r.Ω × s.Ω → ℕ := fun ω => r.C ω.1
  let C' : r.Ω × s.Ω → ℕ := fun ω => s.C ω.2
  let D' : r.Ω × s.Ω → ℕ := fun ω => s.D ω.2
  have eE : r.costE = costEOf ν X' Y' W' := by
    rw [Extension.costE_eq]
    simp only [costEOf]
    rw [condMutualInfo_couple_fst r s, condMutualInfo_couple_fst r s,
      condMutualInfo_couple_fst r s]
  have eT : s.costT = costTOf ν X' Y' C' D' := by
    have hsupp : ∀ ω, 0 < ν ω → X' ω = s.X ω.2 ∧ Y' ω = s.Y ω.2 := fun ω h => by
      have := coupleWeight_support r s h
      simp only [Prod.mk.injEq] at this
      exact this
    rw [Extension.costT_eq]
    simp only [costTOf]
    rw [condMutualInfo_congr_support hν.1 (fun ω h => (hsupp ω h).1) (fun ω h => (hsupp ω h).2)
        (fun _ _ => rfl) (h := C'),
      condMutualInfo_congr_support hν.1 (fun ω h => (hsupp ω h).1) (fun ω h => (hsupp ω h).2)
        (fun _ _ => rfl) (h := D'),
      condMutualInfo_couple_snd r s, condMutualInfo_couple_snd r s, mutualInfo_couple_snd r s]
  have eM : M P = mutualInfo ν X' Y' := by
    rw [mutualInfo_couple_fst r s, r.mutualInfo_source hP]
  let v : Fin 5 → r.Ω × s.Ω → ℕ := ![W', fun ω => code (X' ω), fun ω => code (Y' ω), C', D']
  have d0 : Determines v {0} W' := determines_eq fun _ => rfl
  have d1 : Determines v {1} X' := determines_code fun _ => rfl
  have d2 : Determines v {2} Y' := determines_code fun _ => rfl
  have d3 : Determines v {3} C' := determines_eq fun _ => rfl
  have d4 : Determines v {4} D' := determines_eq fun _ => rfl
  have d12 : Determines v {1, 2} (fun ω => (X' ω, Y' ω)) :=
    determines_congr (determines_pair d1 d2) (by decide)
  have d34 : Determines v {3, 4} (fun ω => (C' ω, D' ω)) :=
    determines_congr (determines_pair d3 d4) (by decide)
  have d03 : Determines v {0, 3} (fun ω => (W' ω, C' ω)) :=
    determines_congr (determines_pair d0 d3) (by decide)
  have d04 : Determines v {0, 4} (fun ω => (W' ω, D' ω)) :=
    determines_congr (determines_pair d0 d4) (by decide)
  simp only [costEOf] at eE
  simp only [costTOf] at eT
  rw [cmi_sets hν.1 d1 d2 d0 {0, 1} {0, 2} {0, 1, 2},
    cmi_sets hν.1 d0 d1 d2 {0, 2} {1, 2} {0, 1, 2},
    cmi_sets hν.1 d0 d2 d1 {0, 1} {1, 2} {0, 1, 2}] at eE
  rw [cmi_sets hν.1 d1 d2 d3 {1, 3} {2, 3} {1, 2, 3},
    cmi_sets hν.1 d1 d2 d4 {1, 4} {2, 4} {1, 2, 4},
    mi_sets hν.1 d3 d4 {3, 4}] at eT
  rw [mi_sets hν.1 d1 d2 {1, 2}] at eM
  have m1 := condMutualInfo_couple_markov r s r.C (fun j => (s.C j, s.D j))
  have m2 := condMutualInfo_couple_markov r s r.C s.C
  have m3 := condMutualInfo_couple_markov r s r.C s.D
  rw [cmi_sets hν.1 d0 d34 d12 {0, 1, 2} {1, 2, 3, 4} {0, 1, 2, 3, 4}] at m1
  rw [cmi_sets hν.1 d0 d3 d12 {0, 1, 2} {1, 2, 3} {0, 1, 2, 3}] at m2
  rw [cmi_sets hν.1 d0 d4 d12 {0, 1, 2} {1, 2, 4} {0, 1, 2, 4}] at m3
  have n1 := cmi_sets_nonneg hν v {1} {2} {0, 3} {0, 1, 3} {0, 2, 3} {0, 1, 2, 3}
  have n2 := cmi_sets_nonneg hν v {1} {2} {0, 4} {0, 1, 4} {0, 2, 4} {0, 1, 2, 4}
  have n3 := cmi_sets_nonneg hν v {3} {4} {0} {0, 3} {0, 4} {0, 3, 4}
  have n4 := cmi_sets_nonneg hν v {0} {1, 2} {3, 4} {0, 3, 4} {1, 2, 3, 4} {0, 1, 2, 3, 4}
  have n5 := cmi_sets_nonneg hν v {0} {3} {1} {0, 1} {1, 3} {0, 1, 3}
  have n6 := cmi_sets_nonneg hν v {0} {3} {2} {0, 2} {2, 3} {0, 2, 3}
  have n7 := cmi_sets_nonneg hν v {0} {4} {1} {0, 1} {1, 4} {0, 1, 4}
  have n8 := cmi_sets_nonneg hν v {0} {4} {2} {0, 2} {2, 4} {0, 2, 4}
  linarith

theorem M_le_E_add_T (hP : IsLaw P) : M P ≤ E P + T P := by
  have := nonempty_extension hP
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨r, hr⟩ := exists_costE_lt (P := P) (half_pos hε)
  obtain ⟨s, hs⟩ := exists_costT_lt (P := P) (half_pos hε)
  have := costE_add_costT_ge hP r s
  linarith

end B0184
