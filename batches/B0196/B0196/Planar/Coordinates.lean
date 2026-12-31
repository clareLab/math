module

public import B0196.Planar.Paths
public import B0196.Pictures.Labels
public import B0196.Wreath.Lift

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram Statements

namespace Planar

noncomputable section

variable {G : Letter → Type*} [∀ s, Group (G s)]

variable (G) in
def yLabel : (s : Letter) → G .y →* G s
  | .x => 1
  | .y => MonoidHom.id _
  | .z => 1

def labelling (n : ℕ) (F : ℕ → G .y) : ∀ i : Fin (word n).length, G ((word n).get i) :=
  fun i => yLabel G _ (F i)

def yColour (s : Letter) (a : G .y) : ∀ t, G t := coordinate ⟨s, yLabel G s a⟩

theorem yColour_x (a : G .y) : yColour .x a = 1 := coordinate_one _

theorem yColour_z (a : G .y) : yColour .z a = 1 := coordinate_one _

theorem yColour_y_one : yColour (G := G) .y 1 = 1 := coordinate_one _

theorem coordinate_yLabel_congr {s t : Letter} (h : s = t) (a : G .y) :
    coordinate ⟨s, yLabel G s a⟩ = coordinate ⟨t, yLabel G t a⟩ := by
  subst h
  rfl

theorem colourOf_labelling (n : ℕ) (F : ℕ → G .y) {i : ℕ} (hi : i < n + 2) :
    colourOf (labelling n F) i = yColour (wordLetter n i) (F i) := by
  have h : i < (word n).length := by rw [length_word]; exact hi
  unfold colourOf
  rw [dite_eq_left h]
  exact coordinate_yLabel_congr (get_word n ⟨i, h⟩) (F i)

theorem wordLetter_zero (n : ℕ) : wordLetter n 0 = .x := rfl

theorem wordLetter_of_le {n i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n) : wordLetter n i = .y := by
  simp [wordLetter, show i ≠ 0 by omega, h2]

theorem wordLetter_of_lt {n i : ℕ} (h : n < i) : wordLetter n i = .z := by
  simp [wordLetter, show i ≠ 0 by omega, show ¬ i ≤ n by omega]

theorem bounds_of_wordLetter {n i : ℕ} (h : wordLetter n i = .y) : 1 ≤ i ∧ i ≤ n := by
  unfold wordLetter at h
  split_ifs at h with h1 h2
  exact ⟨by omega, h2⟩

theorem colourOf_labelling_eq {n m i j : ℕ} (F F' : ℕ → G .y) (hi : i < n + 2) (hj : j < m + 2)
    (hw : wordLetter n i = wordLetter m j) (hF : wordLetter n i = .y → F i = F' j) :
    colourOf (labelling n F) i = colourOf (labelling m F') j := by
  rw [colourOf_labelling n F hi, colourOf_labelling m F' hj, ← hw]
  cases h : wordLetter n i with
  | x => rw [yColour_x, yColour_x]
  | y => rw [hF h]
  | z => rw [yColour_z, yColour_z]

theorem colourOf_labelling_one {n i : ℕ} (F : ℕ → G .y) (hi : i < n + 2)
    (hF : wordLetter n i = .y → F i = 1) : colourOf (labelling n F) i = 1 := by
  rw [colourOf_labelling n F hi]
  cases h : wordLetter n i with
  | x => exact yColour_x _
  | y => rw [hF h]; exact yColour_y_one
  | z => exact yColour_z _

theorem labelling_mul (n : ℕ) (F F' : ℕ → G .y) :
    labelling n (F * F') = labelling n F * labelling n F' :=
  funext fun _ => map_mul _ _ _

theorem labelling_one (n : ℕ) : labelling (G := G) n 1 = 1 :=
  funext fun _ => map_one _

variable (G) in
def labelLoop (n : ℕ) : (ℕ → G .y) →* DiagramGroup wreathLetterPresentation G (word 0) where
  toFun F := loop (straight G wreathLetterPresentation (word n) (labelling n F))
  map_one' := by
    show loop (straight G wreathLetterPresentation (word n) (labelling n 1)) = 1
    rw [labelling_one]
    exact loop_identity n
  map_mul' F F' := by
    show loop (straight G wreathLetterPresentation (word n) (labelling n (F * F'))) =
      loop (straight G wreathLetterPresentation (word n) (labelling n F)) *
        loop (straight G wreathLetterPresentation (word n) (labelling n F'))
    rw [labelling_mul, ← loop_comp]
    exact loop_equivalent (isComposite_straight _ _ _ _ _).equivalent.symm

theorem labelLoop_apply (n : ℕ) (F : ℕ → G .y) :
    labelLoop G n F = loop (straight G wreathLetterPresentation (word n) (labelling n F)) := rfl

def shiftLabel (F : ℕ → G .y) : ℕ → G .y := fun j => if j ≤ 1 then 1 else F (j - 1)

def truncLabel (n : ℕ) (F : ℕ → G .y) : ℕ → G .y := fun j => if j ≤ n then F j else 1

theorem labelLoop_shiftLabel (n : ℕ) (F : ℕ → G .y) :
    labelLoop G (n + 1) (shiftLabel F) = labelLoop G n F := by
  have key := straight_comp_recast_elementary (P := wreathLetterPresentation) (G := G) []
    (List.replicate n .y ++ [.z]) (.left, true) (leftStep_source n) (leftStep_target n)
    (labelling n F) (labelling (n + 1) (shiftLabel F))
  have h : loop ((straight G wreathLetterPresentation (word n) (labelling n F)).comp
      (leftStep G n)) = loop ((leftStep G n).comp
        (straight G wreathLetterPresentation (word (n + 1)) (labelling (n + 1) (shiftLabel F)))) :=
    loop_equivalent (key
      (fun i hi => absurd hi (Nat.not_lt_zero _))
      (fun i hi => by
        obtain rfl : i = 0 := by change i < 1 at hi; omega
        exact colourOf_labelling_one F (by simp) (fun h => absurd h (by simp [wordLetter])))
      (fun i hi => by
        change i < 2 at hi
        rw [List.length_nil, Nat.zero_add]
        refine colourOf_labelling_one _ (by omega) (fun h => ?_)
        have := bounds_of_wordLetter h
        simp [shiftLabel, show i ≤ 1 by omega])
      (fun i hi => by
        simp only [List.length_append, List.length_replicate, List.length_singleton] at hi
        change colourOf _ (1 + i) = colourOf _ (2 + i)
        refine colourOf_labelling_eq F _ (by omega) (by omega) ?_ (fun _ => ?_)
        · unfold wordLetter
          split_ifs <;> first | rfl | omega
        · simp [shiftLabel, show ¬ (2 + i ≤ 1) by omega, show 2 + i - 1 = 1 + i by omega]))
  rw [loop_comp, loop_comp, loop_leftStep, mul_one, one_mul] at h
  exact h.symm

theorem length_rightStep_prefix (n : ℕ) :
    (Letter.x :: List.replicate n .y).length = n + 1 := by
  simp

theorem labelLoop_mul_rightStep (n : ℕ) (F : ℕ → G .y) :
    labelLoop G n F * loop (rightStep G n) =
      loop (rightStep G n) * labelLoop G (n + 1) (truncLabel n F) := by
  have key := straight_comp_recast_elementary (P := wreathLetterPresentation) (G := G)
    (.x :: List.replicate n .y) [] (.right, true) (rightStep_source n) (rightStep_target n)
    (labelling n F) (labelling (n + 1) (truncLabel n F))
  have h : loop ((straight G wreathLetterPresentation (word n) (labelling n F)).comp
      (rightStep G n)) = loop ((rightStep G n).comp
        (straight G wreathLetterPresentation (word (n + 1))
          (labelling (n + 1) (truncLabel n F)))) :=
    loop_equivalent (key
      (fun i hi => by
        rw [length_rightStep_prefix] at hi
        refine colourOf_labelling_eq F _ (by omega) (by omega) ?_ (fun _ => ?_)
        · unfold wordLetter
          split_ifs <;> first | rfl | omega
        · simp [truncLabel, show i ≤ n by omega])
      (fun i hi => by
        obtain rfl : i = 0 := by change i < 1 at hi; omega
        rw [length_rightStep_prefix]
        exact colourOf_labelling_one F (by omega)
          (fun h => absurd (bounds_of_wordLetter h).2 (by omega)))
      (fun i hi => by
        change i < 2 at hi
        rw [length_rightStep_prefix]
        refine colourOf_labelling_one _ (by omega) (fun h => ?_)
        have := bounds_of_wordLetter h
        simp [truncLabel, show ¬ (n + 1 + i ≤ n) by omega])
      (fun i hi => absurd hi (Nat.not_lt_zero _)))
  rw [loop_comp, loop_comp] at h
  exact h

variable (G) in
def shiftLoop : DiagramGroup wreathLetterPresentation G (word 0) := loop (rightStepInv G 0)

theorem loop_rightStep_eq (n : ℕ) : loop (rightStep G n) = (shiftLoop G)⁻¹ := by
  rw [loop_rightStep, shiftLoop, loop_rightStepInv, inv_inv]

theorem conj_labelLoop (n : ℕ) (F : ℕ → G .y) :
    shiftLoop G * labelLoop G n F * (shiftLoop G)⁻¹ = labelLoop G (n + 1) (truncLabel n F) := by
  have h := labelLoop_mul_rightStep (G := G) n F
  rw [loop_rightStep_eq] at h
  rw [mul_assoc, h, mul_inv_cancel_left]

variable (G) in
def coordinateHom (k : ℕ) : G .y →* DiagramGroup wreathLetterPresentation G (word 0) :=
  (labelLoop G (k + 1)).comp (MonoidHom.mulSingle (fun _ : ℕ => G .y) 1)

theorem coordinateHom_apply (k : ℕ) (a : G .y) :
    coordinateHom G k a = labelLoop G (k + 1) (Pi.mulSingle 1 a) := rfl

theorem shiftLabel_mulSingle {i : ℕ} (hi : 1 ≤ i) (a : G .y) :
    shiftLabel (Pi.mulSingle i a) = Pi.mulSingle (i + 1) a := by
  funext j
  unfold shiftLabel
  split_ifs with h
  · rw [Pi.mulSingle_eq_of_ne (show j ≠ i + 1 by omega)]
  · by_cases hj : j = i + 1
    · subst hj
      simp
    · rw [Pi.mulSingle_eq_of_ne (show j - 1 ≠ i by omega), Pi.mulSingle_eq_of_ne hj]

theorem truncLabel_mulSingle {n i : ℕ} (hi : i ≤ n) (a : G .y) :
    truncLabel n (Pi.mulSingle i a) = Pi.mulSingle i a := by
  funext j
  unfold truncLabel
  split_ifs with h
  · rfl
  · rw [Pi.mulSingle_eq_of_ne (show j ≠ i by omega)]

theorem labelLoop_mulSingle_add (d j : ℕ) (a : G .y) :
    labelLoop G (d + 1 + j) (Pi.mulSingle (j + 1) a) = labelLoop G (d + 1) (Pi.mulSingle 1 a) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← ih, ← labelLoop_shiftLabel (d + 1 + j) (Pi.mulSingle (j + 1) a),
      shiftLabel_mulSingle (i := j + 1) (by omega)]
    rfl

theorem labelLoop_mulSingle {n i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n) (a : G .y) :
    labelLoop G n (Pi.mulSingle i a) = coordinateHom G (n - i) a := by
  obtain ⟨d, j, rfl, rfl⟩ : ∃ d j, n = d + 1 + j ∧ i = j + 1 := ⟨n - i, i - 1, by omega, by omega⟩
  rw [labelLoop_mulSingle_add, coordinateHom_apply, show d + 1 + j - (j + 1) = d by omega]

theorem conj_coordinateHom (k : ℕ) (a : G .y) :
    shiftLoop G * coordinateHom G k a * (shiftLoop G)⁻¹ = coordinateHom G (k + 1) a := by
  rw [coordinateHom_apply, conj_labelLoop, truncLabel_mulSingle (n := k + 1) (i := 1) (by omega)]
  rfl

theorem pow_conj_coordinateHom (m : ℕ) (a : G .y) :
    shiftLoop G ^ m * coordinateHom G 0 a * (shiftLoop G ^ m)⁻¹ = coordinateHom G m a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← conj_coordinateHom, ← ih]
    group

theorem commute_labelLoop (n : ℕ) {F F' : ℕ → G .y} (h : Commute F F') :
    Commute (labelLoop G n F) (labelLoop G n F') :=
  h.map _

theorem commute_coordinateHom {k : ℕ} (hk : 1 ≤ k) (a b : G .y) :
    Commute (coordinateHom G 0 a) (coordinateHom G k b) := by
  have h : coordinateHom G 0 a = labelLoop G (k + 1) (Pi.mulSingle (k + 1) a) := by
    rw [coordinateHom_apply, ← labelLoop_mulSingle_add 0 k a, show 0 + 1 + k = k + 1 by omega]
  rw [h, coordinateHom_apply]
  exact commute_labelLoop _ (Pi.mulSingle_commute (by omega) _ _)

theorem commute_conj_coordinateHom (a b : G .y) (m : ℤ) (hm : m ≠ 0) :
    Commute (coordinateHom G 0 a)
      (shiftLoop G ^ m * coordinateHom G 0 b * (shiftLoop G ^ m)⁻¹) := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [zpow_natCast, pow_conj_coordinateHom]
    exact commute_coordinateHom (by omega) a b
  · rw [← Commute.conj_iff (shiftLoop G ^ k)]
    have e : shiftLoop G ^ k * (shiftLoop G ^ (-(k : ℤ)) * coordinateHom G 0 b *
        (shiftLoop G ^ (-(k : ℤ)))⁻¹) * (shiftLoop G ^ k)⁻¹ = coordinateHom G 0 b := by
      rw [zpow_neg, zpow_natCast]
      group
    rw [e, pow_conj_coordinateHom]
    exact (commute_coordinateHom (by omega) b a).symm

variable (G) in
def wreathHom : restrictedWreath (G .y) →* DiagramGroup wreathLetterPresentation G (word 0) :=
  restrictedWreath.lift (φ := coordinateHom G 0) (τ := shiftLoop G) commute_conj_coordinateHom

theorem wreathHom_single_one (a : G .y) : wreathHom G (restrictedWreath.single 1 a) =
    coordinateHom G 0 a :=
  restrictedWreath.lift_single_one _ a

theorem wreathHom_shift : wreathHom G restrictedWreath.shift = shiftLoop G :=
  restrictedWreath.lift_shift _

theorem wreathHom_single (k : ℕ) (a : G .y) :
    wreathHom G (restrictedWreath.single (Multiplicative.ofAdd (k : ℤ)) a) =
      coordinateHom G k a := by
  rw [wreathHom, restrictedWreath.lift_single, restrictedWreath.conjugates_apply, toAdd_ofAdd,
    zpow_natCast, pow_conj_coordinateHom]

end

end Planar

end B0196
