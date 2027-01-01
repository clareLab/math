module

public import B0208.Controlled.Embedding
public import B0208.Entropy.SumBound

@[expose] public section

namespace B0208

open Finset Matrix B0077
open scoped ComplexOrder

section Cut

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Finset ι} {β : ι → Type*}

omit [Fintype ι] in
theorem piEquivPiSubtypeProd_symm_apply_of_mem (a : ∀ s : {s // s ∈ S}, β s)
    (z : ∀ s : {s // s ∉ S}, β s) {s : ι} (h : s ∈ S) :
    (Equiv.piEquivPiSubtypeProd (· ∈ S) β).symm (a, z) s = a ⟨s, h⟩ := by
  rw [Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_left h]

omit [Fintype ι] in
theorem piEquivPiSubtypeProd_symm_apply_of_not_mem (a : ∀ s : {s // s ∈ S}, β s)
    (z : ∀ s : {s // s ∉ S}, β s) {s : ι} (h : s ∉ S) :
    (Equiv.piEquivPiSubtypeProd (· ∈ S) β).symm (a, z) s = z ⟨s, h⟩ := by
  rw [Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_right h]

theorem rank_matricization_mul_le_one (f g : (ι → Fin 2) → ℂ)
    (hf : ∀ w w' : ι → Fin 2, (∀ s ∈ S, w s = w' s) → f w = f w')
    (hg : ∀ w w' : ι → Fin 2, (∀ s, s ∉ S → w s = w' s) → g w = g w') :
    (matricization (D := fun _ => 2) (fun w => f w * g w) S).rank ≤ 1 := by
  have e : matricization (D := fun _ => 2) (fun w => f w * g w) S = vecMulVec
      (fun a => f ((Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Fin 2)).symm (a, fun _ => 0)))
      (fun z => g ((Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Fin 2)).symm
        (fun _ => 0, z))) := by
    ext a z
    simp only [matricization, vecMulVec_apply]
    congr 1
    · exact hf _ _ fun s hs => by
        rw [piEquivPiSubtypeProd_symm_apply_of_mem _ _ hs,
          piEquivPiSubtypeProd_symm_apply_of_mem _ _ hs]
    · exact hg _ _ fun s hs => by
        rw [piEquivPiSubtypeProd_symm_apply_of_not_mem _ _ hs,
          piEquivPiSubtypeProd_symm_apply_of_not_mem _ _ hs]
  rw [e]
  exact rank_vecMulVec_le _ _

theorem mul_conjTranspose_eq_zero_of_columns {α γ : Type*} [Fintype γ] {X Y : Matrix α γ ℂ}
    (h : ∀ z, (∀ a, X a z = 0) ∨ (∀ a, Y a z = 0)) : X * Yᴴ = 0 := by
  ext a a'
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  rcases h z with h | h
  · rw [h a, zero_mul]
  · rw [conjTranspose_apply, h a', star_zero, mul_zero]

theorem conjTranspose_mul_eq_zero_of_rows {α γ : Type*} [Fintype α] {X Y : Matrix α γ ℂ}
    (h : ∀ a, (∀ z, X a z = 0) ∨ (∀ z, Y a z = 0)) : Xᴴ * Y = 0 := by
  ext z z'
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  rcases h a with h | h
  · rw [conjTranspose_apply, h z, star_zero, zero_mul]
  · rw [h z', mul_zero]

end Cut

section Sites

variable {k N : ℕ}

theorem castAdd_ne_natAdd (i : Fin k) (j : Fin N) : Fin.castAdd N i ≠ Fin.natAdd k j := by
  intro h
  have h' := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at h'
  have := i.isLt
  omega

theorem forall_castAdd_natAdd {P : Fin (k + N) → Prop} :
    (∀ m, P m) ↔ (∀ i, P (Fin.castAdd N i)) ∧ ∀ j, P (Fin.natAdd k j) :=
  ⟨fun h => ⟨fun _ => h _, fun _ => h _⟩, fun h m => Fin.addCases h.1 h.2 m⟩

theorem not_exists_systemEmbedding_iff (s : Fin (k + N) ⊕ Fin (k + N)) :
    (¬∃ j, systemEmbedding k j = s) ↔
      ∃ i, s = Sum.inl (Fin.castAdd N i) ∨ s = Sum.inr (Fin.castAdd N i) := by
  constructor
  · intro h
    rcases s with m | m
    · induction m using Fin.addCases with
      | left i => exact ⟨i, Or.inl rfl⟩
      | right j => exact absurd ⟨Sum.inl j, rfl⟩ h
    · induction m using Fin.addCases with
      | left i => exact ⟨i, Or.inr rfl⟩
      | right j => exact absurd ⟨Sum.inr j, rfl⟩ h
  · rintro ⟨i, h | h⟩ ⟨j, hj⟩ <;> subst h <;> rcases j with j | j <;>
      simp only [systemEmbedding, Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq] at hj
    · exact castAdd_ne_natAdd i j hj.symm
    · exact castAdd_ne_natAdd i j hj.symm

theorem controlSplitEquiv_apply (y : Fin (k + N) → Fin 2) :
    controlSplitEquiv k N y = (fun j => y (Fin.natAdd k j), fun i => y (Fin.castAdd N i)) := by
  refine Prod.ext (funext fun j => ?_) (funext fun i => ?_) <;> simp [controlSplitEquiv]

theorem controlledUnitary_apply (U : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)
    (y x : Fin (k + N) → Fin 2) :
    controlledUnitary k U y x =
      if (fun i => y (Fin.castAdd N i)) = (fun i => x (Fin.castAdd N i)) then
        (if (fun i => y (Fin.castAdd N i)) = 0 then
          U (fun j => y (Fin.natAdd k j)) (fun j => x (Fin.natAdd k j))
        else if (fun j => y (Fin.natAdd k j)) = (fun j => x (Fin.natAdd k j)) then 1 else 0)
      else 0 := by
  rw [controlledUnitary, submatrix_apply, controlSplitEquiv_apply, controlSplitEquiv_apply,
    blockDiagonal_apply]
  dsimp only
  split_ifs with h1 h2 h3 <;> simp_all [Matrix.one_apply]

theorem choiVector_apply_two {n : ℕ} (V : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (w : Fin n ⊕ Fin n → Fin 2) :
    choiVector V w =
      V (fun i => w (Sum.inr i)) (fun i => w (Sum.inl i)) / (Real.sqrt (2 ^ n) : ℂ) := by
  simp [choiVector]

theorem choiVector_one_apply {n : ℕ} (w : Fin n ⊕ Fin n → Fin 2) :
    choiVector (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) w =
      if ∀ m, w (Sum.inl m) = w (Sum.inr m) then ((Real.sqrt (2 ^ n) : ℂ))⁻¹ else 0 := by
  have e : ((fun i => w (Sum.inr i)) = fun i => w (Sum.inl i)) ↔
      ∀ m, w (Sum.inl m) = w (Sum.inr m) :=
    ⟨fun h m => (congrFun h m).symm, fun h => funext fun m => (h m).symm⟩
  rw [choiVector_apply_two, Matrix.one_apply]
  by_cases h : ∀ m, w (Sum.inl m) = w (Sum.inr m)
  · rw [ite_eq_left (e.mpr h), ite_eq_left h, one_div]
  · rw [ite_eq_right (fun h' => h (e.mp h')), ite_eq_right h, zero_div]

end Sites

section Components

variable {k N : ℕ}

def ControlsZero (w : Fin (k + N) ⊕ Fin (k + N) → Fin 2) : Prop :=
  ∀ i : Fin k, w (Sum.inl (Fin.castAdd N i)) = 0 ∧ w (Sum.inr (Fin.castAdd N i)) = 0

def ExistsNonzeroControlIn (A : Finset (Fin (k + N))) (w : Fin (k + N) ⊕ Fin (k + N) → Fin 2) :
    Prop :=
  ∃ i : Fin k, Fin.castAdd N i ∈ A ∧ w (Sum.inl (Fin.castAdd N i)) ≠ 0

def ExistsNonzeroControlNotIn (A : Finset (Fin (k + N))) (w : Fin (k + N) ⊕ Fin (k + N) → Fin 2) :
    Prop :=
  ∃ i : Fin k, Fin.castAdd N i ∉ A ∧ w (Sum.inl (Fin.castAdd N i)) ≠ 0

def InsideDiagonal (A : Finset (Fin (k + N))) (w : Fin (k + N) ⊕ Fin (k + N) → Fin 2) : Prop :=
  ∀ m ∈ A, w (Sum.inl m) = w (Sum.inr m)

def OutsideDiagonal (A : Finset (Fin (k + N))) (w : Fin (k + N) ⊕ Fin (k + N) → Fin 2) : Prop :=
  ∀ m, m ∉ A → w (Sum.inl m) = w (Sum.inr m)

open scoped Classical in
noncomputable def identityComponentOutside (A : Finset (Fin (k + N))) :
    (Fin (k + N) ⊕ Fin (k + N) → Fin 2) → ℂ := fun w =>
  if ExistsNonzeroControlNotIn A w then
    choiVector (1 : Matrix (Fin (k + N) → Fin 2) (Fin (k + N) → Fin 2) ℂ) w else 0

open scoped Classical in
noncomputable def identityComponentInside (A : Finset (Fin (k + N))) :
    (Fin (k + N) ⊕ Fin (k + N) → Fin 2) → ℂ := fun w =>
  if ¬ExistsNonzeroControlNotIn A w ∧ ExistsNonzeroControlIn A w then
    choiVector (1 : Matrix (Fin (k + N) → Fin 2) (Fin (k + N) → Fin 2) ℂ) w else 0

open scoped Classical in
noncomputable def unitaryComponent (k : ℕ) (U : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    (Fin (k + N) ⊕ Fin (k + N) → Fin 2) → ℂ := fun w =>
  if ControlsZero w then
    U (fun j => w (Sum.inr (Fin.natAdd k j))) (fun j => w (Sum.inl (Fin.natAdd k j))) /
      (Real.sqrt (2 ^ (k + N)) : ℂ) else 0

theorem not_controlsZero_of_existsNonzeroControlNotIn {A : Finset (Fin (k + N))}
    {w : Fin (k + N) ⊕ Fin (k + N) → Fin 2} (h : ExistsNonzeroControlNotIn A w) : ¬ControlsZero w :=
  fun h0 => by
    obtain ⟨i, _, hi⟩ := h
    exact hi (h0 i).1

theorem not_controlsZero_of_existsNonzeroControlIn {A : Finset (Fin (k + N))}
    {w : Fin (k + N) ⊕ Fin (k + N) → Fin 2} (h : ExistsNonzeroControlIn A w) : ¬ControlsZero w :=
  fun h0 => by
    obtain ⟨i, _, hi⟩ := h
    exact hi (h0 i).1

theorem choiVector_controlledUnitary_eq (U : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)
    (A : Finset (Fin (k + N))) :
    choiVector (controlledUnitary k U) =
      identityComponentOutside A + identityComponentInside A + unitaryComponent k U := by
  funext w
  rw [Pi.add_apply, Pi.add_apply, choiVector_apply_two (controlledUnitary k U),
    controlledUnitary_apply]
  simp only [identityComponentOutside, identityComponentInside, unitaryComponent,
    choiVector_one_apply]
  by_cases h0 : ControlsZero w
  · have hy : (fun i => w (Sum.inr (Fin.castAdd N i))) = 0 := funext fun i => (h0 i).2
    have hx : (fun i => w (Sum.inl (Fin.castAdd N i))) = 0 := funext fun i => (h0 i).1
    have n₁ : ¬ExistsNonzeroControlNotIn A w := fun h =>
      not_controlsZero_of_existsNonzeroControlNotIn h h0
    have n₂ : ¬(¬ExistsNonzeroControlNotIn A w ∧ ExistsNonzeroControlIn A w) :=
      fun h => not_controlsZero_of_existsNonzeroControlIn h.2 h0
    rw [ite_eq_left (hy.trans hx.symm), ite_eq_left hy, ite_eq_right n₁, ite_eq_right n₂,
      ite_eq_left h0, zero_add, zero_add]
  · rw [ite_eq_right h0, add_zero]
    by_cases hF : (fun i => w (Sum.inr (Fin.castAdd N i))) =
        (fun i => w (Sum.inl (Fin.castAdd N i)))
    · have hy0 : (fun i => w (Sum.inr (Fin.castAdd N i))) ≠ 0 := by
        intro hy
        apply h0
        intro i
        exact ⟨(congrFun hF i).symm.trans (congrFun hy i), congrFun hy i⟩
      have hcontrol : ExistsNonzeroControlNotIn A w ∨ ExistsNonzeroControlIn A w := by
        by_contra hc
        push Not at hc
        apply hy0
        funext i
        rw [congrFun hF i]
        by_cases hi : Fin.castAdd N i ∈ A
        · by_contra hne
          exact hc.2 ⟨i, hi, hne⟩
        · by_contra hne
          exact hc.1 ⟨i, hi, hne⟩
      have hid : (∀ m, w (Sum.inl m) = w (Sum.inr m)) ↔
          (fun j => w (Sum.inr (Fin.natAdd k j))) = (fun j => w (Sum.inl (Fin.natAdd k j))) := by
        rw [forall_castAdd_natAdd]
        constructor
        · rintro ⟨-, h2⟩
          funext j
          exact (h2 j).symm
        · intro h
          exact ⟨fun i => (congrFun hF i).symm, fun j => (congrFun h j).symm⟩
      rw [ite_eq_left hF, ite_eq_right hy0]
      have key : (if (fun j => w (Sum.inr (Fin.natAdd k j))) =
            (fun j => w (Sum.inl (Fin.natAdd k j))) then (1 : ℂ) else 0) /
            (Real.sqrt (2 ^ (k + N)) : ℂ) =
          if ∀ m, w (Sum.inl m) = w (Sum.inr m) then ((Real.sqrt (2 ^ (k + N)) : ℂ))⁻¹
            else 0 := by
        by_cases h2 : (fun j => w (Sum.inr (Fin.natAdd k j))) =
            (fun j => w (Sum.inl (Fin.natAdd k j)))
        · rw [ite_eq_left h2, ite_eq_left (hid.mpr h2), one_div]
        · rw [ite_eq_right h2, ite_eq_right (fun h => h2 (hid.mp h)), zero_div]
      rw [key]
      by_cases h1 : ExistsNonzeroControlNotIn A w
      · simp [h1]
      · simp [h1, hcontrol.resolve_left h1]
    · have hnid : ¬∀ m, w (Sum.inl m) = w (Sum.inr m) :=
        fun h => hF (funext fun i => (h _).symm)
      rw [ite_eq_right hF, ite_eq_right hnid, zero_div]
      simp

variable {A : Finset (Fin (k + N))} {w w' : Fin (k + N) ⊕ Fin (k + N) → Fin 2}

theorem insideDiagonal_congr (h : ∀ s ∈ A.disjSum A, w s = w' s) :
    InsideDiagonal A w ↔ InsideDiagonal A w' :=
  forall₂_congr fun m hm => by rw [h _ (inl_mem_disjSum.mpr hm), h _ (inr_mem_disjSum.mpr hm)]

theorem outsideDiagonal_congr (h : ∀ s, s ∉ A.disjSum A → w s = w' s) :
    OutsideDiagonal A w ↔ OutsideDiagonal A w' :=
  forall₂_congr fun m hm => by
    rw [h _ (fun hs => hm (inl_mem_disjSum.mp hs)), h _ (fun hs => hm (inr_mem_disjSum.mp hs))]

theorem existsNonzeroControlIn_congr (h : ∀ s ∈ A.disjSum A, w s = w' s) :
    ExistsNonzeroControlIn A w ↔ ExistsNonzeroControlIn A w' :=
  exists_congr fun i => and_congr_right fun hi => by rw [h _ (inl_mem_disjSum.mpr hi)]

theorem existsNonzeroControlNotIn_congr (h : ∀ s, s ∉ A.disjSum A → w s = w' s) :
    ExistsNonzeroControlNotIn A w ↔ ExistsNonzeroControlNotIn A w' :=
  exists_congr fun i => and_congr_right fun hi => by
    rw [h _ (fun hs => hi (inl_mem_disjSum.mp hs))]

theorem forall_diagonal_iff :
    (∀ m, w (Sum.inl m) = w (Sum.inr m)) ↔ InsideDiagonal A w ∧ OutsideDiagonal A w :=
  ⟨fun h => ⟨fun m _ => h m, fun m _ => h m⟩, fun h m => by
    by_cases hm : m ∈ A
    exacts [h.1 m hm, h.2 m hm]⟩

end Components

end B0208
