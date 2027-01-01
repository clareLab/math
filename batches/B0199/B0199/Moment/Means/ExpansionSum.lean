module

public import B0199.Moment.Cube.LabelConditions
public import B0199.Moment.Means.GoodIdentity
public import B0199.Moment.Means.BoxReduction
public import B0199.Moment.Means.LabelExpansion

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube B0198.Sums
open NumberField B0199.Moment.Algebra

variable {D : Datum} {d : LowDatum D} {m : ℕ}

def liftList {n : ℕ} {α : Type} {T : Finset α} (f : Fin n → Option T) : List α :=
  (List.finRange n).filterMap fun i => (f i).map Subtype.val

theorem mem_liftList {n : ℕ} {α : Type} {T : Finset α} (f : Fin n → Option T) (a : α) :
    a ∈ liftList f ↔ ∃ i u, f i = some u ∧ u.1 = a := by
  unfold liftList
  simp only [List.mem_filterMap, List.mem_finRange, true_and, Option.map_eq_some_iff]

theorem liftList_ne_nil {n : ℕ} {α : Type} {T : Finset α} (f : Fin n → Option T) :
    liftList f ≠ [] ↔ f ≠ fun _ => none := by
  constructor
  · intro h hf
    apply h
    unfold liftList
    rw [List.filterMap_eq_nil_iff]
    intro i _
    rw [hf]
    rfl
  · intro h hl
    apply h
    funext i
    rcases hfi : f i with _ | u
    · rfl
    · have : u.1 ∈ liftList f := (mem_liftList f u.1).mpr ⟨i, u, hfi, rfl⟩
      rw [hl] at this
      exact absurd this List.not_mem_nil

def expandedSpec (fr : Shape D d m) (table : fr.TablePosition → fr.TablePosition → fr.TableEntry)
    (ℓ : fr.StrictLabel 2) {n : ℕ} {T : Finset (fr.StrictLabel (m - 1))}
    (f : Fin n → Option T) : fr.Specification :=
  ⟨table, ℓ, liftList f⟩

def expansionWeight (p : ℕ) {n : ℕ} {T : Type} (f : Fin n → Option T) : ℝ :=
  -(∏ i, (f i).elim (1 : ℝ) (fun _ => -(1 / (p : ℝ) ^ i.val)))

def phaseAt (fr : Shape D d m) (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+
    B0198.Cohomology.Circle) (c : ZMod D.p) (ℓ : fr.StrictLabel 2) (t : ActiveTuple m D.F) :
    ℂ :=
  toComplex (c.val • phaseValueP d (fr.twistAt t) m F₀ (fr.labelledRep t 2 ℓ))

open scoped Classical in
theorem specifiedPhase_eq (fr : Shape D d m) (spec : fr.Specification)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
    (c : ZMod D.p) :
    specifiedPhase fr spec F₀ c =
      tupleValue fr fun t => if fr.SatisfiesFixed spec t then phaseAt fr F₀ c spec.column t
        else 0 := by
  funext x a b
  unfold specifiedPhase tupleValue phaseAt
  rfl

theorem tupleValue_sum {ι : Type} [Fintype ι] (fr : Shape D d m) (w : ι → ℂ)
    (G : ι → ActiveTuple m D.F → ℂ) (x : Points fr.prefixAxes) (a : fr.axisA.carrier)
    (b : fr.axisB.carrier) :
    tupleValue fr (fun t => ∑ i, w i * G i t) x a b = ∑ i, w i * tupleValue fr (G i) x a b := by
  unfold tupleValue
  rcases fr.tupleAt x a b with _ | t
  · simp
  · rfl

def LiftRealised (fr : Shape D d m) (ℓ : fr.StrictLabel 2) (t : ActiveTuple m D.F)
    (ℓ' : fr.StrictLabel (m - 1)) : Prop :=
  ∃ θ ∈ representatives D d.lattice (m - 1) (fr.twistAt t), fr.strictLabel (m - 1) t θ = ℓ' ∧
    ∃ h : 2 ≤ m - 1, ∀ g, residueMap D d.lattice h (θ g) = fr.labelledRep t 2 ℓ g

theorem satisfiesFixed_iff (hinj : StrictLabelInjective) (fr : Shape D d m)
    (table : fr.TablePosition → fr.TablePosition → fr.TableEntry) (ℓ : fr.StrictLabel 2)
    {n : ℕ} {T : Finset (fr.StrictLabel (m - 1))} (f : Fin n → Option T)
    (t : ActiveTuple m D.F) :
    fr.SatisfiesFixed (expandedSpec fr table ℓ f) t ↔ BaseFixed fr table ℓ t ∧
      f ≠ (fun _ => none) ∧ ∀ i u, f i = some u → LiftRealised fr ℓ t u.1 := by
  constructor
  · rintro ⟨had, hsp, htab, hsam, hr1, hr2, hfe, hf0, hfR, haR, hne, τ, hτ, hlab, hcol, hfull,
      hlifts⟩
    have hrep : fr.labelledRep t 2 ℓ = τ := by
      rw [show ℓ = fr.strictLabel 2 t τ from hlab.symm]
      exact labelledRep_eq hinj had (by norm_num) hτ
    refine ⟨⟨had, hsp, htab, hsam, hr1, hr2, hfe, hf0, hfR, haR, τ, hτ, hlab, hcol, hfull⟩,
      (liftList_ne_nil f).mp hne, fun i u hu => ?_⟩
    obtain ⟨θ, hθ, hθl, h, hred⟩ := hlifts u.1 ((mem_liftList f u.1).mpr ⟨i, u, hu, rfl⟩)
    exact ⟨θ, hθ, hθl, h, fun g => by rw [hrep]; exact hred g⟩
  · rintro ⟨⟨had, hsp, htab, hsam, hr1, hr2, hfe, hf0, hfR, haR, τ, hτ, hlab, hcol, hfull⟩,
      hne, hall⟩
    have hrep : fr.labelledRep t 2 ℓ = τ := by
      rw [show ℓ = fr.strictLabel 2 t τ from hlab.symm]
      exact labelledRep_eq hinj had (by norm_num) hτ
    refine ⟨had, hsp, htab, hsam, hr1, hr2, hfe, hf0, hfR, haR, (liftList_ne_nil f).mpr hne,
      τ, hτ, hlab, hcol, hfull, fun ℓ' hℓ' => ?_⟩
    obtain ⟨i, u, hu, rfl⟩ := (mem_liftList f ℓ').mp hℓ'
    obtain ⟨θ, hθ, hθl, h, hred⟩ := hall i u hu
    exact ⟨θ, hθ, hθl, h, fun g => by rw [← hrep]; exact hred g⟩

theorem realised_count (hcount : LiftLabelCount) (hm : 3 ≤ m) (fr : Shape D d m)
    (ℓ : fr.StrictLabel 2) (t : ActiveTuple m D.F) (had : fr.IsAdmissible t)
    (hrep : fr.labelledRep t 2 ℓ ∈ representatives D d.lattice 2 (fr.twistAt t))
    {n : ℕ} (T : Finset (fr.StrictLabel (m - 1))) (hT : T.card ≤ D.p ^ n)
    (hTmem : ∀ ℓ', LiftRealised fr ℓ t ℓ' → ℓ' ∈ T) :
    Nat.card {u : T // LiftRealised fr ℓ t u.1} = 0 ∨
      ∃ i ≤ n, Nat.card {u : T // LiftRealised fr ℓ t u.1} = D.p ^ i := by
  have h2 : 2 ≤ m - 1 := by omega
  obtain ⟨hfin, hcard⟩ := hcount D d m fr t had 2 (m - 1) h2 (by norm_num)
    (fr.labelledRep t 2 ℓ) hrep
  set N := {ℓ' | ∃ θ ∈ representatives D d.lattice (m - 1) (fr.twistAt t),
    (∀ g, residueMap D d.lattice h2 (θ g) = fr.labelledRep t 2 ℓ g) ∧
      fr.strictLabel (m - 1) t θ = ℓ'} with hN
  have hiff : ∀ ℓ', LiftRealised fr ℓ t ℓ' ↔ ℓ' ∈ N := by
    intro ℓ'
    constructor
    · rintro ⟨θ, hθ, hl, h, hr⟩
      exact ⟨θ, hθ, hr, hl⟩
    · rintro ⟨θ, hθ, hr, hl⟩
      exact ⟨θ, hθ, hl, h2, hr⟩
  have heq : Nat.card {u : T // LiftRealised fr ℓ t u.1} = N.ncard := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_congr
      { toFun := fun u => ⟨u.1.1, (hiff _).mp u.2⟩
        invFun := fun v => ⟨⟨v.1, hTmem _ ((hiff _).mpr v.2)⟩, (hiff _).mpr v.2⟩
        left_inv := fun u => rfl
        right_inv := fun v => rfl }
  rw [heq]
  rcases hcard with h0 | ⟨e, he⟩
  · exact Or.inl h0
  · refine Or.inr ⟨e, ?_, he⟩
    have hsub : N ⊆ ↑T := fun ℓ' h => hTmem _ ((hiff _).mpr h)
    have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet T)
    rw [Set.ncard_coe_finset, he] at h1
    have hp : 1 < D.p := (Fact.out : D.p.Prime).one_lt
    exact (Nat.pow_le_pow_iff_right hp).mp (h1.trans hT)

theorem sum_swap_points {ι P A B : Type} [Fintype ι] [Fintype P] [Fintype A] [Fintype B]
    (w : ι → ℂ) (g : ι → P → A → B → ℂ) :
    ∑ f, w f * ∑ x, ∑ a, ∑ b, g f x a b = ∑ x, ∑ a, ∑ b, ∑ f, w f * g f x a b := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

open scoped Classical in
theorem expansion_sum (hPT : PowerTruncation) (hfacts : StrictLabelFactsP) (hm : 3 ≤ m)
    (fr : Shape D d m) (table : fr.TablePosition → fr.TablePosition → fr.TableEntry)
    (ℓ : fr.StrictLabel 2) (n : ℕ) (T : Finset (fr.StrictLabel (m - 1)))
    (hT : T.card ≤ D.p ^ n)
    (hTmem : ∀ t, BaseFixed fr table ℓ t → ∀ ℓ', LiftRealised fr ℓ t ℓ' → ℓ' ∈ T)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
    (c : ZMod D.p) :
    ∑ f : Fin (n + 1) → Option T, (expansionWeight D.p f : ℂ) *
        ∑ x, ∑ a, ∑ b, specifiedPhase fr (expandedSpec fr table ℓ f) F₀ c x a b =
      ∑ t ∈ candTuples fr, if BaseFixed fr table ℓ t ∧
        HasLift D d.lattice 2 (m - 1) (fr.twistAt t) (fr.labelledRep t 2 ℓ) then
          phaseAt fr F₀ c ℓ t else 0 := by
  set G : (Fin (n + 1) → Option T) → ActiveTuple m D.F → ℂ := fun f t =>
    if fr.SatisfiesFixed (expandedSpec fr table ℓ f) t then phaseAt fr F₀ c ℓ t else 0 with hGdef
  have hG : ∀ f, specifiedPhase fr (expandedSpec fr table ℓ f) F₀ c = tupleValue fr (G f) :=
    fun f => specifiedPhase_eq fr _ F₀ c
  simp only [hG]
  rw [sum_swap_points]
  simp only [← tupleValue_sum]
  rw [sum_points_eq_sum_tuples fr _ (candTuples fr) (fun t ht _ => (mem_candTuples fr t).mpr ht)
    (fun t ht => (mem_candTuples fr t).mp ht)]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hB : BaseFixed fr table ℓ t
  · have hGf : ∀ f, G f t = (indicatorR (fr.SatisfiesFixed (expandedSpec fr table ℓ f) t) : ℂ) *
        phaseAt fr F₀ c ℓ t := by
      intro f
      rw [hGdef]
      dsimp only
      split_ifs with h
      · rw [indicatorR_of h]; simp
      · rw [indicatorR_of_not h]; simp
    simp only [hGf]
    have hsum : ∑ f : Fin (n + 1) → Option T, (expansionWeight D.p f : ℂ) *
        ((indicatorR (fr.SatisfiesFixed (expandedSpec fr table ℓ f) t) : ℂ) *
          phaseAt fr F₀ c ℓ t) =
        ((∑ f : Fin (n + 1) → Option T, expansionWeight D.p f *
          indicatorR (fr.SatisfiesFixed (expandedSpec fr table ℓ f) t) : ℝ) : ℂ) *
          phaseAt fr F₀ c ℓ t := by
      push_cast
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun f _ => by ring
    rw [hsum]
    obtain ⟨had, -, -, -, -, -, -, -, -, -, τ, hτ, hlab, -, -⟩ := id hB
    have hrep : fr.labelledRep t 2 ℓ = τ := by
      rw [show ℓ = fr.strictLabel 2 t τ from hlab.symm]
      exact labelledRep_eq hfacts.1 had (by norm_num) hτ
    have hid := expansion_identity hPT D.p (Fact.out : D.p.Prime).one_lt.le n T
      (fun u => LiftRealised fr ℓ t u.1) (BaseFixed fr table ℓ t)
      (fun f => fr.SatisfiesFixed (expandedSpec fr table ℓ f) t)
      (by rw [Fintype.card_coe]; exact hT)
      (realised_count hfacts.2.2.1 hm fr ℓ t had (by rw [hrep]; exact hτ) T hT (hTmem t hB))
      (fun f => satisfiesFixed_iff hfacts.1 fr table ℓ f t)
    have hw : ∀ f : Fin (n + 1) → Option T, expansionWeight D.p f =
        -(∏ i, (f i).elim (1 : ℝ) (fun _ => -(1 / (D.p : ℝ) ^ i.val))) := fun f => rfl
    simp only [hw]
    rw [hid]
    have hlift : (∃ u : T, LiftRealised fr ℓ t u.1) ↔
        HasLift D d.lattice 2 (m - 1) (fr.twistAt t) (fr.labelledRep t 2 ℓ) := by
      constructor
      · rintro ⟨u, θ, hθ, -, h, hred⟩
        exact ⟨h, θ, hθ, hred⟩
      · rintro ⟨h, θ, hθ, hred⟩
        have hr : LiftRealised fr ℓ t (fr.strictLabel (m - 1) t θ) := ⟨θ, hθ, rfl, h, hred⟩
        exact ⟨⟨_, hTmem t hB _ hr⟩, hr⟩
    by_cases hL : HasLift D d.lattice 2 (m - 1) (fr.twistAt t) (fr.labelledRep t 2 ℓ)
    · rw [indicatorR_of ⟨hB, hlift.mpr hL⟩, ite_eq_left_of_eq_true _ _ (eq_true ⟨hB, hL⟩)]
      simp
    · rw [indicatorR_of_not fun h => hL (hlift.mp h.2),
        ite_eq_right_of_eq_false _ _ (eq_false fun h => hL h.2)]
      simp
  · have h0 : ∀ f, G f t = 0 := by
      intro f
      rw [hGdef]
      dsimp only
      rw [ite_eq_right_of_eq_false _ _
        (eq_false fun h => hB ((satisfiesFixed_iff hfacts.1 fr table ℓ f t).mp h).1)]
    simp only [h0, mul_zero, Finset.sum_const_zero]
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hB h.1)]

end B0199.Moment.Means
