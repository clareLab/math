module

public import B0199.Moment.Means.SumConditions
public import B0198.Arithmetic.PrimeIdealChebyshev
public import B0198.Arithmetic.PrimeSquares
public import B0198.Arithmetic.IdealLattice

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube B0198.Sums
open NumberField

variable {D : Datum} {d : LowDatum D} {m : ℕ}

theorem card_primes_le (F : Type) [Field F] [NumberField F] (Y : ℝ) (hY : 0 ≤ Y) :
    ({p : PrimeIdeal F | primeNorm p ≤ Y}.ncard : ℝ) ≤ 2 * Module.finrank ℚ F * Y := by
  have hs : {p : PrimeIdeal F | primeNorm p ≤ Y} = ↑(primesUpTo F Y) :=
    Set.ext fun p => (mem_primesUpTo hY p).symm
  rw [hs, Set.ncard_coe_finset]
  have hc := primeIdeal_chebyshev F Y hY
  have hl : ∀ p ∈ primesUpTo F Y, Real.log 2 ≤ Real.log (primeNorm p) :=
    fun p _ => Real.log_le_log two_pos (primeNorm_two_le p)
  have hsum := Finset.card_nsmul_le_sum _ _ _ hl
  rw [nsmul_eq_mul] at hsum
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [h4] at hc
  have key : ((primesUpTo F Y).card : ℝ) * Real.log 2 ≤
      2 * Module.finrank ℚ F * Y * Real.log 2 := by
    linarith
  exact le_of_mul_le_mul_right key h2

theorem norm_lt_of_cell {Z ρ y : ℝ} {c : ℤ} (hZ : 0 < Z) (hρ : 1 < ρ) (hy : Z < y)
    (hc : ⌊Real.log (y / Z) / Real.log ρ⌋ = c) : y < Z * ρ ^ (c + 1) := by
  have hl : 0 < Real.log ρ := Real.log_pos hρ
  have h1 : Real.log (y / Z) / Real.log ρ < c + 1 := by
    have := Int.lt_floor_add_one (Real.log (y / Z) / Real.log ρ)
    rw [hc] at this
    exact_mod_cast this
  have h2 : Real.log (y / Z) < Real.log (ρ ^ (c + 1)) := by
    rw [Real.log_zpow, div_lt_iff₀ hl] at *
    push_cast
    linarith
  have hyZ : 0 < y / Z := div_pos (hZ.trans hy) hZ
  have h3 := (Real.log_lt_log_iff hyZ (zpow_pos (by linarith) _)).mp h2
  rwa [div_lt_iff₀ hZ, mul_comm] at h3

def cellTop (H : ℝ) (k : ℤ) : ℝ :=
  Real.exp (Real.log (Real.log H) ^ 8) * (1 + Real.exp (-Real.log (Real.log H) ^ 2)) ^ (k + 1)

theorem cellTop_nonneg (H : ℝ) (k : ℤ) : 0 ≤ cellTop H k :=
  (mul_pos (Real.exp_pos _) (zpow_pos (by positivity) _)).le

theorem candP_subset (H : ℝ) (e : GridRecord D m) :
    candP D m H e ⊆ {p : PrimeIdeal D.F | primeNorm p ≤ cellTop H e.1} := by
  intro p hp
  obtain ⟨-, -, hZ, hc, -⟩ := hp
  exact (norm_lt_of_cell (Real.exp_pos _)
    (by linarith [Real.exp_pos (-Real.log (Real.log H) ^ 2)]) hZ hc).le

theorem primes_le_finite (Y : ℝ) (hY : 0 ≤ Y) :
    {p : PrimeIdeal D.F | primeNorm p ≤ Y}.Finite := by
  rw [show {p : PrimeIdeal D.F | primeNorm p ≤ Y} = ↑(primesUpTo D.F Y) from
    Set.ext fun p => (mem_primesUpTo hY p).symm]
  exact Finset.finite_toSet _

theorem candP_finite (H : ℝ) (e : GridRecord D m) : (candP D m H e).Finite :=
  (primes_le_finite _ (cellTop_nonneg H e.1)).subset (candP_subset H e)

theorem ncard_candP_le (H : ℝ) (e : GridRecord D m) :
    (candP D m H e).ncard ≤ paddedLength D H e.1 := by
  have h1 := Set.ncard_le_ncard (candP_subset H e) (primes_le_finite _ (cellTop_nonneg H e.1))
  have h2 := card_primes_le D.F (cellTop H e.1) (cellTop_nonneg H e.1)
  have h3 : ((candP D m H e).ncard : ℝ) ≤ 2 * Module.finrank ℚ D.F * cellTop H e.1 :=
    (Nat.cast_le.mpr h1).trans h2
  set w : ℤ := ⌈2 * (Module.finrank ℚ D.F : ℝ) * Real.exp (Real.log (Real.log H) ^ 8) *
    (1 + Real.exp (-Real.log (Real.log H) ^ 2)) ^ (e.1 + 1)⌉ with hw
  have h3' : ((candP D m H e).ncard : ℝ) ≤ 2 * (Module.finrank ℚ D.F : ℝ) *
      Real.exp (Real.log (Real.log H) ^ 8) *
        (1 + Real.exp (-Real.log (Real.log H) ^ 2)) ^ (e.1 + 1) := by
    unfold cellTop at h3
    linarith
  have h4 : ((candP D m H e).ncard : ℤ) ≤ w := by
    have h := h3'.trans (Int.le_ceil (2 * (Module.finrank ℚ D.F : ℝ) *
      Real.exp (Real.log (Real.log H) ^ 8) *
        (1 + Real.exp (-Real.log (Real.log H) ^ 2)) ^ (e.1 + 1)))
    rw [← hw] at h
    exact_mod_cast h
  have h5 : (candP D m H e).ncard ≤ w.toNat := by
    have := h4.trans (Int.self_le_toNat w)
    exact_mod_cast this
  show _ ≤ max 1 w.toNat
  exact h5.trans (le_max_right 1 w.toNat)

def IsPaddingList (D : Datum) (m : ℕ) (H : ℝ) (e : GridRecord D m)
    (π : Fin (paddedLength D H e.1) → Option (PrimeIdeal D.F)) : Prop :=
  (∀ n p, π n = some p → p ∈ candP D m H e) ∧ ∀ p ∈ candP D m H e, ∃! n, π n = some p

theorem exists_paddingList {H : ℝ} {e : GridRecord D m} (hfin : (candP D m H e).Finite)
    (hcard : (candP D m H e).ncard ≤ paddedLength D H e.1) :
    ∃ π, IsPaddingList D m H e π := by
  classical
  set s := hfin.toFinset
  have hs : s.card ≤ paddedLength D H e.1 := by
    rwa [← Set.ncard_eq_toFinset_card _ hfin]
  let ι : s → Fin (paddedLength D H e.1) := fun p => Fin.castLE hs (s.equivFin p)
  have hι : Function.Injective ι := fun p q hpq =>
    s.equivFin.injective (Fin.castLE_injective hs hpq)
  refine ⟨fun n => if h : ∃ p, ι p = n then some (Classical.choose h).1 else none, ?_, ?_⟩
  · intro n p hp
    dsimp only at hp
    split_ifs at hp with h
    rw [← Option.some_injective _ hp]
    exact hfin.mem_toFinset.mp (Classical.choose h).2
  · intro p hp
    have hps : p ∈ s := hfin.mem_toFinset.mpr hp
    have h : ∃ q, ι q = ι ⟨p, hps⟩ := ⟨_, rfl⟩
    refine ⟨ι ⟨p, hps⟩, ?_, ?_⟩
    · dsimp only
      split_ifs
      rw [hι (Classical.choose_spec h)]
    · intro n hn
      dsimp only at hn
      split_ifs at hn with h'
      have hq : (Classical.choose h').1 = p := Option.some_injective _ hn
      rw [← Classical.choose_spec h']
      exact congrArg ι (Subtype.ext hq)

theorem padding_spec (H : ℝ) (e : GridRecord D m) :
    IsPaddingList D m H e (padding D m H e) :=
  Classical.epsilon_spec (exists_paddingList (candP_finite H e) (ncard_candP_le H e))

theorem padding_injective {H : ℝ} {e : GridRecord D m} {n n' : Fin (paddedLength D H e.1)}
    {p : PrimeIdeal D.F} (hn : padding D m H e n = some p) (hn' : padding D m H e n' = some p) :
    n = n' := by
  obtain ⟨h1, h2⟩ := padding_spec H e
  obtain ⟨n₀, -, hu⟩ := h2 p (h1 n p hn)
  exact (hu n hn).trans (hu n' hn').symm

theorem pointValue_injective (n : ℕ) (ax : Fin n → Axis) {x y : Points (axisList n ax)}
    (h : ∀ i, pointValue n ax x i = pointValue n ax y i) : x = y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a, x⟩ := x
    obtain ⟨b, y⟩ := y
    have h0 : a = b := h 0
    have hs : x = y := ih (fun i => ax i.succ) fun i => h i.succ
    rw [h0, hs]

theorem pointValue_surjective (n : ℕ) (ax : Fin n → Axis) (f : (i : Fin n) → (ax i).carrier) :
    ∃ x : Points (axisList n ax), ∀ i, pointValue n ax x i = f i := by
  induction n with
  | zero => exact ⟨(), fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := ih (fun i => ax i.succ) fun i => f i.succ
    refine ⟨(f 0, x), fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact hx j

theorem tupleAt_eq_some_iff (fr : Shape D d m) (x : Points fr.prefixAxes)
    (a : fr.axisA.carrier) (b : fr.axisB.carrier) (t : ActiveTuple m D.F) :
    fr.tupleAt x a b = some t ↔ (∀ i, fr.prefixEntry x i = some (t (.inl i))) ∧
      padding D m fr.H fr.recordA a = some (t (posA m)) ∧
      padding D m fr.H fr.recordB b = some (t (posB m)) := by
  unfold Shape.tupleAt
  split_ifs with h
  · rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨fun i => (Option.some_get (h.1 i)).symm, (Option.some_get h.2.1).symm,
        by simp [posB]⟩
    · rintro ⟨h1, h2, h3⟩
      funext s
      rcases s with i | j
      · exact Option.some_injective _ ((Option.some_get _).trans (h1 i))
      · fin_cases j
        · exact Option.some_injective _ ((Option.some_get _).trans h2)
        · simp only [Fin.mk_one, one_ne_zero, ite_false]
          exact Option.some_injective _ ((Option.some_get _).trans h3)
  · simp only [false_iff]
    rintro ⟨h1, h2, h3⟩
    exact h ⟨fun i => by simp [h1 i], by simp [h2], by simp [h3]⟩

def IsCandidateTuple (fr : Shape D d m) (t : ActiveTuple m D.F) : Prop :=
  ∀ s, t s ∈ candP D m fr.H (fr.record s)

theorem isCandidateTuple_of_tupleAt (fr : Shape D d m) {x : Points fr.prefixAxes}
    {a : fr.axisA.carrier} {b : fr.axisB.carrier} {t : ActiveTuple m D.F}
    (h : fr.tupleAt x a b = some t) : IsCandidateTuple fr t := by
  rw [tupleAt_eq_some_iff] at h
  intro s
  rcases s with i | j
  · exact (padding_spec fr.H (fr.prefixRecords i)).1 _ _ (h.1 i)
  · fin_cases j
    · exact (padding_spec fr.H fr.recordA).1 _ _ h.2.1
    · exact (padding_spec fr.H fr.recordB).1 _ _ h.2.2

theorem tupleAt_injective (fr : Shape D d m) {x x' : Points fr.prefixAxes}
    {a a' : fr.axisA.carrier} {b b' : fr.axisB.carrier} {t : ActiveTuple m D.F}
    (h : fr.tupleAt x a b = some t) (h' : fr.tupleAt x' a' b' = some t) :
    x = x' ∧ a = a' ∧ b = b' := by
  rw [tupleAt_eq_some_iff] at h h'
  refine ⟨pointValue_injective (m - 2) _ fun i => ?_, padding_injective h.2.1 h'.2.1,
    padding_injective h.2.2 h'.2.2⟩
  exact padding_injective (h.1 i) (h'.1 i)

theorem exists_point_of_candidate (fr : Shape D d m) {t : ActiveTuple m D.F}
    (ht : IsCandidateTuple fr t) :
    ∃ x : Points fr.prefixAxes, ∃ a : fr.axisA.carrier, ∃ b : fr.axisB.carrier,
      fr.tupleAt x a b = some t := by
  have hP : ∀ i, ∃ n, padding D m fr.H (fr.prefixRecords i) n = some (t (.inl i)) := fun i =>
    ((padding_spec fr.H (fr.prefixRecords i)).2 _ (ht (.inl i))).exists
  choose f hf using hP
  obtain ⟨x, hx⟩ := pointValue_surjective (m - 2)
    (fun i => paddedAxis D fr.H (fr.prefixRecords i).1) f
  obtain ⟨a, ha⟩ := ((padding_spec fr.H fr.recordA).2 _ (ht (posA m))).exists
  obtain ⟨b, hb⟩ := ((padding_spec fr.H fr.recordB).2 _ (by
    have := ht (posB m)
    simpa [Shape.record, posB] using this)).exists
  refine ⟨x, a, b, (tupleAt_eq_some_iff fr x a b t).mpr ⟨fun i => ?_, ha, hb⟩⟩
  show padding D m fr.H (fr.prefixRecords i) (pointValue (m - 2) _ x i) = some (t (.inl i))
  rw [hx i]
  exact hf i

open scoped Classical in
def candTuples (fr : Shape D d m) : Finset (ActiveTuple m D.F) :=
  Fintype.piFinset fun s => (candP_finite fr.H (fr.record s)).toFinset

theorem mem_candTuples (fr : Shape D d m) (t : ActiveTuple m D.F) :
    t ∈ candTuples fr ↔ IsCandidateTuple fr t := by
  unfold candTuples IsCandidateTuple
  simp only [Fintype.mem_piFinset, Set.Finite.mem_toFinset]

def tupleValue (fr : Shape D d m) (G : ActiveTuple m D.F → ℂ) (x : Points fr.prefixAxes)
    (a : fr.axisA.carrier) (b : fr.axisB.carrier) : ℂ :=
  match fr.tupleAt x a b with
  | some t => G t
  | none => 0

theorem isSome_of_tupleValue_ne_zero {fr : Shape D d m} {G : ActiveTuple m D.F → ℂ}
    {x : Points fr.prefixAxes} {a : fr.axisA.carrier} {b : fr.axisB.carrier}
    (h : tupleValue fr G x a b ≠ 0) : (fr.tupleAt x a b).isSome := by
  unfold tupleValue at h
  rcases e : fr.tupleAt x a b with _ | t
  · rw [e] at h
    exact absurd rfl h
  · rfl

open scoped Classical in
theorem sum_points_eq_sum_tuples (fr : Shape D d m) (G : ActiveTuple m D.F → ℂ)
    (T : Finset (ActiveTuple m D.F)) (hT : ∀ t, IsCandidateTuple fr t → G t ≠ 0 → t ∈ T)
    (hT' : ∀ t ∈ T, IsCandidateTuple fr t) :
    ∑ x, ∑ a, ∑ b, tupleValue fr G x a b = ∑ t ∈ T, G t := by
  rw [← Finset.sum_product', ← Finset.sum_product']
  have hget : ∀ q : (Points fr.prefixAxes × fr.axisA.carrier) × fr.axisB.carrier,
      ∀ hq : tupleValue fr G q.1.1 q.1.2 q.2 ≠ 0,
        fr.tupleAt q.1.1 q.1.2 q.2 = some ((fr.tupleAt q.1.1 q.1.2 q.2).get
          (isSome_of_tupleValue_ne_zero hq)) := fun q hq => (Option.some_get _).symm
  have hval : ∀ q : (Points fr.prefixAxes × fr.axisA.carrier) × fr.axisB.carrier,
      ∀ t, fr.tupleAt q.1.1 q.1.2 q.2 = some t → tupleValue fr G q.1.1 q.1.2 q.2 = G t := by
    intro q t ht
    unfold tupleValue
    rw [ht]
  refine Finset.sum_bij_ne_zero (fun p _ hp => (fr.tupleAt p.1.1 p.1.2 p.2).get
    (isSome_of_tupleValue_ne_zero hp)) ?_ ?_ ?_ ?_
  · intro p _ hp
    have h := hget p hp
    refine hT _ (isCandidateTuple_of_tupleAt fr h) ?_
    rw [← hval p _ h]
    exact hp
  · intro p _ hp p' _ hp' e
    have h1 := hget p hp
    have h2 := hget p' hp'
    rw [e] at h1
    obtain ⟨e1, e2, e3⟩ := tupleAt_injective fr h1 h2
    exact Prod.ext (Prod.ext e1 e2) e3
  · intro t ht hGt
    obtain ⟨x, a, b, hxt⟩ := exists_point_of_candidate fr (hT' t ht)
    have hne : tupleValue fr G x a b ≠ 0 := by
      rw [hval ((x, a), b) t hxt]
      exact hGt
    refine ⟨((x, a), b), Finset.mem_univ _, hne, ?_⟩
    exact Option.some_injective _ ((hget ((x, a), b) hne).symm.trans hxt)
  · intro p _ hp
    exact hval p _ (hget p hp)

end B0199.Moment.Means
