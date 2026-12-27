module

public import B0151.Reduction.BinaryCode
public import B0151.Reduction.LiftCode
public import B0151.Reduction.Detection

@[expose] public section

namespace B0151

open B0040 B0064

noncomputable def primeSystemCode (p : ℕ) (x : PresInput) : SystemCode :=
  if p = 2 then binaryCode x else primeCode p x

theorem primeSystem_of_three_le {p : ℕ} {P : FinPres} {W : Word P.n} (hp : 3 ≤ p) :
    primeSystem p P W = reduce p P W := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 3 := ⟨p - 3, by omega⟩
  rfl

noncomputable def representsPrimeSystemOfReduce {p : ℕ} (hp : p.Prime) (h : ¬ p = 2)
    (P : FinPres) (W : Word P.n) {C : SystemCode} (hC : C.Represents (reduce p P W)) :
    C.Represents (primeSystem p P W) := by
  rw [primeSystem_of_three_le (by have := hp.two_le; omega)]
  exact hC

noncomputable def representsPrimeSystem {p : ℕ} (hp : p.Prime) (n : ℕ)
    (rels : List (List (ℕ × Bool))) (w : List (ℕ × Bool)) :
    (primeSystemCode p ((n, rels), w)).Represents
      (primeSystem p (presentationOfLists n rels) (wordOfList n w)) := by
  unfold primeSystemCode
  by_cases h : p = 2
  · subst h
    exact representsBinary n rels w
  · rw [ite_eq_right h]
    have : NeZero p := ⟨hp.ne_zero⟩
    exact representsPrimeSystemOfReduce hp h _ _ (representsPrime p n rels w)

theorem primrec_primeSystemCode (p : ℕ) : Primrec (primeSystemCode p) := by
  by_cases h : p = 2
  · exact primrec_binaryCode.of_eq fun x => by simp [primeSystemCode, h]
  · exact (primrec_primeCode p).of_eq fun x => by simp [primeSystemCode, h]

theorem minFac_lt_self {m : ℕ} (hm : 2 ≤ m) : m / m.minFac < m :=
  Nat.div_lt_self (by omega) (Nat.minFac_prime (by omega)).one_lt

noncomputable def reduceInst (m : ℕ) (x : PresInput) : Instance m :=
  if h : 2 ≤ m then
    haveI : NeZero m := ⟨by omega⟩
    if 2 ≤ m / m.minFac then
      linCode m m (liftCode m m.minFac (reduceInst (m / m.minFac) x) (primeSystemCode m.minFac x))
    else linCode m m (primeSystemCode m x)
  else []
termination_by m
decreasing_by exact minFac_lt_self h

theorem reduceInst_composite {m : ℕ} [NeZero m] (hm : 2 ≤ m) (h : 2 ≤ m / m.minFac)
    (x : PresInput) : reduceInst m x = linCode m m
      (liftCode m m.minFac (reduceInst (m / m.minFac) x) (primeSystemCode m.minFac x)) := by
  conv_lhs => rw [reduceInst]
  simp only [hm, h, ↓reduceDIte, ↓reduceIte]

theorem reduceInst_prime {m : ℕ} [NeZero m] (hm : 2 ≤ m) (h : ¬ 2 ≤ m / m.minFac)
    (x : PresInput) : reduceInst m x = linCode m m (primeSystemCode m x) := by
  conv_lhs => rw [reduceInst]
  simp only [hm, h, ↓reduceDIte, ↓reduceIte]

theorem reduceInst_of_lt {m : ℕ} (hm : ¬ 2 ≤ m) (x : PresInput) : reduceInst m x = [] := by
  conv_lhs => rw [reduceInst]
  simp only [hm, ↓reduceDIte]

theorem primrec_reduceInst (m : ℕ) : Primrec (reduceInst m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h : 2 ≤ m
    · have : NeZero m := ⟨by omega⟩
      by_cases h' : 2 ≤ m / m.minFac
      · refine ((primrec_linCode m m).comp ((primrec_liftCode m m.minFac).comp
          (ih _ (minFac_lt_self h)) (primrec_primeSystemCode _))).of_eq fun x =>
          (reduceInst_composite h h' x).symm
      · exact ((primrec_linCode m m).comp (primrec_primeSystemCode m)).of_eq fun x =>
          (reduceInst_prime h h' x).symm
    · exact (Primrec.const []).of_eq fun x => (reduceInst_of_lt h x).symm

theorem detects_reduceInst (m : ℕ) (hm : 2 ≤ m) (n : ℕ) (rels : List (List (ℕ × Bool)))
    (w : List (ℕ × Bool)) :
    Detects (presentationOfLists n rels) (wordOfList n w) m
      (B0064.LinList.IsSol (reduceInst m ((n, rels), w)).toLin) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have : NeZero m := ⟨by omega⟩
    have hp := Nat.minFac_prime (show m ≠ 1 by omega)
    have : NeZero m.minFac := ⟨hp.ne_zero⟩
    have hm' : m = m.minFac * (m / m.minFac) := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
    by_cases h' : 2 ≤ m / m.minFac
    · have : NeZero (m / m.minFac) := ⟨by omega⟩
      have hr := ih _ (minFac_lt_self hm) h'
      have hD := detects_linOf (by omega) _ (detects_liftSystem hp h' hm' hr)
      obtain ⟨e, h1, h2⟩ := LinSys.exists_rename_linOf (m := m)
        (representsLift (X := reduceInst (m / m.minFac) ((n, rels), w))
          (representsPrimeSystem hp n rels w) m) (show 0 < m by omega)
      have := detects_of_rename e h1 h2 hD
      rwa [reduceInst_composite hm h']
    · have hle : m.minFac ≤ m := Nat.minFac_le (by omega)
      have h1 : m / m.minFac = 1 := by
        have := Nat.div_pos hle hp.pos
        omega
      have hmp : m.Prime := by
        rw [hm', h1, mul_one]
        exact hp
      have hD := detects_linOf (by omega) _ (primeSystem_detects hmp (presentationOfLists n rels)
        (wordOfList n w))
      obtain ⟨e, h1, h2⟩ := LinSys.exists_rename_linOf (m := m)
        (representsPrimeSystem hmp n rels w)
        (show 0 < m by omega)
      have := detects_of_rename e h1 h2 hD
      rwa [reduceInst_prime hm h']

theorem computableReductionEveryModulus : ComputableReductionEveryModulus := by
  intro m hm
  exact ⟨reduceInst m, (primrec_reduceInst m).to_comp, fun n rels w =>
    hasOpSol_iff_of_detects hm _ (detects_reduceInst m hm n rels w)⟩

end B0151
