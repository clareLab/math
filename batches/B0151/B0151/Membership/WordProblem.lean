module

public import B0151.Membership.Certificate
public import B0151.Membership.Presentation
public import B0151.Computability.Enumeration

@[expose] public section

namespace B0151

open FreeGroup B0040 B0064

open scoped commutatorElement

def generatorWord (k : ℕ) : List (ℕ × Bool) := [(k, true)]

def powerWord (w : List (ℕ × Bool)) (k : ℕ) : List (ℕ × Bool) :=
  (List.range k).flatMap fun _ => w

def commutatorWord (a b : List (ℕ × Bool)) : List (ℕ × Bool) :=
  a ++ b ++ invRev a ++ invRev b

theorem mk_generatorWord (k : ℕ) : mk (generatorWord k) = FreeGroup.of k := rfl

theorem mk_powerWord (w : List (ℕ × Bool)) (k : ℕ) : mk (powerWord w k) = mk w ^ k := by
  induction k with
  | zero => simp [powerWord, ← one_eq_mk]
  | succ k ih =>
    simp only [powerWord] at ih ⊢
    rw [List.range_succ, List.flatMap_append, ← mul_mk, ih, List.flatMap_singleton, pow_succ]

theorem mk_commutatorWord (a b : List (ℕ × Bool)) :
    mk (commutatorWord a b) = ⁅mk a, mk b⁆ := by
  rw [commutatorWord, ← mul_mk, ← mul_mk, ← mul_mk, ← inv_mk, ← inv_mk, commutatorElement_def]

theorem primrec_generatorWord : Primrec generatorWord :=
  Primrec.list_cons.comp (Primrec.pair Primrec.id (Primrec.const true)) (Primrec.const [])

theorem primrec_powerWord : Primrec₂ powerWord :=
  Primrec.list_flatMap (f := fun p : List (ℕ × Bool) × ℕ => List.range p.2)
    (g := fun p _ => p.1) (Primrec.list_range.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)

theorem primrec_commutatorWord : Primrec₂ commutatorWord :=
  Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.list_append.comp Primrec.fst Primrec.snd) (primrec_invRev.comp Primrec.fst))
    (primrec_invRev.comp Primrec.snd)

namespace Constraint

variable {m : ℕ}

def relatorWords : Constraint m → List (List (ℕ × Bool))
  | .zero x => [generatorWord (x + 1)]
  | .tri x y z c => [commutatorWord (generatorWord (x + 1)) (generatorWord (y + 1)),
      commutatorWord (generatorWord (y + 1)) (generatorWord (z + 1)),
      commutatorWord (generatorWord (x + 1)) (generatorWord (z + 1)),
      generatorWord (x + 1) ++ generatorWord (y + 1) ++ generatorWord (z + 1) ++
        invRev (powerWord (generatorWord 0) c)]

theorem relators_eq (c : Constraint m) : c.relators = c.relatorWords.map mk := by
  cases c with
  | zero x => rfl
  | tri x y z c =>
    simp only [relators, relatorWords, List.map_cons, List.map_nil, mk_commutatorWord,
      mk_generatorWord, ← mul_mk, ← inv_mk, mk_powerWord, variableGenerator, centralGenerator]

theorem primrec_toSum : Primrec (toSum : Constraint m → ℕ ⊕ (ℕ × ℕ × ℕ × Fin m)) :=
  (Primrec.of_equiv (e := equivSum m)).of_eq fun _ => rfl

theorem primrec_vars : Primrec (vars : Constraint m → List ℕ) := by
  refine (Primrec.sumCasesOn (f := toSum) (g := fun _ x => [x])
    (h := fun _ p => [p.1, p.2.1, p.2.2.1]) primrec_toSum
    (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
    (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
          Primrec.snd))) (Primrec.const []))))).of_eq ?_
  intro c
  cases c <;> rfl

theorem primrec_relatorWords : Primrec (relatorWords : Constraint m → List (List (ℕ × Bool))) := by
  have g : ∀ {α : Type} [Primcodable α] {f : α → ℕ}, Primrec f →
      Primrec fun a => generatorWord (f a + 1) :=
    fun hf => primrec_generatorWord.comp (Primrec.succ.comp hf)
  have gx := g (Primrec.fst.comp (Primrec.snd (α := Constraint m)
    (β := ℕ × ℕ × ℕ × Fin m)))
  have gy := g (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd (α := Constraint m)
    (β := ℕ × ℕ × ℕ × Fin m))))
  have gz := g (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd (α := Constraint m) (β := ℕ × ℕ × ℕ × Fin m)))))
  have gc : Primrec fun p : Constraint m × (ℕ × ℕ × ℕ × Fin m) =>
      invRev (powerWord (generatorWord 0) p.2.2.2.2) :=
    primrec_invRev.comp (primrec_powerWord.comp (Primrec.const _)
      (Primrec.fin_val.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
        Primrec.snd)))))
  refine (Primrec.sumCasesOn (f := toSum) (g := fun _ x => [generatorWord (x + 1)])
    (h := fun _ p => [commutatorWord (generatorWord (p.1 + 1)) (generatorWord (p.2.1 + 1)),
      commutatorWord (generatorWord (p.2.1 + 1)) (generatorWord (p.2.2.1 + 1)),
      commutatorWord (generatorWord (p.1 + 1)) (generatorWord (p.2.2.1 + 1)),
      generatorWord (p.1 + 1) ++ generatorWord (p.2.1 + 1) ++ generatorWord (p.2.2.1 + 1) ++
        invRev (powerWord (generatorWord 0) p.2.2.2)]) primrec_toSum
    (Primrec.list_cons.comp (g Primrec.snd) (Primrec.const []))
    (Primrec.list_cons.comp (primrec_commutatorWord.comp gx gy)
      (Primrec.list_cons.comp (primrec_commutatorWord.comp gy gz)
        (Primrec.list_cons.comp (primrec_commutatorWord.comp gx gz)
          (Primrec.list_cons.comp (Primrec.list_append.comp (Primrec.list_append.comp
            (Primrec.list_append.comp gx gy) gz) gc) (Primrec.const [])))))).of_eq ?_
  intro c
  cases c <;> rfl

end Constraint

namespace Instance

variable {m : ℕ}

def relatorWords (X : Instance m) : List (List (ℕ × Bool)) :=
  powerWord (generatorWord 0) m :: ((X.flatMap Constraint.vars).flatMap fun x =>
    [powerWord (generatorWord (x + 1)) m, commutatorWord (generatorWord (x + 1)) (generatorWord 0)])
    ++ X.flatMap Constraint.relatorWords

theorem relators_eq (X : Instance m) : X.relators = X.relatorWords.map mk := by
  simp only [relators, relatorWords, List.map_cons, List.map_append, List.map_flatMap,
    List.map_nil, mk_powerWord, mk_commutatorWord, mk_generatorWord, variableGenerator,
    centralGenerator]
  rw [show (Constraint.relators : Constraint m → List (FreeGroup ℕ)) =
    fun c => c.relatorWords.map mk from funext Constraint.relators_eq]

theorem primrec_relatorWords : Primrec (relatorWords : Instance m → List (List (ℕ × Bool))) := by
  have hv : Primrec fun X : Instance m => X.flatMap Constraint.vars :=
    Primrec.list_flatMap Primrec.id (Constraint.primrec_vars.comp Primrec.snd)
  have hx : Primrec fun p : Instance m × ℕ => generatorWord (p.2 + 1) :=
    primrec_generatorWord.comp (Primrec.succ.comp Primrec.snd)
  have hl : Primrec₂ fun (_ : Instance m) (x : ℕ) =>
      [powerWord (generatorWord (x + 1)) m, commutatorWord (generatorWord (x + 1))
        (generatorWord 0)] :=
    Primrec.list_cons.comp (primrec_powerWord.comp hx (Primrec.const m))
      (Primrec.list_cons.comp (primrec_commutatorWord.comp hx (Primrec.const _))
        (Primrec.const []))
  exact Primrec.list_cons.comp (Primrec.const _) (Primrec.list_append.comp
    (Primrec.list_flatMap hv hl)
    (Primrec.list_flatMap Primrec.id (Constraint.primrec_relatorWords.comp Primrec.snd)))

def orderCertificateCheck (X : Instance m) (b : ℕ × List (List (ℕ × Bool) × ℕ × Bool)) : Bool :=
  decide (0 < b.1) && decide (b.1 < m) &&
    decide (reduce (invRev (powerWord (generatorWord 0) b.1) ++
      certificateWord X.relatorWords b.2) = [])

theorem primrec_orderCertificateCheck : Primrec₂ (orderCertificateCheck (m := m)) := by
  have hk : Primrec fun p : Instance m × (ℕ × List (List (ℕ × Bool) × ℕ × Bool)) => p.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hw : Primrec fun p : Instance m × (ℕ × List (List (ℕ × Bool) × ℕ × Bool)) =>
      reduce (invRev (powerWord (generatorWord 0) p.2.1) ++
        certificateWord p.1.relatorWords p.2.2) :=
    primrec_reduce.comp (Primrec.list_append.comp
      (primrec_invRev.comp (primrec_powerWord.comp (Primrec.const _) hk))
      (primrec_certificateWord.comp (primrec_relatorWords.comp Primrec.fst)
        (Primrec.snd.comp Primrec.snd)))
  exact Primrec.and.comp (Primrec.and.comp (Primrec.nat_lt.comp (Primrec.const 0) hk).decide
    (Primrec.nat_lt.comp hk (Primrec.const m)).decide)
    (Primrec.eq.comp hw (Primrec.const [])).decide

theorem centralElement_pow_eq_one_iff (X : Instance m) (k : ℕ) :
    X.centralElement ^ k = 1 ↔ ∃ C, reduce (invRev (powerWord (generatorWord 0) k) ++
      certificateWord X.relatorWords C) = [] := by
  rw [← mem_normalClosure_iff, ← relators_eq]
  show (PresentedGroup.mk _ (FreeGroup.of 0) : X.solutionGroup) ^ k = 1 ↔ _
  rw [← map_pow, mk_powerWord, mk_generatorWord]
  exact QuotientGroup.eq_one_iff _

theorem not_hasOpSol_iff (hm : 2 ≤ m) (X : Instance m) :
    ¬ X.toLin.HasOpSol ↔ ∃ b, X.orderCertificateCheck b = true := by
  rw [X.hasOpSol_iff_orderOf hm]
  have hJ : X.centralElement ^ m = 1 := X.isSol_solutionGroup.pow_j
  constructor
  · intro h
    have hpos : 0 < orderOf X.centralElement :=
      orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, by omega, hJ⟩)
    have hle : orderOf X.centralElement ≤ m := orderOf_le_of_pow_eq_one (by omega) hJ
    obtain ⟨C, hC⟩ := (X.centralElement_pow_eq_one_iff _).mp (pow_orderOf_eq_one _)
    refine ⟨(orderOf X.centralElement, C), ?_⟩
    simp only [orderCertificateCheck, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hpos, lt_of_le_of_ne hle h⟩, hC⟩
  · rintro ⟨⟨k, C⟩, hb⟩ hord
    simp only [orderCertificateCheck, Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨⟨hk0, hkm⟩, hC⟩ := hb
    have := orderOf_le_of_pow_eq_one hk0 ((X.centralElement_pow_eq_one_iff k).mpr ⟨C, hC⟩)
    omega

end Instance

theorem rePred_not_hasOpSol {m : ℕ} (hm : 2 ≤ m) :
    REPred fun X : Instance m => ¬ X.toLin.HasOpSol :=
  rePred_of_exists_primcodable Instance.primrec_orderCertificateCheck.to_comp
    (Instance.not_hasOpSol_iff hm)

end B0151
