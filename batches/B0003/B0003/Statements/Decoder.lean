import B0003.Statements.Gadget

namespace B0003.Statements

inductive Prog (α : Type) : Type where
  | ret : α → Prog α
  | ask : (N : ℕ) → CNF → ((Fin N → Bool) → Prog α) → Prog α

def Prog.bind {α β : Type} : Prog α → (α → Prog β) → Prog β
  | .ret a, f => f a
  | .ask N G k, f => .ask N G (fun y => (k y).bind f)

abbrev QueryAnswer : Type := (N : ℕ) × CNF × (Fin N → Bool)

abbrev Oracle : Type := List QueryAnswer → (N : ℕ) → CNF → Fin N → Bool

def Prog.run {α : Type} : Prog α → Oracle → List QueryAnswer → α × List QueryAnswer
  | .ret a, _, log => (a, log)
  | .ask N G k, O, log => (k (O log N G)).run O (log ++ [⟨N, G, O log N G⟩])

def HalfRadiusAnswer (e : QueryAnswer) : Prop :=
  ∀ z : Fin e.1 → Bool, Exact3 e.1 e.2.1 → e.1 % 2 = 1 → UniqueSolution e.1 e.2.1 z →
    hammingDist e.2.2 z ≤ e.1 / 2

def Admissible (O : Oracle) : Prop := ∀ log N G, HalfRadiusAnswer ⟨N, G, O log N G⟩

def sgn (b : Bool) : ℤ := if b then -1 else 1

def pairDiffs {n : ℕ} : List (Fin n → Bool) → List (Fin n → Bool)
  | [] => []
  | v :: vs => vs.map (fun w i => v i ^^ w i) ++ pairDiffs vs

def isTop {n : ℕ} (d : Fin n → Bool) (i : Fin n) : Bool :=
  d i && (List.finRange n).all (fun j => decide (j ≤ i) || !d j)

def greedyStep {n : ℕ} (D : List (Fin n → Bool)) (v : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  if (D.filter (fun d => isTop d i)).length < 2 * (D.filter (fun d => isTop d i && !dot v d)).length
  then Function.update v i true else v

def greedyUpTo {n : ℕ} (D : List (Fin n → Bool)) : ℕ → Fin n → Bool
  | 0 => fun _ => false
  | i + 1 => if h : i < n then greedyStep D (greedyUpTo D i) ⟨i, h⟩ else greedyUpTo D i

def greedyCheck {n : ℕ} (D : List (Fin n → Bool)) : Fin n → Bool := greedyUpTo D n

def colliding {n : ℕ} (basis cands : List (Fin n → Bool)) : List (Fin n → Bool) :=
  (pairDiffs cands).filter (fun d => basis.all (fun b => !dot b d))

def chooseChecks {n : ℕ} (cands : List (Fin n → Bool)) (m : ℕ) :
    ℕ → List (Fin n → Bool) → List (Fin n → Bool)
  | 0, basis => basis
  | t + 1, basis =>
    if m < (colliding basis cands).length then
      chooseChecks cands m t (basis ++ [greedyCheck (colliding basis cands)])
    else basis

def comb {n : ℕ} (basis : List (Fin n → Bool)) (c : Fin basis.length → Bool) : Fin n → Bool :=
  fun i => dot c (fun k => basis.get k i)

def allVecs : (r : ℕ) → List (Fin r → Bool)
  | 0 => [fun _ => false]
  | r + 1 => (allVecs r).flatMap (fun c => [Fin.cons false c, Fin.cons true c])

def askAll (N : ℕ) {κ : Type} [DecidableEq κ] (g : κ → CNF) : List κ → Prog (κ → Fin N → Bool)
  | [] => .ret (fun _ _ => false)
  | k :: ks => .ask N (g k) (fun y => (askAll N g ks).bind (fun f => .ret (Function.update f k y)))

def score {D r : ℕ} (L : ℕ) (y : (Fin r → Bool) × (Fin r → Bool) → Fin D → Bool)
    (χ : (Fin r → Bool) → Bool) : ℤ :=
  ∑ j : Fin D, ∑ e : Fin r → Bool, |∑ c : Fin r → Bool,
    sgn (y (if L ≤ j.val ∧ j.val < 2 * L then (e, c) else (c, e)) j) * sgn (χ c)|

def round (n M D L : ℕ) (query : (Fin n → Bool) → (Fin n → Bool) → CNF)
    (compress : (Fin M → Bool) → Fin D → Bool) (k : Fin n) (keep : List (Fin n → Bool)) :
    Prog (List (Fin n → Bool)) :=
  let cands := keep.flatMap (fun v => [v, Function.update v k true])
  let basis := chooseChecks cands (D ^ 2) (pairDiffs cands).length []
  let grid := (allVecs basis.length).flatMap
    (fun c => (allVecs basis.length).map (fun c' => (c, c')))
  (askAll M (fun cc => query (comb basis cc.1) (comb basis cc.2)) grid).bind (fun y =>
    .ret (cands.filter (fun v => decide (((2 ^ basis.length) ^ 2 : ℤ) ≤
      score L (fun cc => compress (y cc)) (fun c => dot (comb basis c) v)))))

def rounds (n M D L : ℕ) (query : (Fin n → Bool) → (Fin n → Bool) → CNF)
    (compress : (Fin M → Bool) → Fin D → Bool) :
    List (Fin n) → List (Fin n → Bool) → Prog (List (Fin n → Bool))
  | [], keep => .ret keep
  | k :: ks, keep => (round n M D L query compress k keep).bind (rounds n M D L query compress ks)

def decodeWith (n M D L : ℕ) (F : CNF) (query : (Fin n → Bool) → (Fin n → Bool) → CNF)
    (compress : (Fin M → Bool) → Fin D → Bool) : Prog (Option (Fin n → Bool)) :=
  (rounds n M D L query compress (List.finRange n) [fun _ => false]).bind
    (fun keep => .ret (keep.find? (fun v => holds (ext v) F)))

def decoder (n : ℕ) (F : CNF) : Prog (Option (Fin n → Bool)) :=
  decodeWith n (gadgetSize n F.length) (gadgetSize n F.length) (side n F.length) F (gadget n F) id

def ListBound : Prop :=
  ∀ (D r L : ℕ) (y : (Fin r → Bool) × (Fin r → Bool) → Fin D → Bool) (T : Finset (Fin r → Bool)),
    (∀ τ ∈ T, ((2 ^ r) ^ 2 : ℤ) ≤ score L y (fun c => dot τ c)) → T.card ≤ D ^ 2

def TrueTagSurvives : Prop :=
  ∀ (D r L : ℕ) (y : (Fin r → Bool) × (Fin r → Bool) → Fin D → Bool) (χ : (Fin r → Bool) → Bool)
    (Z : (Fin r → Bool) → (Fin r → Bool) → Fin D → Bool) (Z0 Z1 : (Fin r → Bool) → Fin D → Bool),
    (∀ c c' (j : Fin D), ¬(L ≤ j.val ∧ j.val < 2 * L) → Z c c' j = (χ c ^^ Z0 c' j)) →
    (∀ c c' (j : Fin D), (L ≤ j.val ∧ j.val < 2 * L) → Z c c' j = (χ c' ^^ Z1 c j)) →
    (∀ c c', 1 ≤ ∑ j, sgn (y (c, c') j) * sgn (Z c c' j)) →
    ((2 ^ r) ^ 2 : ℤ) ≤ score L y χ

/-- R0009 Half-radius recovery of unique 3-SAT witnesses: an explicit decoder, running time not
  claimed, given an exact-3 CNF on n variables makes at most 256 n N^4 queries, all gadget formulas
  on N variables, outputs only solutions, and the unique one, if any, from answers within Hamming
  distance floor(N/2) of the unique solutions of the queries -/
def HalfRadiusDecoder : Prop :=
  ∀ (n : ℕ) (F : CNF), Exact3 n F →
    (∀ O : Oracle, ((decoder n F).run O []).2.length ≤ 256 * n * gadgetSize n F.length ^ 4) ∧
    (∀ O : Oracle, ∀ e ∈ ((decoder n F).run O []).2,
      e.1 = gadgetSize n F.length ∧ ∃ p q : Fin n → Bool, e.2.1 = gadget n F p q) ∧
    (∀ (O : Oracle) (y : Fin n → Bool), ((decoder n F).run O []).1 = some y → Solution n F y) ∧
    (∀ (O : Oracle) (x : Fin n → Bool), UniqueSolution n F x →
      (∀ e ∈ ((decoder n F).run O []).2, HalfRadiusAnswer e) → ((decoder n F).run O []).1 = some x)

def HalfRadiusAdmissible : Prop :=
  ∀ (n : ℕ) (F : CNF) (O : Oracle) (x : Fin n → Bool), Exact3 n F → UniqueSolution n F x →
    Admissible O → ((decoder n F).run O []).1 = some x

end B0003.Statements
