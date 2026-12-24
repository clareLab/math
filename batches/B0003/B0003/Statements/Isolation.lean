import B0003.Statements.Decoder

namespace B0003.Statements

def unitC (z : ℕ) (b : Bool) (u v : ℕ) : CNF :=
  [[(z, b), (u, true), (v, true)], [(z, b), (u, true), (v, false)],
   [(z, b), (u, false), (v, true)], [(z, b), (u, false), (v, false)]]

def chainC (n : ℕ) (c : Fin n → Bool) (b : Bool) (o : ℕ) : CNF :=
  unitC o false 0 1 ++
  (List.range n).flatMap (fun j =>
    if ext c j then xorC (o + j) j (o + j + 1) else eqC (o + j + 1) (o + j) 0) ++
  unitC (o + n) b 0 1

def compileTests (n : ℕ) (F : CNF) (eqs : List ((Fin n → Bool) × Bool)) : CNF :=
  F ++ (List.range eqs.length).flatMap (fun t =>
    chainC n (eqs.getD t ((fun _ => false), false)).1 (eqs.getD t ((fun _ => false), false)).2
      (n + t * (n + 1)))

def isolateRun (n : ℕ) (F : CNF) :
    List (List ((Fin n → Bool) × Bool)) → Prog (Option (Fin n → Bool))
  | [] => .ret none
  | eqs :: rest =>
    (decoder (n + eqs.length * (n + 1)) (compileTests n F eqs)).bind (fun r =>
      match r with
      | some z =>
        if holds (ext (fun i : Fin n => ext z i.val)) F then
          .ret (some (fun i : Fin n => ext z i.val))
        else isolateRun n F rest
      | none => isolateRun n F rest)

def Satisfies {n : ℕ} (eqs : List ((Fin n → Bool) × Bool)) (x : Fin n → Bool) : Prop :=
  ∀ e ∈ eqs, dot e.1 x = e.2

def fieldTests {K : Type} [Field K] (n m : ℕ) (elems : List K) (coord : K → Fin m → Bool) :
    List (List ((Fin n → Bool) × Bool)) :=
  elems.flatMap (fun a => elems.map (fun w =>
    (List.finRange m).map (fun k => ((fun i : Fin n => coord (a ^ i.val) k), coord w k))))

def CompiledTests : Prop :=
  ∀ (n : ℕ) (F : CNF) (eqs : List ((Fin n → Bool) × Bool)), 2 ≤ n → Exact3 n F →
    Exact3 (n + eqs.length * (n + 1)) (compileTests n F eqs) ∧
    (compileTests n F eqs).length = F.length + eqs.length * (4 * n + 8) ∧
    (∀ z : Fin (n + eqs.length * (n + 1)) → Bool,
      Solution (n + eqs.length * (n + 1)) (compileTests n F eqs) z →
        Solution n F (fun i => ext z i.val) ∧ Satisfies eqs (fun i => ext z i.val)) ∧
    (∀ x : Fin n → Bool, Solution n F x → Satisfies eqs x →
      ∃ z : Fin (n + eqs.length * (n + 1)) → Bool,
        Solution (n + eqs.length * (n + 1)) (compileTests n F eqs) z ∧ (fun i => ext z i.val) = x) ∧
    (∀ z z' : Fin (n + eqs.length * (n + 1)) → Bool,
      Solution (n + eqs.length * (n + 1)) (compileTests n F eqs) z →
      Solution (n + eqs.length * (n + 1)) (compileTests n F eqs) z' →
      (fun i : Fin n => ext z i.val) = (fun i : Fin n => ext z' i.val) → z = z')

def IsolationDecoder : Prop :=
  ∀ (n : ℕ) (F : CNF) (tests : List (List ((Fin n → Bool) × Bool))), 2 ≤ n → Exact3 n F →
    (∀ O : Oracle, ((isolateRun n F tests).run O []).2.length ≤
      (tests.map (fun eqs => 256 * (n + eqs.length * (n + 1)) *
        gadgetSize (n + eqs.length * (n + 1)) (F.length + eqs.length * (4 * n + 8)) ^ 4)).sum) ∧
    (∀ (O : Oracle) (y : Fin n → Bool), ((isolateRun n F tests).run O []).1 = some y →
      Solution n F y) ∧
    (∀ O : Oracle, (∃ eqs ∈ tests, ∃ x, Solution n F x ∧ Satisfies eqs x ∧
        ∀ y, Solution n F y → Satisfies eqs y → y = x) →
      (∀ e ∈ ((isolateRun n F tests).run O []).2, HalfRadiusAnswer e) →
      ∃ y, ((isolateRun n F tests).run O []).1 = some y)

def FieldIsolation : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (n m s : ℕ) (elems : List K)
    (coord : K → Fin m → Bool),
    (∀ a, a ∈ elems) → (∀ a b, coord (a + b) = fun k => coord a k ^^ coord b k) →
    Function.Injective coord → (n - 1) * s.choose 2 < Fintype.card K →
    (fieldTests n m elems coord).length = elems.length ^ 2 ∧
    (∀ eqs ∈ fieldTests n m elems coord, eqs.length = m) ∧
    ∀ S : Finset (Fin n → Bool), S.card ≤ s → ∀ x ∈ S,
      ∃ eqs ∈ fieldTests n m elems coord, Satisfies eqs x ∧ ∀ y ∈ S, Satisfies eqs y → y = x

def BinaryField : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K)
    (coord : K → Fin m → Bool), Fintype.card K = 2 ^ m ∧
      (∀ a b, coord (a + b) = fun k => coord a k ^^ coord b k) ∧ Function.Injective coord

/-- R0010 Few-solution half-radius search: for every finite field K embedded additively in m bits
  and (n-1) C(s,2) < |K|, an explicit decoder isolating by linear tests over K, running time not
  claimed, outputs only solutions and, within an explicit query bound, finds one from half-radius
  answers for every exact-3 CNF on n >= 2 variables with 1 to s solutions -/
def FewSolutionDecoder : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (n m s : ℕ) (F : CNF) (elems : List K)
    (coord : K → Fin m → Bool), 2 ≤ n → Exact3 n F → (∀ a, a ∈ elems) → elems.Nodup →
    (∀ a b, coord (a + b) = fun k => coord a k ^^ coord b k) → Function.Injective coord →
    (n - 1) * s.choose 2 < Fintype.card K →
    (∀ O : Oracle, ((isolateRun n F (fieldTests n m elems coord)).run O []).2.length ≤
      Fintype.card K ^ 2 * (256 * (n + m * (n + 1)) *
        gadgetSize (n + m * (n + 1)) (F.length + m * (4 * n + 8)) ^ 4)) ∧
    (∀ (O : Oracle) (y : Fin n → Bool),
      ((isolateRun n F (fieldTests n m elems coord)).run O []).1 = some y → Solution n F y) ∧
    (∀ O : Oracle, (∃ x, Solution n F x) →
      (Finset.univ.filter (fun x : Fin n → Bool => holds (ext x) F = true)).card ≤ s →
      (∀ e ∈ ((isolateRun n F (fieldTests n m elems coord)).run O []).2, HalfRadiusAnswer e) →
      ∃ y, ((isolateRun n F (fieldTests n m elems coord)).run O []).1 = some y)

end B0003.Statements
