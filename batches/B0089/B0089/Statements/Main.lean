module

public import B0009.Statements.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Logic.Function.Basic

@[expose] public section

namespace B0089.Statements

open B0009.Statements Finset

def chainVertex (i y : Nat) : Nat := Nat.pair 0 (Nat.pair i y)

def pathVertex (j i : Nat) : Nat := Nat.pair 1 (Nat.pair j i)

def pebblingClause (v : Nat) (U : Finset Nat) : Clause :=
  insert (v, true) (U.image fun u => (u, false))

def chainPredecessor (i y : Nat) : Finset Nat :=
  if y = 0 then ∅ else {chainVertex i (y - 1)}

def pathPredecessor (r j i : Nat) : Finset Nat :=
  if i = 0 then (if j = 0 then ∅ else {pathVertex (j - 1) (r - 1)}) else {pathVertex j (i - 1)}

def repeatedPebblingFormula (r n : Nat) : BlockCNF :=
  insert {(pathVertex (n - 1) (r - 1), false)}
    ((range r ×ˢ range n).image (fun q =>
        pebblingClause (chainVertex q.1 q.2) (chainPredecessor q.1 q.2)) ∪
      (range n ×ˢ range r).image (fun q =>
        pebblingClause (pathVertex q.1 q.2)
          (insert (chainVertex q.2 (n - 1)) (pathPredecessor r q.1 q.2))))

def xorBlock (k v : Nat) : Finset Nat := (range (k + 1)).image (Nat.pair v)

def parity (S : Finset Nat) (a : Assignment) : Bool :=
  decide ((S.filter fun i => a i).card % 2 = 1)

def bitPattern (T : Finset Nat) : Assignment := fun i => decide (i ∈ T)

open scoped Classical in
noncomputable def xorSubstitution (k : Nat) (F : BlockCNF) : BlockCNF :=
  F.biUnion fun A =>
    ((A.biUnion fun l => xorBlock k l.1).powerset.filter fun T =>
        ∀ l ∈ A, parity (xorBlock k l.1) (bitPattern T) ≠ l.2).image fun T =>
      (A.biUnion fun l => xorBlock k l.1).image fun i => (i, !bitPattern T i)

noncomputable def substitutedPebblingFormula (k r n : Nat) : BlockCNF :=
  xorSubstitution k (repeatedPebblingFormula r n)

def Sensitive (D : Family) (k v : Nat) : Prop :=
  ∃ x, Models D x ∧ ∀ c ∈ xorBlock k v, ¬ Models D (Function.update x c (!x c))

def Mentions (D : Family) (k v : Nat) : Prop :=
  ∃ X ∈ D, ∃ t ∈ X, ∃ l ∈ t, l.1 ∈ xorBlock k v

structure Refutation (Q : BlockCNF) (k s : Nat) (rule : Family → Formula → Prop) where
  last : Nat
  config : Nat → Family
  downloads : Nat → Nat
  length : Nat → Nat
  config_zero : config 0 = ∅
  downloads_zero : downloads 0 = 0
  length_zero : length 0 = 0
  within : ∀ t ≤ last, Within k s (config t)
  step : ∀ t < last, ∃ a b, Move (Q.image asDNF) rule (config t) (config (t + 1)) a b ∧
    downloads (t + 1) = downloads t + a ∧ length (t + 1) = length t + b
  refuted : (∅ : Formula) ∈ config last

/-- R0204 Superlinear refutation length below formula space r on the formulas of R0031: R0031
  holds with the 2-bit XOR substitution of the pebbling formula of the graph G(r, n) made of r
  chains of n vertices and a path of rn vertices whose i-th vertex in its j-th block of r
  vertices also has the last vertex of chain i as a parent; and for all k ≥ 1, A ≥ 1 and r, s with
  b = (1+k+k·2^(k+1))^(k-1)·s^k < r and all n ≥ 32A(2r+1)³(b+1), every semantic R(k) refutation
  in formula space s of the (k+1)-bit XOR substitution of the pebbling formula of G(r, n) has
  more than A·rn axiom downloads and at least as many steps -/
def LinearLengthSpaceRange : Prop :=
  (∃ C K : Nat, 0 < C ∧ ∀ r n : Nat, 0 < r → r ≤ n →
    let Q := substitutedPebblingFormula 1 r n
    (2*r*n ≤ Q.card * 6 ∧ Q.card ≤ (2*r*n+1) * 64) ∧
    (∀ A ∈ Q, ProperClause A ∧ A.card ≤ 6) ∧
    (∀ s d l, Refutes Q 1 s Semantic d l → 2*r*n+1 ≤ 4*d ∧ d ≤ l) ∧
    (∀ s, C ≤ s → 12*s ≤ r →
      (∀ d l, Refutes Q 1 s Semantic d l → r*n*n ≤ 192*s*d ∧ d ≤ l) ∧
      (∃ d l, Refutes Q 1 s Syntax d l ∧ s*l ≤ K * (r*n*n))) ∧
    (∃ d l, Refutes Q 1 (C*r) Syntax d l ∧ l ≤ K * (2*r*n+1))) ∧
  ∀ k A r s n : Nat, 0 < k → 0 < A →
    let b := (1 + k + k * 2 ^ (k + 1)) ^ (k - 1) * s ^ k
    b < r → 32 * A * (2 * r + 1) ^ 3 * (b + 1) ≤ n →
    ∀ d l, Refutes (substitutedPebblingFormula k r n) k s Semantic d l →
      A * (r * n) < d ∧ d ≤ l

/-- R0205 Long runs of sensitive chain ends in linear-length refutations: for every k ≥ 1, with
  b(x) = (1+k+k·2^(k+1))^(k-1)·x^k, there are C and A₀ such that for all r, n ≥ 1 resolution with
  weakening refutes the (k+1)-bit XOR substitution of the pebbling formula of G(r, n) of R0204 in
  formula space Cr and length at most A₀·rn; and for all A, m, r ≥ 1, s and n ≥ 32Am³(b(s)+1),
  every semantic R(k) refutation of it in formula space s with at most A·rn axiom downloads has a
  set H of chains with m(r − |H|) ≤ 2r and a contiguous run of configurations spanning at least
  rn/(16Am³) axiom downloads in each of which the number f of formulas has b(f) ≥ |H| and, for
  every chain of H, the configuration is sensitive to one of the last ⌊n/m⌋ vertices of that
  chain, a configuration being sensitive to a vertex when some assignment satisfying it is
  falsified whenever one variable of that vertex is flipped -/
def LongSensitiveInterval : Prop :=
  ∀ k : Nat, 0 < k → ∃ C A₀ : Nat,
    (∀ r n : Nat, 0 < r → 0 < n → ∃ d l,
      Refutes (substitutedPebblingFormula k r n) 1 (C * r) Syntax d l ∧ l ≤ A₀ * (r * n)) ∧
    ∀ A m r s n : Nat, 0 < A → 0 < m → 0 < r →
      let b := (1 + k + k * 2 ^ (k + 1)) ^ (k - 1) * s ^ k
      32 * A * m ^ 3 * (b + 1) ≤ n →
      ∀ T : Refutation (substitutedPebblingFormula k r n) k s Semantic,
        T.downloads T.last ≤ A * (r * n) →
        ∃ a c : Nat, ∃ H : Finset Nat, a ≤ c ∧ c ≤ T.last ∧ H ⊆ range r ∧
          m * (r - H.card) ≤ 2 * r ∧
          r * n ≤ 16 * A * m ^ 3 * (T.downloads c - T.downloads a) ∧
          ∀ t, a ≤ t → t ≤ c →
            H.card ≤ (1 + k + k * 2 ^ (k + 1)) ^ (k - 1) * (T.config t).card ^ k ∧
            ∀ i ∈ H, ∃ y, n - n / m ≤ y ∧ y < n ∧ Sensitive (T.config t) k (chainVertex i y)

/-- R0206 One-chain locality at depth r and sensitivity at a depth independent of n in
  linear-length refutations: for every k ≥ 1, with b(x) = (1+k+k·2^(k+1))^(k-1)·x^k, there are C
  and A₀ such that for all 1 ≤ r < n resolution with weakening refutes the (k+1)-bit XOR
  substitution of the pebbling formula of G(r, n) of R0204 in formula space Cr and length at most
  A₀·rn with no configuration mentioning variables of the last r vertices of two different chains;
  and for all A, m, r ≥ 1, s and n ≥ e = 8Am²(b(s)+1), every semantic R(k) refutation of it in
  formula space s with at most A·rn axiom downloads has a set H of chains with m(r − |H|) ≤ 2r and
  a contiguous run of configurations spanning at least (b(s)+1)r axiom downloads in each of which
  the number f of formulas has b(f) ≥ |H| and, for every chain of H, the configuration is
  sensitive as in R0205 to one of the last e vertices of that chain -/
def FinalSegmentDepth : Prop :=
  ∀ k : Nat, 0 < k → ∃ C A₀ : Nat,
    (∀ r n : Nat, 0 < r → r < n →
      ∃ T : Refutation (substitutedPebblingFormula k r n) 1 (C * r) Syntax,
        T.length T.last ≤ A₀ * (r * n) ∧
        ∀ t ≤ T.last, ∃ i, ∀ j y, j < r → n - r ≤ y → y < n →
          Mentions (T.config t) k (chainVertex j y) → j = i) ∧
    ∀ A m r s n : Nat, 0 < A → 0 < m → 0 < r →
      let b := (1 + k + k * 2 ^ (k + 1)) ^ (k - 1) * s ^ k
      8 * A * m ^ 2 * (b + 1) ≤ n →
      ∀ T : Refutation (substitutedPebblingFormula k r n) k s Semantic,
        T.downloads T.last ≤ A * (r * n) →
        ∃ a c : Nat, ∃ H : Finset Nat, a ≤ c ∧ c ≤ T.last ∧ H ⊆ range r ∧
          m * (r - H.card) ≤ 2 * r ∧
          (b + 1) * r ≤ T.downloads c - T.downloads a ∧
          ∀ t, a ≤ t → t ≤ c →
            H.card ≤ (1 + k + k * 2 ^ (k + 1)) ^ (k - 1) * (T.config t).card ^ k ∧
            ∀ i ∈ H, ∃ y, n - 8 * A * m ^ 2 * (b + 1) ≤ y ∧ y < n ∧
              Sensitive (T.config t) k (chainVertex i y)

end B0089.Statements
