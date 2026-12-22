import B0001.TM2.Block

noncomputable section

namespace B0001.Oracle

open Turing B0001.TM2Block

structure Ctrl (K : Type) where
  pre : Block K (Option Bool)
  ask : Block K (Option Bool)
  use : Block K (Option Bool)
  post : Block K (Option Bool)
  kin : K
  kout : K
  qk : K
  ck : K

variable {K : Type} [DecidableEq K]

def inS (C : Ctrl K) (x : List Bool) : ∀ k : K, List (BΓ K k) :=
  fun k => if k = C.kin then x else []

def outS (C : Ctrl K) (y : List Bool) : ∀ k : K, List (BΓ K k) :=
  fun k => if k = C.kout then y else []

def RoundLe (C : Ctrl K) (d : List Bool → Bool) (T : ℕ → ℕ) (S S' : ∀ k : K, List (BΓ K k))
    (B : ℕ) : Prop :=
  ∃ (b : Bool) (c : List Bool) (S₁ : ∀ k : K, List (BΓ K k)) (q : List Bool) (t₁ t₂ : ℕ),
    S C.ck = b :: c ∧
    RunsLe C.ask (some b) (Function.update S C.ck c) none S₁ t₁ ∧
    S₁ C.qk = q.reverse ∧
    RunsLe C.use (some (d q)) (Function.update S₁ C.qk []) none S' t₂ ∧
    t₁ + t₂ + q.length + T q.length + 3 ≤ B

end B0001.Oracle
