import Mathlib
import B0001.Statements.LevinReduction

namespace B0001.Concat

open B0001.Statements.PNP B0001.Statements.Stack B0001.Statements.LevinReduction

def BasicSpec : Prop :=
  (∃ (c : Word) (q : Polynomial ℕ), Runs1 c q id) ∧
    ∃ (c : Word) (q : Polynomial ℕ), Runs2 c q (fun p => p.2)

def TransportSpec : Prop :=
  ∀ (cf cs cg : Word) (q : Polynomial ℕ) (f s : Word → Word) (g : Word × Word → Word),
    Runs1 cf q f → Runs1 cs q s → Runs2 cg q g →
      ∃ (c : Word) (q' : Polynomial ℕ), Runs1 c q' (fun x => g (x, s (f x)))

def LevinRedCompSpec : Prop :=
  ∃ C : ℕ, ∀ (cf₁ cg₁ cf₂ cg₂ : Word) (q : Polynomial ℕ) (f₁ f₂ : Word → Word)
    (g₁ g₂ : Word × Word → Word),
    Runs1 cf₁ q f₁ → Runs2 cg₁ q g₁ → Runs1 cf₂ q f₂ → Runs2 cg₂ q g₂ →
      ∃ (cf cg : Word) (q' : Polynomial ℕ), Runs1 cf q' (f₂ ∘ f₁) ∧
        Runs2 cg q' (fun p => g₁ (p.1, g₂ (f₁ p.1, p.2))) ∧
        cf.length + cg.length ≤ C * (cf₁.length + cg₁.length + cf₂.length + cg₂.length + 1) ^ 2

end B0001.Concat
