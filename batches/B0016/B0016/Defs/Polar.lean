module

public import B0016.Defs.ED

@[expose] public section

namespace B0016

open B0016.Statements

def orS (k : ℕ) (P Q : Sampler × Sampler) : Sampler × Sampler :=
  (prodS k P.1 Q.1, prodS k P.2 Q.2)

def muxFold : ℕ → ℕ → List (ℕ × ℕ) → List Instr × List ℕ
  | _, _, [] => ([], [])
  | w, c, p :: ps =>
    let t := muxFold (w + 4) c ps
    (muxG w c p.1 p.2 ++ t.1, (w + 3) :: t.2)

def mixS (k : ℕ) (flip : Bool) (P Q : Sampler × Sampler) : Sampler :=
  let L₁ := max P.1.out.length P.2.out.length
  let L₂ := max Q.1.out.length Q.2.out.length
  let Z := prodS k (prodS k (padS L₁ P.1) (padS L₁ P.2)) (prodS k (padS L₂ Q.1) (padS L₂ Q.2))
  let o := Z.out
  let w := instrsWidth Z.instrs
  let a := muxFold (w + 2) w ((List.range L₁).map fun r => (o.getD r 0, o.getD (L₁ + r) 0))
  let w' := w + 2 + a.1.length
  let cb := if flip then w + 1 else w
  let b := muxFold w' cb ((List.range L₂).map fun r =>
    (o.getD (2 * L₁ + r) 0, o.getD (2 * L₁ + L₂ + r) 0))
  ⟨Z.instrs ++ [.coin, .nand w w] ++ a.1 ++ b.1, a.2 ++ b.2⟩

def andS (k : ℕ) (P Q : Sampler × Sampler) : Sampler × Sampler :=
  (mixS k false P Q, mixS k true P Q)

def andPow (k : ℕ) : ℕ → Sampler × Sampler → Sampler × Sampler
  | 0, P => P
  | j + 1, P => andS k P (andPow k j P)

def polar (k j : ℕ) (P : Sampler × Sampler) : Sampler × Sampler :=
  let Q := andPow k j P
  (copiesS k (4 ^ j) Q.1, copiesS k (4 ^ j) Q.2)

end B0016
