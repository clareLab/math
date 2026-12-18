module

public import B0016.Defs.Leaf

@[expose] public section

namespace B0016

open B0016.Statements

def hashLen (k c : ℕ) (C₀ : Sampler) : ℕ := (coinBits k (copiesS k c C₀)).length

def edSD (k c ℓ : ℕ) (C₀ C₁ : Sampler) : Sampler × Sampler :=
  let W := copiesS k c C₀
  let V := copiesS k c C₁
  let Z := prodS k V W
  let rs := (coinBits k W).map (shiftIdx k (instrsWidth V.instrs - k))
  let xs := Z.out.take V.out.length ++ rs
  let ws := Z.out.drop V.out.length
  let w₀ := instrsWidth Z.instrs
  let key := (List.range (keyLen ℓ xs.length)).map (w₀ + ·)
  let w₁ := w₀ + keyLen ℓ xs.length
  let h := toeplitzG w₁ key xs ℓ
  (⟨Z.instrs ++ List.replicate (keyLen ℓ xs.length) .coin ++ h.1, ws ++ key ++ h.2⟩,
    ⟨Z.instrs ++ List.replicate (keyLen ℓ xs.length + ℓ) .coin,
      ws ++ key ++ (List.range ℓ).map (w₁ + ·)⟩)

end B0016
