module

public import B0118.Octopus.LinearCombination

@[expose] public section

namespace B0118

variable {β : Type} [DecidableEq β]

def pairCombination (k i j : β) : List (ℤ × Equiv.Perm β) :=
  [(1, Equiv.swap i k), (1, Equiv.swap j k), (-1, Equiv.swap i j)] ++
    if i = j then [(1, 1)] else []

def pairWeight (i j : β) : ℤ :=
  if i = j then 2 else 1

def permutationsFour : List (Equiv.Perm (Fin 4)) :=
  ([0, 1, 2, 3] : List (Fin 4)).flatMap fun a => ([1, 2, 3] : List (Fin 4)).flatMap fun b =>
    ([2, 3] : List (Fin 4)).map fun c => Equiv.swap 0 a * Equiv.swap 1 b * Equiv.swap 2 c

def quarticCombination (k : β) (t : Fin 4 → β) : List (ℤ × Equiv.Perm β) :=
  permutationsFour.flatMap fun σ =>
    (pairWeight (t (σ 0)) (t (σ 1)) * pairWeight (t (σ 2)) (t (σ 3)), 1) ::
      combinationScale (-1) (combinationProduct (pairCombination k (t (σ 0)) (t (σ 1)))
        (pairCombination k (t (σ 2)) (t (σ 3))))

theorem permutationsFour_nodup : permutationsFour.Nodup := by
  decide +kernel

theorem permutationsFour_length : permutationsFour.length = 24 := by
  decide +kernel

theorem positivityCertificate_one :
    positivityCertificate 96 (quarticCombination (Fin.last 1) ![0, 0, 0, 0]) = true := by
  decide +kernel

theorem positivityCertificate_two_one :
    positivityCertificate 96 (quarticCombination (Fin.last 2) ![0, 0, 0, 1]) = true := by
  decide +kernel

theorem positivityCertificate_two_two :
    positivityCertificate 96 (quarticCombination (Fin.last 2) ![0, 0, 1, 1]) = true := by
  decide +kernel

theorem positivityCertificate_two_three :
    positivityCertificate 96 (quarticCombination (Fin.last 2) ![0, 1, 1, 1]) = true := by
  decide +kernel

theorem positivityCertificate_three_one :
    positivityCertificate 96 (quarticCombination (Fin.last 3) ![0, 0, 1, 2]) = true := by
  decide +kernel

theorem positivityCertificate_three_two :
    positivityCertificate 96 (quarticCombination (Fin.last 3) ![0, 1, 1, 2]) = true := by
  decide +kernel

theorem positivityCertificate_three_three :
    positivityCertificate 96 (quarticCombination (Fin.last 3) ![0, 1, 2, 2]) = true := by
  decide +kernel

theorem positivityCertificate_four :
    positivityCertificate 96 (quarticCombination (Fin.last 4) ![0, 1, 2, 3]) = true := by
  decide +kernel

end B0118
