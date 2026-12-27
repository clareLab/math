module

public import B0017.SevenSubgroups
public import B0017.Separation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0017.Z4Cube
open B0017.Statements
open Finset
noncomputable section

variable {I : Type} {G E : Type} [AddCommGroup G] [AddCommGroup E]

def padded (E : Type) [AddCommGroup E] (H : I → AddSubgroup G) (i : I) :=
  (H i).prod (⊤ : AddSubgroup E)

theorem logIndex_padded (E : Type) [AddCommGroup E] [Finite E] [Finite G]
    (H : I → AddSubgroup G) : logIndex 2 (padded E H) = logIndex 2 H := by
  funext s
  have eq : s.inf (padded E H) = (s.inf H).prod (⊤ : AddSubgroup E) := by
    ext x
    simp [mem_meet, padded, AddSubgroup.mem_prod]
  rw [logIndex, logIndex, eq, Nat.card_congr (AddSubgroup.prodEquiv _ _).toEquiv,
    Nat.card_prod, Nat.card_prod, AddSubgroup.card_top, Nat.cast_mul, Nat.cast_mul,
    Real.log_mul (by exact_mod_cast (Nat.card_pos (α := G)).ne')
      (by exact_mod_cast (Nat.card_pos (α := E)).ne'),
    Real.log_mul (by exact_mod_cast (Nat.card_pos (α := ↥(s.inf H))).ne')
      (by exact_mod_cast (Nat.card_pos (α := E)).ne')]
  ring

open Witness

def kernels (i : Fin 8) := (joint {i}).ker

theorem meet_kernels (s : Subsets) : s.inf kernels = (joint s).ker := by
  ext x
  simp [mem_meet, kernels, AddMonoidHom.mem_ker, ker_iff]

theorem logIndex_kernels : logIndex 2 kernels = witnessEntropy := by
  funext s
  have card : Nat.card (joint s).ker = size s := by
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact congrArg Finset.card (filter_congr fun x _ =>
      AddMonoidHom.mem_ker.trans (ker_iff s x))
  obtain ⟨k, _, eq⟩ := size_pow s
  rw [logIndex, meet_kernels, card, witnessEntropy_eq, bits, eq, Nat.log2_eq_log_two,
    Nat.log_pow (by decide : 1 < 2),
    show Nat.card W = 2^6 by simp [Nat.card_eq_fintype_card, W, Cube],
    Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_pow]
  have two := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  push_cast
  field_simp

theorem seven_mixed_eight_not [Finite E] (exp : ∀ t : E, t+t = 0) :
    (∀ n ≤ 7, ∀ H : Fin n → AddSubgroup (W × E), IsMixedRepresentable (logIndex 2 H)) ∧
    ∃ H : Fin 8 → AddSubgroup (W × E), logIndex 2 H ∉ closedCone IsRankFunction := by
  refine ⟨fun n small H => at_most_seven exp (by simpa using small) H, padded E kernels, ?_⟩
  rw [logIndex_padded, logIndex_kernels]
  exact separated.2

end
end B0017.Z4Cube
