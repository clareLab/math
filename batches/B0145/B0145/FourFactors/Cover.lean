module

public import B0145.FourFactors.Representable
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.FinCases

@[expose] public section

namespace B0145.FourFactors

open B0017.Statements

noncomputable section

variable {I : Type}

theorem card_comap {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Finite X] (π : X →+ Y)
    (hπ : Function.Surjective π) (K : AddSubgroup Y) :
    Nat.card ↥(K.comap π) = Nat.card K * Nat.card π.ker := by
  have range : (π.comp (K.comap π).subtype).range = K := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact x.2
    · intro hy
      obtain ⟨x, rfl⟩ := hπ y
      exact ⟨⟨x, hy⟩, rfl⟩
  have ker : Nat.card (π.comp (K.comap π).subtype).ker = Nat.card π.ker := by
    have mem : ∀ x : X, π x = 0 → x ∈ K.comap π := fun x hx => by
      rw [AddSubgroup.mem_comap, hx]
      exact K.zero_mem
    exact Nat.card_congr
      { toFun := fun z => ⟨z.1.1, z.2⟩
        invFun := fun x => ⟨⟨x.1, mem x.1 x.2⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have total := card_range_mul (π.comp (K.comap π).subtype)
  rw [range, ker] at total
  exact total.symm

theorem logIndex_comap {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Finite X] (p : ℕ)
    (π : X →+ Y) (hπ : Function.Surjective π) (K : I → AddSubgroup Y) :
    logIndex p (fun i => (K i).comap π) = logIndex p K := by
  have : Finite Y := Finite.of_surjective π hπ
  funext s
  have eq : (s.inf fun i => (K i).comap π) = (s.inf K).comap π := by
    ext x
    rw [Finset.inf_eq_iInf, Finset.inf_eq_iInf]
    simp only [AddSubgroup.mem_iInf, AddSubgroup.mem_comap]
  have top := card_comap π hπ ⊤
  rw [AddSubgroup.comap_top, AddSubgroup.card_top, AddSubgroup.card_top] at top
  rw [logIndex, logIndex, eq, card_comap π hπ, top, log_card_mul, log_card_mul]
  ring

theorem mixed_of_cover {X F : Type} [AddCommGroup X] [AddCommGroup F] [Finite F]
    (exp : ∀ t : F, t + t = 0) (π : Cube × F →+ X) (hπ : Function.Surjective π) [Fintype I]
    (small : Fintype.card I ≤ 7) (K : I → AddSubgroup X) :
    IsMixedRepresentable (logIndex 2 K) := by
  rw [← logIndex_comap 2 π hπ]
  exact B0017.Z4Cube.at_most_seven exp small _

def lift2 (c : ZMod 2) : ZMod 4 := (c.val : ZMod 4)

theorem exists_cover (X : Type) [AddCommGroup X] [Finite X] (h4 : ∀ x : X, (4 : ℕ) • x = 0)
    (h8 : Nat.card (nsmulAddMonoidHom (α := X) 2).range ≤ 8) :
    ∃ (F : Type) (_ : AddCommGroup F) (_ : Finite F), (∀ t : F, t + t = 0) ∧
      ∃ π : Cube × F →+ X, Function.Surjective π := by
  let T := (nsmulAddMonoidHom (α := X) 2).range
  have hT : ∀ t : T, (2 : ℕ) • t = 0 := fun t => by
    obtain ⟨x, hx⟩ := t.2
    apply Subtype.ext
    change 2 • t.1 = 0
    rw [← hx]
    change 2 • 2 • x = 0
    rw [← mul_nsmul]
    exact h4 x
  let _ : Module (ZMod 2) T := AddCommGroup.zmodModule hT
  let _ : Module (ZMod 4) X := AddCommGroup.zmodModule h4
  have : Fintype T := Fintype.ofFinite T
  have hd : Module.finrank (ZMod 2) T ≤ 3 := by
    have c := Module.card_eq_pow_finrank (K := ZMod 2) (V := T)
    rw [ZMod.card, ← Nat.card_eq_fintype_card] at c
    have : 2 ^ Module.finrank (ZMod 2) T ≤ 2 ^ 3 := by rw [← c]; exact h8
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this
  set d := Module.finrank (ZMod 2) T
  let b := Module.finBasis (ZMod 2) T
  have pre : ∀ j : Fin d, ∃ y : X, 2 • y = (b j : X) := fun j => (b j).2
  choose y hy using pre
  let F := (nsmulAddMonoidHom (α := X) 2).ker
  let coord : Cube → Fin 3 → ZMod 4 := fun a => ![a.1, a.2.1, a.2.2]
  have hz : ∀ k : Fin 3, coord 0 k = 0 := by
    intro k
    fin_cases k <;> rfl
  have hc : ∀ (a a' : Cube) (k : Fin 3), coord (a + a') k = coord a k + coord a' k := by
    intro a a' k
    fin_cases k <;> rfl
  let main : Cube →+ X :=
    { toFun := fun a => ∑ j : Fin d, coord a (Fin.castLE hd j) • y j
      map_zero' := Finset.sum_eq_zero fun j _ => by rw [hz, zero_smul]
      map_add' := fun a a' => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← add_smul, hc] }
  refine ⟨F, inferInstance, inferInstance, fun t => Subtype.ext ?_,
    main.coprod F.subtype, ?_⟩
  · change t.1 + t.1 = 0
    rw [← two_nsmul]
    exact t.2
  intro x
  let c := b.equivFun ⟨2 • x, x, rfl⟩
  let v : Fin 3 → ZMod 4 := fun k => if h : (k : ℕ) < d then lift2 (c ⟨k, h⟩) else 0
  let a : Cube := (v 0, v 1, v 2)
  have ha : ∀ j : Fin d, coord a (Fin.castLE hd j) = lift2 (c j) := fun j => by
    have : coord a (Fin.castLE hd j) = v (Fin.castLE hd j) := by
      change ![v 0, v 1, v 2] (Fin.castLE hd j) = v (Fin.castLE hd j)
      generalize Fin.castLE hd j = k
      fin_cases k <;> rfl
    rw [this]
    exact dite_eq_left j.2
  have step : ∀ (e : ZMod 2) (j : Fin d), 2 • (lift2 e • y j) = ((e • b j : T) : X) := by
    intro e j
    rw [two_nsmul, ← smul_add, ← two_nsmul, hy j]
    rcases (show ∀ e : ZMod 2, e = 0 ∨ e = 1 by decide) e with rfl | rfl
    · simp [lift2]
    · rw [show lift2 1 = 1 from rfl, one_smul, one_smul]
  have two : 2 • main a = 2 • x := by
    change 2 • ∑ j : Fin d, coord a (Fin.castLE hd j) • y j = 2 • x
    rw [Finset.smul_sum]
    simp only [ha, step]
    rw [show (∑ j, ((c j • b j : T) : X)) = ((∑ j, c j • b j : T) : X) from
      (map_sum T.subtype (fun j => c j • b j) Finset.univ).symm,
      ← Module.Basis.equivFun_symm_apply,
      show b.equivFun.symm c = ⟨2 • x, x, rfl⟩ from b.equivFun.symm_apply_apply _]
  refine ⟨(a, ⟨x - main a, ?_⟩), ?_⟩
  · rw [AddMonoidHom.mem_ker]
    change 2 • (x - main a) = 0
    rw [nsmul_sub, two, sub_self]
  · change main a + (x - main a) = x
    abel

end

end B0145.FourFactors
