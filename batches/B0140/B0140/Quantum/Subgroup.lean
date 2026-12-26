module

public import B0047.Quantum.Product
public import Mathlib.Data.ZMod.Basic
public import B0140.Statements.Main

@[expose] public section

namespace B0140

open B0047

variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ}

def subgroupCode (C : AddSubgroup (κ → ZMod (n + 1))) (x : κ → Fin (n + 1)) : Prop :=
  (fun i => ((x i : ℕ) : ZMod (n + 1))) ∈ C

theorem natCast_val_add (u v : Fin (n + 1)) :
    (((u + v : Fin (n + 1)) : ℕ) : ZMod (n + 1)) =
      ((u : ℕ) : ZMod (n + 1)) + ((v : ℕ) : ZMod (n + 1)) := by
  rw [Fin.val_add, ZMod.natCast_mod, Nat.cast_add]

theorem natCast_val_sub (u v : Fin (n + 1)) :
    (((u - v : Fin (n + 1)) : ℕ) : ZMod (n + 1)) =
      ((u : ℕ) : ZMod (n + 1)) - ((v : ℕ) : ZMod (n + 1)) := by
  have h := natCast_val_add (u - v) v
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

omit [Fintype κ] [DecidableEq κ] in
theorem subgroupCode_zero (C : AddSubgroup (κ → ZMod (n + 1))) : subgroupCode C 0 := by
  have e : (fun i => (((0 : κ → Fin (n + 1)) i : ℕ) : ZMod (n + 1))) = 0 := by
    funext i
    simp
  unfold subgroupCode
  rw [e]
  exact C.zero_mem

omit [Fintype κ] [DecidableEq κ] in
theorem subgroupCode_sub (C : AddSubgroup (κ → ZMod (n + 1))) (x y : κ → Fin (n + 1))
    (hx : subgroupCode C x) (hy : subgroupCode C y) : subgroupCode C (x - y) := by
  have e : (fun i => (((x - y) i : ℕ) : ZMod (n + 1))) =
      (fun i => ((x i : ℕ) : ZMod (n + 1))) - fun i => ((y i : ℕ) : ZMod (n + 1)) :=
    funext fun i => natCast_val_sub (x i) (y i)
  unfold subgroupCode
  rw [e]
  exact C.sub_mem hx hy

open scoped Classical in
omit [Fintype κ] [DecidableEq κ] in
theorem subgroupState_eq_codeState (C : AddSubgroup (κ → ZMod (n + 1))) :
    subgroupState C = codeState (subgroupCode C) (Real.sqrt (Nat.card C))⁻¹ := by
  funext x
  unfold subgroupState codeState
  by_cases h : subgroupCode C x
  · have h' : (fun i => ((x i : ℕ) : ZMod (n + 1))) ∈ C := h
    rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true h),
      Complex.ofReal_inv]
  · have h' : (fun i => ((x i : ℕ) : ZMod (n + 1))) ∉ C := h
    rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false h)]

def finToZMod (n : ℕ) (a : Fin (n + 1)) : ZMod (n + 1) := ((a : ℕ) : ZMod (n + 1))

theorem finToZMod_bijective : Function.Bijective (finToZMod n) := by
  refine ⟨fun a b hab => ?_, fun z => ⟨⟨z.val, ZMod.val_lt z⟩, ZMod.natCast_zmod_val z⟩⟩
  have h := (ZMod.natCast_eq_natCast_iff' (a : ℕ) (b : ℕ) (n + 1)).mp hab
  rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h
  exact Fin.ext h

open scoped Classical in
theorem card_filter_subgroupCode (C : AddSubgroup (κ → ZMod (n + 1))) :
    (Finset.univ.filter (subgroupCode C)).card = Nat.card C := by
  let e : (κ → Fin (n + 1)) ≃ (κ → ZMod (n + 1)) :=
    Equiv.piCongrRight fun _ => Equiv.ofBijective _ finToZMod_bijective
  have he : ∀ x, e x = fun i => ((x i : ℕ) : ZMod (n + 1)) := fun _ => rfl
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (e.subtypeEquiv fun x => ?_)
  rw [he]
  exact Iff.rfl

open scoped Classical in
theorem siteEntropy_subgroupState {V : Type} [DecidableEq V] (C : AddSubgroup (κ → ZMod (n + 1)))
    (place : κ → V) (U : Finset V) (hn : 0 < n) {EN EIn EOut : ℕ}
    (hN : Nat.card C = (n + 1) ^ EN)
    (hIn : (Finset.univ.filter fun x : κ → Fin (n + 1) =>
      subgroupCode C x ∧ ∀ i, i ∉ Finset.univ.filter (fun r => place r ∈ U) → x i = 0).card =
        (n + 1) ^ EIn)
    (hOut : (Finset.univ.filter fun x : κ → Fin (n + 1) =>
      subgroupCode C x ∧ ∀ i ∈ Finset.univ.filter (fun r => place r ∈ U), x i = 0).card =
        (n + 1) ^ EOut) :
    siteEntropy place (subgroupState C) U = (EN : ℝ) - EIn - EOut := by
  have hα : (Real.sqrt (Nat.card C))⁻¹ ^ 2 * (Finset.univ.filter (subgroupCode C)).card = 1 := by
    rw [card_filter_subgroupCode, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hpos : (0 : ℝ) < Nat.card C := by
      rw [hN]
      positivity
    field_simp
  rw [siteEntropy, subgroupState_eq_codeState]
  exact entropy_div_log (subgroupCode_zero C) (subgroupCode_sub C) _ hα _ (by omega)
    (by rw [card_filter_subgroupCode, hN]) hIn hOut

def codeSubgroup (P : (κ → Fin (n + 1)) → Prop) (hz : P 0)
    (hs : ∀ x y, P x → P y → P (x - y)) : AddSubgroup (κ → Fin (n + 1)) where
  carrier := {x | P x}
  add_mem' := fun hx hy => code_add hz hs hx hy
  zero_mem' := hz
  neg_mem' := fun {x} hx => by
    have h := hs 0 x hz hx
    rwa [zero_sub] at h

def finToZModHom : (κ → Fin (n + 1)) →+ (κ → ZMod (n + 1)) where
  toFun x i := ((x i : ℕ) : ZMod (n + 1))
  map_zero' := by
    funext i
    simp
  map_add' x y := funext fun i => natCast_val_add (x i) (y i)

omit [Fintype κ] [DecidableEq κ] in
theorem finToZModHom_injective : Function.Injective (finToZModHom (κ := κ) (n := n)) :=
  fun _ _ h => funext fun i => finToZMod_bijective.1 (congrFun h i)

omit [Fintype κ] [DecidableEq κ] in
theorem subgroupCode_map_iff (H : AddSubgroup (κ → Fin (n + 1))) (x : κ → Fin (n + 1)) :
    subgroupCode (H.map finToZModHom) x ↔ x ∈ H :=
  AddSubgroup.mem_map_iff_mem finToZModHom_injective

theorem card_map_codeSubgroup (P : (κ → Fin (n + 1)) → Prop) [DecidablePred P] (hz : P 0)
    (hs : ∀ x y, P x → P y → P (x - y)) :
    Nat.card ((codeSubgroup P hz hs).map finToZModHom) = (Finset.univ.filter P).card := by
  rw [AddSubgroup.card_map_of_injective finToZModHom_injective]
  change Nat.card {x // P x} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem subgroupState_map_codeSubgroup (P : (κ → Fin (n + 1)) → Prop) [DecidablePred P]
    (hz : P 0) (hs : ∀ x y, P x → P y → P (x - y)) :
    subgroupState ((codeSubgroup P hz hs).map finToZModHom) =
      codeState P (Real.sqrt (Finset.univ.filter P).card)⁻¹ := by
  classical
  rw [subgroupState_eq_codeState, card_map_codeSubgroup]
  funext x
  unfold codeState
  by_cases h : P x
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ((subgroupCode_map_iff _ x).mpr h)),
      ite_eq_left_of_eq_true _ _ (eq_true h)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt (subgroupCode_map_iff _ x).mp h)),
      ite_eq_right_of_eq_false _ _ (eq_false h)]

end B0140
