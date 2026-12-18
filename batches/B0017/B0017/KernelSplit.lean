module

public import B0017.ModelLog
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0017.Threshold
open B0017.Statements
open Finset
noncomputable section

variable {I G E : Type} [AddCommGroup G] [AddCommGroup E]

def ground (H : I → AddSubgroup (W × E)) (i : I) :
    AddSubgroup ↥(proj (E := E)).ker :=
  (H i).comap (proj (E := E)).ker.subtype

theorem kernel_card {B : Type} [AddCommGroup B] (q : G →+ B) (L : AddSubgroup G) :
    Nat.card L = Nat.card ↥(L.map q) * Nat.card ↥(L.comap q.ker.subtype) := by
  let f := q.comp L.subtype
  have ran : f.range = L.map q := by
    rw [show f = q.comp L.subtype from rfl, AddMonoidHom.range_comp, AddSubgroup.range_subtype]
  have ker : Nat.card f.ker = Nat.card ↥(L.comap q.ker.subtype) := by
    exact Nat.card_congr
      ⟨fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩,
       fun y => ⟨⟨y.val.val, y.property⟩, y.val.property⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← ran, ← ker, ← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]
  exact f.ker.card_eq_card_quotient_mul_card_addSubgroup

theorem ground_card (H : I → AddSubgroup (W × E)) (s : Finset I) :
    Nat.card ↥(s.inf H) = Nat.card ↥(shadow (s.inf H)) * Nat.card ↥(s.inf (ground H)) := by
  have eq : (s.inf H).comap proj.ker.subtype = s.inf (ground H) := by
    ext x
    simp only [AddSubgroup.mem_comap, mem_meet, ground]
  rw [kernel_card proj, eq]
  rfl

theorem ground_exponent (exp : ∀ t : E, t+t = 0) (x : ↥(proj (E := E)).ker) :
    x + x = 0 := by
  have h : low x.val.1 = 0 := x.property
  apply Subtype.ext
  exact Prod.ext (by change x.val.1 + x.val.1 = 0; rw [← double, h]; rfl) (exp x.val.2)

variable [Finite E]

theorem ground_log (H : I → AddSubgroup (W × E)) (s : Finset I) :
    units 2 (Nat.card ↥(s.inf H)) =
      units 2 (Nat.card ↥(shadow (s.inf H))) + units 2 (Nat.card ↥(s.inf (ground H))) := by
  unfold units
  rw [ground_card, Nat.cast_mul, Real.log_mul, add_div]
  · exact_mod_cast (Nat.card_pos (α := ↥(shadow (s.inf H)))).ne'
  · exact_mod_cast (Nat.card_pos (α := ↥(s.inf (ground H)))).ne'

theorem split_profile {H : Label → AddSubgroup (W × E)}
    (al : Aligned H) (full : FullPairs H) {K : Type} [Field K] [Fintype K]
    {v : Label → Triple K} (ok : Model (retained H) v) :
    profile 2 H = profile 2 (ground H) + profile (Nat.card K) (zeros v) := by
  have eq (s : Finset Label) :
      units 2 (Nat.card ↥(s.inf H)) = units (Nat.card K) (Nat.card ↥(s.inf (zeros v))) +
        units 2 (Nat.card ↥(s.inf (ground H))) := by
    rw [ground_log, model_log al full ok]
  have base := eq ∅
  simp only [inf_empty, AddSubgroup.card_top] at base
  funext s
  simp only [profile, Pi.add_apply, sub_div]
  unfold units at base eq
  linarith only [base, eq s]

end
end B0017.Threshold
