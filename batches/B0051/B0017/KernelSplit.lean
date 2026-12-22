module

public import B0017.ModelLog
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0017.Z4Cube
open B0017.Statements
open Finset
noncomputable section

variable {I G E : Type} [AddCommGroup G] [AddCommGroup E]

def kerRestrict (H : I → AddSubgroup (W × E)) (i : I) :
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

theorem kerRestrict_card (H : I → AddSubgroup (W × E)) (s : Finset I) :
    Nat.card ↥(s.inf H) = Nat.card ↥(projImage (s.inf H)) * Nat.card ↥(s.inf (kerRestrict H)) := by
  have eq : (s.inf H).comap proj.ker.subtype = s.inf (kerRestrict H) := by
    ext x
    simp only [AddSubgroup.mem_comap, mem_meet, kerRestrict]
  rw [kernel_card proj, eq]
  rfl

theorem kerRestrict_exponent (exp : ∀ t : E, t+t = 0) (x : ↥(proj (E := E)).ker) :
    x + x = 0 := by
  have h : low x.val.1 = 0 := x.property
  apply Subtype.ext
  exact Prod.ext (by change x.val.1 + x.val.1 = 0; rw [← double, h]; rfl) (exp x.val.2)

variable [Finite E]

theorem kerRestrict_log (H : I → AddSubgroup (W × E)) (s : Finset I) :
    natLogb 2 (Nat.card ↥(s.inf H)) =
      natLogb 2 (Nat.card ↥(projImage (s.inf H))) +
        natLogb 2 (Nat.card ↥(s.inf (kerRestrict H))) := by
  unfold natLogb
  rw [kerRestrict_card, Nat.cast_mul, Real.log_mul, add_div]
  · exact_mod_cast (Nat.card_pos (α := ↥(projImage (s.inf H)))).ne'
  · exact_mod_cast (Nat.card_pos (α := ↥(s.inf (kerRestrict H)))).ne'

theorem logIndex_split {H : Label → AddSubgroup (W × E)}
    (al : PlaneImages H) (full : PairImages H) {K : Type} [Field K] [Fintype K]
    {v : Label → Triple K} (ok : Model (dependentLines H) v) :
    logIndex 2 H = logIndex 2 (kerRestrict H) + logIndex (Nat.card K) (zeros v) := by
  have eq (s : Finset Label) :
      natLogb 2 (Nat.card ↥(s.inf H)) = natLogb (Nat.card K) (Nat.card ↥(s.inf (zeros v))) +
        natLogb 2 (Nat.card ↥(s.inf (kerRestrict H))) := by
    rw [kerRestrict_log, model_log al full ok]
  have base := eq ∅
  simp only [inf_empty, AddSubgroup.card_top] at base
  funext s
  simp only [logIndex, Pi.add_apply, sub_div]
  unfold natLogb at base eq
  linarith only [base, eq s]

end
end B0017.Z4Cube
