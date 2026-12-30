module

public import B0194.Groups.SemidirectExtension
public import B0194.Groups.QuotientClass
public import Mathlib.Combinatorics.SimpleGraph.Cayley

@[expose] public noncomputable section

namespace B0194

open SimpleGraph FreeGroup SemidirectExtension
open scoped Classical

universe u

variable {α : Type u}

def edgeHom (a : α) : FreeGroup α →* Extension (FreeGroup α) :=
  FreeGroup.lift fun b => ⟨fun g => Multiplicative.ofAdd (if a = b ∧ g = 1 then 1 else 0), of b⟩

theorem edgeHom_right (a : α) (x : FreeGroup α) : (edgeHom a x).right = x := by
  have he : SemidirectProduct.rightHom.comp (edgeHom a) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro b
    rw [MonoidHom.comp_apply, edgeHom, FreeGroup.lift_apply_of]
    rfl
  exact DFunLike.congr_fun he x

def edgeCount (a : α) (x y : FreeGroup α) : ℤ := ((edgeHom a y).left x).toAdd

theorem edgeCount_mul (a b : α) (x y : FreeGroup α) :
    edgeCount a x (y * of b) = edgeCount a x y + if a = b ∧ y = x then 1 else 0 := by
  rw [edgeCount, _root_.map_mul]
  have hb : edgeHom a (of b) =
      ⟨fun g => Multiplicative.ofAdd (if a = b ∧ g = 1 then 1 else 0), of b⟩ :=
    by rw [edgeHom, FreeGroup.lift_apply_of]
  rw [hb]
  change edgeCount a x y + (if a = b ∧ (edgeHom a y).right⁻¹ * x = 1 then 1 else 0) = _
  rw [edgeHom_right, inv_mul_eq_one]

theorem mul_of_ne_self (x : FreeGroup α) (a : α) : x * of a ≠ x := by
  intro he
  have ht := edgeCount_mul a a x x
  simp [he] at ht

def freeCayleyGraph (α : Type u) := mulCayley (Set.range (FreeGroup.of (α := α)))

theorem freeCayleyGraph_adj (x : FreeGroup α) (a : α) :
    (freeCayleyGraph α).Adj x (x * of a) :=
  (mulCayley_adj' _ _ _).mpr ⟨(mul_of_ne_self x a).symm, of a, ⟨a, rfl⟩, Or.inl rfl⟩

theorem freeCayleyGraph_connected (α : Type u) : (freeCayleyGraph α).Connected := by
  have he (y : FreeGroup α) : ∀ x, (freeCayleyGraph α).Reachable x (x * y) := by
    induction y using FreeGroup.induction_on with
    | one => intro x; rw [mul_one]
    | of a => exact fun x => (freeCayleyGraph_adj x a).reachable
    | inv_of a ih =>
      intro x
      simpa using (ih (x * (of a)⁻¹)).symm
    | mul x y hx hy =>
      intro z
      rw [← mul_assoc]
      exact (hx z).trans (hy (z * x))
  exact ⟨fun x y => by simpa using he (x⁻¹ * y) x⟩

theorem freeCayleyGraph_bridge (x : FreeGroup α) (a : α) :
    (freeCayleyGraph α).IsBridge s(x, x * of a) := by
  have hc (y z : FreeGroup α) (h : ((freeCayleyGraph α).deleteEdges {s(x, x * of a)}).Adj y z) :
      edgeCount a x y = edgeCount a x z := by
    have hh : (freeCayleyGraph α).Adj y z := h.1
    have hn : s(y, z) ≠ s(x, x * of a) := fun e => h.2 ⟨e, hh.ne⟩
    obtain ⟨_, _, ⟨b, rfl⟩, he | he⟩ := (mulCayley_adj' _ _ _).mp hh
    · subst z
      have hm : ¬ (a = b ∧ y = x) := by rintro ⟨rfl, rfl⟩; exact hn rfl
      rw [edgeCount_mul, ite_eq_right hm, add_zero]
    · subst y
      have hm : ¬ (a = b ∧ z = x) := by rintro ⟨rfl, rfl⟩; exact hn Sym2.eq_swap
      rw [edgeCount_mul, ite_eq_right hm, add_zero]
  have ht (y) (h : ((freeCayleyGraph α).deleteEdges {s(x, x * of a)}).Reachable x y) :
      edgeCount a x x = edgeCount a x y := by
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => rfl
    | tail _ h ih => exact ih.trans (hc _ _ h)
  rw [isBridge_iff]
  intro h
  have hu := ht _ h
  simp [edgeCount_mul] at hu

theorem freeCayleyGraph_isTree (α : Type u) : (freeCayleyGraph α).IsTree := by
  refine ⟨freeCayleyGraph_connected α, isAcyclic_iff_forall_adj_isBridge.mpr ?_⟩
  intro x y h
  obtain ⟨_, _, ⟨b, rfl⟩, he | he⟩ := (mulCayley_adj' _ _ _).mp h
  · rw [← he]
    exact freeCayleyGraph_bridge _ _
  rw [he, Sym2.eq_swap]
  exact freeCayleyGraph_bridge _ _

theorem freeCayleyGraph_no_inversion (g : FreeGroup α) {x y : FreeGroup α}
    (h : (freeCayleyGraph α).Adj x y) (hx : g * x = y) (hy : g * y = x) : False := by
  have he (z : FreeGroup α) (a : α) (h1 : g * z = z * of a) (h2 : g * (z * of a) = z) :
      False := by
    rw [← mul_assoc, h1] at h2
    have ht := edgeCount_mul a a z (z * of a)
    rw [h2, edgeCount_mul, ite_eq_left ⟨rfl, rfl⟩] at ht
    split at ht <;> omega
  obtain ⟨_, _, ⟨a, rfl⟩, ha | ha⟩ := (mulCayley_adj' _ _ _).mp h
  · subst ha; exact he _ a hx hy
  subst ha; exact he _ a hy hx

def freeTree (α : Type u) : TreeAction (FreeGroup α) where
  V := FreeGroup α
  graph := freeCayleyGraph α
  isTree := freeCayleyGraph_isTree α
  act := inferInstance
  adj_smul _ _ _ h := mulCayley_adj_mul_iff_right.mpr h
  not_inversion g _ _ := freeCayleyGraph_no_inversion g

theorem freeTree_stab {G : Type u} [Group G] (q : G →* FreeGroup α)
    (x : ((freeTree α).comap q).V) : ((freeTree α).comap q).stab x = q.ker := by
  ext g
  change (fun y : FreeGroup α => q g * y = y) x ↔ q g = 1
  exact mul_eq_right

end B0194
