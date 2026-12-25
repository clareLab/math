module

public import B0127.Groups.MachineCommutativity
public import B0127.Machines.Counter
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.List.FinRange

@[expose] public section

namespace B0127.Groups

open Machines

section Composition

variable {α ι : Type*}

def compList (f : ι → α → α) (L : List ι) : α → α := L.foldr (fun i g => f i ∘ g) id

theorem compList_nil (f : ι → α → α) : compList f [] = id := rfl

theorem compList_cons (f : ι → α → α) (i : ι) (L : List ι) :
    compList f (i :: L) = f i ∘ compList f L := rfl

theorem compList_congr {f g : ι → α → α} {L : List ι} (h : ∀ i ∈ L, f i = g i) :
    compList f L = compList g L := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [compList_cons, compList_cons, h i List.mem_cons_self,
      ih fun j hj => h j (List.mem_cons_of_mem i hj)]

theorem commute_compList {f : ι → α → α} {L : List ι} {g : α → α}
    (h : ∀ i ∈ L, Function.Commute (f i) g) : Function.Commute (compList f L) g := by
  induction L with
  | nil => exact Function.Commute.id_left
  | cons i L ih =>
    rw [compList_cons]
    exact (h i List.mem_cons_self).comp_left (ih fun j hj => h j (List.mem_cons_of_mem i hj))

theorem compList_erase [DecidableEq ι] {f : ι → α → α} (hf : ∀ i j, Function.Commute (f i) (f j))
    {L : List ι} {c : ι} (hc : c ∈ L) : compList f L = compList f (L.erase c) ∘ f c := by
  induction L with
  | nil => exact absurd hc List.not_mem_nil
  | cons d L ih =>
    by_cases h : d = c
    · subst h
      rw [List.erase_cons_head, compList_cons]
      exact (commute_compList fun j _ => hf j d).symm.comp_eq
    · rw [List.erase_cons_tail (by simpa using h), compList_cons, compList_cons,
        ih (List.mem_of_ne_of_mem (Ne.symm h) hc)]
      rfl

theorem compList_map {β : Type*} {f : ι → α → α} {f' : ι → β → β} (π : β → α)
    (h : ∀ i y, π (f' i y) = f i (π y)) (L : List ι) (y : β) :
    π (compList f' L y) = compList f L (π y) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [compList_cons, Function.comp_apply]
    rw [h, ih]

end Composition

namespace MachineElements

variable {K : ℕ} {G : Type*} [Group G] (E : MachineElements K G)

def starA (i : Fin K) (y : G) : G :=
  y * MulAut.conj (E.a i) y * (MulAut.conj (E.a i))⁻¹ y * (MulAut.conj (E.a' i))⁻¹ y

def starFix (μ : Option (Fin K)) (y : G) : G := y * MulAut.conj (E.A μ) y

def X (q : ℕ) : G := E.x q {none}

def starPow (m : Fin K → ℕ) : G → G :=
  compList (fun c => (E.starA c)^[m c]) (List.finRange K)

def fixAll : G → G := compList (fun c => E.starFix (some c)) (List.finRange K)

def designated (n : ℕ) : G :=
  E.fixAll (E.starPow (fun c => if c.val = 0 then n else 0) (E.X 1))

structure MachineRelations (P : Program) : Prop extends E.CommutationRelations where
  inc : ∀ q c j (hc : c < K), P[q]? = some (.inc c j) →
    E.X (q + 1) = E.starA ⟨c, hc⟩ (E.X j)
  dec_pos : ∀ q c j l (hc : c < K), P[q]? = some (.dec c j l) →
    E.starA ⟨c, hc⟩ (E.X (q + 1)) = E.X j
  dec_zero : ∀ q c j l (hc : c < K), P[q]? = some (.dec c j l) →
    E.starFix (some ⟨c, hc⟩) (E.X (q + 1)) = E.starFix (some ⟨c, hc⟩) (E.X l)
  halt : E.X 0 = 1

theorem starA_conj {g : G} {i : Fin K} (h₁ : Commute (MulAut.conj g) (MulAut.conj (E.a i)))
    (h₂ : Commute (MulAut.conj g) (MulAut.conj (E.a' i))) (y : G) :
    E.starA i (MulAut.conj g y) = MulAut.conj g (E.starA i y) := by
  simp only [starA, map_mul]
  rw [apply_comm h₁, apply_comm h₁.inv_right, apply_comm h₂.inv_right]

theorem starFix_conj {g : G} {μ : Option (Fin K)}
    (h : Commute (MulAut.conj g) (MulAut.conj (E.A μ))) (y : G) :
    E.starFix μ (MulAut.conj g y) = MulAut.conj g (E.starFix μ y) := by
  simp only [starFix, map_mul]
  rw [apply_comm h]

section Normal

variable {N : Subgroup G} (hN : ∀ y ∈ N, ∀ w ∈ N, Commute y w)
  (hH : E.H ≤ Subgroup.normalizer (N : Set G))

include hH in
theorem conj_mem {g : G} (hg : g ∈ E.H) {y : G} (hy : y ∈ N) : MulAut.conj g y ∈ N := by
  rw [MulAut.conj_apply]
  exact (Subgroup.mem_normalizer_iff.mp (hH hg) y).mp hy

include hH in
theorem conj_inv_mem {g : G} (hg : g ∈ E.H) {y : G} (hy : y ∈ N) :
    (MulAut.conj g)⁻¹ y ∈ N := by
  rw [← map_inv]
  exact E.conj_mem hH (Subgroup.inv_mem _ hg) hy

theorem a_mem_H (i : Fin K) : E.a i ∈ E.H :=
  Subgroup.subset_closure (Or.inl (Or.inl ⟨Sum.inl i, rfl⟩))

theorem a'_mem_H (i : Fin K) : E.a' i ∈ E.H :=
  Subgroup.subset_closure (Or.inl (Or.inr ⟨Sum.inl i, rfl⟩))

include hH in
theorem starA_mem (i : Fin K) {y : G} (hy : y ∈ N) : E.starA i y ∈ N :=
  N.mul_mem (N.mul_mem (N.mul_mem hy (E.conj_mem hH (E.a_mem_H i) hy))
    (E.conj_inv_mem hH (E.a_mem_H i) hy)) (E.conj_inv_mem hH (E.a'_mem_H i) hy)

include hH in
theorem starFix_mem (μ : Option (Fin K)) {y : G} (hy : y ∈ N) : E.starFix μ y ∈ N :=
  N.mul_mem hy (E.conj_mem hH (E.A_mem_H μ) hy)

theorem mul_four {p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : G} (h₁ : Commute q₁ p₂) (h₂ : Commute (q₁ * q₂) p₃)
    (h₃ : Commute (q₁ * q₂ * q₃) p₄) :
    p₁ * q₁ * (p₂ * q₂) * (p₃ * q₃) * (p₄ * q₄) = p₁ * p₂ * p₃ * p₄ * (q₁ * q₂ * q₃ * q₄) := by
  rw [h₁.mul_mul_mul_comm, h₂.mul_mul_mul_comm, h₃.mul_mul_mul_comm]

include hN hH in
theorem starA_mul (i : Fin K) {y z : G} (hy : y ∈ N) (hz : z ∈ N) :
    E.starA i (y * z) = E.starA i y * E.starA i z := by
  have m₁ := E.conj_mem hH (E.a_mem_H i) hy
  have m₂ := E.conj_inv_mem hH (E.a_mem_H i) hy
  have m₃ := E.conj_inv_mem hH (E.a'_mem_H i) hy
  have n₁ := E.conj_mem hH (E.a_mem_H i) hz
  have n₂ := E.conj_inv_mem hH (E.a_mem_H i) hz
  simp only [starA, map_mul]
  exact mul_four (hN _ hz _ m₁) (hN _ (N.mul_mem hz n₁) _ m₂)
    (hN _ (N.mul_mem (N.mul_mem hz n₁) n₂) _ m₃)

include hN hH in
theorem starFix_mul (μ : Option (Fin K)) {y z : G} (hy : y ∈ N) (hz : z ∈ N) :
    E.starFix μ (y * z) = E.starFix μ y * E.starFix μ z := by
  simp only [starFix, map_mul]
  rw [mul_assoc y, ← mul_assoc z, (hN _ hz _ (E.conj_mem hH (E.A_mem_H μ) hy)).eq]
  simp only [mul_assoc]

theorem map_starA {φ : G → G}
    (hφ : ∀ y ∈ N, ∀ z ∈ N, φ (y * z) = φ y * φ z) (i : Fin K)
    (h₁ : ∀ y, φ (MulAut.conj (E.a i) y) = MulAut.conj (E.a i) (φ y))
    (h₂ : ∀ y, φ ((MulAut.conj (E.a i))⁻¹ y) = (MulAut.conj (E.a i))⁻¹ (φ y))
    (h₃ : ∀ y, φ ((MulAut.conj (E.a' i))⁻¹ y) = (MulAut.conj (E.a' i))⁻¹ (φ y))
    (hH' : E.H ≤ Subgroup.normalizer (N : Set G)) {y : G} (hy : y ∈ N) :
    φ (E.starA i y) = E.starA i (φ y) := by
  have m₁ := E.conj_mem hH' (E.a_mem_H i) hy
  have m₂ := E.conj_inv_mem hH' (E.a_mem_H i) hy
  have m₃ := E.conj_inv_mem hH' (E.a'_mem_H i) hy
  simp only [starA]
  rw [hφ _ (N.mul_mem (N.mul_mem hy m₁) m₂) _ m₃, hφ _ (N.mul_mem hy m₁) _ m₂, hφ _ hy _ m₁,
    h₁, h₂, h₃]

end Normal


theorem starA_conj_inv {g : G} {i : Fin K} (h₁ : Commute (MulAut.conj g) (MulAut.conj (E.a i)))
    (h₂ : Commute (MulAut.conj g) (MulAut.conj (E.a' i))) (y : G) :
    E.starA i ((MulAut.conj g)⁻¹ y) = (MulAut.conj g)⁻¹ (E.starA i y) := by
  have k := E.starA_conj (g := g⁻¹) (by rw [map_inv]; exact h₁.inv_left)
    (by rw [map_inv]; exact h₂.inv_left) y
  rwa [map_inv] at k

theorem starFix_conj_inv {g : G} {μ : Option (Fin K)}
    (h : Commute (MulAut.conj g) (MulAut.conj (E.A μ))) (y : G) :
    E.starFix μ ((MulAut.conj g)⁻¹ y) = (MulAut.conj g)⁻¹ (E.starFix μ y) := by
  have k := E.starFix_conj (g := g⁻¹) (by rw [map_inv]; exact h.inv_left) y
  rwa [map_inv] at k

theorem starA_one (i : Fin K) : E.starA i 1 = 1 := by simp [starA]

theorem starFix_one (μ : Option (Fin K)) : E.starFix μ 1 = 1 := by simp [starFix]

abbrev Normal : Subgroup G := Subgroup.closure E.normalPart

theorem H_le : E.H ≤ Subgroup.normalizer (E.Normal : Set G) :=
  CommutationRelations.H_le_normalizer

def sA (i : Fin K) (y : E.Normal) : E.Normal := ⟨E.starA i y, E.starA_mem E.H_le i y.2⟩

def sS (μ : Option (Fin K)) (y : E.Normal) : E.Normal :=
  ⟨E.starFix μ y, E.starFix_mem E.H_le μ y.2⟩

theorem iterate_sA_val (i : Fin K) (k : ℕ) (y : E.Normal) :
    (((E.sA i)^[k] y : E.Normal) : G) = (E.starA i)^[k] y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    rfl

theorem compList_one {α : Type*} [One α] {f : Fin K → α → α} (h : ∀ i, f i 1 = 1)
    (L : List (Fin K)) : compList f L 1 = 1 := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [compList_cons, Function.comp_apply, ih, h]

def restrict (m : ℕ → ℕ) : Fin K → ℕ := fun c => m c.val

theorem restrict_update (m : ℕ → ℕ) (κ : Fin K) (v : ℕ) :
    restrict (Function.update m κ.val v) = Function.update (restrict m) κ v := by
  funext k
  by_cases h : k = κ
  · subst h
    simp [restrict]
  · have h' : k.val ≠ κ.val := fun e => h (Fin.ext e)
    simp [restrict, Function.update_of_ne h, Function.update_of_ne h']

def pw (m : Fin K → ℕ) : E.Normal → E.Normal :=
  compList (fun c => (E.sA c)^[m c]) (List.finRange K)

def fixN : E.Normal → E.Normal := compList (fun c => E.sS (some c)) (List.finRange K)

namespace MachineRelations

variable {E} {P : Program}

def xN (hR : E.MachineRelations P) (q : ℕ) : E.Normal :=
  ⟨E.X q, hR.toCommutationRelations.x_mem_normalPart q {none}⟩

def w (hR : E.MachineRelations P) (c : Config) : E.Normal :=
  E.fixN (E.pw (restrict c.2) (hR.xN c.1))

variable (hR : E.MachineRelations P)

include hR

theorem sA_comm (i j : Fin K) : Function.Commute (E.sA i) (E.sA j) := fun y => by
  have hc := hR.toCommutationRelations
  apply Subtype.ext
  show E.starA i (E.starA j y) = E.starA j (E.starA i y)
  exact E.map_starA (φ := E.starA i)
    (fun y hy z hz => E.starA_mul hc.commute_closure_normalPart E.H_le i hy hz) j
    (fun z => E.starA_conj (hc.gen_gen (Sum.inl j) (Sum.inl i))
      (hc.gen_gen' (Sum.inl j) (Sum.inl i)) z)
    (fun z => E.starA_conj_inv (hc.gen_gen (Sum.inl j) (Sum.inl i))
      (hc.gen_gen' (Sum.inl j) (Sum.inl i)) z)
    (fun z => E.starA_conj_inv (hc.gen_gen' (Sum.inl i) (Sum.inl j)).symm
      (hc.gen'_gen' (Sum.inl j) (Sum.inl i)) z) E.H_le y.2

theorem sS_sA_comm {μ : Option (Fin K)} {i : Fin K} (hμ : some i ≠ μ) :
    Function.Commute (E.sS μ) (E.sA i) := fun y => by
  have hc := hR.toCommutationRelations
  apply Subtype.ext
  show E.starFix μ (E.starA i y) = E.starA i (E.starFix μ y)
  have h₁ : Commute (MulAut.conj (E.a i)) (MulAut.conj (E.A μ)) :=
    ((hc.A_gen μ (Sum.inl i) hμ).map MulAut.conj).symm
  have h₂ : Commute (MulAut.conj (E.a' i)) (MulAut.conj (E.A μ)) :=
    ((hc.A_gen' μ (Sum.inl i) hμ).map MulAut.conj).symm
  exact E.map_starA (fun y hy z hz => E.starFix_mul hc.commute_closure_normalPart E.H_le μ hy hz)
    i (fun z => E.starFix_conj h₁ z) (fun z => E.starFix_conj_inv h₁ z)
    (fun z => E.starFix_conj_inv h₂ z) E.H_le y.2

theorem sS_comm (μ ν : Option (Fin K)) : Function.Commute (E.sS μ) (E.sS ν) := fun y => by
  have hc := hR.toCommutationRelations
  apply Subtype.ext
  show E.starFix μ (E.starFix ν y) = E.starFix ν (E.starFix μ y)
  have hA : Commute (MulAut.conj (E.A ν)) (MulAut.conj (E.A μ)) := (hc.A_A ν μ).map MulAut.conj
  rw [show E.starFix ν (y : G) = y * MulAut.conj (E.A ν) y from rfl,
    E.starFix_mul hc.commute_closure_normalPart E.H_le μ y.2
      (E.conj_mem E.H_le (E.A_mem_H ν) y.2), E.starFix_conj hA]
  rfl

theorem commute_iterate (m : Fin K → ℕ) (i j : Fin K) :
    Function.Commute ((E.sA i)^[m i]) ((E.sA j)^[m j]) :=
  (hR.sA_comm i j).iterate_iterate _ _

theorem pw_update (m : Fin K → ℕ) (κ : Fin K) :
    E.pw (Function.update m κ (m κ + 1)) = E.sA κ ∘ E.pw m := by
  have hκ : κ ∈ List.finRange K := List.mem_finRange κ
  have e₁ : E.pw (Function.update m κ (m κ + 1)) =
      compList (fun c => (E.sA c)^[m c]) ((List.finRange K).erase κ) ∘ (E.sA κ)^[m κ + 1] := by
    unfold pw
    rw [compList_erase (hR.commute_iterate (Function.update m κ (m κ + 1))) hκ]
    refine congrArg₂ (· ∘ ·) (compList_congr fun i hi => ?_) ?_
    · have hne : i ≠ κ := ((List.nodup_finRange K).mem_erase_iff.mp hi).1
      rw [Function.update_of_ne hne]
    · show (E.sA κ)^[Function.update m κ (m κ + 1) κ] = _
      rw [Function.update_self]
  have e₂ : E.pw m = compList (fun c => (E.sA c)^[m c]) ((List.finRange K).erase κ) ∘
      (E.sA κ)^[m κ] := compList_erase (hR.commute_iterate m) hκ
  have hcomm : Function.Commute (E.sA κ)
      (compList (fun c => (E.sA c)^[m c]) ((List.finRange K).erase κ)) :=
    (commute_compList fun i _ => ((hR.sA_comm κ i).iterate_right (m i)).symm).symm
  rw [e₁, e₂, Function.iterate_succ']
  funext y
  simp only [Function.comp_apply]
  exact (hcomm _).symm

theorem pw_comm_sA (m : Fin K → ℕ) (κ : Fin K) : Function.Commute (E.pw m) (E.sA κ) :=
  commute_compList fun i _ => (hR.sA_comm i κ).iterate_left (m i)

theorem pw_comm_sS (m : Fin K → ℕ) (κ : Fin K) (hm : m κ = 0) :
    Function.Commute (E.pw m) (E.sS (some κ)) :=
  commute_compList (f := fun c => (E.sA c)^[m c]) fun i _ => by
    show Function.Commute ((E.sA i)^[m i]) (E.sS (some κ))
    by_cases h : i = κ
    · subst h
      rw [hm]
      exact Function.Commute.id_left
    · exact ((hR.sS_sA_comm (fun e => h (Option.some.inj e))).symm).iterate_left (m i)

theorem fixN_erase (κ : Fin K) :
    E.fixN = compList (fun c => E.sS (some c)) ((List.finRange K).erase κ) ∘ E.sS (some κ) :=
  compList_erase (fun i j => hR.sS_comm (some i) (some j)) (List.mem_finRange κ)

end MachineRelations

end MachineElements

namespace MachineElements

variable {K : ℕ} {G : Type*} [Group G] {E : MachineElements K G}

namespace MachineRelations

variable {P : Program} (hR : E.MachineRelations P)

include hR

theorem w_step (hP : WellFormed P K) {c d : Config} (h : Step P c d) : hR.w c = hR.w d := by
  obtain ⟨q, m⟩ := c
  cases q with
  | zero => rw [Step, step_zero] at h; simp at h
  | succ q =>
    rw [Step, step_succ] at h
    cases hq : P[q]? with
    | none => rw [hq] at h; simp at h
    | some ins =>
      rw [hq] at h
      cases Option.some.inj h
      have hwf := hP ins (List.mem_of_getElem? hq)
      cases ins with
      | inc c₀ j =>
        have hc : c₀ < K := hwf.1
        set κ : Fin K := ⟨c₀, hc⟩
        have hx : hR.xN (q + 1) = E.sA κ (hR.xN j) := Subtype.ext (hR.inc q c₀ j hc hq)
        show E.fixN (E.pw (restrict m) (hR.xN (q + 1))) =
          E.fixN (E.pw (restrict (Function.update m κ.val (m κ.val + 1))) (hR.xN j))
        rw [hx, restrict_update, show m κ.val = restrict m κ from rfl, hR.pw_update,
          Function.comp_apply, (hR.pw_comm_sA _ κ) (hR.xN j)]
      | dec c₀ j l =>
        have hc : c₀ < K := hwf.1
        set κ : Fin K := ⟨c₀, hc⟩
        by_cases hm : m c₀ = 0
        · show E.fixN (E.pw (restrict m) (hR.xN (q + 1))) =
            hR.w (Instr.apply (.dec c₀ j l) m)
          simp only [Instr.apply, hm, ↓reduceIte]
          show E.fixN (E.pw (restrict m) (hR.xN (q + 1))) =
            E.fixN (E.pw (restrict m) (hR.xN l))
          have hz : restrict m κ = 0 := hm
          rw [hR.fixN_erase κ, Function.comp_apply, Function.comp_apply,
            ← (hR.pw_comm_sS _ κ hz) (hR.xN (q + 1)), ← (hR.pw_comm_sS _ κ hz) (hR.xN l),
            show E.sS (some κ) (hR.xN (q + 1)) = E.sS (some κ) (hR.xN l) from
              Subtype.ext (hR.dec_zero q c₀ j l hc hq)]
        · show E.fixN (E.pw (restrict m) (hR.xN (q + 1))) =
            hR.w (Instr.apply (.dec c₀ j l) m)
          simp only [Instr.apply, hm, ↓reduceIte]
          show E.fixN (E.pw (restrict m) (hR.xN (q + 1))) =
            E.fixN (E.pw (restrict (Function.update m c₀ (m c₀ - 1))) (hR.xN j))
          set m' := Function.update m c₀ (m c₀ - 1) with hm'def
          have hm' : m = Function.update m' κ.val (restrict m' κ + 1) := by
            show m = Function.update m' c₀ (m' c₀ + 1)
            rw [hm'def, Function.update_self, Function.update_idem,
              Nat.sub_add_cancel (Nat.pos_of_ne_zero hm), Function.update_eq_self]
          have hx : E.sA κ (hR.xN (q + 1)) = hR.xN j := Subtype.ext (hR.dec_pos q c₀ j l hc hq)
          conv_lhs => rw [hm']
          rw [restrict_update, hR.pw_update, Function.comp_apply,
            ← (hR.pw_comm_sA _ κ) (hR.xN (q + 1)), hx]

theorem w_eq_one (hP : WellFormed P K) {c : Config} (h : Halts P c) (hc : c.1 ≤ P.length) :
    hR.w c = 1 := by
  obtain ⟨d, hcd, hd⟩ := h
  revert hc
  induction hcd using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro hc
    have h0 : d.1 = 0 := eq_zero_of_step_eq_none hc hd
    obtain ⟨q, m⟩ := d
    simp only at h0
    subst h0
    have hx : hR.xN 0 = 1 := Subtype.ext hR.halt
    have h1 : ∀ i, (E.sA i)^[restrict m i] 1 = 1 := fun i =>
      Subtype.ext ((E.iterate_sA_val i _ 1).trans (Function.iterate_fixed (E.starA_one i) _))
    have h2 : ∀ i : Fin K, E.sS (some i) 1 = 1 := fun i => Subtype.ext (E.starFix_one _)
    show E.fixN (E.pw (restrict m) (hR.xN 0)) = 1
    rw [hx]
    unfold pw fixN
    rw [compList_one h1, compList_one h2]
  | head hstep _ ih =>
    intro hc
    rw [hR.w_step hP hstep]
    exact ih (step_fst_le hP hstep)

theorem w_val (c : Config) : (hR.w c : G) = E.fixAll (E.starPow (restrict c.2) (E.X c.1)) := by
  unfold w fixN pw fixAll starPow
  rw [compList_map (f := fun i => E.starFix (some i)) (f' := fun i => E.sS (some i))
      Subtype.val (fun i y => rfl),
    compList_map (f := fun i => (E.starA i)^[restrict c.2 i])
      (f' := fun i => (E.sA i)^[restrict c.2 i]) Subtype.val
      (fun i y => E.iterate_sA_val i _ y)]
  rfl

theorem designated_eq_one (hP : WellFormed P K) (hlen : 1 ≤ P.length) (n : ℕ)
    (h : Halts P (1, fun k => if k = 0 then n else 0)) : E.designated n = 1 := by
  have k := hR.w_val (1, fun k => if k = 0 then n else 0)
  rw [hR.w_eq_one hP h hlen] at k
  exact k.symm

end MachineRelations

end MachineElements

end B0127.Groups
