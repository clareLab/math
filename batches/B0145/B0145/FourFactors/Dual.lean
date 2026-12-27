module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Algebra.BigOperators.Pi
public import B0017.Statements.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0145.FourFactors

open B0017.Statements

noncomputable section

section Annihilator

variable {A : Type} [AddCommGroup A] [Finite A]

def annihilator (B : AddSubgroup A) : AddSubgroup (AddChar A ℂ) where
  carrier := {ψ | ∀ b ∈ B, ψ b = 1}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {ψ χ} hψ hχ b hb => by
    change ψ b * χ b = 1
    rw [hψ b hb, hχ b hb, one_mul]
  neg_mem' := fun {ψ} hψ b hb => by
    change ψ (-b) = 1
    exact hψ _ (B.neg_mem hb)

omit [Finite A] in
theorem mem_annihilator {B : AddSubgroup A} {ψ : AddChar A ℂ} :
    ψ ∈ annihilator B ↔ ∀ b ∈ B, ψ b = 1 := Iff.rfl

def annihilatorEquiv (B : AddSubgroup A) : annihilator B ≃ AddChar (A ⧸ B) ℂ where
  toFun ψ := AddChar.toAddMonoidHomEquiv.symm
    (QuotientAddGroup.lift B (AddChar.toAddMonoidHom ψ.1) fun b hb => ψ.2 b hb)
  invFun χ := ⟨χ.compAddMonoidHom (QuotientAddGroup.mk' B), fun b hb => by
    rw [AddChar.compAddMonoidHom_apply, QuotientAddGroup.mk'_apply,
      (QuotientAddGroup.eq_zero_iff b).mpr hb, AddChar.map_zero_eq_one]⟩
  left_inv ψ := Subtype.ext (AddChar.ext _ _ fun _ => rfl)
  right_inv χ := AddChar.ext _ _ fun q => QuotientAddGroup.induction_on q fun _ => rfl

theorem card_addChar (X : Type) [AddCommGroup X] [Finite X] :
    Nat.card (AddChar X ℂ) = Nat.card X := by
  have := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card, AddChar.card_eq, Nat.card_eq_fintype_card]

theorem card_annihilator (B : AddSubgroup A) :
    Nat.card (annihilator B) * Nat.card B = Nat.card A := by
  rw [Nat.card_congr (annihilatorEquiv B), card_addChar,
    ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup]

omit [Finite A] in
theorem annihilator_sup (X Y : AddSubgroup A) :
    annihilator (X ⊔ Y) = annihilator X ⊓ annihilator Y := by
  ext ψ
  rw [AddSubgroup.mem_inf, mem_annihilator, mem_annihilator, mem_annihilator]
  constructor
  · intro h
    exact ⟨fun x hx => h x (AddSubgroup.mem_sup_left hx),
      fun y hy => h y (AddSubgroup.mem_sup_right hy)⟩
  · rintro ⟨hx, hy⟩ b hb
    obtain ⟨x, hxm, y, hym, rfl⟩ := AddSubgroup.mem_sup.mp hb
    rw [AddChar.map_add_eq_mul, hx x hxm, hy y hym, one_mul]

end Annihilator

section Family

variable {N G : Type} [Fintype N] [DecidableEq N] [AddCommGroup G] [Finite G]
  (H : N → AddSubgroup G)

def diagonal : G →+ (∀ i, G ⧸ H i) := AddMonoidHom.pi fun i => QuotientAddGroup.mk' (H i)

def supported (s : Finset N) : AddSubgroup (∀ i, G ⧸ H i) where
  carrier := {x | ∀ i ∉ s, x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {x y} hx hy i hi => by
    change x i + y i = 0
    rw [hx i hi, hy i hi, add_zero]
  neg_mem' := fun {x} hx i hi => by
    change -x i = 0
    rw [hx i hi, neg_zero]

def dualAmbient : AddSubgroup (AddChar (∀ i, G ⧸ H i) ℂ) := annihilator (diagonal H).range

def dualFamily (i : N) : AddSubgroup (dualAmbient H) :=
  (annihilator (supported H {i})).comap (dualAmbient H).subtype

def dualFunction (h : Finset N → ℝ) (s : Finset N) : ℝ :=
  ∑ i ∈ s, h {i} + h (Finset.univ \ s) - h Finset.univ

omit [Finite G] in
theorem mem_supported_sum {s : Finset N} {x : ∀ i, G ⧸ H i} (hx : x ∈ supported H s) :
    x = ∑ i ∈ s, Pi.single i (x i) := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  refine (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => ?_).symm
  rw [hx i hi, Pi.single_zero]

omit [Fintype N] [Finite G] in
theorem single_mem_supported {s : Finset N} {i : N} (hi : i ∈ s) (q : G ⧸ H i) :
    Pi.single i q ∈ supported H s := fun j hj => by
  have hne : j ≠ i := fun e => hj (by rw [e]; exact hi)
  exact Function.update_of_ne (β := fun k => G ⧸ H k) hne q 0

theorem char_sum {A ι : Type} [AddCommGroup A] (ψ : AddChar A ℂ) (s : Finset ι) (f : ι → A) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, AddChar.map_zero_eq_one]
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.prod_insert hk, AddChar.map_add_eq_mul, ih]

omit [Finite G] in
theorem mem_inf_dualFamily (s : Finset N) (ψ : dualAmbient H) :
    ψ ∈ s.inf (dualFamily H) ↔ ψ.1 ∈ annihilator (supported H s) := by
  rw [Finset.inf_eq_iInf]
  simp only [AddSubgroup.mem_iInf, dualFamily, AddSubgroup.mem_comap, AddSubgroup.subtype_apply,
    mem_annihilator]
  constructor
  · intro h x hx
    rw [mem_supported_sum H hx, char_sum]
    refine Finset.prod_eq_one fun i hi => h i hi _ ?_
    exact single_mem_supported H (Finset.mem_singleton_self i) _
  · intro h i hi x hx
    exact h x fun j hj => hx j fun hj' => hj (by rw [Finset.mem_singleton.mp hj']; exact hi)

omit [Finite G] in
theorem card_inf_dualFamily (s : Finset N) :
    Nat.card ↥(s.inf (dualFamily H)) =
      Nat.card ↥(annihilator ((diagonal H).range ⊔ supported H s)) := by
  have fwd : ∀ ψ : dualAmbient H, ψ ∈ s.inf (dualFamily H) →
      ψ.1 ∈ annihilator ((diagonal H).range ⊔ supported H s) := fun ψ h => by
    rw [annihilator_sup]
    exact ⟨ψ.2, (mem_inf_dualFamily H s ψ).mp h⟩
  have amb : ∀ ψ, ψ ∈ annihilator ((diagonal H).range ⊔ supported H s) → ψ ∈ dualAmbient H :=
    fun ψ h => by
      rw [annihilator_sup] at h
      exact h.1
  have bwd : ∀ ψ (h : ψ ∈ annihilator ((diagonal H).range ⊔ supported H s)),
      (⟨ψ, amb ψ h⟩ : dualAmbient H) ∈ s.inf (dualFamily H) := fun ψ h => by
    rw [mem_inf_dualFamily]
    rw [annihilator_sup] at h
    exact h.2
  exact Nat.card_congr
    { toFun := fun ψ => ⟨ψ.1.1, fwd ψ.1 ψ.2⟩
      invFun := fun ψ => ⟨⟨ψ.1, amb ψ.1 ψ.2⟩, bwd ψ.1 ψ.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem card_range_mul {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Finite X] (f : X →+ Y) :
    Nat.card f.range * Nat.card f.ker = Nat.card X := by
  rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv,
    ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup]

omit [Finite G] in
theorem ker_diagonal (s : Finset N) (g : G) :
    (∀ i ∉ s, diagonal H g i = 0) ↔ g ∈ (Finset.univ \ s).inf H := by
  have app : ∀ i, diagonal H g i = (g : G ⧸ H i) := fun _ => rfl
  rw [Finset.inf_eq_iInf]
  simp only [AddSubgroup.mem_iInf, Finset.mem_sdiff, Finset.mem_univ, true_and, app,
    QuotientAddGroup.eq_zero_iff]

omit [DecidableEq N] in
theorem card_diagonal :
    Nat.card (diagonal H).range * Nat.card ↥(Finset.univ.inf H) = Nat.card G := by
  have eq : (diagonal H).ker = Finset.univ.inf H := by
    ext g
    have app : ∀ i, diagonal H g i = (g : G ⧸ H i) := fun _ => rfl
    rw [AddMonoidHom.mem_ker, funext_iff, Finset.inf_eq_iInf]
    simp only [AddSubgroup.mem_iInf, Finset.mem_univ, forall_const, app, Pi.zero_apply,
      QuotientAddGroup.eq_zero_iff]
  rw [← eq]
  exact card_range_mul _

def sumMap (s : Finset N) : G × supported H s →+ (∀ i, G ⧸ H i) :=
  (diagonal H).coprod (supported H s).subtype

omit [Fintype N] [DecidableEq N] [Finite G] in
theorem range_sumMap (s : Finset N) :
    (sumMap H s).range = (diagonal H).range ⊔ supported H s := by
  ext x
  constructor
  · rintro ⟨⟨g, y⟩, rfl⟩
    exact AddSubgroup.mem_sup.mpr ⟨_, ⟨g, rfl⟩, y.1, y.2, rfl⟩
  · intro hx
    obtain ⟨_, ⟨g, rfl⟩, y, hy, rfl⟩ := AddSubgroup.mem_sup.mp hx
    exact ⟨(g, ⟨y, hy⟩), rfl⟩

omit [Finite G] in
theorem card_ker_sumMap (s : Finset N) :
    Nat.card (sumMap H s).ker = Nat.card ↥((Finset.univ \ s).inf H) := by
  have sum_zero : ∀ z : (sumMap H s).ker,
      diagonal H z.1.1 + (z.1.2 : ∀ i, G ⧸ H i) = 0 := fun z => AddMonoidHom.mem_ker.mp z.2
  have fwd : ∀ z : (sumMap H s).ker, z.1.1 ∈ (Finset.univ \ s).inf H := fun z => by
    rw [← ker_diagonal]
    intro i hi
    have h := congrFun (sum_zero z) i
    change diagonal H z.1.1 i + (z.1.2 : ∀ i, G ⧸ H i) i = 0 at h
    rw [z.1.2.2 i hi, add_zero] at h
    exact h
  have neg_mem : ∀ g : ↥((Finset.univ \ s).inf H), -diagonal H g.1 ∈ supported H s :=
    fun g i hi => by
      change -diagonal H g.1 i = 0
      rw [(ker_diagonal H s g.1).mpr g.2 i hi, neg_zero]
  have bwd : ∀ g : ↥((Finset.univ \ s).inf H),
      ((g.1, ⟨-diagonal H g.1, neg_mem g⟩) : G × supported H s) ∈ (sumMap H s).ker := fun g => by
    rw [AddMonoidHom.mem_ker]
    change diagonal H g.1 + -diagonal H g.1 = 0
    rw [add_neg_cancel]
  exact Nat.card_congr
    { toFun := fun z => ⟨z.1.1, fwd z⟩
      invFun := fun g => ⟨_, bwd g⟩
      left_inv := fun z => Subtype.ext (Prod.ext rfl (Subtype.ext
        (neg_eq_of_add_eq_zero_right (sum_zero z))))
      right_inv := fun _ => rfl }

def supportedEquiv (s : Finset N) : supported H s ≃ ∀ i : s, G ⧸ H i where
  toFun x i := x.1 i
  invFun y := ⟨fun i => if h : i ∈ s then y ⟨i, h⟩ else 0, fun i hi => by simp [hi]⟩
  left_inv x := Subtype.ext (funext fun i => by
    by_cases h : i ∈ s
    · simp [h]
    · simp [h, x.2 i h])
  right_inv y := funext fun i => by simp

omit [Fintype N] [Finite G] in
theorem card_supported (s : Finset N) :
    Nat.card (supported H s) = ∏ i ∈ s, Nat.card (G ⧸ H i) := by
  rw [Nat.card_congr (supportedEquiv H s), Nat.card_pi]
  exact Finset.prod_coe_sort s fun i => Nat.card (G ⧸ H i)

theorem card_sup (s : Finset N) :
    Nat.card ↥((diagonal H).range ⊔ supported H s) * Nat.card ↥((Finset.univ \ s).inf H) =
      Nat.card G * ∏ i ∈ s, Nat.card (G ⧸ H i) := by
  rw [← range_sumMap, ← card_ker_sumMap, card_range_mul, Nat.card_prod, card_supported]

theorem logIndex_dualFamily (p : ℕ) :
    logIndex p (dualFamily H) = dualFunction (logIndex p H) := by
  funext s
  have hq : ∀ i, (Nat.card G : ℝ) = Nat.card (G ⧸ H i) * Nat.card (H i) := fun i => by
    exact_mod_cast AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (H i)
  have ann := fun B : AddSubgroup (∀ i, G ⧸ H i) => card_annihilator B
  have d := card_diagonal H
  have c := card_sup H s
  have amb : Nat.card (dualAmbient H) * Nat.card (diagonal H).range =
      Nat.card (∀ i, G ⧸ H i) := ann _
  have ks := ann ((diagonal H).range ⊔ supported H s)
  rw [← card_inf_dualFamily] at ks
  simp only [logIndex, dualFunction, Finset.inf_singleton]
  have lg : ∀ {a b : ℕ}, 0 < a → 0 < b → Real.log ((a * b : ℕ) : ℝ) = Real.log a + Real.log b :=
    fun ha hb => by
      rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast ha.ne') (by exact_mod_cast hb.ne')]
  have p1 := Nat.card_pos (α := dualAmbient H)
  have p2 := Nat.card_pos (α := (diagonal H).range)
  have p3 := Nat.card_pos (α := ↥(s.inf (dualFamily H)))
  have p4 := Nat.card_pos (α := ↥((diagonal H).range ⊔ supported H s))
  have p5 := Nat.card_pos (α := ↥(Finset.univ.inf H))
  have p6 := Nat.card_pos (α := ↥((Finset.univ \ s).inf H))
  have p7 := Nat.card_pos (α := G)
  have e1 := congrArg (fun n : ℕ => Real.log n) amb
  have e2 := congrArg (fun n : ℕ => Real.log n) ks
  have e3 := congrArg (fun n : ℕ => Real.log n) d
  have e4 := congrArg (fun n : ℕ => Real.log n) c
  rw [lg p1 p2] at e1
  rw [lg p3 p4] at e2
  rw [lg p2 p5] at e3
  have pp : 0 < ∏ i ∈ s, Nat.card (G ⧸ H i) :=
    Finset.prod_pos fun i _ => Nat.card_pos
  rw [lg p4 p6, lg p7 pp, Nat.cast_prod, Real.log_prod (fun i _ => by
    exact_mod_cast (Nat.card_pos (α := G ⧸ H i)).ne')] at e4
  have hsum : ∑ i ∈ s, (Real.log (Nat.card G) - Real.log (Nat.card ↥(H i))) / Real.log p =
      (∑ i ∈ s, Real.log (Nat.card (G ⧸ H i))) / Real.log p := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hq i, Real.log_mul (by exact_mod_cast (Nat.card_pos (α := G ⧸ H i)).ne')
      (by exact_mod_cast (Nat.card_pos (α := H i)).ne')]
    ring
  rw [hsum, ← add_div, ← sub_div]
  congr 1
  linarith

end Family

end

end B0145.FourFactors
