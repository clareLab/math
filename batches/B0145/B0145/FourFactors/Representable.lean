module

public import B0145.FourFactors.Dual
public import B0017.SevenSubgroups
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0145.FourFactors

open B0017.Statements

noncomputable section

variable {I : Type}

theorem logIndex_empty {G : Type} [AddCommGroup G] (p : ℕ) (H : I → AddSubgroup G) :
    logIndex p H ∅ = 0 := by
  simp [logIndex]

theorem mem_inf_submodule {p : ℕ} {M : Type} [AddCommGroup M] [Module (ZMod p) M]
    (U : I → Submodule (ZMod p) M) (s : Finset I) (x : M) :
    x ∈ s.inf (fun i => (U i).toAddSubgroup) ↔ ∀ i ∈ s, x ∈ U i := by
  rw [Finset.inf_eq_iInf]
  simp only [AddSubgroup.mem_iInf, Submodule.mem_toAddSubgroup]

theorem representable_zero (p : ℕ) : IsRepresentable p (0 : Finset I → ℝ) := by
  refine ⟨Unit, inferInstance, inferInstance, inferInstance, fun _ => ⊤, ?_⟩
  funext s
  have one : ∀ (X : Type) [Subsingleton X] [Nonempty X], Nat.card X = 1 := fun X _ _ =>
    Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
  rw [Pi.zero_apply, logIndex, one, one, sub_self, zero_div]

theorem log_card_mul {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] :
    Real.log ((Nat.card X * Nat.card Y : ℕ) : ℝ) =
      Real.log (Nat.card X) + Real.log (Nat.card Y) := by
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (Nat.card_pos (α := X)).ne')
    (by exact_mod_cast (Nat.card_pos (α := Y)).ne')]

theorem representable_add {p : ℕ} {f g : Finset I → ℝ} (hf : IsRepresentable p f)
    (hg : IsRepresentable p g) : IsRepresentable p (f + g) := by
  obtain ⟨M, _, _, _, U, rfl⟩ := hf
  obtain ⟨M', _, _, _, U', rfl⟩ := hg
  refine ⟨M × M', inferInstance, inferInstance, inferInstance, fun i => (U i).prod (U' i), ?_⟩
  funext s
  have fwd : ∀ x : ↥(s.inf fun i => ((U i).prod (U' i)).toAddSubgroup),
      x.1.1 ∈ s.inf (fun i => (U i).toAddSubgroup) ∧
        x.1.2 ∈ s.inf (fun i => (U' i).toAddSubgroup) := fun x => by
    have h := (mem_inf_submodule _ s x.1).mp x.2
    exact ⟨(mem_inf_submodule _ s _).mpr fun i hi => (Submodule.mem_prod.mp (h i hi)).1,
      (mem_inf_submodule _ s _).mpr fun i hi => (Submodule.mem_prod.mp (h i hi)).2⟩
  have bwd : ∀ y : ↥(s.inf fun i => (U i).toAddSubgroup) ×
      ↥(s.inf fun i => (U' i).toAddSubgroup),
      (y.1.1, y.2.1) ∈ s.inf (fun i => ((U i).prod (U' i)).toAddSubgroup) := fun y =>
    (mem_inf_submodule _ s _).mpr fun i hi => Submodule.mem_prod.mpr
      ⟨(mem_inf_submodule _ s _).mp y.1.2 i hi, (mem_inf_submodule _ s _).mp y.2.2 i hi⟩
  have card : Nat.card ↥(s.inf fun i => ((U i).prod (U' i)).toAddSubgroup) =
      Nat.card ↥(s.inf fun i => (U i).toAddSubgroup) *
        Nat.card ↥(s.inf fun i => (U' i).toAddSubgroup) := by
    rw [← Nat.card_prod]
    exact Nat.card_congr
      { toFun := fun x => (⟨x.1.1, (fwd x).1⟩, ⟨x.1.2, (fwd x).2⟩)
        invFun := fun y => ⟨(y.1.1, y.2.1), bwd y⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  simp only [logIndex, Pi.add_apply]
  rw [card, Nat.card_prod, log_card_mul, log_card_mul]
  ring

theorem representable_sum {p : ℕ} (T : Finset ℕ) (f : ℕ → Finset I → ℝ)
    (h : ∀ k ∈ T, IsRepresentable p (f k)) : IsRepresentable p (∑ k ∈ T, f k) := by
  induction T using Finset.induction_on with
  | empty => simpa using representable_zero p
  | @insert k T hk ih =>
    rw [Finset.sum_insert hk]
    exact representable_add (h k (Finset.mem_insert_self k T))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem representable_indicator [DecidableEq I] (i : I) (e : ℕ) :
    IsRepresentable 2 fun s : Finset I => if i ∈ s then (e : ℝ) else 0 := by
  refine ⟨Fin e → ZMod 2, inferInstance, inferInstance, inferInstance,
    fun j => if j = i then ⊥ else ⊤, ?_⟩
  funext s
  by_cases hi : i ∈ s
  · have : s.inf (fun j => ((if j = i then ⊥ else ⊤ : Submodule (ZMod 2) (Fin e → ZMod 2))
        ).toAddSubgroup) = ⊥ := by
      refine eq_bot_iff.mpr fun x hx => ?_
      have := (mem_inf_submodule _ s x).mp hx i hi
      simpa using this
    rw [ite_eq_left hi, logIndex, this, AddSubgroup.card_bot, Nat.cast_one, Real.log_one, sub_zero,
      Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow,
      Real.log_pow, mul_div_assoc,
      div_self (Real.log_pos (by norm_num : (1 : ℝ) < (2 : ℕ))).ne', mul_one]
  · have : s.inf (fun j => ((if j = i then ⊥ else ⊤ : Submodule (ZMod 2) (Fin e → ZMod 2))
        ).toAddSubgroup) = ⊤ := by
      refine eq_top_iff.mpr fun x _ => (mem_inf_submodule _ s x).mpr fun j hj => ?_
      rw [ite_eq_right (fun e : j = i => hi (e ▸ hj))]
      exact Submodule.mem_top
    rw [ite_eq_right hi, logIndex, this, AddSubgroup.card_top, sub_self, zero_div]

theorem representable_linear [Fintype I] [DecidableEq I] (e : I → ℕ) :
    IsRepresentable 2 fun s : Finset I => ∑ i ∈ s, (e i : ℝ) := by
  classical
  have eq : (fun s : Finset I => ∑ i ∈ s, (e i : ℝ)) =
      ∑ i : I, fun s : Finset I => if i ∈ s then (e i : ℝ) else 0 := by
    funext s
    rw [Finset.sum_apply, ← Finset.sum_filter]
    congr 1
    ext i
    simp
  rw [eq]
  have key : ∀ T : Finset I,
      IsRepresentable 2 (∑ i ∈ T, fun s : Finset I => if i ∈ s then (e i : ℝ) else 0) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa using representable_zero 2
    | @insert k T hk ih =>
      rw [Finset.sum_insert hk]
      exact representable_add (representable_indicator k (e k)) ih
  exact key Finset.univ

theorem exponent_addChar {X : Type} [AddCommGroup X] (p : ℕ) (h : ∀ x : X, p • x = 0)
    (ψ : AddChar X ℂ) : p • ψ = 0 := by
  ext x
  change ψ x ^ p = 1
  rw [← AddChar.map_nsmul_eq_pow, h, AddChar.map_zero_eq_one]

theorem representable_dual [Fintype I] [DecidableEq I] {p : ℕ} {f : Finset I → ℝ}
    (hf : IsRepresentable p f) : IsRepresentable p (dualFunction f) := by
  obtain ⟨M, _, _, _, U, rfl⟩ := hf
  have hM : ∀ x : M, p • x = 0 := fun x => by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
  rw [← logIndex_dualFamily]
  have hP : ∀ x : ∀ i, M ⧸ (U i).toAddSubgroup, p • x = 0 := fun x => funext fun i => by
    obtain ⟨g, hg⟩ := QuotientAddGroup.mk_surjective (x i)
    change p • x i = 0
    rw [← hg, ← QuotientAddGroup.mk_nsmul, hM, QuotientAddGroup.mk_zero]
  exact B0017.Z4Cube.of_exponent _ fun ψ => Subtype.ext (exponent_addChar p hP ψ.1)

theorem dual_inversion [Fintype I] [DecidableEq I] (h f g : Finset I → ℝ) (h0 : h ∅ = 0)
    (eq : dualFunction h = f + g) :
    h = (fun s => ∑ i ∈ s, (h Finset.univ - h (Finset.univ \ {i}))) + dualFunction f +
      dualFunction g := by
  funext s
  have key : ∀ t, f t + g t = dualFunction h t := fun t => (congrFun eq t).symm
  simp only [Pi.add_apply, dualFunction]
  have k1 : ∑ i ∈ s, f {i} + ∑ i ∈ s, g {i} =
      ∑ i ∈ s, h {i} + ∑ i ∈ s, h (Finset.univ \ {i}) - ∑ i ∈ s, h Finset.univ := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [key {i}, dualFunction, Finset.sum_singleton]
  have k2 : f (Finset.univ \ s) + g (Finset.univ \ s) =
      ∑ i ∈ Finset.univ \ s, h {i} + h s - h Finset.univ := by
    rw [key, dualFunction, Finset.sdiff_sdiff_eq_self (Finset.subset_univ s)]
  have k3 : f Finset.univ + g Finset.univ = ∑ i, h {i} - h Finset.univ := by
    rw [key, dualFunction, Finset.sdiff_self, h0, add_zero]
  have k4 : ∑ i ∈ s, (h Finset.univ - h (Finset.univ \ {i})) =
      ∑ i ∈ s, h Finset.univ - ∑ i ∈ s, h (Finset.univ \ {i}) := by
    rw [Finset.sum_sub_distrib]
  have split : ∑ i, h {i} = ∑ i ∈ s, h {i} + ∑ i ∈ Finset.univ \ s, h {i} := by
    rw [← Finset.sum_sdiff (Finset.subset_univ s)]
    ring
  linarith

end

end B0145.FourFactors
