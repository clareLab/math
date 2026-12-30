module

public import B0194.Lemmas
public import B0194.Groups.PermutationWreath
public import Mathlib.Topology.Algebra.OpenSubgroup

@[expose] public noncomputable section

namespace B0194

open Filter Topology

universe u v

section

variable {F A B : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Group A] [Group B] [Finite A] [Finite B] {p : ℕ}

theorem IsFreeProP.lift (hF : IsFreeProP p F)
    (hA : ∃ n : ℕ, Nat.card A = p ^ n) (hB : ∃ n : ℕ, Nat.card B = p ^ n)
    (e : A →* B) (he : Function.Surjective e) (q : F →* B)
    (ho : IsOpen (q.ker : Set F)) :
    ∃ r : F →* A, IsOpen (r.ker : Set F) ∧ e.comp r = q := by
  classical
  obtain ⟨X, b, hb, h⟩ := hF.2
  have hq : ∀ᶠ i in cofinite, q (b i) = 1 :=
    hb.eventually (ho.mem_nhds q.ker.one_mem)
  let a : X → A := fun i => if q (b i) = 1 then 1 else (he (q (b i))).choose
  have ha : ∀ᶠ i in cofinite, a i = 1 := hq.mono fun i hi => ite_eq_left hi
  obtain ⟨r, ⟨hr, hrb⟩, -⟩ := h A hA a ha
  refine ⟨r, hr, (h B hB _ hq).unique ⟨?_, ?_⟩ ⟨ho, fun _ => rfl⟩⟩
  · exact Subgroup.isOpen_mono (H₁ := r.ker)
      (fun x hx => show e (r x) = 1 from (congrArg e hx).trans (map_one e)) hr
  intro i
  rw [MonoidHom.comp_apply, hrb]
  by_cases hi : q (b i) = 1
  · simp [a, hi]
  · rw [show a i = _ from ite_eq_right hi]
    exact (he (q (b i))).choose_spec

end

open PermutationWreath

theorem IsFreeProP.lift_subgroup {F Q : Type (max u v)} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] {p : ℕ} (hF : IsFreeProP p F) (H : Subgroup F)
    [Group Q] [Finite Q] (q : F →* Q) (hQ : ∃ n : ℕ, Nat.card Q = p ^ n)
    (ho : IsOpen (q.ker : Set F)) {A B : Type v} [Group A] [Group B] [Finite A] [Finite B]
    (hA : ∃ n : ℕ, Nat.card A = p ^ n) (hB : ∃ n : ℕ, Nat.card B = p ^ n)
    (e : A →* B) (he : Function.Surjective e) (f : H.map q →* B) :
    ∃ g : H →* A, IsOpen (g.ker : Set H) ∧ e.comp g = f.comp (q.subgroupMap H) := by
  let S := H.map q
  let t := (induced S f).comp q
  have ht : IsOpen (t.ker : Set F) := by
    refine Subgroup.isOpen_mono (H₁ := q.ker) ?_ ho
    intro x hx
    exact (congrArg (induced S f) hx).trans (map_one _)
  have : Finite (Wreath S A) := PermutationWreath.finite S
  have : Finite (Wreath S B) := PermutationWreath.finite S
  obtain ⟨r, hr, heq⟩ := hF.lift (card_power S hQ hA) (card_power S hQ hB)
    (PermutationWreath.map S e) (map_surjective S e he) t ht
  have hright (x : F) : (r x).right = q x :=
    congrArg SemidirectProduct.right (DFunLike.congr_fun heq x)
  let g : H →* A :=
    { toFun := fun x => (r x.val).left (origin S)
      map_one' := by
        change (r 1).left (origin S) = 1
        rw [map_one]
        rfl
      map_mul' := by
        intro x y
        change (r (x.val * y.val)).left (origin S) = _
        rw [map_mul]
        change (r x.val).left (origin S) *
          (r y.val).left ((r x.val).right⁻¹ • origin S) = _
        have hm : q x.val ∈ S := ⟨_, x.property, rfl⟩
        rw [hright, smul_origin S (S.inv_mem hm)] }
  refine ⟨g, ?_, ?_⟩
  · refine Subgroup.isOpen_mono (H₁ := r.ker.comap H.subtype) ?_
      (hr.preimage continuous_subtype_val)
    intro x hx
    exact congrArg (fun w : Wreath S A => w.left (origin S)) (show r x.val = 1 from hx)
  ext x
  have h := congrArg (fun w : Wreath S B => w.left (origin S))
    (DFunLike.congr_fun heq x.val)
  exact h.trans (congrArg f (cocycle_origin S (q.subgroupMap H x)))

theorem freeProPLifting : Statements.FreeProPLifting.{u} := by
  intro p _ F _ _ _ hF H Q _ _ q hQ ho A B _ _ _ _ hA hB e he f
  exact IsFreeProP.lift_subgroup.{u,u} hF H q hQ ho hA hB e he f

end B0194
