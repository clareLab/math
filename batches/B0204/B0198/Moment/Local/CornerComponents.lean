module

public import B0198.Moment.Local.LevelRefinement
import Mathlib.Tactic.Abel

@[expose] public section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment B0198.RamifiedCharacters

variable {D : Datum} {T : Set (Space D.n)} {k : ℕ}

theorem sum_zmod_two {M : Type} [AddCommMonoid M] (f : ZMod 2 → M) : ∑ x, f x = f 0 + f 1 := by
  have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_singleton]

noncomputable def fullCorner (ε : Corner k) (t : CubeGroup k → Lat D T) : Lat D T :=
  ∑ e, cornerSign ε e • t e

noncomputable def latticeCornerHom (ε : Fin k → Bool) :
    ((Fin k → ZMod 2) → Lat D T) →+ Lat D T where
  toFun := latticeCorner ε
  map_zero' := by simp [latticeCorner]
  map_add' := latticeCorner_add ε

theorem zmodSign_zero : zmodSign 0 = 1 := rfl

theorem zmodSign_one : zmodSign 1 = -1 := rfl

theorem fullCorner_split (ε₁ : Fin k → Bool) (a b : Bool) (t : CubeGroup k → Lat D T) :
    fullCorner (ε₁, a, b) t = latticeCorner ε₁ (fun e =>
      t (e, 0, 0) + zmodSign (if a then 1 else 0) • t (e, 1, 0) +
        zmodSign (if b then 1 else 0) • t (e, 0, 1) +
          (zmodSign (if a then 1 else 0) * zmodSign (if b then 1 else 0)) • t (e, 1, 1)) := by
  unfold fullCorner latticeCorner
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_prod_type, sum_zmod_two, sum_zmod_two, sum_zmod_two]
  simp only [cornerSign_split, smul_add, smul_smul]
  have h0 : ∀ c : Bool, zmodSign (if c then (0 : ZMod 2) else 0) = 1 := fun c => by
    cases c <;> rfl
  rw [h0 a, h0 b]
  simp only [mul_one]
  abel_nf
  rw [mul_comm (prefixSign ε₁ e * zmodSign (if a then 1 else 0))]
  ring_nf

theorem toResidue_add_self_of_scaled {y : Lat D T} (h : (y : Space D.n) ∈ scaled D T 1) :
    toResidue D T 2 y + toResidue D T 2 y = 0 := by
  unfold toResidue
  rw [← QuotientAddGroup.mk_add]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  rw [AddSubgroup.mem_addSubgroupOf]
  obtain ⟨z, hz, e⟩ := AddSubgroup.mem_map.mp h
  refine AddSubgroup.mem_map.mpr ⟨z, hz, ?_⟩
  change (2 ^ 2 : ℕ) • z = (y : Space D.n) + y
  change (2 ^ 1 : ℕ) • z = (y : Space D.n) at e
  rw [← e, ← two_nsmul, smul_smul]
  norm_num

theorem add_self_of_residue {x : Residue D T 2} (h : residueMap D T 2 1 x = 0) : x + x = 0 := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  change toResidue D T 2 y + toResidue D T 2 y = 0
  apply toResidue_add_self_of_scaled
  change residueMap D T 2 1 (toResidue D T 2 y) = 0 at h
  rw [residueMap_mk (by omega)] at h
  have := (toResidue_eq_iff (T := T) (k := 1) 0 y).mp
    (h.trans (QuotientAddGroup.mk_zero _).symm |>.symm)
  simpa using this

theorem toResidue_add {n : ℕ} (a b : Lat D T) :
    toResidue D T n (a + b) = toResidue D T n a + toResidue D T n b :=
  QuotientAddGroup.mk_add _ _ _

theorem specialization_lift {n : ℕ} (ε : Corner k) (t : CubeGroup k → Lat D T) :
    specialization ε (fun e => toResidue D T n (t e)) = toResidue D T n (fullCorner ε t) := by
  unfold specialization fullCorner toResidue
  rw [← QuotientAddGroup.mk'_apply, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_zsmul, QuotientAddGroup.mk'_apply]

theorem components_lift {n : ℕ} (hn : 2 ≤ n) (t : CubeGroup k → Lat D T) :
    components (fun e => toResidue D T n (t e)) =
      (fun e => toResidue D T 2 (t (e, 0, 0) + t (e, 1, 0) + t (e, 0, 1) + t (e, 1, 1)),
        fun e => toResidue D T 2 (t (e, 1, 0) + t (e, 1, 1)),
        fun e => toResidue D T 2 (t (e, 0, 1) + t (e, 1, 1)),
        fun e => toResidue D T 2 (t (e, 1, 1))) := by
  unfold components
  simp only [← toResidue_add, residueMap_mk hn]

theorem corners_high {n : ℕ} (hk : 1 ≤ k) (hn : k + 1 ≤ n) (U : GroupRing D T k n)
    (hU : ∀ ε, residueMap D T n (k + 1) (specialization ε U) = 0) :
    coefficientsIn (highSubgroup D T k) (components U) ∧
    (∀ e, (components U).1 e + (components U).1 e = 0) ∧
    (∀ e, residueMap D T 2 1 ((components U).2.1 e) =
      residueMap D T 2 1 ((components U).2.1 0)) ∧
    ∀ e, residueMap D T 2 1 ((components U).2.2.1 e) =
      residueMap D T 2 1 ((components U).2.2.1 0) := by
  choose t ht using fun e => QuotientAddGroup.mk_surjective (U e)
  have hUt : U = fun e => toResidue D T n (t e) := funext fun e => (ht e).symm
  subst hUt
  have hc : ∀ ε, (fullCorner ε t : Space D.n) ∈ scaled D T (k + 1) := by
    intro ε
    have h := hU ε
    rw [specialization_lift, residueMap_mk hn] at h
    have := (toResidue_eq_iff (T := T) (k := k + 1) 0 (fullCorner ε t)).mp
      (h.trans (QuotientAddGroup.mk_zero _).symm |>.symm)
    simpa using this
  rw [components_lift (by omega)]
  let f₀ : (Fin k → ZMod 2) → Lat D T := fun e => t (e, 0, 0) + t (e, 1, 0) + t (e, 0, 1) +
    t (e, 1, 1)
  let y₀ : (Fin k → ZMod 2) → Lat D T := fun e => t (e, 1, 0) + t (e, 1, 1)
  let z₀ : (Fin k → ZMod 2) → Lat D T := fun e => t (e, 0, 1) + t (e, 1, 1)
  let d₀ : (Fin k → ZMod 2) → Lat D T := fun e => t (e, 1, 1)
  have split : ∀ (ε₁ : Fin k → Bool) (a b : Bool), fullCorner (ε₁, a, b) t =
      latticeCornerHom ε₁ (fun e => t (e, 0, 0) + zmodSign (if a then 1 else 0) • t (e, 1, 0) +
        zmodSign (if b then 1 else 0) • t (e, 0, 1) +
          (zmodSign (if a then 1 else 0) * zmodSign (if b then 1 else 0)) • t (e, 1, 1)) :=
    fun ε₁ a b => by rw [fullCorner_split]; rfl
  have cf : ∀ ε₁, latticeCorner ε₁ f₀ = fullCorner (ε₁, false, false) t := by
    intro ε₁
    rw [split]
    change latticeCornerHom ε₁ f₀ = _
    congr 1
    funext e
    simp [zmodSign_zero, f₀]
  have cy : ∀ ε₁, (2 : ℤ) • latticeCorner ε₁ y₀ =
      fullCorner (ε₁, false, false) t - fullCorner (ε₁, true, false) t := by
    intro ε₁
    rw [split, split, ← map_sub]
    change (2 : ℤ) • latticeCornerHom ε₁ y₀ = _
    rw [← map_zsmul]
    congr 1
    funext e
    simp only [y₀, Pi.smul_apply, Pi.sub_apply, zmodSign_zero, zmodSign_one, ↓reduceIte,
      Bool.false_eq_true]
    simp only [smul_add, mul_one, one_smul, neg_smul]
    abel
  have cz : ∀ ε₁, (2 : ℤ) • latticeCorner ε₁ z₀ =
      fullCorner (ε₁, false, false) t - fullCorner (ε₁, false, true) t := by
    intro ε₁
    rw [split, split, ← map_sub]
    change (2 : ℤ) • latticeCornerHom ε₁ z₀ = _
    rw [← map_zsmul]
    congr 1
    funext e
    simp only [z₀, Pi.smul_apply, Pi.sub_apply, zmodSign_zero, zmodSign_one, ↓reduceIte,
      Bool.false_eq_true]
    simp only [smul_add, mul_one, one_smul, neg_smul, one_mul]
    abel
  have cd : ∀ ε₁, (4 : ℤ) • latticeCorner ε₁ d₀ =
      fullCorner (ε₁, false, false) t - fullCorner (ε₁, true, false) t -
        fullCorner (ε₁, false, true) t + fullCorner (ε₁, true, true) t := by
    intro ε₁
    rw [split, split, split, split, ← map_sub, ← map_sub, ← map_add]
    change (4 : ℤ) • latticeCornerHom ε₁ d₀ = _
    rw [← map_zsmul]
    congr 1
    funext e
    simp only [d₀, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, zmodSign_zero, zmodSign_one,
      ↓reduceIte, Bool.false_eq_true]
    simp only [mul_one, one_smul, neg_smul, one_mul, neg_mul, neg_neg]
    abel
  have two_scaled : ∀ {x : Lat D T} {r : ℕ}, ((2 : ℤ) • x : Lat D T).1 ∈ scaled D T (r + 1) →
      (x : Space D.n) ∈ scaled D T r := by
    intro x r h
    apply scaled_of_nsmul (m := 1)
    rw [add_comm 1 r]
    rw [AddSubgroup.coe_zsmul] at h
    simpa using h
  have hf : ∀ ε₁, (latticeCorner ε₁ f₀ : Space D.n) ∈ scaled D T (k + 1) := fun ε₁ => by
    rw [cf]
    exact hc _
  have hy : ∀ ε₁, (latticeCorner ε₁ y₀ : Space D.n) ∈ scaled D T k := fun ε₁ =>
    two_scaled (by rw [cy, AddSubgroup.coe_sub]; exact sub_mem (hc _) (hc _))
  have hz : ∀ ε₁, (latticeCorner ε₁ z₀ : Space D.n) ∈ scaled D T k := fun ε₁ =>
    two_scaled (by rw [cz, AddSubgroup.coe_sub]; exact sub_mem (hc _) (hc _))
  have hd : ∀ ε₁, (latticeCorner ε₁ d₀ : Space D.n) ∈ scaled D T (k - 1) := by
    intro ε₁
    apply scaled_of_nsmul (m := 2)
    rw [show 2 + (k - 1) = k + 1 by omega]
    have h4 := congrArg (fun x : Lat D T => (x : Space D.n)) (cd ε₁)
    simp only [AddSubgroup.coe_zsmul, AddSubgroup.coe_add, AddSubgroup.coe_sub] at h4
    have e4 : (2 ^ 2 : ℕ) • (latticeCorner ε₁ d₀ : Space D.n) =
        (4 : ℤ) • (latticeCorner ε₁ d₀ : Space D.n) := by
      rw [← natCast_zsmul]
      norm_num
    rw [e4, h4]
    exact add_mem (sub_mem (sub_mem (hc _) (hc _)) (hc _)) (hc _)
  refine ⟨⟨⟨f₀, fun e => rfl, fun ε₁ => scaled_mono (by omega) (hf ε₁)⟩,
    ⟨y₀, fun e => rfl, fun ε₁ => scaled_mono (by omega) (hy ε₁)⟩,
    ⟨z₀, fun e => rfl, fun ε₁ => scaled_mono (by omega) (hz ε₁)⟩,
    ⟨d₀, fun e => rfl, hd⟩⟩, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · exact toResidue_add_self_of_scaled (even_of_corners f₀ hf e)
  · change residueMap D T 2 1 (toResidue D T 2 (y₀ e)) = residueMap D T 2 1 (toResidue D T 2 (y₀ 0))
    rw [residueMap_mk (by omega), residueMap_mk (by omega), toResidue_eq_iff]
    have := neg_mem (parity_of_corners y₀ hy e)
    rwa [neg_sub] at this
  · change residueMap D T 2 1 (toResidue D T 2 (z₀ e)) = residueMap D T 2 1 (toResidue D T 2 (z₀ 0))
    rw [residueMap_mk (by omega), residueMap_mk (by omega), toResidue_eq_iff]
    have := neg_mem (parity_of_corners z₀ hz e)
    rwa [neg_sub] at this

theorem defect_of_corners {n : ℕ} (hk : 1 ≤ k) (hn : k + 1 ≤ n) (U : GroupRing D T k n)
    (hU : ∀ ε, residueMap D T n (k + 1) (specialization ε U) = 0)
    (hy : residueMap D T 2 1 ((components U).2.1 0) = 0)
    (hz : residueMap D T 2 1 ((components U).2.2.1 0) = 0) :
    Defect (highSubgroup D T k) (components U) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, hf, hpy, hpz⟩ := corners_high hk hn U hU
  refine ⟨h1, h2, h3, h4, funext hf, funext fun e => add_self_of_residue ?_,
    funext fun e => add_self_of_residue ?_⟩
  · rw [hpy e, hy]
  · rw [hpz e, hz]

end B0198.Moment.Local
