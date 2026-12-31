module

public import B0198.Moment.Cube.CornerLifts
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField B0198.RamifiedCharacters
open B0198.Cohomology hiding Place

variable {D : Datum} {T : Set (Space D.n)} {k : ℕ}

theorem binarySign_add (x y : Binary) : binarySign (x + y) = binarySign x * binarySign y := by
  fin_cases x <;> fin_cases y <;> decide

theorem binarySign_natCast (m : ℕ) : binarySign (m : Binary) = (-1) ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.cast_succ, binarySign_add, ih, pow_succ]
    rfl

theorem localCornerSign_eq (ε : Local.Corner k) (e : Local.CubeGroup k) :
    Local.cornerSign ε e = binarySign (cornerBit ε e) := rfl

def topVector (k : ℕ) : Local.CubeGroup k := (fun _ => 1, 1, 1)

theorem cornerSign_eq_top (ε : Local.Corner k) :
    cornerSign ε = Local.cornerSign ε (topVector k) := by
  rw [localCornerSign_eq]
  unfold cornerBit cornerSign topVector
  have h : ∀ b : Bool, (if b then (1 : ZMod 2) else 0) = ((if b then 1 else 0 : ℕ) : ZMod 2) := by
    intro b
    cases b <;> simp
  simp only [h, ← Nat.cast_sum, ← Nat.cast_add, binarySign_natCast, Finset.sum_boole,
    Nat.cast_id]

def prefixSign (ε : Fin k → Bool) (e : Fin k → ZMod 2) : ℤ :=
  ∏ i, binarySign (if ε i then e i else 0)

theorem binarySign_sum {ι : Type} (s : Finset ι) (f : ι → Binary) :
    binarySign (∑ i ∈ s, f i) = ∏ i ∈ s, binarySign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, binarySign_add, ih]

theorem cornerSign_split (ε : Local.Corner k) (e : Local.CubeGroup k) :
    Local.cornerSign ε e = prefixSign ε.1 e.1 * (binarySign (if ε.2.1 then e.2.1 else 0) *
      binarySign (if ε.2.2 then e.2.2 else 0)) := by
  rw [localCornerSign_eq]
  unfold cornerBit prefixSign
  rw [binarySign_add, binarySign_add, binarySign_sum, mul_assoc]

theorem sum_bool_prod (a : Fin k → Bool → ℤ) :
    ∑ δ : Fin k → Bool, ∏ i, a i (δ i) = ∏ i, (a i true + a i false) := by
  rw [← Fintype.prod_sum]
  exact Finset.prod_congr rfl fun i _ => Fintype.sum_bool _

theorem prefixSign_sum (e : Fin k → ZMod 2) :
    ∑ ε, prefixSign ε e = if e = 0 then 2 ^ k else 0 := by
  unfold prefixSign
  rw [sum_bool_prod (fun i b => binarySign (if b then e i else 0))]
  change ∏ i, (binarySign (e i) + binarySign 0) = _
  split_ifs with he
  · subst he
    simp [binarySign]
  · obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
      by_contra h
      exact he (funext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rcases zmod_two_cases (e i) with h | h
    · exact absurd h hi
    · rw [h]
      decide

theorem bitSign_sum (x : ZMod 2) :
    ∑ b : Bool, binarySign (if b then x else 0) = if x = 0 then 2 else 0 := by
  rcases zmod_two_cases x with rfl | rfl <;> decide

theorem sum_cornerSign (x : Local.CubeGroup k) :
    ∑ ε : Local.Corner k, Local.cornerSign ε x = if x = 0 then 2 ^ (k + 2) else 0 := by
  have e1 : ∑ ε : Local.Corner k, Local.cornerSign ε x =
      (∑ ε₁ : Fin k → Bool, prefixSign ε₁ x.1) *
        ((∑ b : Bool, binarySign (if b then x.2.1 else 0)) *
          (∑ b : Bool, binarySign (if b then x.2.2 else 0))) := by
    simp only [cornerSign_split, Fintype.sum_prod_type, ← Finset.mul_sum]
    rw [Finset.sum_mul, Finset.sum_mul_sum]
  rw [e1, prefixSign_sum, bitSign_sum, bitSign_sum]
  obtain ⟨x₁, xa, xb⟩ := x
  by_cases h₁ : x₁ = 0 <;> rcases zmod_two_cases xa with rfl | rfl <;>
    rcases zmod_two_cases xb with rfl | rfl <;> simp [h₁, pow_add]

theorem cubeGroup_eq_add_of {e e' t : Local.CubeGroup k} : t + (e + e') = 0 ↔ e' = e + t := by
  constructor
  · intro h
    have : t + (e + e') + (e + t) = e' := by
      rw [show t + (e + e') + (e + t) = e' + (e + e) + (t + t) by abel, cubeGroup_add_self,
        cubeGroup_add_self, add_zero, add_zero]
    rw [← this, h, zero_add]
  · rintro rfl
    rw [show t + (e + (e + t)) = (e + e) + (t + t) by abel, cubeGroup_add_self,
      cubeGroup_add_self, add_zero]

theorem sum_sign_pairing {A M : Type} [AddCommGroup A] [AddCommGroup M] (β : A →+ A →+ M)
    (U U' : Local.CubeGroup k → A) :
    ∑ ε : Local.Corner k, cornerSign ε • β (∑ e, Local.cornerSign ε e • U e)
        (∑ e, Local.cornerSign ε e • U' e) =
      (2 ^ (k + 2) : ℕ) • ∑ e, β (U e) (U' (e + topVector k)) := by
  have expand : ∀ ε : Local.Corner k, β (∑ e, Local.cornerSign ε e • U e)
      (∑ e, Local.cornerSign ε e • U' e) =
      ∑ e, ∑ e', (Local.cornerSign ε e * Local.cornerSign ε e') • β (U e) (U' e') := by
    intro ε
    rw [show β (∑ e, Local.cornerSign ε e • U e) (∑ e, Local.cornerSign ε e • U' e) =
      ∑ e, β (Local.cornerSign ε e • U e) (∑ e, Local.cornerSign ε e • U' e) from
      map_sum (β.flip (∑ e, Local.cornerSign ε e • U' e)) _ _]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [map_zsmul, map_zsmul β, AddMonoidHom.zsmul_apply, smul_smul, mul_comm]
  simp only [expand, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hz : ∀ x : M, ((2 : ℤ) ^ (k + 2)) • x = (2 ^ (k + 2) : ℕ) • x := by
    intro x
    rw [← natCast_zsmul]
    push_cast
    rfl
  have inner : ∀ e : Local.CubeGroup k, ∑ ε : Local.Corner k, ∑ e' : Local.CubeGroup k,
      (cornerSign ε * (Local.cornerSign ε e * Local.cornerSign ε e')) • β (U e) (U' e') =
      (2 ^ (k + 2) : ℕ) • β (U e) (U' (e + topVector k)) := by
    intro e
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    have key : ∀ e' : Local.CubeGroup k, ∑ ε : Local.Corner k,
        cornerSign ε * (Local.cornerSign ε e * Local.cornerSign ε e') =
        if e' = e + topVector k then 2 ^ (k + 2) else 0 := by
      intro e'
      simp only [cornerSign_eq_top, ← cornerSign_add]
      rw [sum_cornerSign]
      simp only [cubeGroup_eq_add_of]
    simp only [key, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hz _
  rw [Finset.sum_congr rfl fun e _ => inner e, ← Finset.smul_sum]

def specializationHom {n : ℕ} (ε : Local.Corner k) : Local.GroupRing D T k n →+ Residue D T n where
  toFun := Local.specialization ε
  map_zero' := by simp [Local.specialization]
  map_add' x y := by
    simp only [Local.specialization, Pi.add_apply, zsmul_add, Finset.sum_add_distrib]

theorem specialization_add {n : ℕ} (ε : Local.Corner k) (x y : Local.GroupRing D T k n) :
    Local.specialization ε (x + y) = Local.specialization ε x + Local.specialization ε y :=
  map_add (specializationHom ε) x y

theorem specialization_sub {n : ℕ} (ε : Local.Corner k) (x y : Local.GroupRing D T k n) :
    Local.specialization ε (x - y) = Local.specialization ε x - Local.specialization ε y :=
  map_sub (specializationHom ε) x y

def residueMapHom {n l : ℕ} (h : l ≤ n) : Residue D T n →+ Residue D T l :=
  AddMonoidHom.mk' (residueMap D T n l) (residueMap_add h)

theorem residueMap_specialization {n l : ℕ} (hl : l ≤ n) (ε : Local.Corner k)
    (x : Local.GroupRing D T k n) :
    residueMap D T n l (Local.specialization ε x) =
      Local.specialization ε (fun e => residueMap D T n l (x e)) := by
  change residueMapHom hl (∑ e, _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_zsmul]
  rfl

def componentsHom {n : ℕ} (hn : 2 ≤ n) :
    Local.GroupRing D T k n →+ Coefficients (Local.LevelModule D T k) where
  toFun := Local.components
  map_zero' := by
    simp only [Local.components, Pi.zero_apply, add_zero, residueMap_zero hn]
    rfl
  map_add' x y := by
    simp only [Local.components, Pi.add_apply, residueMap_add hn]
    refine Prod.ext (funext fun e => ?_) (Prod.ext (funext fun e => ?_)
      (Prod.ext (funext fun e => ?_) (funext fun e => ?_)))
    all_goals simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    all_goals abel

theorem components_add {n : ℕ} (hn : 2 ≤ n) (x y : Local.GroupRing D T k n) :
    Local.components (x + y) = Local.components x + Local.components y :=
  map_add (componentsHom hn) x y

theorem components_sub {n : ℕ} (hn : 2 ≤ n) (x y : Local.GroupRing D T k n) :
    Local.components (x - y) = Local.components x - Local.components y :=
  map_sub (componentsHom hn) x y

def levelMap (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) (a₀ : SquareClass D.F) (w : Fin k → ZMod 2)
    (g : Gal(D.L/D.F)) : Local.LevelModule D T k →+ Local.LevelModule D T k where
  toFun t e := twistedAction D T 2 a₀ g (t (e + w))
  map_zero' := by
    funext e
    change twistedAction D T 2 a₀ g 0 = 0
    unfold twistedAction
    rw [← residueHom_apply hT, map_zero, smul_zero]
  map_add' t t' := by
    funext e
    change twistedAction D T 2 a₀ g (t (e + w) + t' (e + w)) =
      twistedAction D T 2 a₀ g (t (e + w)) + twistedAction D T 2 a₀ g (t' (e + w))
    unfold twistedAction
    rw [residueAction_add hT, zsmul_add]

theorem levelAction_eq (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) (a₀ : SquareClass D.F)
    (η : Fin k → Gal(D.L/D.F) → ZMod 2) (g : Gal(D.L/D.F)) (t : Local.LevelModule D T k) :
    Local.levelAction D T a₀ η g t =
      levelMap (D := D) (T := T) (k := k) hT a₀ (fun i => η i g) g t :=
  rfl

def cubeBits (w : Local.CubeGroup k) : Bits := ⟨decide (w.2.1 = 1), decide (w.2.2 = 1)⟩

theorem components_action (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) {n : ℕ} (hn : 2 ≤ n)
    (a₀ : SquareClass D.F) (w : Local.CubeGroup k) (g : Gal(D.L/D.F))
    (x : Local.GroupRing D T k n) :
    Local.components (Local.groupRingAction a₀ w g x) =
      translate (cubeBits w) (diagonalAction (levelMap (D := D) (T := T) (k := k) hT a₀ w.1 g)
        (Local.components x)) := by
  obtain ⟨w₁, wa, wb⟩ := w
  have r : ∀ z : Residue D T n, residueMap D T n 2 (twistedAction D T n a₀ g z) =
      twistedAction D T 2 a₀ g (residueMap D T n 2 z) := residueMap_twistedAction hT hn a₀ g
  have one : (1 : ZMod 2) + 1 = 0 := by decide
  have ra := residueMap_add (T := T) hn
  have ta : ∀ x y : Residue D T 2,
      twistedAction D T 2 a₀ g (x + y) =
        twistedAction D T 2 a₀ g x + twistedAction D T 2 a₀ g y := by
    intro x y
    unfold twistedAction
    rw [residueAction_add hT, zsmul_add]
  rcases zmod_two_cases wa with rfl | rfl <;> rcases zmod_two_cases wb with rfl | rfl <;>
  · refine Prod.ext (funext fun e => ?_) (Prod.ext (funext fun e => ?_)
      (Prod.ext (funext fun e => ?_) (funext fun e => ?_))) <;>
    simp [Local.components, Local.groupRingAction, diagonalAction, cubeBits, levelMap,
      translate, one, ra, r, ta] <;>
    abel

end B0198.Moment.Cube
