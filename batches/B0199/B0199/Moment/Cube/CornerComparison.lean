module

public import B0199.Moment.Cube.TwistedResidue
public import B0199.Moment.Cube.ResidueLevels
public import B0199.Moment.Cube.MobiusVanishing

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0199.Cyclic B0199.Moment Finset

variable {D : Datum} {T : Set (SpaceP D.p D.n)}

theorem lat_lam_pow (i : ℕ) : ∀ y ∈ Lat D T, (lam D ^ i) y ∈ Lat D T := by
  induction i with
  | zero => exact fun y hy => hy
  | succ i ih =>
    intro y hy
    rw [pow_succ', mul_apply_eq_comp]
    exact lat_lam D T _ (ih y hy)

theorem mem_lamPowSet_iff (k : ℕ) (x : SpaceP D.p D.n) :
    x ∈ Algebra.lamPowSet D.Z (latSub D T) k ↔ InLamPow D T k x := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩

theorem InLamPow.mem {k : ℕ} {x : SpaceP D.p D.n} (hx : InLamPow D T k x) : x ∈ Lat D T := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact lat_lam_pow k y hy

theorem InLamPow.mono {j k : ℕ} (h : j ≤ k) {x : SpaceP D.p D.n} (hx : InLamPow D T k x) :
    InLamPow D T j x := by
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨(lam D ^ (k - j)) y, lat_lam_pow _ y hy, ?_⟩
  rw [← mul_apply_eq_comp, ← pow_add, Nat.add_sub_cancel' h]

theorem InLamPow.sub {k : ℕ} {x y : SpaceP D.p D.n} (hx : InLamPow D T k x)
    (hy : InLamPow D T k y) : InLamPow D T k (x - y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a - b, sub_mem ha hb, (map_sub _ a b).symm⟩

theorem residueLift_mem {k : ℕ} (x : Residue D T k) : residueLift D T x ∈ Lat D T :=
  (Quotient.out x).2

theorem toResidue_of_mem {k : ℕ} {x : SpaceP D.p D.n} (hx : x ∈ Lat D T) :
    toResidue D T k x = Submodule.Quotient.mk ⟨x, hx⟩ := by
  unfold toResidue
  simp only [hx, ↓reduceDIte]

theorem toResidue_residueLift {k : ℕ} (x : Residue D T k) :
    toResidue D T k (residueLift D T x) = x := by
  rw [toResidue_of_mem (residueLift_mem x)]
  exact Quotient.out_eq x

theorem toResidue_residueLift_map {l k : ℕ} (h : l ≤ k) (x : Residue D T k) :
    toResidue D T l (residueLift D T x) = residueMap D T h x := by
  rw [toResidue_of_mem (residueLift_mem x)]
  conv_rhs => rw [← Quotient.out_eq x]
  rfl

theorem toResidue_sub {k : ℕ} {x y : SpaceP D.p D.n} (hx : x ∈ Lat D T) (hy : y ∈ Lat D T) :
    toResidue D T k (x - y) = toResidue D T k x - toResidue D T k y := by
  rw [toResidue_of_mem (sub_mem hx hy), toResidue_of_mem hx, toResidue_of_mem hy,
    ← Submodule.Quotient.mk_sub]
  rfl

theorem toResidue_add {k : ℕ} {x y : SpaceP D.p D.n} (hx : x ∈ Lat D T) (hy : y ∈ Lat D T) :
    toResidue D T k (x + y) = toResidue D T k x + toResidue D T k y := by
  rw [toResidue_of_mem (add_mem hx hy), toResidue_of_mem hx, toResidue_of_mem hy,
    ← Submodule.Quotient.mk_add]
  rfl

theorem toResidue_eq_zero_iff {k : ℕ} {x : SpaceP D.p D.n} (hx : x ∈ Lat D T) :
    toResidue D T k x = 0 ↔ InLamPow D T k x := by
  rw [toResidue_of_mem hx, Submodule.Quotient.mk_eq_zero, mem_lamLat_iff D T]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, w.2, hw⟩
  · rintro ⟨y, hy, e⟩
    exact ⟨⟨y, hy⟩, e⟩

theorem toResidue_eq_iff {k : ℕ} {x y : SpaceP D.p D.n} (hx : x ∈ Lat D T) (hy : y ∈ Lat D T) :
    toResidue D T k x = toResidue D T k y ↔ InLamPow D T k (x - y) := by
  rw [← toResidue_eq_zero_iff (sub_mem hx hy), toResidue_sub hx hy, sub_eq_zero]

theorem isUnit_lam : IsUnit (lam D) :=
  (Module.End.isUnit_iff (lam D)).mpr
    ⟨lam_injective D, LinearMap.injective_iff_surjective.mp (lam_injective D)⟩

theorem lamInv_lam (z : SpaceP D.p D.n) : Algebra.lamInv D.Z (lam D z) = z := by
  have h : Ring.inverse (lam D) * lam D = 1 := Ring.inverse_mul_cancel _ isUnit_lam
  exact congrArg (fun f : Module.End ℚ_[D.p] (SpaceP D.p D.n) => f z) h

theorem lamInv_pow_lam_pow (j : ℕ) (z : SpaceP D.p D.n) :
    (Algebra.lamInv D.Z ^ j) ((lam D ^ j) z) = z := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ, pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, lamInv_lam, ih]

theorem InLamPow.lamInv {j k : ℕ} (h : j ≤ k) {x : SpaceP D.p D.n} (hx : InLamPow D T k x) :
    InLamPow D T (k - j) ((Algebra.lamInv D.Z ^ j) x) := by
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨y, hy, ?_⟩
  conv_lhs => rw [show k = j + (k - j) by omega, pow_add, mul_apply_eq_comp]
  rw [lamInv_pow_lam_pow]

theorem lam_pow_lamInv_pow {j : ℕ} {x : SpaceP D.p D.n} (hx : InLamPow D T j x) :
    (lam D ^ j) ((Algebra.lamInv D.Z ^ j) x) = x := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [lamInv_pow_lam_pow]

theorem Z_pow_sub_one_mem (a : ℕ) {y : SpaceP D.p D.n} (hy : y ∈ Lat D T) :
    InLamPow D T 1 ((D.Z ^ a - 1) y) := by
  refine ⟨(∑ i ∈ range a, D.Z ^ i) y, ?_, ?_⟩
  · rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun i _ => lat_Z_pow D T i y hy
  · rw [pow_one, ← mul_apply_eq_comp, lam, mul_geom_sum]

def ofSpace : Algebra.ResidueSpace D.Z (latSub D T) →+ Residue D T 1 :=
  QuotientAddGroup.lift _ ((Submodule.mkQ (lamLat D T 1)).toAddMonoidHom.comp
    { toFun := fun x : latSub D T => (⟨x.1, x.2⟩ : Lat D T)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }) (by
    intro x hx
    rw [AddMonoidHom.mem_ker]
    have hx' : (x : SpaceP D.p D.n) ∈ Algebra.lamPowSet D.Z (latSub D T) 1 := hx
    rw [mem_lamPowSet_iff] at hx'
    obtain ⟨y, hy, e⟩ := hx'
    change Submodule.Quotient.mk (⟨x.1, x.2⟩ : Lat D T) = 0
    rw [Submodule.Quotient.mk_eq_zero, mem_lamLat_iff D T]
    exact ⟨⟨y, hy⟩, e⟩)

theorem ofSpace_toResidue (x : SpaceP D.p D.n) :
    ofSpace (Algebra.toResidue D.Z (latSub D T) x) = toResidue D T 1 x := by
  by_cases h : x ∈ Lat D T
  · have h' : x ∈ latSub D T := h
    rw [toResidue_of_mem h]
    unfold Algebra.toResidue
    simp only [h', ↓reduceDIte]
    rfl
  · have h' : x ∉ latSub D T := h
    unfold Algebra.toResidue toResidue
    simp only [h', h, ↓reduceDIte, map_zero]

theorem ofSpace_injective : Function.Injective (ofSpace (D := D) (T := T)) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective v
  change Submodule.Quotient.mk (⟨x.1, x.2⟩ : Lat D T) = 0 at hv
  rw [Submodule.Quotient.mk_eq_zero, mem_lamLat_iff D T] at hv
  obtain ⟨y, e⟩ := hv
  rw [QuotientAddGroup.eq_zero_iff]
  change (x : SpaceP D.p D.n) ∈ Algebra.lamPowSet D.Z (latSub D T) 1
  rw [mem_lamPowSet_iff]
  exact ⟨y, y.2, e⟩

theorem ofSpace_residueOp (A : Module.End ℚ_[D.p] (SpaceP D.p D.n))
    (hA : ∀ y ∈ Lat D T, A y ∈ Lat D T) (g : Gal(D.L/D.F))
    (hAg : ∀ y ∈ Lat D T, InLamPow D T 1 (A y - D.ρ g y))
    (v : Algebra.ResidueSpace D.Z (latSub D T)) :
    ofSpace (Algebra.residueOp D.Z (latSub D T) A v) = residueAct D T 1 g (ofSpace v) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective v
  unfold Algebra.residueOp
  rw [ofSpace_toResidue]
  set y : latSub D T := Quotient.out (QuotientAddGroup.mk x : Algebra.ResidueSpace D.Z (latSub D T))
  have hy : (QuotientAddGroup.mk y : Algebra.ResidueSpace D.Z (latSub D T)) =
      QuotientAddGroup.mk x := Quotient.out_eq _
  rw [← hy]
  change toResidue D T 1 (A y) =
    residueAct D T 1 g (Submodule.Quotient.mk (⟨y.1, y.2⟩ : Lat D T))
  have hyL : (y : SpaceP D.p D.n) ∈ Lat D T := y.2
  rw [residueAct_mk]
  change toResidue D T 1 (A y) =
    Submodule.Quotient.mk (⟨D.ρ g y, lat_rho D T g y hyL⟩ : Lat D T)
  rw [← toResidue_of_mem (lat_rho D T g y hyL), toResidue_eq_iff (hA y hyL) (lat_rho D T g y hyL)]
  exact hAg y hyL

end B0199.Moment.Cube
