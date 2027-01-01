module

public import B0199.Moment.Local.OppositeExponent
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.KrullTopology

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Finset Topology
open scoped Pointwise

variable {D : Datum} {d : LowDatum D} {m : ℕ}

theorem normalised_cong {X Y : Cube.BoolVal D m} (hXY : CubeCong d (m + 1) X Y)
    (hY : Algebra.NormalisedB D.Z (Cube.latSub D d.lattice) Y) (hm : 3 ≤ m) :
    Algebra.NormalisedB D.Z (Cube.latSub D d.lattice) X := by
  intro J
  have hJ : J.card ≤ m := by
    have := card_le_univ J
    rw [card_position hm] at this
    exact this
  have h1 : Algebra.mobius X J = Algebra.mobius (fun ε => X ε - Y ε) J + Algebra.mobius Y J := by
    rw [Cube.mobius_sub]
    abel
  rw [h1]
  refine add_mem ?_ (hY J)
  apply lamPowSet_iff.mpr
  exact latPow_mono D d.lattice (by omega)
    (lamPowSet_iff.mp (Cube.mobius_mem _ J _ fun ε => lamPowSet_iff.mpr (hXY ε)))

theorem normalised_zero : Algebra.NormalisedB D.Z (Cube.latSub D d.lattice)
    (0 : Cube.BoolVal D m) := fun J => by
  have : Algebra.mobius (0 : Cube.BoolVal D m) J = 0 := by simp [Algebra.mobius]
  rw [this]
  exact zero_mem _

variable (hBC : Algebra.BooleanCoefficients) (Q : Cube.CubeData D d m) {q : PrimeIdeal D.F}
  {Cl : decomposition D.L (.inl q) → Cube.BoolVal D m}
include hBC

theorem normalised_mul (hmem : ∀ g ε, Cl g ε ∈ Lat D d.lattice)
    (hcoc : ∀ g h, CubeCong d (m + 1) (Cl (g * h))
      (fun ε => Cl g ε + Q.cubeAction g.1 (Cl h) ε))
    {g h : decomposition D.L (.inl q)}
    (hg : Algebra.NormalisedB D.Z (Cube.latSub D d.lattice) (Cl g))
    (hh : Algebra.NormalisedB D.Z (Cube.latSub D d.lattice) (Cl h)) :
    Algebra.NormalisedB D.Z (Cube.latSub D d.lattice) (Cl (g * h)) :=
  normalised_cong (hcoc g h) (normalised_add hg (cubeAction_spec hBC (lattice_stable d) Q g.1
    (Cl h) (hmem h) hh).2.1) Q.three_le

omit hBC in
theorem normalised_one
    (hcoc : ∀ g h, CubeCong d (m + 1) (Cl (g * h))
      (fun ε => Cl g ε + Q.cubeAction g.1 (Cl h) ε)) :
    Algebra.NormalisedB D.Z (Cube.latSub D d.lattice) (Cl 1) := by
  refine normalised_cong (Y := 0) (fun ε => ?_) normalised_zero Q.three_le
  have h := hcoc 1 1 ε
  rw [mul_one, Subgroup.coe_one, cubeAction_one] at h
  rw [Pi.zero_apply, sub_zero]
  have e : Cl 1 ε = -(Cl 1 ε - (Cl 1 ε + Cl 1 ε)) := by abel
  rw [e]
  exact neg_mem h

theorem normalised_everywhere (hq : (D.p : 𝓞 D.F) ∉ q.asIdeal)
    (hlc : IsLocallyConstant Cl) (hmem : ∀ g ε, Cl g ε ∈ Lat D d.lattice)
    (hcoc : ∀ g h, CubeCong d (m + 1) (Cl (g * h))
      (fun ε => Cl g ε + Q.cubeAction g.1 (Cl h) ε))
    (htame : ∀ g n, n.1 ∈ tameKernel D.p D.F D.L q → CubeCong d (m + 1) (Cl (g * n)) (Cl g))
    (hτ : Algebra.NormalisedB D.Z (Cube.latSub D d.lattice)
      (Cl ⟨selTau D q, Ideal.inertia_le_stabilizer _ (selTau_spec D q hq).1⟩))
    (hφ : Algebra.NormalisedB D.Z (Cube.latSub D d.lattice) (Cl ⟨selPhi D q, (selPhi_spec D q).2⟩))
    (g : decomposition D.L (.inl q)) :
    Algebra.NormalisedB D.Z (Cube.latSub D d.lattice) (Cl g) := by
  set τD : decomposition D.L (.inl q) :=
    ⟨selTau D q, Ideal.inertia_le_stabilizer _ (selTau_spec D q hq).1⟩
  set φD : decomposition D.L (.inl q) := ⟨selPhi D q, (selPhi_spec D q).2⟩
  have hpow : ∀ (x : decomposition D.L (.inl q)),
      Algebra.NormalisedB D.Z (Cube.latSub D d.lattice) (Cl x) →
      ∀ a : ℕ, Algebra.NormalisedB D.Z (Cube.latSub D d.lattice) (Cl (x ^ a)) := by
    intro x hx a
    induction a with
    | zero => rw [pow_zero]; exact normalised_one Q hcoc
    | succ a ih => rw [pow_succ]; exact normalised_mul hBC Q hmem hcoc ih hx
  have hab : ∀ a b : ℕ, Algebra.NormalisedB D.Z (Cube.latSub D d.lattice) (Cl (τD ^ a * φD ^ b)) :=
    fun a b => normalised_mul hBC Q hmem hcoc (hpow τD hτ a) (hpow φD hφ b)
  have hopen : IsOpen (Cl ⁻¹' {Cl g}) := hlc.isOpen_fiber _
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.mp hopen
  have hgO : g.1 ∈ O := by
    have : g ∈ Subtype.val ⁻¹' O := by rw [hOe]; rfl
    exact this
  have hW0 : (fun x => g.1 * x) ⁻¹' O ∈ 𝓝 (1 : Gal(D.L/D.F)) :=
    (hO.preimage (continuous_const.mul continuous_id)).mem_nhds (by simpa using hgO)
  obtain ⟨E, fin, nor, hE⟩ := (krullTopology_mem_nhds_one_iff_of_normal D.F D.L _).mp hW0
  have hWn : E.fixingSubgroup.Normal := by
    rw [← IntermediateField.restrictNormalHom_ker E]
    exact MonoidHom.normal_ker _
  obtain ⟨a, b, w, hw, n, hn, e⟩ := tame_approximation hq (zetaL_spec D)
    (selTau_spec D q hq) (selPhi_spec D q).2 (selPhi_spec D q).1 E.fixingSubgroup
    E.fixingSubgroup_isOpen g.2
  have hnD := tameKernel_le_decomposition hn
  have hwD : w ∈ decomposition D.L (.inl q) := by
    have : w = g.1⁻¹ * (selTau D q ^ a * selPhi D q ^ b) * n⁻¹ := by rw [e]; group
    rw [this]
    exact mul_mem (mul_mem (inv_mem g.2) (mul_mem (pow_mem τD.2 a) (pow_mem φD.2 b)))
      (inv_mem hnD)
  have hgw : Cl (g * ⟨w, hwD⟩) = Cl g := by
    have : (g * ⟨w, hwD⟩ : decomposition D.L (.inl q)) ∈ Cl ⁻¹' {Cl g} := by
      rw [← hOe]
      exact hE hw
    exact this
  have hd : τD ^ a * φD ^ b = g * ⟨w, hwD⟩ * ⟨n, hnD⟩ := Subtype.ext (by simpa using e)
  have hcong : CubeCong d (m + 1) (Cl (τD ^ a * φD ^ b)) (Cl g) := by
    rw [hd]
    have h := htame (g * ⟨w, hwD⟩) ⟨n, hnD⟩ hn
    rwa [hgw] at h
  exact normalised_cong hcong.symm (hab a b) Q.three_le

end B0199.Moment.Local
