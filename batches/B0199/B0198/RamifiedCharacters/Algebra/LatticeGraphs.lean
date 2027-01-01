module

public import B0198.RamifiedCharacters.Algebra.LatticeScaling
public import Mathlib.Algebra.Module.Lattice.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Order.ModularLattice

public section

namespace B0198.RamifiedCharacters

theorem exists_finset_iInf_le {K M ι : Type} [DivisionRing K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (f : ι → Submodule K M) :
    ∃ s : Finset ι, ∀ i, (⨅ j ∈ s, f j) ≤ f i := by
  classical
  have ex : ∃ k, ∃ s : Finset ι, Module.finrank K (⨅ j ∈ s, f j : Submodule K M) = k :=
    ⟨_, ∅, rfl⟩
  obtain ⟨s, hs⟩ := Nat.find_spec ex
  refine ⟨s, fun i => ?_⟩
  have le : (⨅ j ∈ insert i s, f j) ≤ ⨅ j ∈ s, f j :=
    biInf_mono fun j hj => Finset.mem_insert_of_mem hj
  have ge : Module.finrank K (⨅ j ∈ s, f j : Submodule K M) ≤
      Module.finrank K (⨅ j ∈ insert i s, f j : Submodule K M) := by
    rw [hs]
    exact Nat.find_min' ex ⟨insert i s, rfl⟩
  rw [← Submodule.eq_of_le_of_finrank_le le ge]
  exact iInf₂_le i (Finset.mem_insert_self i s)

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V]
  [IsScalarTower ℤ_[p] ℚ_[p] V]

set_option linter.unusedSectionVars false in
theorem exists_coordinates {ι : Type} [Fintype ι] {b : ι → V}
    (hb : LinearIndependent ℚ_[p] b) {U : Submodule ℚ_[p] V}
    (hU : Submodule.span ℚ_[p] (Set.range b) = U) :
    ∃ c : ι → V →ₗ[ℚ_[p]] ℚ_[p], (∀ i (x : ι → V), ∑ j, c j (b i) • x j = x i) ∧
      ∀ u ∈ U, ∑ j, c j u • b j = u := by
  classical
  let B := Module.Basis.span hb
  obtain ⟨r, hr⟩ := (Submodule.span ℚ_[p] (Set.range b)).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  have hB : ∀ i, (B i : V) = b i := fun i => by simp [B]
  have hrs : ∀ y : Submodule.span ℚ_[p] (Set.range b), r (y : V) = y := fun y =>
    LinearMap.congr_fun hr y
  refine ⟨fun j => (B.coord j).comp r, fun i x => ?_, fun u hu => ?_⟩
  · have hri : r (b i) = B i := by
      rw [← hB]
      exact hrs (B i)
    simp [hri, Finsupp.single_apply]
  · have hu' : u ∈ Submodule.span ℚ_[p] (Set.range b) := hU ▸ hu
    have hru : r u = ⟨u, hu'⟩ := hrs ⟨u, hu'⟩
    have := congrArg Subtype.val (B.sum_repr ⟨u, hu'⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, hB] at this
    simpa [hru] using this

theorem graph_lattices {G : Type} [Group G] [FiniteDimensional ℚ_[p] V]
    (ρ : G →* V →ₗ[ℚ_[p]] V) {W₁ U W : Submodule ℚ_[p] V} (hWU : W₁ ⊔ U = W)
    (q : V →ₗ[ℚ_[p]] V) (hq : ∀ g x, q (ρ g x) = ρ g (q x)) (hq₁ : ∀ x ∈ W₁, q x = 0)
    (hqU : ∀ x ∈ U, q x = x) (hW₁ : ∀ g, ∀ x ∈ W₁, ρ g x ∈ W₁)
    (hU : ∀ g, ∀ x ∈ U, ρ g x ∈ U)
    {R₁ RU : Submodule ℤ_[p] V} (h₁ : IsInvariantLattice ρ W₁ R₁)
    (hRU : IsInvariantLattice ρ U RU) :
    ∃ S : Set (Submodule ℤ_[p] V), S.Finite ∧ (∀ M ∈ S, IsInvariantLattice ρ W M) ∧
      ∀ M, IsInvariantLattice ρ W M → M.map (q.restrictScalars ℤ_[p]) = RU →
        M ⊓ W₁.restrictScalars ℤ_[p] = R₁ →
        ∃ M' ∈ S, ∃ f f' : V →ₗ[ℚ_[p]] V, IsEquivariantOn ρ W f f' ∧
          M = M'.map (f.restrictScalars ℤ_[p]) := by
  classical
  subst hWU
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have : Submodule.IsLattice ℚ_[p] RU := Submodule.IsLattice.of_fg ℚ_[p] hRU.1
  obtain ⟨bZ, li⟩ := Submodule.IsLattice.exists_basis_linearIndependent ℚ_[p] RU
  generalize Module.finrank ℤ_[p] RU = k at bZ li
  let bv := fun i => (bZ i : V)
  have hbvRU : ∀ i, bv i ∈ RU := fun i => (bZ i).2
  have hbvU : ∀ i, bv i ∈ U := fun i => hRU.le _ (hbvRU i)
  have expand : ∀ u ∈ RU, ∃ a : _ → ℤ_[p], u = ∑ i, a i • bv i := by
    intro u hu
    refine ⟨bZ.repr ⟨u, hu⟩, ?_⟩
    have := congrArg Subtype.val (bZ.sum_repr ⟨u, hu⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    exact this.symm
  have spanU : Submodule.span ℚ_[p] (Set.range bv) = U := by
    rw [← hRU.2.1]
    apply le_antisymm
    · exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact hbvRU i)
    · rw [Submodule.span_le]
      intro u hu
      obtain ⟨a, rfl⟩ := expand u hu
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [padicInt_smul_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨c, hc_self, hc_exp⟩ := exists_coordinates li spanU
  let X : (Fin k → V) → V →ₗ[ℚ_[p]] V := fun v =>
    { toFun := fun x => ∑ j, c j (q x) • v j
      map_add' := by
        intro x y
        simp only [map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro r x
        simp only [map_smul, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have Xapply : ∀ v x, X v x = ∑ j, c j (q x) • v j := fun _ _ => rfl
  have XW₁ : ∀ v, (∀ i, v i ∈ W₁) → ∀ x, X v x ∈ W₁ := fun v hv x => by
    rw [Xapply]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hv j)
  have Xkill : ∀ v, ∀ x ∈ W₁, X v x = 0 := by
    intro v x hx
    simp [Xapply, hq₁ x hx]
  have Xbv : ∀ v i, X v (bv i) = v i := by
    intro v i
    rw [Xapply, hqU _ (hbvU i)]
    exact hc_self i v
  have XX : ∀ v y, (∀ i, v i ∈ W₁) → ∀ x, X y (X v x) = 0 :=
    fun v y hv x => Xkill y _ (XW₁ v hv x)
  have Xadd : ∀ v y x, X (v + y) x = X v x + X y x := by
    intro v y x
    simp only [Xapply, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  have memW : ∀ x ∈ W₁ ⊔ U, q x ∈ U ∧ x - q x ∈ W₁ := by
    intro x hx
    obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, hq₁ w hw, zero_add, hqU u hu, add_sub_cancel_right]
    exact ⟨hu, hw⟩
  have kerW : ∀ x ∈ W₁ ⊔ U, q x = 0 → x ∈ W₁ := by
    intro x hx h0
    have := (memW x hx).2
    rwa [h0, sub_zero] at this
  have stW : ∀ g, ∀ x ∈ W₁ ⊔ U, ρ g x ∈ W₁ ⊔ U := by
    intro g x hx
    obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.add_mem_sup (hW₁ g w hw) (hU g u hu)
  have Xq : ∀ v, ∀ x ∈ W₁ ⊔ U, X v (q x) = X v x := by
    intro v x hx
    rw [Xapply, Xapply, hqU _ (memW x hx).1]
  let Φ : G → (Fin k → V) →ₗ[ℚ_[p]] (Fin k → V) := fun g =>
    { toFun := fun v i => ρ g (v i) - X v (ρ g (bv i))
      map_add' := by
        intro v y
        funext i
        simp only [Pi.add_apply, map_add, Xadd]
        abel
      map_smul' := by
        intro r v
        funext i
        simp only [Pi.smul_apply, map_smul, Xapply, smul_sub, Finset.smul_sum, RingHom.id_apply]
        congr 1
        exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _ }
  have Φapply : ∀ g v i, Φ g v i = ρ g (v i) - X v (ρ g (bv i)) := fun _ _ _ => rfl
  let Γ : (Fin k → V) → Submodule ℤ_[p] V := fun v =>
    RU.map ((LinearMap.id + X v).restrictScalars ℤ_[p]) ⊔ R₁
  have graphMem : ∀ v, ∀ u ∈ RU, u + X v u ∈ Γ v := fun v u hu =>
    Submodule.mem_sup_left ⟨u, hu, rfl⟩
  have G1 : ∀ M, IsInvariantLattice ρ (W₁ ⊔ U) M → M.map (q.restrictScalars ℤ_[p]) = RU →
      M ⊓ W₁.restrictScalars ℤ_[p] = R₁ → ∃ v, (∀ i, v i ∈ W₁) ∧ M = Γ v := by
    intro M hM hq' hint
    have lift : ∀ i, ∃ m ∈ M, q m = bv i := by
      intro i
      have h : bv i ∈ M.map (q.restrictScalars ℤ_[p]) := by
        rw [hq']
        exact hbvRU i
      obtain ⟨m, hm, e⟩ := h
      exact ⟨m, hm, e⟩
    choose m hm hmq using lift
    let v := fun i => m i - bv i
    have hv : ∀ i, v i ∈ W₁ := by
      intro i
      refine kerW _ (Submodule.sub_mem _ (hM.le _ (hm i)) (Submodule.mem_sup_right (hbvU i))) ?_
      rw [map_sub, hmq, hqU _ (hbvU i), sub_self]
    have hR₁M : ∀ x ∈ R₁, x ∈ M := by
      intro x hx
      rw [← hint] at hx
      exact (Submodule.mem_inf.mp hx).1
    have graphM : ∀ u ∈ RU, u + X v u ∈ M := by
      intro u hu
      obtain ⟨a, rfl⟩ := expand u hu
      have e : (∑ i, a i • bv i) + X v (∑ i, a i • bv i) = ∑ i, a i • m i := by
        rw [map_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [LinearMap.map_smul_of_tower, Xbv, ← smul_add]
        congr 1
        simp only [v]
        abel
      rw [e]
      exact Submodule.sum_mem _ fun i _ => M.smul_mem _ (hm i)
    refine ⟨v, hv, le_antisymm ?_ ?_⟩
    · intro x hx
      have hu : q x ∈ RU := by
        rw [← hq']
        exact ⟨x, hx, rfl⟩
      have hqxU : q x ∈ U := hRU.le _ hu
      have hw : x - (q x + X v (q x)) ∈ R₁ := by
        rw [← hint]
        refine Submodule.mem_inf.mpr ⟨M.sub_mem hx (graphM _ hu), ?_⟩
        show _ ∈ W₁
        apply kerW
        · exact Submodule.sub_mem _ (hM.le _ hx) (Submodule.add_mem _
            (Submodule.mem_sup_right hqxU) (Submodule.mem_sup_left (XW₁ v hv _)))
        · rw [map_sub, map_add, hqU _ hqxU, hq₁ _ (XW₁ v hv _), add_zero, sub_self]
      have e : x = (q x + X v (q x)) + (x - (q x + X v (q x))) := by abel
      rw [e]
      exact Submodule.add_mem_sup ⟨q x, hu, rfl⟩ hw
    · refine sup_le ?_ (fun x hx => hR₁M x hx)
      rintro _ ⟨u, hu, rfl⟩
      exact graphM u hu
  obtain ⟨s, hs⟩ := exists_finset_iInf_le (fun g => LinearMap.ker (Φ g))
  let Hv : Submodule ℚ_[p] (Fin k → V) := Submodule.pi Set.univ fun _ => W₁
  let E := Hv ⊓ ⨅ g ∈ s, LinearMap.ker (Φ g)
  obtain ⟨C₀, hC₀⟩ := E.exists_isCompl
  let C := C₀ ⊓ Hv
  have decomp : Hv = E ⊔ C := by
    simp only [C]
    rw [← sup_inf_assoc_of_le C₀ (inf_le_left : E ≤ Hv), hC₀.sup_eq_top, top_inf_eq]
  let Φs : (Fin k → V) →ₗ[ℚ_[p]] (s → Fin k → V) := LinearMap.pi fun g : s => Φ g
  let J : Submodule ℤ_[p] (s → Fin k → V) :=
    Submodule.pi Set.univ fun _ => Submodule.pi Set.univ fun _ => R₁
  have hJ : J.FG := Submodule.fg_pi fun _ => Submodule.fg_pi fun _ => h₁.1
  let Jv : Submodule ℤ_[p] (Fin k → V) := Submodule.pi Set.univ fun _ => R₁
  let Z : Submodule ℤ_[p] (Fin k → V) :=
    C.restrictScalars ℤ_[p] ⊓ J.comap (Φs.restrictScalars ℤ_[p])
  have hZ : Z.FG := by
    refine Submodule.fg_of_fg_map_of_fg_inf_ker (Φs.restrictScalars ℤ_[p]) ?_ ?_
    · exact hJ.of_le (Submodule.map_le_iff_le_comap.mpr inf_le_right)
    · refine Submodule.fg_bot.of_le ?_
      intro x hx
      obtain ⟨hxZ, hxker⟩ := Submodule.mem_inf.mp hx
      have hxC : x ∈ C := (Submodule.mem_inf.mp hxZ).1
      have h0 : Φs x = 0 := LinearMap.mem_ker.mp hxker
      have hxE : x ∈ E := by
        refine Submodule.mem_inf.mpr ⟨(Submodule.mem_inf.mp hxC).2, ?_⟩
        refine (Submodule.mem_iInf _).mpr fun g => (Submodule.mem_iInf _).mpr fun hg => ?_
        exact LinearMap.mem_ker.mpr (congrFun h0 ⟨g, hg⟩)
      have hx0 : x ∈ E ⊓ C₀ := Submodule.mem_inf.mpr ⟨hxE, (Submodule.mem_inf.mp hxC).1⟩
      rw [hC₀.inf_eq_bot] at hx0
      exact (Submodule.mem_bot _).mpr ((Submodule.mem_bot _).mp hx0)
  have Zspan : ∀ y ∈ Z, y ∈ Submodule.span ℚ_[p] (Jv : Set (Fin k → V)) := by
    intro y hy
    have hyHv : y ∈ Hv := (Submodule.mem_inf.mp (Submodule.mem_inf.mp hy).1).2
    have ex : ∀ i, ∃ a : ℕ, (p : ℤ_[p]) ^ a • y i ∈ R₁ := fun i =>
      exists_pow_smul_mem (by
        rw [h₁.2.1]
        exact (Submodule.mem_pi.mp hyHv) i (Set.mem_univ i))
    choose a ha using ex
    have mem : (p : ℤ_[p]) ^ (Finset.univ.sup a) • y ∈ Jv := by
      refine Submodule.mem_pi.mpr fun i _ => ?_
      have hle : a i ≤ Finset.univ.sup a := Finset.le_sup (f := a) (Finset.mem_univ i)
      rw [Pi.smul_apply, ← Nat.sub_add_cancel hle, pow_add, mul_smul]
      exact R₁.smul_mem _ (ha i)
    have e : y = ((p : ℚ_[p]) ^ (Finset.univ.sup a))⁻¹ •
        ((p : ℤ_[p]) ^ (Finset.univ.sup a) • y) := by
      rw [padicInt_smul_eq, smul_smul, PadicInt.coe_pow, PadicInt.coe_natCast,
        inv_mul_cancel₀ (pow_ne_zero _ hp0), one_smul]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span mem)
  obtain ⟨bnd, hbnd⟩ := exists_pow_smul_le hZ Zspan
  let N : Submodule ℤ_[p] V := RU ⊔ R₁
  have hN : N.FG := hRU.1.sup h₁.1
  let μ : V →ₗ[ℤ_[p]] V := (p : ℤ_[p]) ^ bnd • LinearMap.id
  have hμ : Function.Injective μ := by
    intro x y e
    have e' : (p : ℤ_[p]) ^ bnd • x = (p : ℤ_[p]) ^ bnd • y := e
    rw [padicInt_smul_eq, padicInt_smul_eq] at e'
    exact smul_right_injective V (by push_cast; exact pow_ne_zero _ hp0) e'
  let S : Set (Submodule ℤ_[p] V) := {M | IsInvariantLattice ρ (W₁ ⊔ U) M ∧
    (∀ x ∈ N, (p : ℤ_[p]) ^ (bnd + bnd) • x ∈ M.map μ) ∧ M.map μ ≤ N}
  have finS : S.Finite := by
    refine (Set.Finite.preimage (f := Submodule.map μ) ?_
      (finite_between hN (bnd + bnd))).subset ?_
    · intro M₁ _ M₂ _ e
      exact Submodule.map_injective_of_injective hμ e
    · intro M hM
      exact ⟨hM.2.1, hM.2.2⟩
  refine ⟨S, finS, fun M hM => hM.1, fun M hM hq' hint => ?_⟩
  obtain ⟨v, hv, rfl⟩ := G1 M hM hq' hint
  have hΦ : ∀ g i, Φ g v i ∈ R₁ := by
    intro g i
    have h1 : ρ g (bv i + v i) ∈ Γ v := by
      refine hM.2.2 g _ ?_
      have := graphMem v (bv i) (hbvRU i)
      rwa [Xbv] at this
    have h2 : ρ g (bv i) + X v (ρ g (bv i)) ∈ Γ v := graphMem v _ (hRU.2.2 g _ (hbvRU i))
    rw [← hint]
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · have e : Φ g v i = ρ g (bv i + v i) - (ρ g (bv i) + X v (ρ g (bv i))) := by
        rw [Φapply, map_add]
        abel
      rw [e]
      exact Submodule.sub_mem _ h1 h2
    · show ρ g (v i) - X v (ρ g (bv i)) ∈ W₁
      exact Submodule.sub_mem _ (hW₁ g _ (hv i)) (XW₁ v hv _)
  have hvHv : v ∈ Hv := Submodule.mem_pi.mpr fun i _ => hv i
  rw [decomp] at hvHv
  obtain ⟨y, hyE, c', hc'C, hyc⟩ := Submodule.mem_sup.mp hvHv
  have hyker : ∀ g, Φ g y = 0 := by
    intro g
    exact LinearMap.mem_ker.mp (hs g (Submodule.mem_inf.mp hyE).2)
  have hyW : ∀ i, y i ∈ W₁ := fun i =>
    (Submodule.mem_pi.mp (Submodule.mem_inf.mp hyE).1) i (Set.mem_univ i)
  have hc'W : ∀ i, c' i ∈ W₁ := fun i =>
    (Submodule.mem_pi.mp (Submodule.mem_inf.mp hc'C).2) i (Set.mem_univ i)
  have hc'Z : c' ∈ Z := by
    refine Submodule.mem_inf.mpr ⟨hc'C, ?_⟩
    rw [Submodule.mem_comap]
    refine Submodule.mem_pi.mpr fun g _ => Submodule.mem_pi.mpr fun i _ => ?_
    have e : c' = v - y := by
      rw [← hyc]
      abel
    show Φ g c' i ∈ R₁
    rw [e, map_sub, hyker, sub_zero]
    exact hΦ g i
  have hbc : ∀ i, (p : ℤ_[p]) ^ bnd • c' i ∈ R₁ := fun i =>
    (Submodule.mem_pi.mp (hbnd c' hc'Z)) i (Set.mem_univ i)
  have e2 : ∀ g i, X y (ρ g (bv i)) = ρ g (y i) := by
    intro g i
    have h := congrFun (hyker g) i
    rw [Φapply, Pi.zero_apply, sub_eq_zero] at h
    exact h.symm
  have hUeq : ∀ g, ∀ u ∈ U, X y (ρ g u) = ρ g (X y u) := by
    intro g u hu
    have e1 : X y (ρ g u) = ∑ i, c i u • X y (ρ g (bv i)) := by
      conv_lhs => rw [← hc_exp u hu]
      rw [map_sum, map_sum]
      simp only [map_smul]
      rfl
    rw [e1, Xapply y u, hqU u hu, map_sum]
    simp only [e2, map_smul]
  have Fequiv : ∀ g, ∀ x ∈ W₁ ⊔ U, X y (ρ g x) = ρ g (X y x) := by
    intro g x hx
    rw [← Xq y _ (stW g x hx), hq, hUeq g _ (memW x hx).1, Xq y x hx]
  let F : V →ₗ[ℚ_[p]] V := LinearMap.id + X y
  let F' : V →ₗ[ℚ_[p]] V := LinearMap.id - X y
  have FF' : ∀ x, F (F' x) = x := by
    intro x
    simp only [F, F', LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
      XX y y hyW]
    abel
  have F'F : ∀ x, F' (F x) = x := by
    intro x
    simp only [F, F', LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply, map_add,
      XX y y hyW]
    abel
  have hEq : IsEquivariantOn ρ (W₁ ⊔ U) F F' := by
    refine ⟨fun g x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x _ => ⟨FF' x, F'F x⟩⟩
    · simp only [F, LinearMap.add_apply, LinearMap.id_apply, map_add, Fequiv g x hx]
    · show x + X y x ∈ W₁ ⊔ U
      exact Submodule.add_mem _ hx (Submodule.mem_sup_left (XW₁ y hyW x))
    · show x - X y x ∈ W₁ ⊔ U
      exact Submodule.sub_mem _ hx (Submodule.mem_sup_left (XW₁ y hyW x))
  have comp : ∀ x, F (x + X c' x) = x + X v x := by
    intro x
    simp only [F, LinearMap.add_apply, LinearMap.id_apply, map_add, XX c' y hc'W]
    rw [← hyc, Xadd]
    abel
  have fixR : ∀ r ∈ R₁, F r = r := by
    intro r hr
    simp only [F, LinearMap.add_apply, LinearMap.id_apply, Xkill y r (h₁.le r hr), add_zero]
  have hΓ : Γ v = (Γ c').map (F.restrictScalars ℤ_[p]) := by
    simp only [Γ]
    rw [Submodule.map_sup, ← Submodule.map_comp]
    congr 1
    · congr 1
      ext x
      simp only [LinearMap.coe_restrictScalars, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.id_apply]
      exact (comp x).symm
    · refine le_antisymm (fun r hr => ⟨r, hr, fixR r hr⟩) ?_
      rintro _ ⟨r, hr, rfl⟩
      simp only [LinearMap.coe_restrictScalars]
      rw [fixR r hr]
      exact hr
  have idc : (F'.restrictScalars ℤ_[p]).comp (F.restrictScalars ℤ_[p]) = LinearMap.id :=
    LinearMap.ext fun x => F'F x
  have back : (Γ v).map (F'.restrictScalars ℤ_[p]) = Γ c' := by
    rw [hΓ, ← Submodule.map_comp, idc, Submodule.map_id]
  have Xint : ∀ u ∈ RU, X c' ((p : ℤ_[p]) ^ bnd • u) ∈ R₁ := by
    intro u hu
    obtain ⟨a, rfl⟩ := expand u hu
    rw [Finset.smul_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [smul_comm, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, Xbv]
    exact R₁.smul_mem _ (hbc i)
  have hS : Γ c' ∈ S := by
    refine ⟨by rw [← back]; exact hM.map (hEq.symm stW), fun x hx => ?_, ?_⟩
    · obtain ⟨u, hu, r, hr, rfl⟩ := Submodule.mem_sup.mp hx
      refine ⟨(p : ℤ_[p]) ^ bnd • u + (p : ℤ_[p]) ^ bnd • r, ?_, ?_⟩
      · have e : (p : ℤ_[p]) ^ bnd • u + (p : ℤ_[p]) ^ bnd • r =
            ((p : ℤ_[p]) ^ bnd • u + X c' ((p : ℤ_[p]) ^ bnd • u)) +
              ((p : ℤ_[p]) ^ bnd • r - X c' ((p : ℤ_[p]) ^ bnd • u)) := by abel
        rw [e]
        exact Submodule.add_mem_sup ⟨_, RU.smul_mem _ hu, rfl⟩
          (R₁.sub_mem (R₁.smul_mem _ hr) (Xint u hu))
      · show (p : ℤ_[p]) ^ bnd • ((p : ℤ_[p]) ^ bnd • u + (p : ℤ_[p]) ^ bnd • r) = _
        rw [smul_add, smul_smul, smul_smul, ← pow_add, smul_add]
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨_, ⟨u, hu, rfl⟩, r, hr, rfl⟩ := Submodule.mem_sup.mp hz
      show (p : ℤ_[p]) ^ bnd • ((u + X c' u) + r) ∈ N
      have e : (p : ℤ_[p]) ^ bnd • ((u + X c' u) + r) =
          (p : ℤ_[p]) ^ bnd • u + (X c' ((p : ℤ_[p]) ^ bnd • u) + (p : ℤ_[p]) ^ bnd • r) := by
        rw [LinearMap.map_smul_of_tower, smul_add, smul_add]
        abel
      rw [e]
      exact Submodule.add_mem_sup (RU.smul_mem _ hu) (R₁.add_mem (Xint u hu) (R₁.smul_mem _ hr))
  exact ⟨Γ c', hS, F, F', hEq, hΓ⟩

end B0198.RamifiedCharacters
