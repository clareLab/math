module

public import B0198.Criteria.Galois.Span

@[expose] public section

noncomputable section

namespace B0198.Criteria

open B0198.Twists

section Plane

abbrev Plane := Fin 2 → ZMod 2

def columns (a b : Plane) : Plane →+ Plane where
  toFun v := v 0 • a + v 1 • b
  map_zero' := by simp
  map_add' v w := by
    simp only [Pi.add_apply, add_smul]
    abel

theorem columns_kernel : ∀ a0 a1 b0 b1 v0 v1 : ZMod 2, a0 * b1 + a1 * b0 ≠ 0 →
    v0 * a0 + v1 * b0 = 0 → v0 * a1 + v1 * b1 = 0 → v0 = 0 ∧ v1 = 0 := by
  decide

theorem exists_complement : ∀ a0 a1 b0 b1 : ZMod 2, ∃ c0 c1 d0 d1 : ZMod 2,
    c0 * d1 + c1 * d0 ≠ 0 ∧ (a0 - c0) * (b1 - d1) + (a1 - c1) * (b0 - d0) ≠ 0 := by
  decide

theorem columns_bijective {a b : Plane} (h : a 0 * b 1 + a 1 * b 0 ≠ 0) :
    Function.Bijective (columns a b) := by
  refine Finite.injective_iff_bijective.mp ((injective_iff_map_eq_zero _).mpr fun v hv => ?_)
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  simp only [columns, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Pi.zero_apply] at h0 h1
  obtain ⟨e0, e1⟩ := columns_kernel _ _ _ _ _ _ h h0 h1
  exact funext (Fin.forall_fin_two.mpr ⟨e0, e1⟩)

theorem eq_columns (f : Plane →+ Plane) (v : Plane) :
    f v = columns (f (Pi.single 0 1)) (f (Pi.single 1 1)) v := by
  have hv : v = v 0 • (Pi.single 0 1 : Plane) + v 1 • (Pi.single 1 1 : Plane) := by
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> simp
  conv_lhs => rw [hv]
  rw [map_add, ZMod.map_smul, ZMod.map_smul]
  rfl

theorem sum_two_automorphisms (f : Plane →+ Plane) :
    ∃ g h : Plane ≃+ Plane, ∀ v, f v = g v + h v := by
  set a := f (Pi.single 0 1)
  set b := f (Pi.single 1 1)
  obtain ⟨c0, c1, d0, d1, hcd, hab⟩ := exists_complement (a 0) (a 1) (b 0) (b 1)
  let c : Plane := ![c0, c1]
  let d : Plane := ![d0, d1]
  have h1 : c 0 * d 1 + c 1 * d 0 ≠ 0 := hcd
  have h2 : (a - c) 0 * (b - d) 1 + (a - c) 1 * (b - d) 0 ≠ 0 := hab
  refine ⟨AddEquiv.ofBijective _ (columns_bijective h2),
    AddEquiv.ofBijective _ (columns_bijective h1), fun v => ?_⟩
  rw [eq_columns f v]
  simp only [AddEquiv.ofBijective_apply, columns, AddMonoidHom.coe_mk, ZeroHom.coe_mk, smul_sub]
  abel

theorem sum_two_of_equiv {T : Type} [AddCommGroup T] {n : ℕ} (hn : n = 2)
    (e : T ≃+ (Fin n → ZMod 2)) (f : T →+ T) : ∃ g h : T ≃+ T, ∀ t, f t = g t + h t := by
  subst hn
  let f' : Plane →+ Plane := (e.toAddMonoidHom.comp f).comp e.symm.toAddMonoidHom
  obtain ⟨g, h, hgh⟩ := sum_two_automorphisms f'
  refine ⟨e.trans (g.trans e.symm), e.trans (h.trans e.symm), fun t => ?_⟩
  have hf : f' (e t) = e (f t) := by
    simp only [f', AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      AddEquiv.symm_apply_apply]
  have := hgh (e t)
  rw [hf] at this
  apply e.injective
  rw [this, map_add]
  simp only [AddEquiv.trans_apply, AddEquiv.apply_symm_apply]

end Plane

section Reduction

variable {n : ℕ} {G : Type} {ρ : G → Module.End ℚ_[2] (Space n)} {Λ : AddSubgroup (Space n)}
  {T : Type} [AddCommGroup T] {act : G → T →+ T} {π : Λ →+ T} {M : Space n ≃ₗ[ℚ_[2]] Space n}

theorem coordinates_mem (hM : (Λ : Set (Space n)) = M '' integralPoints n)
    (c : Fin n → ℤ_[2]) : M (fun i => (c i : ℚ_[2])) ∈ Λ := by
  rw [← SetLike.mem_coe, hM]
  exact ⟨_, fun i => by rw [← PadicInt.norm_def]; exact PadicInt.norm_le_one _, rfl⟩

theorem coordinates_add (c d : Fin n → ℤ_[2]) :
    M (fun i => ((c + d) i : ℚ_[2])) =
      M (fun i => (c i : ℚ_[2])) + M (fun i => (d i : ℚ_[2])) := by
  rw [← map_add]
  congr 1

def latticeCoordinates (hM : (Λ : Set (Space n)) = M '' integralPoints n) :
    (Fin n → ℤ_[2]) →+ Λ :=
  AddMonoidHom.mk' (fun c => ⟨M fun i => (c i : ℚ_[2]), coordinates_mem hM c⟩)
    (fun c d => Subtype.ext (coordinates_add c d))

def residueCoordinates (n : ℕ) : (Fin n → ℤ_[2]) →+ (Fin n → ZMod 2) :=
  (PadicInt.toZMod : ℤ_[2] →+* ZMod 2).toAddMonoidHom.compLeft (Fin n)

theorem dvd_of_toZMod_eq_zero {x : ℤ_[2]} (h : PadicInt.toZMod x = 0) : (2 : ℤ_[2]) ∣ x := by
  have hm : x ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
    rw [← PadicInt.ker_toZMod]
    exact h
  have := (PadicInt.norm_lt_one_iff_dvd x).mp (PadicInt.mem_nonunits.mp hm)
  exact_mod_cast this

theorem toZMod_eq_zero_of_dvd {x : ℤ_[2]} (h : (2 : ℤ_[2]) ∣ x) : PadicInt.toZMod x = 0 := by
  obtain ⟨y, rfl⟩ := h
  rw [map_mul, map_ofNat]
  have : (2 : ZMod 2) = 0 := rfl
  rw [this, zero_mul]

theorem ker_eq (h : IsReduction ρ Λ act π 1) (hM : (Λ : Set (Space n)) = M '' integralPoints n) :
    (π.comp (latticeCoordinates hM)).ker = (residueCoordinates n).ker := by
  ext c
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply]
  constructor
  · intro hc
    obtain ⟨y, hy⟩ := (h.ker _).mp hc
    have hy2 := y.2
    rw [← SetLike.mem_coe, hM] at hy2
    obtain ⟨w, hw, hwy⟩ := hy2
    have e := congrArg Subtype.val hy
    change M (fun i => (c i : ℚ_[2])) = ((2 ^ 1 • y : Λ) : Space n) at e
    rw [AddSubgroup.coe_nsmul, ← hwy, pow_one, ← map_nsmul] at e
    have e2 := M.injective e
    funext i
    have ei := congrFun e2 i
    change (c i : ℚ_[2]) = (2 • w) i at ei
    rw [Pi.smul_apply, two_nsmul] at ei
    let z : ℤ_[2] := ⟨w i, hw i⟩
    have hcz : c i = 2 * z := Subtype.ext (by
      rw [PadicInt.coe_mul]
      change (c i : ℚ_[2]) = 2 * w i
      rw [ei]
      ring)
    exact toZMod_eq_zero_of_dvd ⟨z, hcz⟩
  · intro hc
    have hd : ∀ i, (2 : ℤ_[2]) ∣ c i := fun i => dvd_of_toZMod_eq_zero (congrFun hc i)
    choose d hd using hd
    refine (h.ker _).mpr ⟨latticeCoordinates hM d, Subtype.ext ?_⟩
    change M (fun i => (c i : ℚ_[2])) = ((2 ^ 1 • latticeCoordinates hM d : Λ) : Space n)
    rw [AddSubgroup.coe_nsmul, pow_one]
    change _ = 2 • M (fun i => (d i : ℚ_[2]))
    rw [← map_nsmul]
    refine congrArg M (funext fun i => ?_)
    rw [Pi.smul_apply, two_nsmul, hd i, PadicInt.coe_mul]
    change (2 : ℚ_[2]) * _ = _
    ring

theorem comp_surjective (h : IsReduction ρ Λ act π 1)
    (hM : (Λ : Set (Space n)) = M '' integralPoints n) :
    Function.Surjective (π.comp (latticeCoordinates hM)) := by
  intro z
  obtain ⟨x, rfl⟩ := h.surjective z
  have hx := x.2
  rw [← SetLike.mem_coe, hM] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  have hy' : ∀ i, ‖y i‖ ≤ 1 := hy
  refine ⟨fun i => ⟨y i, hy' i⟩, ?_⟩
  show π (latticeCoordinates hM _) = π x
  congr 1
  exact Subtype.ext hxy

theorem residueCoordinates_surjective (n : ℕ) : Function.Surjective (residueCoordinates n) := by
  intro v
  refine ⟨fun i => ((v i).val : ℤ_[2]), funext fun i => ?_⟩
  change PadicInt.toZMod ((v i).val : ℤ_[2]) = v i
  rw [map_natCast, ZMod.natCast_zmod_val]

def levelOneEquiv (h : IsReduction ρ Λ act π 1)
    (hM : (Λ : Set (Space n)) = M '' integralPoints n) : T ≃+ (Fin n → ZMod 2) :=
  (QuotientAddGroup.quotientKerEquivOfSurjective _ (comp_surjective h hM)).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (ker_eq h hM)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective _ (residueCoordinates_surjective n)))

theorem base_of_residual (h : IsReduction ρ Λ act π 1)
    (hM : (Λ : Set (Space n)) = M '' integralPoints n) (hn : n = 2)
    (hres : ∀ f : T ≃+ T, ∃ g, ∀ t, act g t = f t) (Φ : Module.End ℚ_[2] (Space n))
    (hΦ : ∀ x ∈ Λ, Φ x ∈ Λ) :
    ∃ s ∈ AddSubgroup.closure (Set.range ρ), ∀ x ∈ Λ, ∃ y ∈ Λ, Φ x - s x = (2 : ℚ_[2]) • y := by
  obtain ⟨g, g', hgg⟩ := sum_two_of_equiv hn (levelOneEquiv h hM) (induced h Φ hΦ)
  obtain ⟨σ, hσ⟩ := hres g
  obtain ⟨τ, hτ⟩ := hres g'
  refine ⟨ρ σ + ρ τ, AddSubgroup.add_mem _ (AddSubgroup.subset_closure ⟨σ, rfl⟩)
    (AddSubgroup.subset_closure ⟨τ, rfl⟩), fun x hx => ?_⟩
  let xx : Λ := ⟨x, hx⟩
  have hs1 := h.stable σ x hx
  have hs2 := h.stable τ x hx
  have hmem : Φ x - (ρ σ + ρ τ) x ∈ Λ := Λ.sub_mem (hΦ x hx) (Λ.add_mem hs1 hs2)
  have e : (⟨Φ x - (ρ σ + ρ τ) x, hmem⟩ : Λ) = ⟨Φ x, hΦ x hx⟩ - (⟨ρ σ x, hs1⟩ + ⟨ρ τ x, hs2⟩) :=
    Subtype.ext rfl
  have h0 : π ⟨Φ x - (ρ σ + ρ τ) x, hmem⟩ = 0 := by
    rw [e, map_sub, map_add, h.comp σ xx hs1, h.comp τ xx hs2, ← induced_apply h Φ hΦ xx, hgg,
      hσ, hτ, sub_self]
  obtain ⟨y, hy⟩ := (h.ker _).mp h0
  refine ⟨y.1, y.2, ?_⟩
  have := congrArg Subtype.val hy
  rw [AddSubgroup.coe_nsmul, pow_one, two_nsmul] at this
  rw [two_smul]
  exact this

end Reduction

section Elliptic

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]

theorem isReduction_of_realizes {A : AbelianRealization F L} {E : WeierstrassCurve F}
    (hR : Realizes A E) (hT : Torsion A) (k : ℕ) :
    ∃ π : A.lattice →+ torsion L E k,
      IsReduction (fun σ => A.rep σ) A.lattice (torsionAction L E k) π k := by
  obtain ⟨π, hs, hk, hc⟩ := hR.2.2 k
  exact ⟨π, ⟨hs, hk, hT.2, hc, fun t => Subtype.ext t.2⟩⟩

theorem mem_closure_of_residual {A : AbelianRealization F L} {E : WeierstrassCurve F}
    (hR : Realizes A E) (hT : Torsion A)
    (hres : ∀ f : torsion L E 1 ≃+ torsion L E 1, ∃ σ : Gal(L/F),
      ∀ P, torsionAction L E 1 σ P = f P)
    (k : ℕ) (f : torsion L E k →+ torsion L E k) :
    f ∈ AddSubgroup.closure (Set.range (torsionAction L E k)) := by
  obtain ⟨M, hM⟩ := hT.1
  obtain ⟨π1, h1⟩ := isReduction_of_realizes hR hT 1
  obtain ⟨πk, hk⟩ := isReduction_of_realizes hR hT k
  have hn : 2 * A.dimension = 2 := by rw [hR.1]
  exact mem_closure_of_base hk hM (base_of_residual h1 hM hn hres) f

end Elliptic

end B0198.Criteria
