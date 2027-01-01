module

public import B0205.Crossed.CyclicDirections
public import B0205.Crossed.HomogeneousUnits
public import B0194.Rank.MatrixModels
public import B0194.Rank.DivisionRank

@[expose] public noncomputable section

namespace B0205

open B0194 Matrix
open scoped Classical

universe w

variable {E : Type*} {G : Type*} {R : Type*} [DivisionRing E] [Group G] [Ring R]

namespace CrossedProduct

variable (C : CrossedProduct E G R)

theorem exists_u_zpow (t : G) (z : ℤ) :
    ∃ a : E, a ≠ 0 ∧ (((C.u t) ^ z : Rˣ) : R) = C.ι a * C.u (t ^ z) := by
  have hm : C.u t ∈ C.homogeneousUnits := ⟨t, 1, one_ne_zero, by rw [map_one, one_mul]⟩
  let v : C.homogeneousUnits := ⟨C.u t, hm⟩
  have hv : C.degree v = t := by
    obtain ⟨a, ha, h⟩ := C.exists_eq_degree v
    refine C.degree_unique (b := 1) ha (h.symm.trans ?_)
    show (C.u t : R) = C.ι 1 * C.u t
    rw [map_one, one_mul]
  obtain ⟨a, ha, h⟩ := C.exists_eq_degree (v ^ z)
  refine ⟨a, ha, ?_⟩
  rw [map_zpow, hv] at h
  exact h

theorem map_u_zpow {D : Type*} [DivisionRing D] (φ : R →+* D) (t : G) (z : ℤ) :
    φ (((C.u t) ^ z : Rˣ) : R) = φ (C.u t) ^ z := by
  have h := Units.val_zpow_eq_zpow_val (Units.map (φ : R →* D) (C.u t)) z
  rw [← map_zpow] at h
  simpa only [Units.coe_map, MonoidHom.coe_ofClass] using h

theorem map_u_ne_zero {D : Type*} [DivisionRing D] (φ : R →+* D) (g : G) : φ (C.u g) ≠ 0 :=
  ((C.u g).isUnit.map φ).ne_zero

theorem twistWith_fixed {X : Type*} (f : G → Equiv.Perm X) {x : R}
    (hx : ∀ g ∈ (C.coeff x).support, f g = 1) (α β : X) :
    C.twistWith f x α β = if β = α then x else 0 := by
  have h : C.twistWith f x α β =
      (C.coeff x).sum fun g a => if β = α then C.ι a * C.u g else 0 := by
    refine Finsupp.sum_congr fun g hg => ?_
    rw [hx g hg, Equiv.Perm.one_apply]
  rw [h]
  by_cases hαβ : β = α
  · simp only [hαβ, ↓reduceIte]
    exact C.sum_coeff x
  · simp [hαβ]

variable {C}

theorem CyclicInvariant.independent {D : Type*} [DivisionRing D] (φ : R →+* D)
    {r : SylvesterRank R} (hr : ∀ i j (X : Mat R i j), r.rank X = rowRank (X.map φ))
    {H : Subgroup G} {χ : H →* Multiplicative ℤ} (h : C.CyclicInvariant r χ) (t : H)
    (ht : χ t = Multiplicative.ofAdd 1) (S : Finset ℤ) (c : ℤ → D)
    (hc : ∀ z ∈ S, c z ∈ Subfield.closure
      (φ '' {x | ∀ g ∈ (C.coeff x).support, ∃ h : H, χ h = 1 ∧ (h : G) = g}))
    (he : ∑ z ∈ S, c z * φ (C.u t) ^ z = 0) : ∀ z ∈ S, c z = 0 := by
  let m := (S ×ˢ S).sup fun q => (q.2 - q.1).natAbs
  have hb : Set.InjOn (fun z : ℤ => (z : ZMod (m + 1))) S := by
    intro x hx y hy he'
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y (m + 1)).mp he'
    have hl : (y - x).natAbs ≤ m :=
      Finset.le_sup (f := fun q : ℤ × ℤ => (q.2 - q.1).natAbs)
        (show (x, y) ∈ S ×ˢ S from Finset.mem_product.mpr ⟨hx, hy⟩)
    exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega))).symm
  let X := Multiplicative (ZMod (m + 1))
  let p := divisionRank D
  have hr' : ∀ i j (A : Mat R i j), r.rank A = p.rank (A.map φ) :=
    fun i j A => (hr i j A).trans (p.rank_eq_rowRank _).symm
  let F := C.cyclicHom φ χ (m + 1)
  have hF : ∀ i j (A : Mat (C.sub H) i j),
      (p.amplification X).rank (A.map F) = rowRank (A.map (φ.comp (C.sub H).subtype)) := by
    intro i j A
    rw [← h.rank_cyclicHom φ p hr' (m + 1)]
    exact p.rank_eq_rowRank _
  let Γ := divisionClosure ((φ.comp (C.sub H).subtype).prod F).range
  have hzero : ∀ Y : Matrix X X D, (0, Y) ∈ Γ → Y = 0 := by
    intro Y hm
    have h1 := scalarRank_of_mem_graph (φ.comp (C.sub H).subtype) F (p.amplification X) hF hm
    rw [SylvesterRank.scalarRank_zero] at h1
    exact p.amplification_faithful (divisionRank_faithful D) Y h1
  let f := (RingHom.id D).prod (Matrix.scalar X)
  let K : Subfield D :=
    { (Γ.comap f) with
      inv_mem' := by
        intro a ha
        by_cases h0 : a = 0
        · rw [h0, _root_.inv_zero]
          exact (Γ.comap f).zero_mem
        change f a ∈ Γ at ha
        change f a⁻¹ ∈ Γ
        exact inv_mem_divisionClosure _ ha
          (by rw [← map_mul, mul_inv_cancel₀ h0, map_one])
          (by rw [← map_mul, inv_mul_cancel₀ h0, map_one]) }
  have hK : Subfield.closure
      (φ '' {x | ∀ g ∈ (C.coeff x).support, ∃ h : H, χ h = 1 ∧ (h : G) = g}) ≤ K := by
    refine Subfield.closure_le.mpr ?_
    rintro _ ⟨y, hy, rfl⟩
    have hyH : C.IsSupportedIn H y := fun g hg => by
      obtain ⟨k, _, rfl⟩ := hy g hg
      exact k.2
    have hFy : F ⟨y, hyH⟩ = Matrix.scalar X (φ y) := by
      ext α β
      change φ (C.twistWith (cyclicShift χ (m + 1)) y α β) = _
      rw [C.twistWith_fixed _ (fun g hg => ?_)]
      · rw [Matrix.scalar_apply, Matrix.diagonal_apply]
        by_cases hαβ : α = β
        · subst hαβ
          simp
        · simp [hαβ, Ne.symm hαβ]
      · obtain ⟨k, hk, rfl⟩ := hy g hg
        ext x
        rw [cyclicShift_coe, hk]
        simp
    have hmem : ((φ.comp (C.sub H).subtype).prod F) ⟨y, hyH⟩ ∈ Γ :=
      le_divisionClosure _ ⟨_, rfl⟩
    change f (φ y) ∈ Γ
    convert hmem using 1
    exact Prod.ext rfl hFy.symm
  have hw : ∀ z : ℤ, ∃ hz : C.IsSupportedIn H (((C.u t) ^ z : Rˣ) : R),
      (φ (((C.u t) ^ z : Rˣ) : R), F ⟨_, hz⟩) ∈ Γ ∧
      ∀ α β, F ⟨_, hz⟩ α β = if β * Multiplicative.ofAdd ((z : ℤ) : ZMod (m + 1)) = α
        then φ (((C.u t) ^ z : Rˣ) : R) else 0 := by
    intro z
    obtain ⟨a, _, hwa⟩ := C.exists_u_zpow (t : G) z
    have hzH : C.IsSupportedIn H (((C.u t) ^ z : Rˣ) : R) := by
      rw [hwa]
      exact C.isSupportedIn_homogeneous (H.zpow_mem t.2 z) a
    refine ⟨hzH, le_divisionClosure _ ⟨⟨_, hzH⟩, rfl⟩, fun α β => ?_⟩
    have h1 := C.cyclicHom_homogeneous φ χ (m + 1) (t ^ z) a ⟨_, hzH⟩ hwa α β
    rw [h1]
    have h2 : (χ (t ^ z)).toAdd = z := by
      rw [map_zpow, ht, toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one]
    rw [h2]
  choose hzH hwΓ hwF using hw
  let Y := ∑ z ∈ S, Matrix.scalar X (c z) * F ⟨_, hzH z⟩
  have hmem : (∑ z ∈ S, ((c z, Matrix.scalar X (c z)) *
      (φ (((C.u t) ^ z : Rˣ) : R), F ⟨_, hzH z⟩) : D × Matrix X X D)) ∈ Γ :=
    Γ.sum_mem fun z hz => Γ.mul_mem (hK (hc z hz)) (hwΓ z)
  have hsum : (∑ z ∈ S, ((c z, Matrix.scalar X (c z)) *
      (φ (((C.u t) ^ z : Rˣ) : R), F ⟨_, hzH z⟩) : D × Matrix X X D)) = (0, Y) := by
    refine Prod.ext ?_ ?_
    · rw [← he]
      refine (map_sum (RingHom.fst D (Matrix X X D)) _ S).trans
        (Finset.sum_congr rfl fun z _ => ?_)
      show c z * φ (((C.u t) ^ z : Rˣ) : R) = c z * φ (C.u t) ^ z
      rw [C.map_u_zpow]
    · exact map_sum (RingHom.snd D (Matrix X X D)) _ S
  rw [hsum] at hmem
  have hY := hzero Y hmem
  intro z hz
  have hterm : ∀ z' ∈ S, (Matrix.scalar X (c z') * F ⟨_, hzH z'⟩)
      (Multiplicative.ofAdd ((z : ℤ) : ZMod (m + 1))) 1 =
        if z' = z then c z * φ (((C.u t) ^ z : Rˣ) : R) else 0 := by
    intro z' hz'
    rw [Matrix.scalar_apply, Matrix.diagonal_mul, hwF, one_mul]
    by_cases hzz : z' = z
    · subst hzz
      simp
    · have hne : Multiplicative.ofAdd ((z' : ℤ) : ZMod (m + 1)) ≠
          Multiplicative.ofAdd ((z : ℤ) : ZMod (m + 1)) :=
        fun h' => hzz (hb hz' hz (Multiplicative.ofAdd.injective h'))
      simp [hne, hzz]
  have hentry := congrArg (fun M => M (Multiplicative.ofAdd ((z : ℤ) : ZMod (m + 1))) 1) hY
  simp only [Y, Matrix.sum_apply, Matrix.zero_apply] at hentry
  rw [Finset.sum_congr rfl hterm] at hentry
  simp only [Finset.sum_ite_eq', hz, ↓reduceIte] at hentry
  refine (mul_eq_zero.mp hentry).resolve_right ?_
  rw [C.map_u_zpow]
  exact zpow_ne_zero z (C.map_u_ne_zero φ t)

theorem exists_hughesFree_of_locallyCyclicInvariant {U : Type w} [Ring U] (φ : R →+* U)
    (p : SylvesterRank U) (hi : Function.Injective φ)
    (hz : ∀ n (A : Mat U n n), p.rank A = 0 → A = 0)
    (hu : ∀ n (A : Mat U n n), p.rank A = n → IsUnit A)
    (hc : C.LocallyCyclicInvariant (p.comap φ)) :
    ∃ (D : Type w) (_ : DivisionRing D) (ψ : R →+* D), IsHughesFreeCP C D ψ ∧
      ∀ m n (A : Mat R m n), p.rank (A.map φ) = rowRank (A.map ψ) := by
  let T := divisionClosure φ.range
  have ht (x : T) (hx : x ≠ 0) : IsUnit x := by
    have hh := isUnit_of_locallyCyclicInvariant (C := C) p hz hu (fun _ _ _ => rfl) hc
      x.property (fun he => hx (Subtype.ext he))
    obtain ⟨y, hxy, hyx⟩ := isUnit_iff_exists.mp hh
    exact isUnit_iff_exists.mpr ⟨⟨y, inv_mem_divisionClosure _ x.property hxy hyx⟩,
      Subtype.ext hxy, Subtype.ext hyx⟩
  have hn : Nontrivial U := ⟨0, 1, fun h =>
    zero_ne_one (p.scalarRank_zero.symm.trans ((congrArg p.scalarRank h).trans
      p.scalarRank_one))⟩
  let : DivisionRing T := DivisionRing.ofIsUnitOrEqZero fun x =>
    or_iff_not_imp_right.mpr (ht x)
  let ψ := φ.codRestrict T (fun x => le_divisionClosure _ ⟨x, rfl⟩)
  have he (m n) (A : Mat R m n) : p.rank (A.map φ) = rowRank (A.map ψ) :=
    (p.comap T.subtype).rank_eq_rowRank (A.map ψ)
  have hi' : Function.Injective ψ := fun _ _ h => hi (congrArg Subtype.val h)
  let S := Subfield.closure (Set.range ψ)
  have hg : S = ⊤ := by
    have hs : T ≤ S.toSubring.map T.subtype := by
      refine sInf_le ⟨?_, ?_⟩
      · rintro _ ⟨x, rfl⟩
        exact ⟨ψ x, Subfield.subset_closure ⟨x, rfl⟩, rfl⟩
      · rintro _ y ⟨x, hx, rfl⟩ hxy hyx
        have hne : x ≠ 0 := by
          intro h
          simp [h] at hxy
        refine ⟨x⁻¹, S.inv_mem hx, ?_⟩
        rw [← mul_one (T.subtype x⁻¹), ← hxy, ← mul_assoc, ← map_mul,
          inv_mul_cancel₀ hne, map_one, one_mul]
    apply top_unique
    intro x _
    obtain ⟨y, hy, he'⟩ := hs x.property
    exact (show y = x from Subtype.ext he') ▸ (show y ∈ S from hy)
  refine ⟨T, inferInstance, ψ, ⟨hi', hg, ?_⟩, he⟩
  intro K _ χ _ t ht' s c hcK hsum
  exact (cyclicInvariant_all p hz hu hc K χ).independent ψ he t ht' s c hcK hsum

end CrossedProduct

end B0205
