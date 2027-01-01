module

public import B0198.Moment.Local.UnramifiedCharacters
public import B0198.Moment.Local.TwistedCyclic

public section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment B0198.RamifiedCharacters
open Topology Filter
open scoped Pointwise

theorem unramified_finite_local_coboundary : UnramifiedFiniteLocalCoboundary := by
  classical
  intro F L _ _ _ _ _ p u z hu hz um u2 ui zi zc
  have : CompactSpace (decomposition L (.inl p)) := isCompact_iff_compactSpace.mp
    (decomposition_closed (F := F) (primeAbove L p)).isCompact
  obtain ⟨U, hU⟩ := uniform_locallyConstant z u hz hu
  let I : Subgroup (decomposition L (.inl p)) :=
    ((primeAbove L p).inertia Gal(L/F)).subgroupOf
      (MulAction.stabilizer Gal(L/F) (primeAbove L p))
  have : I.Normal := inertia_normal (primeAbove L p)
  have memI : ∀ g : decomposition L (.inl p),
      g ∈ I ↔ g.1 ∈ (primeAbove L p).inertia Gal(L/F) := fun g => Subgroup.mem_subgroupOf
  let H : Subgroup (decomposition L (.inl p)) := I ⊔ U.toSubgroup
  have hHo : IsOpen (H : Set (decomposition L (.inl p))) :=
    Subgroup.isOpen_mono le_sup_right U.isOpen'
  let W : Subgroup (decomposition L (.inl p)) :=
    { carrier := {w | ∀ g h, z (g * w) h = z g h ∧ z g (h * w) = z g h ∧ u (g * w) = u g}
      mul_mem' := by
        intro a b ha hb
        have ha' : ∀ g h, z (g * a) h = z g h ∧ z g (h * a) = z g h ∧ u (g * a) = u g := ha
        have hb' : ∀ g h, z (g * b) h = z g h ∧ z g (h * b) = z g h ∧ u (g * b) = u g := hb
        intro g h
        refine ⟨?_, ?_, ?_⟩
        · rw [← mul_assoc, (hb' (g * a) h).1, (ha' g h).1]
        · rw [← mul_assoc, (hb' g (h * a)).2.1, (ha' g h).2.1]
        · rw [← mul_assoc, (hb' (g * a) h).2.2, (ha' g h).2.2]
      one_mem' := by
        intro g h
        simp only [mul_one, and_self]
      inv_mem' := by
        intro a ha
        have ha' : ∀ g h, z (g * a) h = z g h ∧ z g (h * a) = z g h ∧ u (g * a) = u g := ha
        intro g h
        have e1 := (ha' (g * a⁻¹) h).1
        have e2 := (ha' g (h * a⁻¹)).2.1
        have e3 := (ha' (g * a⁻¹) h).2.2
        rw [inv_mul_cancel_right] at e1 e2 e3
        exact ⟨e1.symm, e2.symm, e3.symm⟩ }
  have hHW : H ≤ W := by
    refine sup_le (fun i hi g h => ⟨(zi g h i ((memI i).mp hi)).1,
      (zi g h i ((memI i).mp hi)).2, ui g i ((memI i).mp hi)⟩)
      (fun w hw g h => ⟨?_, ?_, ?_⟩)
    · simpa using (hU g h w 1 hw (one_mem _)).1
    · simpa using (hU g h 1 w (one_mem _) hw).1
    · exact (hU g h w 1 hw (one_mem _)).2
  have : Finite (decomposition L (.inl p) ⧸ H) := H.quotient_finite_of_isOpen hHo
  let q := QuotientGroup.mk' H
  have lq : IsLocallyConstant q := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have hn : {x : decomposition L (.inl p) | g⁻¹ * x ∈ H} ∈ 𝓝 g := by
      apply (hHo.preimage (continuous_const.mul continuous_id)).mem_nhds
      show g⁻¹ * g ∈ H
      rw [inv_mul_cancel]
      exact H.one_mem
    filter_upwards [hn] with x hx
    exact ((QuotientGroup.eq (s := H)).mpr hx).symm
  have hI : ∀ g : decomposition L (.inl p), g.1 ∈ (primeAbove L p).inertia Gal(L/F) →
      q g = 1 := fun g hg =>
    (QuotientGroup.eq_one_iff g).mpr (le_sup_left (a := I) ((memI g).mpr hg))
  let φ : decomposition L (.inl p) := ⟨selPhi L p, (selPhi_spec p).2⟩
  obtain ⟨ψ, lψ, ψφ, -, ψq⟩ :=
    exists_unramified_character p q lq hI φ rfl 4 (by norm_num)
  have m0 : 0 < orderOf (q φ) := orderOf_pos _
  have : NeZero (4 * orderOf (q φ)) := ⟨by positivity⟩
  have : NeZero (orderOf (q φ)) := ⟨m0.ne'⟩
  have move : ∀ a b : decomposition L (.inl p), q a = q b →
      (∀ h, z a h = z b h) ∧ (∀ g, z g a = z g b) ∧ u a = u b := by
    intro a b hab
    have hw : a⁻¹ * b ∈ W := hHW ((QuotientGroup.eq (s := H)).mp hab)
    have hw' : ∀ g h, z (g * (a⁻¹ * b)) h = z g h ∧ z g (h * (a⁻¹ * b)) = z g h ∧
        u (g * (a⁻¹ * b)) = u g := hw
    refine ⟨fun h => ?_, fun g => ?_, ?_⟩
    · calc z a h = z (a * (a⁻¹ * b)) h := ((hw' a h).1).symm
        _ = z b h := by rw [mul_inv_cancel_left]
    · calc z g a = z g (a * (a⁻¹ * b)) := ((hw' g a).2.1).symm
        _ = z g b := by rw [mul_inv_cancel_left]
    · calc u a = u (a * (a⁻¹ * b)) := ((hw' a a).2.2).symm
        _ = u b := by rw [mul_inv_cancel_left]
  let π := ZMod.castHom (dvd_mul_left (orderOf (q φ)) 4) (ZMod (orderOf (q φ)))
  have hπ : ∀ x : ZMod (4 * orderOf (q φ)), (π x).val = x.val % orderOf (q φ) := by
    intro x
    change (ZMod.castHom (dvd_mul_left (orderOf (q φ)) 4) (ZMod (orderOf (q φ))) x).val = _
    rw [ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.val_natCast]
  have coset : ∀ g, q g = q (φ ^ (π (ψ g).toAdd).val) := by
    intro g
    rw [ψq g, map_pow, hπ]
    exact (pow_mod_orderOf _ _).symm
  let ω : ZMod (orderOf (q φ)) → ZMod (orderOf (q φ)) → R :=
    fun a b => z (φ ^ a.val) (φ ^ b.val)
  let ν : ZMod (orderOf (q φ)) → R := fun a => u (φ ^ a.val)
  have hz' : ∀ g h, z g h = ω (π (ψ g).toAdd) (π (ψ h).toAdd) := by
    intro g h
    rw [(move _ _ (coset g)).1 h, (move _ _ (coset h)).2.1]
  have hu' : ∀ g, u g = ν (π (ψ g).toAdd) := fun g => (move _ _ (coset g)).2.2
  have surj : Function.Surjective ψ := by
    intro x
    refine ⟨φ ^ (Multiplicative.toAdd x).val, ?_⟩
    rw [map_pow, ψφ, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
  exact twisted_unramified_local_entry (orderOf (q φ)) m0 ψ lψ surj ν ω u z hu' um u2 hz' zc

theorem unramified_local_coboundary : UnramifiedLocalCoboundary :=
  fun F L _ _ _ _ _ p _ => unramified_finite_local_coboundary F L p

end B0198.Moment.Local
