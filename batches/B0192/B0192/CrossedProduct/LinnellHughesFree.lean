module

public import B0192.CrossedProduct.Uniqueness

@[expose] public section

namespace B0192

universe u

noncomputable section

namespace CrossedProduct

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G) {L : Subgroup G}

theorem isHughesFree_of_isLinnell (hL : IsLocallyIndicable L) {i : DivRep (X.sub L)}
    (hi : X.IsLinnell L i) : X.IsHughesFree L i := by
  classical
  refine ⟨hL, hi.1, hi.2.1, fun H hH _ _ χ _ t ht => ?_⟩
  have hML : χ.ker.map H.subtype ≤ L := fun x hx => by
    obtain ⟨y, -, rfl⟩ := hx
    exact hH y.2
  rw [← X.unitClosure_eq_coefficientField i hML, linearIndependent_iff']
  intro S c hsum j hj
  set e := S.equivFin.symm with he
  let w : Fin S.card → L := fun k => ⟨(t : G) ^ ((e k : ℤ)), L.zpow_mem (hH t.2) _⟩
  have hw : ∀ a b, (w a : G) * (w b : G)⁻¹ ∈ χ.ker.map H.subtype → a = b := by
    intro a b hab
    obtain ⟨y, hy, hyeq⟩ := hab
    have hy' : y = t ^ ((e a : ℤ) - (e b : ℤ)) := Subtype.ext (by
      rw [Subgroup.coe_zpow, zpow_sub]
      exact hyeq)
    have hy2 : χ y = 1 := hy
    rw [hy', map_zpow, ht, ← ofAdd_zsmul, smul_eq_mul, mul_one] at hy2
    have h1 : (e a : ℤ) = e b := by
      have := ofAdd_eq_one.1 hy2
      omega
    exact e.injective (Subtype.ext h1)
  have hlin := hi.2.2 _ hML S.card w hw
  rw [← X.unitClosure_eq_coefficientField i hML, Fintype.linearIndependent_iff] at hlin
  set t₀ := X.lift L ⟨t, hH t.2⟩ with ht₀
  have hdeg : ∀ k, X.degree L (t₀ ^ ((e k : ℤ)) * (X.lift L (w k))⁻¹) ∈
      (χ.ker.map H.subtype).subgroupOf L := by
    intro k
    rw [map_mul, map_inv, map_zpow, ht₀, X.degree_lift, X.degree_lift]
    have h1 : (⟨(t : G), hH t.2⟩ : L) ^ ((e k : ℤ)) * (w k)⁻¹ = 1 := by
      rw [mul_inv_eq_one]
      exact Subtype.ext (by simp [w])
    rw [h1]
    exact Subgroup.one_mem _
  have h0 := hlin (fun k => ⟨(c (e k) : i.D) *
      (X.unitHom i (t₀ ^ ((e k : ℤ)) * (X.lift L (w k))⁻¹) : i.D),
      Subfield.mul_mem _ (c (e k)).2 (unit_mem_unitClosure _ _ (hdeg k))⟩) (by
    rw [← hsum]
    calc ∑ k : Fin S.card, (⟨(c (e k) : i.D) *
          (X.unitHom i (t₀ ^ ((e k : ℤ)) * (X.lift L (w k))⁻¹) : i.D),
          Subfield.mul_mem _ (c (e k)).2 (unit_mem_unitClosure _ _ (hdeg k))⟩ :
            unitClosure (X.degree L) (X.unitHom i) ((χ.ker.map H.subtype).subgroupOf L)) •
          i.map (X.subUnit L (w k))
        = ∑ k : Fin S.card, (c (e k) : i.D) * (X.unitHom i t₀ : i.D) ^ ((e k : ℤ)) :=
          Finset.sum_congr rfl fun k _ => by
            show (c (e k) : i.D) *
                (X.unitHom i (t₀ ^ ((e k : ℤ)) * (X.lift L (w k))⁻¹) : i.D) *
                (X.unitHom i (X.lift L (w k)) : i.D) = _
            rw [mul_assoc, ← Units.val_mul, ← map_mul, inv_mul_cancel_right, map_zpow,
              Units.val_zpow_eq_zpow_val]
      _ = ∑ x : S, (c x : i.D) * (X.unitHom i t₀ : i.D) ^ (x : ℤ) :=
          Fintype.sum_equiv e _ _ fun _ => rfl
      _ = ∑ j ∈ S, c j • i.map (X.subUnit L ⟨t, hH t.2⟩) ^ j :=
          Finset.sum_coe_sort S fun j => (c j : i.D) * (X.unitHom i t₀ : i.D) ^ j)
  have h1 := congrArg Subtype.val (h0 (e.symm ⟨j, hj⟩))
  dsimp only at h1
  rw [Equiv.apply_symm_apply] at h1
  exact Subtype.ext ((mul_eq_zero.1 h1).resolve_right (Units.ne_zero _))

theorem isLinnell_iff_isHughesFree (hL : IsLocallyIndicable L) (i : DivRep (X.sub L)) :
    X.IsLinnell L i ↔ X.IsHughesFree L i :=
  ⟨X.isHughesFree_of_isLinnell hL, X.isLinnell_of_isHughesFree⟩

theorem hasUniqueLinnell_of_isHughesFree {i : DivRep (X.sub ⊤)} (hi : X.IsHughesFree ⊤ i) :
    X.HasUniqueLinnell :=
  ⟨i, X.isLinnell_of_isHughesFree hi, fun _ hj =>
    X.exists_unique_ringEquiv_of_isHughesFree hi (X.isHughesFree_of_isLinnell hi.1 hj)⟩

end CrossedProduct

end

end B0192
