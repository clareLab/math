module

public import B0096.Homology.Ordered
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.PUnit
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic

@[expose] public section

namespace B0096

noncomputable section

open Finsupp CategoryTheory

section Quotients

variable {k : Type*} [Field k] {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
  [Module k N]

theorem finrank_quotient_codRestrict (f : M →ₗ[k] N) (Z : Submodule k N)
    (hf : ∀ x, f x ∈ Z) :
    Module.finrank k (Z ⧸ LinearMap.range (f.codRestrict Z hf)) =
      Module.finrank k (Z.map (LinearMap.range f).mkQ) := by
  let φ := (LinearMap.range f).mkQ ∘ₗ Z.subtype
  have hker : LinearMap.ker φ = LinearMap.range (f.codRestrict Z hf) := by
    ext ⟨z, hz⟩
    simp only [φ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, congrArg Subtype.val hx⟩
  have hrange : LinearMap.range φ = Z.map (LinearMap.range f).mkQ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  exact ((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (φ.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange))).finrank_eq

end Quotients

variable {k : Type} [Field k]

section Inhomogeneous

variable {H : Type} [Group H]

theorem finrank_groupHomology (A : Rep k H) (n : ℕ) :
    Module.finrank k (groupHomology A n) =
      betti (C := fun n => (Fin n → H) →₀ A)
        (fun n => (groupHomology.inhomogeneousChains.d A n).hom) n := by
  have key : ∀ (j l : ℕ) (hj : (ComplexShape.down ℕ).prev n = j)
      (hl : (ComplexShape.down ℕ).next n = l),
      Module.finrank k (groupHomology A n) = Module.finrank k
        ((LinearMap.ker ((groupHomology.inhomogeneousChains A).d n l).hom).map
          (LinearMap.range ((groupHomology.inhomogeneousChains A).d j n).hom).mkQ) := by
    intro j l hj hl
    have e1 := ((groupHomology.inhomogeneousChains A).homologyIsoSc' j n l hj hl).toLinearEquiv
    have e2 := ((groupHomology.inhomogeneousChains A).sc' j n l).moduleCatHomologyIso.toLinearEquiv
    rw [show Module.finrank k (groupHomology A n) = Module.finrank k
        (((groupHomology.inhomogeneousChains A).sc' j n l).homology) from e1.finrank_eq,
      e2.finrank_eq]
    exact finrank_quotient_codRestrict _ _ _
  cases n with
  | zero =>
    rw [key 1 0 (by simp) (by simp), (groupHomology.inhomogeneousChains A).shape 0 0 (by simp),
      groupHomology.inhomogeneousChains.d_def, ModuleCat.hom_zero, LinearMap.ker_zero]
    rfl
  | succ m =>
    rw [key (m + 2) m (by simp) (by simp), groupHomology.inhomogeneousChains.d_def,
      groupHomology.inhomogeneousChains.d_def]
    rfl

theorem inhomogeneous_d_single (n : ℕ) (h : Fin (n + 1) → H) (c : k) :
    (groupHomology.inhomogeneousChains.d (Rep.trivial k H k) n).hom (single h c) =
      single (fun i => h i.succ) c + ∑ j : Fin (n + 1),
        (-1 : k) ^ ((j : ℕ) + 1) • single (Fin.contractNth j (· * ·) h) c := by
  simp [groupHomology.inhomogeneousChains.d]

end Inhomogeneous

section Bar

variable (H : Type) [Group H]

def barSet (n : ℕ) : Set (Fin (n + 1) → H) :=
  Set.univ

omit [Group H] in
theorem mem_barSet {n : ℕ} (f : Fin (n + 1) → H) : f ∈ barSet H n :=
  Set.mem_univ f

omit [Group H] in
theorem isFaceClosed_barSet : IsFaceClosed (barSet H) :=
  fun _ _ _ _ => mem_barSet H _

instance (n : ℕ) : MulAction H (barSet H n) where
  smul g f := ⟨fun i => g * f.1 i, mem_barSet H _⟩
  one_smul _ := Subtype.ext (funext fun _ => one_mul _)
  mul_smul _ _ _ := Subtype.ext (funext fun _ => mul_assoc _ _ _)

variable {H}

theorem barSet_smul_apply {n : ℕ} (g : H) (f : barSet H n) (i : Fin (n + 1)) :
    (g • f).1 i = g * f.1 i :=
  rfl

theorem bar_free (n : ℕ) (g : H) (f : barSet H n) (h : g • f = f) : g = 1 :=
  mul_right_cancel ((congrFun (congrArg Subtype.val h) 0).trans (one_mul _).symm)

theorem isEquivariant_barBoundary (n : ℕ) :
    IsEquivariant (H := H) (orderedBoundary (k := k) (isFaceClosed_barSet H) n) :=
  isEquivariant_orderedBoundary _ (fun _ _ _ _ => rfl) n

theorem isAcyclicCarrier_bar :
    IsAcyclicCarrier (H := H) (k := k) (Θ := fun n => barSet H n) (P := Unit)
      (orderedBoundary (isFaceClosed_barSet H)) (fun _ _ => ()) :=
  isAcyclicCarrier_of_cone (isFaceClosed_barSet H) _ (fun _ _ _ => rfl) (fun _ _ _ => le_rfl)
    (fun _ => 1) (fun _ _ _ _ => ⟨mem_barSet H _, le_rfl⟩)
    (fun _ => ⟨⟨fun _ => 1, mem_barSet H _⟩, le_rfl⟩)

def barQuotientEquiv (n : ℕ) :
    (Fin n → H) ≃ MulAction.orbitRel.Quotient (⊤ : Subgroup H) (barSet H n) where
  toFun h := Quotient.mk _ ⟨Fin.partialProd h, mem_barSet H _⟩
  invFun := Quotient.lift (fun f => fun i => (f.1 i.castSucc)⁻¹ * f.1 i.succ) (by
    intro f f' hff'
    obtain ⟨x, hx⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 hff')
    subst hx
    funext i
    change ((x : H) * f'.1 i.castSucc)⁻¹ * ((x : H) * f'.1 i.succ) = _
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left])
  left_inv h := funext fun i => Fin.partialProd_right_inv h i
  right_inv := by
    intro o
    induction o using Quotient.inductionOn with
    | h f =>
    apply Quotient.sound
    change MulAction.orbitRel _ _ _ _
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    refine ⟨⟨(f.1 0)⁻¹, Subgroup.mem_top _⟩, Subtype.ext (funext fun i => ?_)⟩
    have hf := congrFun (Fin.partialProd_left_inv f.1) i
    simp only [Pi.smul_apply, smul_eq_mul] at hf
    change (f.1 0)⁻¹ * f.1 i = Fin.partialProd (fun i => (f.1 i.castSucc)⁻¹ * f.1 i.succ) i
    rw [← hf, inv_mul_cancel_left]

theorem barQuotientEquiv_apply (n : ℕ) (h : Fin n → H) :
    barQuotientEquiv n h = Quotient.mk _ ⟨Fin.partialProd h, mem_barSet H _⟩ :=
  rfl

theorem barQuotientEquiv_tail (n : ℕ) (h : Fin (n + 1) → H) :
    barQuotientEquiv n (fun i => h i.succ) =
      Quotient.mk _ (simplexFace (isFaceClosed_barSet H) 0
        (⟨Fin.partialProd h, mem_barSet H _⟩ : barSet H (n + 1))) := by
  apply Quotient.sound
  change MulAction.orbitRel _ _ _ _
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  refine ⟨⟨(h 0)⁻¹, Subgroup.mem_top _⟩, Subtype.ext (funext fun i => ?_)⟩
  change (h 0)⁻¹ * Fin.partialProd h ((0 : Fin (n + 2)).succAbove i) =
    Fin.partialProd (fun i => h i.succ) i
  rw [Fin.succAbove_zero, Fin.partialProd_succ', inv_mul_cancel_left]
  rfl

theorem barQuotientEquiv_contractNth (n : ℕ) (h : Fin (n + 1) → H) (j : Fin (n + 1)) :
    barQuotientEquiv n (Fin.contractNth j (· * ·) h) =
      Quotient.mk _ (simplexFace (isFaceClosed_barSet H) j.succ
        (⟨Fin.partialProd h, mem_barSet H _⟩ : barSet H (n + 1))) := by
  rw [barQuotientEquiv_apply]
  congr 1
  exact Subtype.ext (Fin.partialProd_contractNth h j)

theorem barQuotientEquiv_comm (n : ℕ) (x : (Fin (n + 1) → H) →₀ k) :
    Finsupp.domLCongr (R := k) (barQuotientEquiv n)
        ((groupHomology.inhomogeneousChains.d (Rep.trivial k H k) n).hom x) =
      descend ⊤ (orderedBoundary (k := k) (isFaceClosed_barSet H) n)
        (Finsupp.domLCongr (R := k) (barQuotientEquiv (n + 1)) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add v w hv hw => simp only [map_add, hv, hw]
  | single h c =>
    have e1 : Finsupp.domLCongr (R := k) (barQuotientEquiv (n + 1)) (single h c) =
        orbitProjection ⊤
          (single (⟨Fin.partialProd h, mem_barSet H _⟩ : barSet H (n + 1)) c) := by
      rw [Finsupp.domLCongr_single, orbitProjection_single]
      rfl
    rw [inhomogeneous_d_single, e1, descend_orbitProjection ⊤ (isEquivariant_barBoundary n),
      orderedBoundary_single, map_add, map_sum, Finsupp.domLCongr_single, barQuotientEquiv_tail]
    conv_rhs => rw [Fin.sum_univ_succ, smul_add, map_add]
    simp only [map_sum, Finset.smul_sum, Finsupp.domLCongr_single,
      barQuotientEquiv_contractNth, orbitProjection_single, smul_single, smul_eq_mul, mul_one,
      Fin.val_zero, pow_zero, Fin.val_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]

end Bar

section Resolution

variable {G : Type} [Group G] {Ξ : ℕ → Type} [∀ n, MulAction G (Ξ n)]

theorem mem_piece_unit {X : Type*} (z : X →₀ k) : z ∈ piece (fun _ : X => ()) () :=
  (Finsupp.mem_supported k z).2 fun _ _ => show () ≤ () from le_rfl

theorem betti_descend_top_eq (Λ : Subgroup G) {d : ∀ n, (Ξ (n + 1) →₀ k) →ₗ[k] (Ξ n →₀ k)}
    (hd : ∀ n, IsEquivariant (H := G) (d n)) (n : ℕ) :
    betti (C := fun n => MulAction.orbitRel.Quotient (⊤ : Subgroup Λ) (Ξ n) →₀ k)
        (fun n => descend ⊤ (d n)) n =
      betti (C := fun n => MulAction.orbitRel.Quotient Λ (Ξ n) →₀ k)
        (fun n => descend Λ (d n)) n := by
  let e : ∀ n, MulAction.orbitRel.Quotient (⊤ : Subgroup Λ) (Ξ n) ≃
      MulAction.orbitRel.Quotient Λ (Ξ n) := fun n =>
    Quotient.congr (Equiv.refl _) fun a b => by
      rw [MulAction.orbitRel_apply, MulAction.orbitRel_apply, MulAction.mem_orbit_iff,
        MulAction.mem_orbit_iff]
      exact ⟨fun ⟨g, hg⟩ => ⟨g.1, hg⟩, fun ⟨g, hg⟩ => ⟨⟨g, Subgroup.mem_top _⟩, hg⟩⟩
  have hproj : ∀ m (v : Ξ m →₀ k),
      Finsupp.domLCongr (R := k) (e m) (orbitProjection ⊤ v) = orbitProjection Λ v := by
    intro m v
    induction v using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add v w hv hw => simp only [map_add, hv, hw]
    | single x c =>
      rw [orbitProjection_single, orbitProjection_single, Finsupp.domLCongr_single]
      rfl
  refine betti_eq_of_linearEquiv (fun n => Finsupp.domLCongr (R := k) (e n)) (fun m x => ?_) n
  obtain ⟨w, rfl⟩ := orbitProjection_surjective (⊤ : Subgroup Λ) x
  rw [descend_orbitProjection (⊤ : Subgroup Λ) (fun (h : Λ) v => hd m (h : G) v), hproj, hproj,
    descend_orbitProjection Λ (hd m)]

theorem finrank_groupHomology_eq_betti {d : ∀ n, (Ξ (n + 1) →₀ k) →ₗ[k] (Ξ n →₀ k)}
    (hfree : ∀ n (g : G) (x : Ξ n), g • x = x → g = 1)
    (hd : ∀ n, IsEquivariant (H := G) (d n)) (hc : IsComplex (C := fun n => Ξ n →₀ k) d)
    (hε : ∀ v, augmentation (Ξ 0) (d 0 v) = 0) (hne : Nonempty (Ξ 0))
    (h0 : ∀ z, augmentation (Ξ 0) z = 0 → ∃ c, d 0 c = z)
    (hsucc : ∀ n z, d n z = 0 → ∃ c, d (n + 1) c = z) (Λ : Subgroup G) (n : ℕ) :
    Module.finrank k (groupHomology (Rep.trivial k Λ k) n) =
      betti (C := fun n => MulAction.orbitRel.Quotient Λ (Ξ n) →₀ k)
        (fun n => descend Λ (d n)) n := by
  have hcar : IsAcyclicCarrier (H := Λ) (k := k) (P := Unit) d (fun _ _ => ()) :=
    ⟨fun _ _ _ => rfl, fun _ _ => mem_piece_unit _, fun _ => ⟨hne.some, le_rfl⟩,
      fun _ z _ hz => (h0 z hz).elim fun c hc => ⟨c, mem_piece_unit c, hc⟩,
      fun _ m z _ hz => (hsucc m z hz).elim fun c hc => ⟨c, mem_piece_unit c, hc⟩⟩
  rw [finrank_groupHomology, ← betti_descend_top_eq Λ hd]
  have e1 := betti_descend_eq_of_carriers (H := Λ) (k := k) (⊤ : Subgroup Λ)
    (fun _ {_ _} _ => le_rfl) (fun m g x hx => Subtype.ext (hfree m g x hx))
    (fun m g f hf => bar_free m g f hf) (fun m h v => hd m h v) isEquivariant_barBoundary hc
    (isComplex_orderedBoundary _) hε (augmentation_orderedBoundary_zero _) hcar
    isAcyclicCarrier_bar n
  rw [e1]
  exact betti_eq_of_linearEquiv (fun n => Finsupp.domLCongr (R := k) (barQuotientEquiv n))
    (fun m x => barQuotientEquiv_comm m x) n

end Resolution

end

end B0096
