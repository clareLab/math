module

public import B0192.CrossedProduct.LinnellHughesFree
public import B0192.Descent.Extension
public import B0192.Descent.Restriction
public import B0192.Descent.Span

@[expose] public section

namespace B0192.CrossedProduct

universe u

variable {G K : Type u} [Group G] [DivisionRing K] (X : CrossedProduct K G)
  {L M : Subgroup G} {i j : DivRep (X.sub L)}

theorem exists_ringHom_of_transversal {ι : Type u} [Fintype ι] {s : ι → L}
    (hs : ∀ g : L, ∃ a, (g : G) * (s a : G)⁻¹ ∈ M)
    (hd : ∀ a b, (s a : G) * (s b : G)⁻¹ ∈ M → a = b)
    (h : M ≤ L) (hi : X.IsLinnell L i)
    (ρ : X.coefficientField i M →+* j.D)
    (hρ : ∀ x : X.sub M, ρ ((X.coefficientRep i h).map x) =
      j.map (Subring.inclusion (X.sub_mono h) x)) :
    ∃ θ : i.D →+* j.D, ∀ x, θ (i.map x) = j.map x := by
  let F := X.coefficientField i M
  let v := fun a => X.lift L (s a)
  have hspan := X.span_transversal hi.2.1 hs
  obtain ⟨T, hT⟩ := exists_addMonoidHom_of_basis (X.linearIndependent_transversal h hi hd)
    hspan ρ (fun a => (X.unitHom j (v a) : j.D))
  have ht : ∀ (c : F) (u : X.homogeneousUnits L),
      T (c.val * (X.unitHom i u : i.D)) = ρ c * (X.unitHom j u : j.D) := by
    intro c u
    obtain ⟨a, ha⟩ := hs (X.degree L u)
    let w := u * (v a)⁻¹
    have hw : (X.degree L w : G) ∈ M := by
      simp only [w, v, map_mul, map_inv, X.degree_lift, Subgroup.coe_mul, Subgroup.coe_inv]
      exact ha
    have hm : X.homogeneousValue w ∈ X.sub M := by
      rw [X.homogeneousValue_eq]
      exact mul_mem (X.coeff_mem_sub M _) (X.unit_mem_sub hw)
    let x : X.sub M := ⟨X.homogeneousValue w, hm⟩
    let d : F := (X.coefficientRep i h).map x
    have hdi : d.val = (X.unitHom i w : i.D) := rfl
    have hdj : ρ d = (X.unitHom j w : j.D) := hρ x
    have eq := hT (c * d) a
    change T (c.val * d.val * (X.unitHom i (v a) : i.D)) =
      ρ (c * d) * (X.unitHom j (v a) : j.D) at eq
    rw [hdi, map_mul ρ, hdj, mul_assoc, mul_assoc, ← Units.val_mul, ← Units.val_mul,
      ← map_mul (X.unitHom i), ← map_mul (X.unitHom j),
      show w * v a = u from inv_mul_cancel_right _ _] at eq
    exact eq
  have hu : ∀ u, T (X.unitHom i u) = (X.unitHom j u : j.D) := fun u => by
    simpa only [OneMemClass.coe_one, one_mul, map_one] using ht 1 u
  have h1 : T 1 = 1 := by simpa only [map_one, Units.val_one] using hu 1
  have hmul : ∀ x y, T (x * y) = T x * T y := by
    apply map_mul_of_generators T h1 (X.unitClosure_top i hi.2.1)
    rintro _ ⟨u, _, rfl⟩ y
    have hy : y ∈ Submodule.span F (Set.range fun a => i.map (X.subUnit L (s a))) :=
      hspan.symm ▸ Submodule.mem_top
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hy
    rw [Finset.sum_mul, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    change T ((c a).val * (X.unitHom i (v a) : i.D) * (X.unitHom i u : i.D)) =
      T ((c a).val * (X.unitHom i (v a) : i.D)) * T (X.unitHom i u)
    rw [mul_assoc, ← Units.val_mul, ← map_mul, ht, ht, hu, map_mul, Units.val_mul, mul_assoc]
  let θ : i.D →+* j.D := { T with map_one' := h1, map_mul' := hmul }
  have he : θ.comp i.map = j.map := X.ringHom_ext_of_homogeneous hu
  exact ⟨θ, fun x => DFunLike.congr_fun he x⟩

theorem exists_ringHom_of_isLinnell [Finite (L ⧸ M.subgroupOf L)] (h : M ≤ L)
    (hM : IsLocallyIndicable M) (hi : X.IsLinnell L i) (hj : X.IsLinnell L j) :
    ∃ θ : i.D →+* j.D, ∀ x, θ (i.map x) = j.map x := by
  let _ := Fintype.ofFinite (L ⧸ M.subgroupOf L)
  let s := fun a : L ⧸ M.subgroupOf L => a.out⁻¹
  have hs : ∀ g : L, ∃ a, (g : G) * (s a : G)⁻¹ ∈ M := by
    intro g
    let a : L ⧸ M.subgroupOf L := ↑(g⁻¹)
    refine ⟨a, ?_⟩
    change g * (s a)⁻¹ ∈ M.subgroupOf L
    have he : (↑(g⁻¹) : L ⧸ M.subgroupOf L) = ↑a.out := (QuotientGroup.out_eq' a).symm
    simpa only [s, inv_inv] using QuotientGroup.eq.1 he
  have hd : ∀ a b, (s a : G) * (s b : G)⁻¹ ∈ M → a = b := by
    intro a b hab
    change a.out⁻¹ * (b.out⁻¹)⁻¹ ∈ M.subgroupOf L at hab
    rw [inv_inv] at hab
    exact (QuotientGroup.out_eq' a).symm.trans
      ((QuotientGroup.eq.2 hab).trans (QuotientGroup.out_eq' b))
  obtain ⟨ψ, hψ⟩ := X.exists_ringHom_of_isHughesFree
    (X.isHughesFree_of_isLinnell hM (X.isLinnell_coefficientRep h hi))
    (X.isHughesFree_of_isLinnell hM (X.isLinnell_coefficientRep h hj))
  apply X.exists_ringHom_of_transversal hs hd h hi ((X.coefficientField j M).subtype.comp ψ)
  intro x
  exact congrArg (X.coefficientField j M).subtype (hψ x)

theorem virtuallyLocallyIndicableUniqueness : VirtuallyLocallyIndicableUniqueness.{u} := by
  intro G K _ _ Y L M _ i j h hM hi hj
  obtain ⟨θ, hθ⟩ := Y.exists_ringHom_of_isLinnell h hM hi hj
  obtain ⟨ψ, hψ⟩ := Y.exists_ringHom_of_isLinnell h hM hj hi
  have h1 : ψ.comp θ = RingHom.id i.D := Y.ringHom_eq_of_isEpic hi.2.1 fun x => by
    rw [RingHom.comp_apply, hθ, hψ, RingHom.id_apply]
  have h2 : θ.comp ψ = RingHom.id j.D := Y.ringHom_eq_of_isEpic hj.2.1 fun x => by
    rw [RingHom.comp_apply, hψ, hθ, RingHom.id_apply]
  refine ⟨RingEquiv.ofRingHom θ ψ h2 h1, hθ, fun e he => ?_⟩
  have heq : e.toRingHom = θ := Y.ringHom_eq_of_isEpic hi.2.1 fun x =>
    (he x).trans (hθ x).symm
  exact RingEquiv.ext fun x => DFunLike.congr_fun heq x

end B0192.CrossedProduct
