module

public import B0192.Descent.ScalarExtension

@[expose] public section

namespace B0192.CrossedProduct

universe u

open MulAction

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {L M N : Subgroup G} {i : DivRep (X.sub L)}
  {S : Type*} [Ring S] [IsDedekindFiniteMonoid S]

theorem exists_extension_of_isLinnell [Finite (L ⧸ M.subgroupOf L)] (h : M ≤ L)
    (hi : X.IsLinnell L i) (f : X.R →+* S) (ρ : X.coefficientField i M →+* S)
    (hρ : ∀ x : X.sub M, ρ ((X.coefficientRep i h).map x) = f x.val) :
    ∃ p : i.D →+* S, ∀ x : X.sub L, p (i.map x) = f x.val := by
  let _ := Fintype.ofFinite (L ⧸ M.subgroupOf L)
  obtain ⟨s, hs, hd⟩ := exists_right_transversal L M
  let F := X.coefficientField i M
  let v := fun a => X.lift L (s a)
  let w := fun u : X.homogeneousUnits L => f (X.homogeneousValue u)
  have hw (u t) : w (u * t) = w u * w t := map_mul f _ _
  have hspan := X.span_transversal hi.2.1 hs
  obtain ⟨T, hT⟩ := exists_additive_extension (X.linearIndependent_transversal h hi hd)
    hspan ρ (fun a => w (v a))
  have ht (c : F) (u : X.homogeneousUnits L) :
      T (c.val * (X.unitHom i u : i.D)) = ρ c * w u := by
    obtain ⟨a, ha⟩ := hs (X.degree L u)
    let t := u * (v a)⁻¹
    have hm : (X.degree L t : G) ∈ M := by
      simp only [t, v, map_mul, map_inv, X.degree_lift, Subgroup.coe_mul, Subgroup.coe_inv]
      exact ha
    have hh : X.homogeneousValue t ∈ X.sub M := by
      rw [X.homogeneousValue_eq]
      exact mul_mem (X.coeff_mem_sub M _) (X.unit_mem_sub hm)
    let x : X.sub M := ⟨X.homogeneousValue t, hh⟩
    let d : F := (X.coefficientRep i h).map x
    have hdi : d.val = (X.unitHom i t : i.D) := rfl
    have hdw : ρ d = w t := hρ x
    have eq := hT (c * d) a
    change T (c.val * d.val * (X.unitHom i (v a) : i.D)) = ρ (c * d) * w (v a) at eq
    rw [hdi, map_mul ρ, hdw, mul_assoc, mul_assoc, ← Units.val_mul, ← map_mul, ← hw,
      show t * v a = u from inv_mul_cancel_right _ _] at eq
    exact eq
  have hu (u) : T (X.unitHom i u) = w u := by
    simpa only [OneMemClass.coe_one, one_mul, map_one] using ht 1 u
  have h1 : T 1 = 1 := by simpa [w, homogeneousValue_one] using hu 1
  have hmul : ∀ x y, T (x * y) = T x * T y := by
    apply map_mul_of_division_generators T h1 (X.unitClosure_top i hi.2.1)
    rintro _ ⟨u, _, rfl⟩ y
    have hy : y ∈ Submodule.span F (Set.range fun a => i.map (X.subUnit L (s a))) :=
      hspan.symm ▸ Submodule.mem_top
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hy
    rw [Finset.sum_mul, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    change T ((c a).val * (X.unitHom i (v a) : i.D) * (X.unitHom i u : i.D)) =
      T ((c a).val * (X.unitHom i (v a) : i.D)) * T (X.unitHom i u)
    rw [mul_assoc, ← Units.val_mul, ← map_mul, ht, ht, hu, hw, mul_assoc]
  let p : i.D →+* S := { T with map_one' := h1, map_mul' := hmul }
  have he : p.comp i.map = f.comp (X.sub L).subtype := X.ringHom_ext_of_homogeneous hu
  exact ⟨p, fun x => DFunLike.congr_fun he x⟩

theorem existsUnique_treeRingHom_of_finiteIndex [N.FiniteIndex] {B : DivRep (X.sub N)}
    {T : TreeAction G} {j : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}
    (hj : ∀ v, X.IsLinnell _ (j v)) (hB : X.IsHughesFree N B)
    (f : X.R →+* S) (e : B.D →+* S) (he : ∀ x : X.sub N, e (B.map x) = f x.val) :
    ∃! q : X.treeRing T j →+* S, ∀ x, q (X.treeRingOf T j x) = f x := by
  have hh (v : T.V) : ∃ p : (j v).D →+* S,
      ∀ x : X.sub (stabilizer G v), p ((j v).map x) = f x.val := by
    let V := stabilizer G v
    let M := N ⊓ V
    have h₁ : M ≤ V := inf_le_right
    have h₂ : M ≤ N := inf_le_left
    have hf : Finite (V ⧸ M.subgroupOf V) := by
      unfold M
      rw [Subgroup.inf_subgroupOf_right]
      infer_instance
    have hm := isLocallyIndicable_of_le h₂ hB.1
    obtain ⟨ψ, hψ⟩ := X.exists_ringHom_of_isHughesFree
      (X.isHughesFree_of_isLinnell hm (X.isLinnell_coefficientRep h₁ (hj v)))
      (X.isHughesFree_of_isLinnell hm
        (X.isLinnell_coefficientRep h₂ (X.isLinnell_of_isHughesFree hB)))
    let φ := e.comp (X.coefficientField B M).subtype
    exact X.exists_extension_of_isLinnell h₁ (hj v) f (φ.comp ψ) fun x =>
      (congrArg φ (hψ x)).trans (he (Subring.inclusion (X.sub_mono h₂) x))
  choose p hp using hh
  exact X.existsUnique_treeRingHom f p hp fun v => (hj v).2.1

end B0192.CrossedProduct
