module

public import B0096.Construction.Special
public import B0096.Cubical.Covering
public import B0096.Groupoid.CanonicalPath
public import Mathlib.Algebra.Field.Rat

@[expose] public section

namespace B0096

noncomputable section

open CategoryTheory Pointwise PrecubicalSet Finsupp

namespace PrecubicalSet

theorem isConnected_and_isSimplyConnected_of_paths (X : PrecubicalSet) (z₀ : X.cube 0)
    (c : ∀ z, X.pointObj z₀ ⟶ X.pointObj z)
    (hc : ∀ e : X.cube 1, c (X.face 0 false e) ≫ X.edgeClass e = c (X.face 0 true e)) :
    X.IsConnected ∧ X.IsSimplyConnected := by
  have key : ∀ {a b : CategoryTheory.Quotient X.SquareRel} (m : a ⟶ b),
      c (X.vertexOf a) ≫ m = c (X.vertexOf b) := by
    intro a b m
    refine hom_induction (motive := fun {a b} m => c (X.vertexOf a) ≫ m = c (X.vertexOf b))
      (fun e => hc e) (fun e => ?_) (fun v => Category.comp_id _) (fun f g hf hg => ?_) m
    · change c (X.face 0 true e) ≫ inv (X.edgeClass e) = c (X.face 0 false e)
      rw [← hc e, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (fun m => m ≫ g) hf).trans hg)
  refine ⟨fun u v => ⟨Groupoid.inv (c u) ≫ c v⟩, fun v m => ?_⟩
  exact (cancel_epi (c v)).1 ((key m).trans (Category.comp_id _).symm)

end PrecubicalSet

theorem mem_of_mem_edgeSpan {W : Type*} {S G : Set (FreeGroup W)} {t₀ t : FreeGroup W}
    (h₀ : t₀ ∈ G) (hstep : ∀ g ∈ S, ∀ x, g * FreeGroup.of x ∈ S →
      (g ∈ G ↔ g * FreeGroup.of x ∈ G))
    (h : single t (1 : ℚ) - single t₀ 1 ∈ edgeSpan ℚ S) : t ∈ G := by
  classical
  let φ : (FreeGroup W →₀ ℚ) →ₗ[ℚ] ℚ := linearCombination ℚ fun g => if g ∈ G then 1 else 0
  have hφ : ∀ v ∈ edgeSpan ℚ S, φ v = 0 := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hv
    rw [← Finsupp.sum_single w, map_finsuppSum, map_finsuppSum]
    refine Finset.sum_eq_zero fun p hp => ?_
    obtain ⟨g, x⟩ := p
    have hpS := (mem_supported ℚ w).1 hw hp
    change φ (cayleyBoundary ℚ (single (g, x) (w (g, x)))) = 0
    rw [cayleyBoundary_single, map_smul, map_sub, linearCombination_single,
      linearCombination_single]
    by_cases hg : g ∈ G
    · have hg' := (hstep g hpS.1 x hpS.2).1 hg
      simp [hg, hg']
    · have hg' : g * FreeGroup.of x ∉ G := fun h' => hg ((hstep g hpS.1 x hpS.2).2 h')
      simp [hg, hg']
  have h1 := hφ _ h
  rw [map_sub, linearCombination_single, linearCombination_single] at h1
  by_contra ht
  simp [ht, h₀] at h1

variable {r : ℕ} {V : Type} [DecidableEq V] [MulAction (FreeGroup (Fin r)) V]
  {L : AbstractSimplicialComplex V} (R : ℕ)

local notation "𝒜" => RightAngledArtinGroup (subdivisionGraph L)
local notation "𝒵" => cubeComplex r L R

def cubeVertex (p : 𝒜 × FreeGroup (Fin r)) : (cubeComplex r L R).cube 0 :=
  ⟨(p, Fin.elim0), fun j => j.elim0, fun j => j.elim0⟩

abbrev vertexPoint (p : 𝒜 × FreeGroup (Fin r)) :
    CategoryTheory.Quotient (cubeComplex r L R).SquareRel :=
  (cubeComplex r L R).pointObj (cubeVertex R p)

variable {R}

omit [DecidableEq V] in
theorem cubeVertex_eq {z : (cubeComplex r L R).cube 0} {p : 𝒜 × FreeGroup (Fin r)}
    (h : z.1.1 = p) :
    z = cubeVertex R p :=
  cubeComplex_cube_zero_ext h

omit [DecidableEq V] in
theorem source_eq (e : (cubeComplex r L R).cube 1) :
    (cubeComplex r L R).face 0 false e = cubeVertex R e.1.1 :=
  cubeVertex_eq (mul_one _)

omit [DecidableEq V] in
theorem target_eq (e : (cubeComplex r L R).cube 1) :
    (cubeComplex r L R).face 0 true e = cubeVertex R (e.1.1 * cubeGenerator L (e.1.2 0)) :=
  cubeVertex_eq rfl

omit [DecidableEq V] in
theorem fin_one_lt (j j' : Fin 1) (h : j < j') : False := by
  rw [Fin.fin_one_eq_zero j, Fin.fin_one_eq_zero j'] at h
  exact lt_irrefl _ h

def horizontalEdge (a : 𝒜) (s : L.faces) (t : FreeGroup (Fin r)) (ht : t ∈ treeSet R s.1) :
    (cubeComplex r L R).cube 1 :=
  ⟨((a, t), fun _ => Sum.inl s), fun j j' h => (fin_one_lt j j' h).elim, fun _ s' hs =>
    ⟨by cases Sum.inl_injective hs; exact ht, fun _ _ hi => absurd hi Sum.inl_ne_inr⟩⟩

def verticalEdge (a : 𝒜) (t : FreeGroup (Fin r)) (i : Fin r) : (cubeComplex r L R).cube 1 :=
  ⟨((a, t), fun _ => Sum.inr i), fun j j' h => (fin_one_lt j j' h).elim,
    fun _ _ hs => absurd hs Sum.inr_ne_inl⟩

def horizontalStep (a : 𝒜) (s : L.faces) (t : FreeGroup (Fin r)) (ht : t ∈ treeSet R s.1) :
    vertexPoint R (a, t) ⟶ vertexPoint R (a * PresentedGroup.of s, t) :=
  eqToHom (congrArg (cubeComplex r L R).pointObj (source_eq (horizontalEdge a s t ht)).symm) ≫
    (cubeComplex r L R).edgeClass (horizontalEdge a s t ht) ≫
      eqToHom (congrArg (cubeComplex r L R).pointObj ((target_eq _).trans (congrArg (cubeVertex R)
        (Prod.ext rfl (mul_one t)))))

def verticalStep (a : 𝒜) (t : FreeGroup (Fin r)) (i : Fin r) :
    vertexPoint R (a, t) ⟶ vertexPoint R (a, t * FreeGroup.of i) :=
  eqToHom (congrArg (cubeComplex r L R).pointObj (source_eq (verticalEdge (R := R) a t i)).symm) ≫
    (cubeComplex r L R).edgeClass (verticalEdge a t i) ≫
      eqToHom (congrArg (cubeComplex r L R).pointObj ((target_eq _).trans (congrArg (cubeVertex R)
        (Prod.ext (mul_one a) rfl))))

def squareHV (a : 𝒜) (s : L.faces) (t : FreeGroup (Fin r)) (i : Fin r)
    (ht : t ∈ treeSet R s.1) (hti : t * FreeGroup.of i ∈ treeSet R s.1) :
    (cubeComplex r L R).cube 2 :=
  ⟨((a, t), ![Sum.inl s, Sum.inr i]), by
    refine ⟨fun j j' h => ?_, fun j s' hs => ?_⟩
    · fin_cases j <;> fin_cases j'
      · exact absurd h (lt_irrefl _)
      · exact trivial
      · exact absurd h (by decide)
      · exact absurd h (lt_irrefl _)
    · fin_cases j
      · cases Sum.inl_injective hs
        refine ⟨ht, fun j' i' hi => ?_⟩
        fin_cases j'
        · exact absurd hi Sum.inl_ne_inr
        · cases Sum.inr_injective hi
          exact hti
      · exact absurd hs Sum.inr_ne_inl⟩

def squareHH (a : 𝒜) (s s' : L.faces) (t : FreeGroup (Fin r)) (hss : s'.1 ⊂ s.1)
    (ht : t ∈ treeSet R s'.1) : (cubeComplex r L R).cube 2 :=
  ⟨((a, t), ![Sum.inl s, Sum.inl s']), by
    refine ⟨fun j j' h => ?_, fun j s'' hs => ?_⟩
    · fin_cases j <;> fin_cases j'
      · exact absurd h (lt_irrefl _)
      · exact hss
      · exact absurd h (by decide)
      · exact absurd h (lt_irrefl _)
    · refine ⟨?_, fun j' i' hi => ?_⟩
      · fin_cases j
        · cases Sum.inl_injective hs
          exact treeSet_mono hss.subset ht
        · cases Sum.inl_injective hs
          exact ht
      · fin_cases j' <;> exact absurd hi Sum.inl_ne_inr⟩

omit [DecidableEq V] in
theorem horizontalStep_comp_verticalStep (a : 𝒜) (s : L.faces) (t : FreeGroup (Fin r))
    (i : Fin r) (ht : t ∈ treeSet R s.1) (hti : t * FreeGroup.of i ∈ treeSet R s.1) :
    horizontalStep a s t ht ≫ verticalStep (a * PresentedGroup.of s) t i =
      verticalStep a t i ≫ horizontalStep a s (t * FreeGroup.of i) hti := by
  obtain ⟨q, hq⟩ : ∃ q, q = squareHV a s t i ht hti := ⟨_, rfl⟩
  have hs := (𝒵).square_eq q
  have e1 : (𝒵).face 1 false q = horizontalEdge a s t ht :=
    by subst hq; exact Subtype.ext (Prod.ext (mul_one _) (funext fun j => by fin_cases j; rfl))
  have e2 : (𝒵).face 0 true q = verticalEdge (a * PresentedGroup.of s) t i :=
    by subst hq; exact Subtype.ext (Prod.ext (Prod.ext rfl (mul_one t))
      (funext fun j => by fin_cases j; rfl))
  have e3 : (𝒵).face 0 false q = verticalEdge a t i :=
    by subst hq; exact Subtype.ext (Prod.ext (mul_one _) (funext fun j => by fin_cases j; rfl))
  have e4 : (𝒵).face 1 true q =
      horizontalEdge a s (t * FreeGroup.of i) hti :=
    by subst hq; exact Subtype.ext (Prod.ext (Prod.ext (mul_one a) rfl)
      (funext fun j => by fin_cases j; rfl))
  rw [edgeClass_congr e1, edgeClass_congr e2, edgeClass_congr e3, edgeClass_congr e4] at hs
  have X : vertexPoint R (a, t) = (𝒵).pointObj ((𝒵).face 0 false ((𝒵).face 1 false q)) :=
    congrArg (𝒵).pointObj ((source_eq _).symm.trans (congrArg ((𝒵).face 0 false) e1).symm)
  have Y : (𝒵).pointObj ((𝒵).face 0 true ((𝒵).face 0 true q)) =
      vertexPoint R (a * PresentedGroup.of s, t * FreeGroup.of i) :=
    congrArg (𝒵).pointObj ((congrArg ((𝒵).face 0 true) e2).trans ((target_eq _).trans
      (congrArg (cubeVertex R) (Prod.ext (mul_one _) rfl))))
  have h := congrArg (fun m => eqToHom X ≫ m ≫ eqToHom Y) hs
  simp only [horizontalStep, verticalStep, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc] at h ⊢
  exact h

omit [DecidableEq V] in
theorem horizontalStep_comp_horizontalStep (a : 𝒜) (s s' : L.faces) (t : FreeGroup (Fin r))
    (hss : s'.1 ⊂ s.1) (ht : t ∈ treeSet R s'.1) :
    horizontalStep a s t (treeSet_mono hss.subset ht) ≫
      horizontalStep (a * PresentedGroup.of s) s' t ht =
      horizontalStep a s' t ht ≫ horizontalStep (a * PresentedGroup.of s') s t
        (treeSet_mono hss.subset ht) ≫
        eqToHom (congrArg (vertexPoint R)
          (show (a * PresentedGroup.of s' * PresentedGroup.of s, t) =
            (a * PresentedGroup.of s * PresentedGroup.of s', t) by
          rw [mul_assoc, mul_assoc, (RightAngledArtinGroup.commute_of (Gr := subdivisionGraph L)
            (u := s) (v := s') (Or.inr hss)).eq])) := by
  obtain ⟨q, hq⟩ : ∃ q, q = squareHH a s s' t hss ht := ⟨_, rfl⟩
  have hs := (𝒵).square_eq q
  have e1 : (𝒵).face 1 false q =
      horizontalEdge a s t (treeSet_mono hss.subset ht) :=
    by subst hq; exact Subtype.ext (Prod.ext (mul_one _) (funext fun j => by fin_cases j; rfl))
  have e2 : (𝒵).face 0 true q =
      horizontalEdge (a * PresentedGroup.of s) s' t ht :=
    by subst hq; exact Subtype.ext (Prod.ext (Prod.ext rfl (mul_one t))
      (funext fun j => by fin_cases j; rfl))
  have e3 : (𝒵).face 0 false q = horizontalEdge a s' t ht :=
    by subst hq; exact Subtype.ext (Prod.ext (mul_one _) (funext fun j => by fin_cases j; rfl))
  have e4 : (𝒵).face 1 true q =
      horizontalEdge (a * PresentedGroup.of s') s t (treeSet_mono hss.subset ht) :=
    by subst hq; exact Subtype.ext (Prod.ext (Prod.ext rfl (mul_one t))
      (funext fun j => by fin_cases j; rfl))
  rw [edgeClass_congr e1, edgeClass_congr e2, edgeClass_congr e3, edgeClass_congr e4] at hs
  have X : vertexPoint R (a, t) = (𝒵).pointObj ((𝒵).face 0 false ((𝒵).face 1 false q)) :=
    congrArg (𝒵).pointObj ((source_eq _).symm.trans (congrArg ((𝒵).face 0 false) e1).symm)
  have Y : (𝒵).pointObj ((𝒵).face 0 true ((𝒵).face 0 true q)) =
      vertexPoint R (a * PresentedGroup.of s * PresentedGroup.of s', t) :=
    congrArg (𝒵).pointObj ((congrArg ((𝒵).face 0 true) e2).trans ((target_eq _).trans
      (congrArg (cubeVertex R) (Prod.ext rfl (mul_one _)))))
  have h := congrArg (fun m => eqToHom X ≫ m ≫ eqToHom Y) hs
  simp only [horizontalStep, Category.assoc, eqToHom_trans, eqToHom_trans_assoc] at h ⊢
  exact h

omit [DecidableEq V] in
theorem exists_tree_path (a : 𝒜) :
    ∃ β : ∀ t : FreeGroup (Fin r), vertexPoint R (a, 1) ⟶ vertexPoint R (a, t),
      ∀ t i, β (t * FreeGroup.of i) = β t ≫ verticalStep a t i :=
  exists_canonical_path (gen := FreeGroup.of) (obj := fun t => vertexPoint R (a, t))
    (fun t i => verticalStep a t i) (fun _ _ => False)
    (fun w => ⟨w, by simp [FreeGroup.lift_of_eq_id]⟩) (fun _ _ h => h.elim)
    (fun w hw => by
      rw [show w = 1 by simpa [FreeGroup.lift_of_eq_id] using hw]
      exact Subgroup.one_mem _)
    (fun _ _ _ h => h.elim)

theorem eqToHom_comp_groupoid_inv_family {C : Type*} [Groupoid C] {Q : Type*} {X Y : Q → C}
    (F : ∀ q, X q ⟶ Y q) {q q' : Q} (h : q = q') (e₁ : Y q = Y q') (e₂ : X q = X q') :
    eqToHom e₁ ≫ Groupoid.inv (F q') = Groupoid.inv (F q) ≫ eqToHom e₂ := by
  subst h
  simp

theorem lift_of_eq_mk {W : Type*} (rels : Set (FreeGroup W)) :
    FreeGroup.lift (PresentedGroup.of (rels := rels)) = PresentedGroup.mk rels :=
  FreeGroup.ext_hom _ _ fun x => by rw [FreeGroup.lift_apply_of]; rfl

omit [DecidableEq V] in
theorem isConnected_and_isSimplyConnected_cubeComplex {R₀ : ℕ}
    (hR₀ : ∀ s ∈ L.faces, ∀ u ∈ s, ∀ w ∈ s,
      ((orbitCoordinate (Γ := FreeGroup (Fin r)) u)⁻¹ * orbitCoordinate w).norm ≤ R₀)
    (hR : R₀ ≤ R) : (𝒵).IsConnected ∧ (𝒵).IsSimplyConnected := by
  choose β hβ using fun a : 𝒜 => exists_tree_path (r := r) (R := R) a
  choose v hv using fun s : L.faces => (L.isRelLowerSet_faces s.2).1
  have hts : ∀ s : L.faces, orbitCoordinate (Γ := FreeGroup (Fin r)) (v s) ∈ treeSet R s.1 :=
    fun s => orbitCoordinate_mem_treeSet (hv s)
  let H : ∀ (a : 𝒜) (s : L.faces),
      vertexPoint R (a, 1) ⟶ vertexPoint R (a * PresentedGroup.of s, 1) :=
    fun a s => β a _ ≫ horizontalStep a s _ (hts s) ≫ Groupoid.inv (β (a * PresentedGroup.of s) _)
  have hmove : ∀ (a : 𝒜) (s : L.faces) (g : FreeGroup (Fin r)) (x : Fin r)
      (hg : g ∈ treeSet R s.1) (hgx : g * FreeGroup.of x ∈ treeSet R s.1),
      β a (g * FreeGroup.of x) ≫ horizontalStep a s _ hgx ≫
        Groupoid.inv (β (a * PresentedGroup.of s) (g * FreeGroup.of x)) =
      β a g ≫ horizontalStep a s g hg ≫ Groupoid.inv (β (a * PresentedGroup.of s) g) := by
    intro a s g x hg hgx
    rw [hβ, hβ, Category.assoc, ← reassoc_of% horizontalStep_comp_verticalStep a s g x hg hgx]
    simp only [groupoid_inv_comp, groupoid_comp_inv_assoc]
  have hslide : ∀ (a : 𝒜) (s : L.faces) (t : FreeGroup (Fin r)) (ht : t ∈ treeSet R s.1),
      β a t ≫ horizontalStep a s t ht ≫ Groupoid.inv (β (a * PresentedGroup.of s) t) = H a s := by
    intro a s t ht
    have hG := mem_of_mem_edgeSpan (G := {t | ∀ ht : t ∈ treeSet R s.1,
        β a t ≫ horizontalStep a s t ht ≫ Groupoid.inv (β (a * PresentedGroup.of s) t) = H a s})
      (S := treeSet R s.1) (t₀ := orbitCoordinate (v s)) (fun _ => rfl)
      (fun g hg x hgx => ⟨fun h hgx' => by rw [hmove a s g x hg hgx']; exact h hg,
        fun h hg' => by rw [← hmove a s g x hg' hgx]; exact h hgx⟩)
      (single_sub_mem_edgeSpan_treeSet ℚ hR₀ hR s.2 (hv s) t ht)
    exact hG ht
  have hsq₁ : ∀ (a : 𝒜) (u w : L.faces), w.1 ⊂ u.1 →
      ∃ e, H a u ≫ H (a * PresentedGroup.of u) w =
        H a w ≫ H (a * PresentedGroup.of w) u ≫ eqToHom e := by
    intro a u w hwu
    have htu := treeSet_mono hwu.subset (hts w)
    have hc : a * PresentedGroup.of w * PresentedGroup.of u =
        a * PresentedGroup.of u * PresentedGroup.of w := by
      rw [mul_assoc, mul_assoc, (RightAngledArtinGroup.commute_of (Gr := subdivisionGraph L)
        (u := u) (v := w) (Or.inr hwu)).eq]
    refine ⟨congrArg (fun q => vertexPoint R (q, 1)) hc, ?_⟩
    rw [← hslide a u _ htu, ← hslide (a * PresentedGroup.of u) w _ (hts w),
      ← hslide a w _ (hts w), ← hslide (a * PresentedGroup.of w) u _ htu]
    simp only [Category.assoc, groupoid_inv_comp_assoc]
    rw [reassoc_of% horizontalStep_comp_horizontalStep a u w _ hwu (hts w),
      eqToHom_comp_groupoid_inv_family (fun q => β q (orbitCoordinate (v w))) hc]
  have hsq : ∀ (a : 𝒜) (u w : L.faces), (subdivisionGraph L).Adj u w →
      ∃ e, H a u ≫ H (a * PresentedGroup.of u) w =
        H a w ≫ H (a * PresentedGroup.of w) u ≫ eqToHom e := by
    rintro a u w (huw | hwu)
    · obtain ⟨e, he⟩ := hsq₁ a w u huw
      refine ⟨e.symm, ?_⟩
      have h2 := congrArg (fun m => m ≫ eqToHom e.symm) he
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h2
      exact h2.symm
    · exact hsq₁ a u w hwu
  obtain ⟨c, hc⟩ := exists_canonical_path (gen := (PresentedGroup.of : L.faces → 𝒜))
    (obj := fun a => vertexPoint R (a, 1)) H (subdivisionGraph L).Adj
    (fun x => by
      obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ x
      exact ⟨w, by rw [lift_of_eq_mk]⟩)
    (fun u w h => (RightAngledArtinGroup.commute_of h).eq)
    (fun w hw => (QuotientGroup.eq_one_iff w).1 (by rwa [lift_of_eq_mk] at hw)) hsq
  let C : ∀ z : (𝒵).cube 0, (𝒵).pointObj (cubeVertex R (1, 1)) ⟶ (𝒵).pointObj z := fun z =>
    (c z.1.1.1 ≫ β z.1.1.1 z.1.1.2) ≫ eqToHom (congrArg (𝒵).pointObj (cubeVertex_eq rfl).symm)
  have hCc : ∀ (z z' : (𝒵).cube 0) (h : z = z'),
      C z' = C z ≫ eqToHom (congrArg (𝒵).pointObj h) := by
    intro z z' h
    subst h
    simp
  have hCv : ∀ (a : 𝒜) (t : FreeGroup (Fin r)), C (cubeVertex R (a, t)) = c a ≫ β a t := by
    intro a t
    simp only [C]
    exact Category.comp_id _
  refine (𝒵).isConnected_and_isSimplyConnected_of_paths _ C fun e => ?_
  obtain ⟨⟨⟨a, t⟩, κ⟩, he⟩ := e
  obtain ⟨d, rfl⟩ : ∃ d, κ = fun _ => d := ⟨κ 0, funext fun j => by rw [Fin.fin_one_eq_zero j]⟩
  rcases d with s | i
  · have ht : t ∈ treeSet R s.1 := (he.2 0 s rfl).1
    change C ((𝒵).face 0 false (horizontalEdge a s t ht)) ≫
      (𝒵).edgeClass (horizontalEdge a s t ht) = C ((𝒵).face 0 true (horizontalEdge a s t ht))
    have h0 : cubeVertex R (a, t) = (𝒵).face 0 false (horizontalEdge a s t ht) :=
      (cubeVertex_eq (mul_one _)).symm
    have h1 : cubeVertex R (a * PresentedGroup.of s, t) =
        (𝒵).face 0 true (horizontalEdge a s t ht) :=
      (cubeVertex_eq (z := (𝒵).face 0 true (horizontalEdge a s t ht))
        (p := (a * PresentedGroup.of s, t)) (Prod.ext rfl (mul_one t))).symm
    rw [hCc _ _ h0, hCc _ _ h1, hCv, hCv, hc, ← hslide a s t ht]
    simp only [horizontalStep, Category.assoc, groupoid_inv_comp_assoc, eqToHom_trans,
      eqToHom_refl, Category.comp_id]
  · change C ((𝒵).face 0 false (verticalEdge a t i)) ≫ (𝒵).edgeClass (verticalEdge a t i) =
      C ((𝒵).face 0 true (verticalEdge a t i))
    have h0 : cubeVertex R (a, t) = (𝒵).face 0 false (verticalEdge (R := R) a t i) :=
      (cubeVertex_eq (mul_one _)).symm
    have h1 : cubeVertex R (a, t * FreeGroup.of i) =
        (𝒵).face 0 true (verticalEdge (R := R) a t i) :=
      (cubeVertex_eq (z := (𝒵).face 0 true (verticalEdge (R := R) a t i))
        (p := (a, t * FreeGroup.of i)) (Prod.ext (mul_one a) rfl)).symm
    rw [hCc _ _ h0, hCc _ _ h1, hCv, hCv, hβ]
    simp only [verticalStep, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

variable (hL : IsInvariant (FreeGroup (Fin r)) L) (Γ' : Subgroup (FreeGroup (Fin r)))
  (hfree : ∀ (g : FreeGroup (Fin r)) (v : V), g • v = v → g = 1)

theorem isConnected_quotientComplex {R₀ : ℕ}
    (hR₀ : ∀ s ∈ L.faces, ∀ u ∈ s, ∀ w ∈ s,
      ((orbitCoordinate (Γ := FreeGroup (Fin r)) u)⁻¹ * orbitCoordinate w).norm ≤ R₀)
    (hR : R₀ ≤ R) : (quotientComplex hL Γ' R hfree).IsConnected :=
  @isConnected_quotient (cubeComplex r L R) (SemidirectGroup hL Γ') _
    (cubeAction hL Γ' R hfree) (isEquivariantFace_cubeComplex hL Γ' R hfree)
    (isConnected_and_isSimplyConnected_cubeComplex hR₀ hR).1

theorem nonempty_mulEquiv_fundamentalGroup_quotientComplex {R₀ : ℕ}
    (hR₀ : ∀ s ∈ L.faces, ∀ u ∈ s, ∀ w ∈ s,
      ((orbitCoordinate (Γ := FreeGroup (Fin r)) u)⁻¹ * orbitCoordinate w).norm ≤ R₀)
    (hR : R₀ ≤ R) (v : (quotientComplex hL Γ' R hfree).cube 0) :
    Nonempty (SemidirectGroup hL Γ' ≃* (quotientComplex hL Γ' R hfree).FundamentalGroup v) :=
  @nonempty_mulEquiv_fundamentalGroup (cubeComplex r L R) (SemidirectGroup hL Γ') _
    (cubeAction hL Γ' R hfree) (isEquivariantFace_cubeComplex hL Γ' R hfree)
    (cubeAction_free hL Γ' R hfree) (isConnected_and_isSimplyConnected_cubeComplex hR₀ hR).1
    (isConnected_and_isSimplyConnected_cubeComplex hR₀ hR).2 v

end

end B0096
