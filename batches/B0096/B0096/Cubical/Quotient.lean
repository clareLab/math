module

public import B0096.Cubical.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.GroupTheory.GroupAction.Defs

@[expose] public section

namespace B0096

namespace PrecubicalSet

variable {X Z : PrecubicalSet}

def IsLocalIso (f : Hom Z X) : Prop :=
  ∀ (z : Z.cube 0) (n : ℕ) (y : X.cube (n + 1)) (ε : Fin (n + 1) → Bool),
    X.vertexAt y ε = f.app 0 z → ∃! x : Z.cube (n + 1), Z.vertexAt x ε = z ∧ f.app (n + 1) x = y

namespace IsLocalIso

variable {f : Hom Z X} (hf : IsLocalIso f)
include hf

theorem germ_unique {z : Z.cube 0} {g₁ g₂ : Z.cube 1 × Bool} (h1 : Z.germVertex g₁ = z)
    (h2 : Z.germVertex g₂ = z) (he : f.germMap g₁ = f.germMap g₂) : g₁ = g₂ := by
  have hb : g₁.2 = g₂.2 := (congrArg Prod.snd he : (f.germMap g₁).2 = (f.germMap g₂).2)
  have hv : X.vertexAt (f.app 1 g₁.1) (fun _ => g₁.2) = f.app 0 z := by
    rw [← h1, ← f.germVertex_germMap]
    rfl
  obtain ⟨x, -, hx⟩ := hf z 0 (f.app 1 g₁.1) (fun _ => g₁.2) hv
  have e1 := hx g₁.1 ⟨h1, rfl⟩
  have hfst : (f.germMap g₁).1 = (f.germMap g₂).1 := congrArg Prod.fst he
  have e2 := hx g₂.1 ⟨by rw [← h2, hb]; rfl, hfst.symm⟩
  exact Prod.ext (e1.trans e2.symm) hb

theorem exists_germ {z : Z.cube 0} {g : X.cube 1 × Bool} (h : X.germVertex g = f.app 0 z) :
    ∃ g' : Z.cube 1 × Bool, Z.germVertex g' = z ∧ f.germMap g' = g := by
  obtain ⟨x, ⟨hx, hfx⟩, -⟩ := hf z 0 g.1 (fun _ => g.2) h
  exact ⟨(x, g.2), hx, Prod.ext hfx rfl⟩

theorem exists_lift {z : Z.cube 0} {n : ℕ} {y : X.cube (n + 1)} {ε : Fin (n + 1) → Bool}
    (h : X.vertexAt y ε = f.app 0 z) :
    ∃ x : Z.cube (n + 1), Z.vertexAt x ε = z ∧ f.app (n + 1) x = y :=
  (hf z n y ε h).exists

theorem germ_eq_iff {z : Z.cube 0} {n : ℕ} {x : Z.cube (n + 1)} {ε : Fin (n + 1) → Bool}
    (hx : Z.vertexAt x ε = z) {g : Z.cube 1 × Bool} (hg : Z.germVertex g = z) (i : Fin (n + 1))
    (he : f.germMap g = f.germMap (Z.germ x ε i)) : g = Z.germ x ε i :=
  hf.germ_unique hg ((Z.germVertex_germ x ε i).trans hx) he

end IsLocalIso

theorem isNonpositivelyCurved_of_isLocalIso {f : Hom Z X} (hf : IsLocalIso f)
    (hsurj : Function.Surjective (f.app 0)) (hZ : Z.IsNonpositivelyCurved) :
    X.IsNonpositivelyCurved := by
  classical
  refine ⟨fun n y ε i j hij => ?_, fun n m y y' ε δ hr => ?_, fun s hs hv hsq => ?_⟩
  · obtain ⟨z, hz⟩ := hsurj (X.vertexAt y ε)
    obtain ⟨x, hx, rfl⟩ := hf.exists_lift hz.symm
    rw [← f.germMap_germ, ← f.germMap_germ] at hij
    exact hZ.1 n x ε (hf.germ_eq_iff hx ((Z.germVertex_germ x ε i).trans hx) j hij)
  · have hv : X.vertexAt y ε = X.vertexAt y' δ := by
      obtain ⟨j, hj⟩ : X.germ y ε 0 ∈ Set.range (X.germ y' δ) := hr ▸ Set.mem_range_self 0
      rw [← X.germVertex_germ y ε 0, ← hj, X.germVertex_germ]
    obtain ⟨z, hz⟩ := hsurj (X.vertexAt y ε)
    obtain ⟨x, hx, rfl⟩ := hf.exists_lift hz.symm
    obtain ⟨x', hx', rfl⟩ := hf.exists_lift (hv.symm.trans hz.symm)
    have key : ∀ {n m : ℕ} (x : Z.cube (n + 1)) (x' : Z.cube (m + 1)) ε δ,
        Z.vertexAt x ε = z → Z.vertexAt x' δ = z →
        Set.range (X.germ (f.app (n + 1) x) ε) = Set.range (X.germ (f.app (m + 1) x') δ) →
        Set.range (Z.germ x ε) ⊆ Set.range (Z.germ x' δ) := by
      rintro n m x x' ε δ hx hx' hr _ ⟨i, rfl⟩
      obtain ⟨j, hj⟩ : X.germ (f.app (n + 1) x) ε i ∈ Set.range (X.germ (f.app (m + 1) x') δ) :=
        hr ▸ Set.mem_range_self i
      rw [← f.germMap_germ, ← f.germMap_germ] at hj
      exact ⟨j, hf.germ_eq_iff hx ((Z.germVertex_germ x' δ j).trans hx') i hj⟩
    have e := hZ.2.1 n m x x' ε δ (Set.Subset.antisymm (key x x' ε δ hx hx' hr)
      (key x' x δ ε hx' hx hr.symm))
    have := congrArg (fun p : Σ k, Z.cube (k + 1) × (Fin (k + 1) → Bool) =>
      (⟨p.1, (f.app (p.1 + 1) p.2.1, p.2.2)⟩ : Σ k, X.cube (k + 1) × (Fin (k + 1) → Bool))) e
    exact this
  · obtain ⟨g₀, hg₀⟩ := hs
    obtain ⟨z, hz⟩ := hsurj (X.germVertex g₀)
    have hvs : ∀ g ∈ s, X.germVertex g = f.app 0 z := fun g hg => (hv g hg g₀ hg₀).trans hz.symm
    let lift : X.cube 1 × Bool → Z.cube 1 × Bool := fun g =>
      if h : X.germVertex g = f.app 0 z then (hf.exists_germ h).choose
      else (hf.exists_germ (hvs g₀ hg₀)).choose
    have hlift : ∀ g ∈ s, Z.germVertex (lift g) = z ∧ f.germMap (lift g) = g := by
      intro g hg
      simp only [lift, dite_eq_left (hvs g hg)]
      exact (hf.exists_germ (hvs g hg)).choose_spec
    have hlift_eq : ∀ g ∈ s, ∀ g' : Z.cube 1 × Bool, Z.germVertex g' = z →
        f.germMap g' = g → g' = lift g := fun g hg g' h1 h2 =>
      hf.germ_unique h1 (hlift g hg).1 (h2.trans (hlift g hg).2.symm)
    obtain ⟨n, x, ε, hx⟩ := hZ.2.2 (s.image lift) ⟨lift g₀, Finset.mem_image_of_mem _ hg₀⟩
      (by
        intro a ha b hb
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hb
        rw [(hlift g hg).1, (hlift h hh).1])
      (by
        intro a ha b hb hab
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hb
        have hgh : g ≠ h := fun e => hab (by rw [e])
        obtain ⟨y, ε, hy⟩ := hsq g hg h hh hgh
        have hyv : X.vertexAt y ε = f.app 0 z := by
          obtain ⟨i, hi⟩ : g ∈ Set.range (X.germ y ε) := by rw [hy]; exact Set.mem_insert _ _
          rw [← X.germVertex_germ y ε i, hi, hvs g hg]
        obtain ⟨x, hx, rfl⟩ := hf.exists_lift hyv
        refine ⟨x, ε, Set.Subset.antisymm ?_ ?_⟩
        · rintro _ ⟨i, rfl⟩
          have hi : X.germ (f.app 2 x) ε i ∈ ({g, h} : Set _) := hy ▸ Set.mem_range_self i
          rw [← f.germMap_germ] at hi
          rcases hi with hi | hi
          · exact Or.inl (hlift_eq g hg _ ((Z.germVertex_germ x ε i).trans hx) hi)
          · exact Or.inr (hlift_eq h hh _ ((Z.germVertex_germ x ε i).trans hx) hi)
        · rintro _ (rfl | rfl)
          · obtain ⟨i, hi⟩ : g ∈ Set.range (X.germ (f.app 2 x) ε) := by
              rw [hy]; exact Set.mem_insert _ _
            rw [← f.germMap_germ] at hi
            exact ⟨i, hlift_eq g hg _ ((Z.germVertex_germ x ε i).trans hx) hi⟩
          · obtain ⟨i, hi⟩ : h ∈ Set.range (X.germ (f.app 2 x) ε) := by
              rw [hy]; exact Set.mem_insert_of_mem _ rfl
            rw [← f.germMap_germ] at hi
            exact ⟨i, hlift_eq h hh _ ((Z.germVertex_germ x ε i).trans hx) hi⟩)
    refine ⟨n, f.app (n + 1) x, ε, ?_⟩
    rw [f.range_germ_app, hx, Finset.coe_image]
    ext g
    constructor
    · rintro ⟨_, ⟨g', hg', rfl⟩, rfl⟩
      rw [(hlift g' hg').2]
      exact hg'
    · intro hg
      exact ⟨lift g, ⟨g, hg, rfl⟩, (hlift g hg).2⟩

section Action

variable (Z) (G : Type) [Group G] [∀ n, MulAction G (Z.cube n)]

def IsEquivariantFace : Prop :=
  ∀ {n : ℕ} (i : Fin (n + 1)) (b : Bool) (g : G) (x : Z.cube (n + 1)),
    Z.face i b (g • x) = g • Z.face i b x

variable {Z G}

def quotient (hG : IsEquivariantFace Z G) : PrecubicalSet where
  cube n := MulAction.orbitRel.Quotient G (Z.cube n)
  face i b := Quotient.map (Z.face i b) fun x y hxy => by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 hxy)
    exact MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2 ⟨g, by rw [← hG, hg]⟩)
  face_face i j a b x h := Quotient.inductionOn x fun x =>
    congrArg (Quotient.mk _) (Z.face_face i j a b x h)

variable (hG : IsEquivariantFace Z G)

def quotientMap : Hom Z (quotient hG) where
  app _ x := Quotient.mk _ x
  map_face _ _ _ := rfl

theorem quotient_face_mk {n : ℕ} (i : Fin (n + 1)) (b : Bool) (x : Z.cube (n + 1)) :
    (quotient hG).face i b (Quotient.mk _ x) = Quotient.mk _ (Z.face i b x) :=
  rfl

theorem vertexAt_smul (hG : IsEquivariantFace Z G) :
    ∀ {n : ℕ} (g : G) (x : Z.cube n) (ε : Fin n → Bool),
    Z.vertexAt (g • x) ε = g • Z.vertexAt x ε
  | 0, _, _, _ => rfl
  | n + 1, g, x, ε => by
    rw [vertexAt_succ, vertexAt_succ, hG, vertexAt_smul hG]

theorem smul_eq_self_of_free (hG : IsEquivariantFace Z G)
    (hfree : ∀ (g : G) (v : Z.cube 0), g • v = v → g = 1) {n : ℕ} (g : G) (x : Z.cube n)
    (h : g • x = x) : g = 1 :=
  hfree g (Z.vertexAt x fun _ => false) (by rw [← vertexAt_smul hG, h])

theorem isLocalIso_quotientMap (hfree : ∀ (g : G) (v : Z.cube 0), g • v = v → g = 1) :
    IsLocalIso (quotientMap hG) := by
  intro z n y ε hy
  induction y using Quotient.inductionOn with
  | h y =>
  have hv : (Quotient.mk _ (Z.vertexAt y ε) : MulAction.orbitRel.Quotient G (Z.cube 0)) =
      Quotient.mk _ z := ((quotientMap hG).vertexAt_app y ε).trans hy
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact hv))
  refine ⟨g⁻¹ • y, ⟨?_, ?_⟩, ?_⟩
  · rw [vertexAt_smul hG, ← hg, inv_smul_smul]
  · exact Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2 ⟨g⁻¹, rfl⟩))
  · rintro x ⟨hx, hxy⟩
    obtain ⟨h, hh⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact hxy))
    have hz : (h * g) • z = z := by
      rw [mul_smul, hg, ← vertexAt_smul hG, hh, hx]
    rw [← hh, eq_inv_of_mul_eq_one_left (hfree _ _ hz)]

theorem isCompact_quotient (hfin : ∀ n, Finite (MulAction.orbitRel.Quotient G (Z.cube n)))
    (hd : ∃ d, ∀ n, d < n → IsEmpty (Z.cube n)) : (quotient hG).IsCompact :=
  ⟨hfin, hd.imp fun _ h n hn => ⟨fun x => (h n hn).false x.out⟩⟩

theorem hasDimension_quotient {d : ℕ} (hd : Z.HasDimension d) : (quotient hG).HasDimension d :=
  ⟨hd.1.map (Quotient.mk _), fun n hn => ⟨fun x => (hd.2 n hn).false x.out⟩⟩

end Action

end PrecubicalSet

end B0096
