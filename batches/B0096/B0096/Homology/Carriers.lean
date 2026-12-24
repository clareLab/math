module

public import B0096.Homology.Coinvariants
public import Mathlib.LinearAlgebra.Finsupp.Supported

@[expose] public section

namespace B0096

noncomputable section

open Finsupp

variable {k : Type*} [Field k] {H : Type*} [Group H] {P : Type*} [Preorder P] [MulAction H P]

def augmentation (X : Type*) : (X →₀ k) →ₗ[k] k :=
  linearCombination k fun _ => 1

theorem augmentation_single {X : Type*} (x : X) (c : k) : augmentation X (single x c) = c := by
  simp [augmentation]

theorem augmentation_actionMap {X : Type*} [MulAction H X] (h : H) (v : X →₀ k) :
    augmentation X (actionMap h v) = augmentation X v := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add v w hv hw => simp only [map_add, hv, hw]
  | single x c => rw [actionMap_single, augmentation_single, augmentation_single]

def piece {X : Type*} (s : X → P) (p : P) : Submodule k (X →₀ k) :=
  supported k k {x | s x ≤ p}

theorem piece_mono {X : Type*} (s : X → P) {p q : P} (h : p ≤ q) :
    piece (k := k) s p ≤ piece s q :=
  supported_mono fun _ hx => le_trans hx h

theorem single_mem_piece {X : Type*} {s : X → P} {p : P} {x : X} (hx : s x ≤ p) (c : k) :
    single x c ∈ piece s p :=
  single_mem_supported k c hx

theorem actionMap_mem_piece {X : Type*} [MulAction H X] {s : X → P}
    (hs : ∀ (h : H) (x : X), s (h • x) = h • s x)
    (hmono : ∀ (h : H) {p q : P}, p ≤ q → h • p ≤ h • q) (h : H) {p : P} {v : X →₀ k}
    (hv : v ∈ piece s p) : actionMap h v ∈ piece s (h • p) := by
  classical
  rw [piece, mem_supported] at hv ⊢
  intro y hy
  have hy' := mapDomain_support (f := (h • · : X → X)) (s := v) hy
  rw [Finset.mem_image] at hy'
  obtain ⟨x, hx, rfl⟩ := hy'
  change s (h • x) ≤ h • p
  rw [hs]
  exact hmono h (hv hx)

def IsCarried {X Y : Type*} (f : (X →₀ k) →ₗ[k] (Y →₀ k)) (sX : X → P) (sY : Y → P) :
    Prop :=
  ∀ x, f (single x 1) ∈ piece sY (sX x)

theorem IsCarried.map_mem {X Y : Type*} {f : (X →₀ k) →ₗ[k] (Y →₀ k)} {sX : X → P}
    {sY : Y → P} (hf : IsCarried f sX sY) {p : P} {v : X →₀ k} (hv : v ∈ piece sX p) :
    f v ∈ piece sY p := by
  rw [piece, supported_eq_span_single] at hv
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨x, hx, rfl⟩
    exact piece_mono sY hx (hf x)
  · simp only [map_zero, Submodule.zero_mem]
  · intro a b _ _ ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  · intro c a _ ha
    rw [map_smul]
    exact Submodule.smul_mem _ c ha

def orbitRepresentative {X : Type*} [MulAction H X] (x : X) : X :=
  (Quotient.mk (MulAction.orbitRel H X) x).out

theorem orbitRepresentative_smul {X : Type*} [MulAction H X] (h : H) (x : X) :
    orbitRepresentative (H := H) (h • x) = orbitRepresentative (H := H) x := by
  unfold orbitRepresentative
  congr 1
  exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨h, rfl⟩)

theorem exists_smul_orbitRepresentative {X : Type*} [MulAction H X] (x : X) :
    ∃ g : H, g • orbitRepresentative (H := H) x = x := by
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1
    (Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel H X) x)))
  refine ⟨g⁻¹, ?_⟩
  have hg' : g • x = orbitRepresentative (H := H) x := hg
  rw [← hg', inv_smul_smul]

theorem exists_equivariant_lift {X Y : Type*} [MulAction H X] [MulAction H Y]
    (hfree : ∀ (h : H) (x : X), h • x = x → h = 1) {sX : X → P} {sY : Y → P}
    (hsX : ∀ (h : H) (x : X), sX (h • x) = h • sX x)
    (hsY : ∀ (h : H) (y : Y), sY (h • y) = h • sY y)
    (hmono : ∀ (h : H) {p q : P}, p ≤ q → h • p ≤ h • q)
    (Q : X → (Y →₀ k) → Prop)
    (hQ : ∀ (h : H) (x : X) (c : Y →₀ k), Q x c → Q (h • x) (actionMap h c))
    (hex : ∀ x, ∃ c ∈ piece sY (sX x), Q x c) :
    ∃ L : (X →₀ k) →ₗ[k] (Y →₀ k), IsEquivariant (H := H) L ∧ IsCarried L sX sY ∧
      ∀ x, Q x (L (single x 1)) := by
  classical
  choose c₀ hc₀ hQ₀ using hex
  choose g hg using exists_smul_orbitRepresentative (H := H) (X := X)
  have hgg : ∀ (h : H) x, g (h • x) = h * g x := fun h x => by
    have e : g (h • x) • orbitRepresentative (H := H) x =
        (h * g x) • orbitRepresentative (H := H) x := by
      rw [← orbitRepresentative_smul h x, hg, mul_smul, orbitRepresentative_smul h x, hg]
    have := hfree ((h * g x)⁻¹ * g (h • x)) (orbitRepresentative (H := H) x)
      (by rw [mul_smul, e, inv_smul_smul])
    rw [inv_mul_eq_one] at this
    exact this.symm
  let c : X → (Y →₀ k) := fun x => actionMap (g x) (c₀ (orbitRepresentative (H := H) x))
  refine ⟨linearCombination k c, ?_, ?_, ?_⟩
  · refine isEquivariant_of_single fun h x => ?_
    simp only [linearCombination_single, one_smul, c, hgg, orbitRepresentative_smul, actionMap_mul]
  · intro x
    simp only [linearCombination_single, one_smul, c]
    have h1 := actionMap_mem_piece hsY hmono (g x) (hc₀ (orbitRepresentative (H := H) x))
    rwa [← hsX, hg] at h1
  · intro x
    simp only [linearCombination_single, one_smul, c]
    have h1 := hQ (g x) (orbitRepresentative (H := H) x) (c₀ (orbitRepresentative (H := H) x))
      (hQ₀ (orbitRepresentative (H := H) x))
    rwa [hg] at h1
theorem exists_seq_of_step {A : ℕ → Type*} (P₀ : A 0 → Prop) (R : ∀ n, A n → A (n + 1) → Prop)
    (base : ∃ a₀ a₁, P₀ a₀ ∧ R 0 a₀ a₁)
    (step : ∀ n a a', R n a a' → ∃ a'', R (n + 1) a' a'') :
    ∃ f : ∀ n, A n, P₀ (f 0) ∧ ∀ n, R n (f n) (f (n + 1)) := by
  classical
  let g : (n : ℕ) → {p : A n × A (n + 1) // R n p.1 p.2} := fun n =>
    Nat.rec (motive := fun n => {p : A n × A (n + 1) // R n p.1 p.2})
      ⟨(base.choose, base.choose_spec.choose), base.choose_spec.choose_spec.2⟩
      (fun n q => ⟨(q.1.2, (step n q.1.1 q.1.2 q.2).choose), (step n _ _ q.2).choose_spec⟩) n
  refine ⟨fun n => (g n).1.1, base.choose_spec.choose_spec.1, fun n => ?_⟩
  show R n (g n).1.1 (g n).1.2
  exact (g n).2

theorem linearMap_ext_single {X Y : Type*} {f g : (X →₀ k) →ₗ[k] (Y →₀ k)}
    (h : ∀ x, f (single x 1) = g (single x 1)) : f = g := by
  refine Finsupp.lhom_ext fun x c => ?_
  have e : (single x c : X →₀ k) = c • single x 1 := by rw [smul_single, smul_eq_mul, mul_one]
  rw [e, map_smul, map_smul, h]

section Comparison

variable {Ξ Θ : ℕ → Type*} [∀ n, MulAction H (Ξ n)] [∀ n, MulAction H (Θ n)]

structure IsAcyclicCarrier (d : ∀ n, (Θ (n + 1) →₀ k) →ₗ[k] (Θ n →₀ k)) (s : ∀ n, Θ n → P) :
    Prop where
  equivariant : ∀ n (h : H) (x : Θ n), s n (h • x) = h • s n x
  face : ∀ n (x : Θ (n + 1)), d n (single x 1) ∈ piece (s n) (s (n + 1) x)
  nonempty : ∀ p : P, ∃ x : Θ 0, s 0 x ≤ p
  acyclic_zero : ∀ p : P, ∀ z ∈ piece (k := k) (s 0) p, augmentation (Θ 0) z = 0 →
    ∃ c ∈ piece (s 1) p, d 0 c = z
  acyclic_succ : ∀ (p : P) (n : ℕ), ∀ z ∈ piece (k := k) (s (n + 1)) p, d n z = 0 →
    ∃ c ∈ piece (s (n + 2)) p, d (n + 1) c = z

variable {dΞ : ∀ n, (Ξ (n + 1) →₀ k) →ₗ[k] (Ξ n →₀ k)} {dΘ : ∀ n, (Θ (n + 1) →₀ k) →ₗ[k] (Θ n →₀ k)}
  {sΞ : ∀ n, Ξ n → P} {sΘ : ∀ n, Θ n → P}

theorem exists_carried_chainMap (hmono : ∀ (h : H) {p q : P}, p ≤ q → h • p ≤ h • q)
    (hfree : ∀ n (h : H) (x : Ξ n), h • x = x → h = 1)
    (hdΞ : ∀ n, IsEquivariant (H := H) (dΞ n)) (hdΘ : ∀ n, IsEquivariant (H := H) (dΘ n))
    (hcΞ : IsComplex (C := fun n => Ξ n →₀ k) dΞ)
    (hεΞ : ∀ v, augmentation (Ξ 0) (dΞ 0 v) = 0)
    (hsΞ : IsAcyclicCarrier (H := H) dΞ sΞ) (hsΘ : IsAcyclicCarrier (H := H) dΘ sΘ) :
    ∃ φ : ∀ n, (Ξ n →₀ k) →ₗ[k] (Θ n →₀ k), (∀ n, IsEquivariant (H := H) (φ n)) ∧
      (∀ n, IsCarried (φ n) (sΞ n) (sΘ n)) ∧ IsChainMap dΞ dΘ φ ∧
      ∀ v, augmentation (Θ 0) (φ 0 v) = augmentation (Ξ 0) v := by
  classical
  refine (exists_seq_of_step (A := fun n => (Ξ n →₀ k) →ₗ[k] (Θ n →₀ k))
    (fun φ => ∀ v, augmentation (Θ 0) (φ v) = augmentation (Ξ 0) v)
    (fun n φ φ' => IsEquivariant (H := H) φ ∧ IsCarried φ (sΞ n) (sΘ n) ∧
      IsEquivariant (H := H) φ' ∧ IsCarried φ' (sΞ (n + 1)) (sΘ (n + 1)) ∧
      ∀ v, φ (dΞ n v) = dΘ n (φ' v)) ?_ ?_).elim fun φ hφ => ?_
  · obtain ⟨φ₀, he₀, hc₀, hQ₀⟩ := exists_equivariant_lift (hfree 0) (hsΞ.equivariant 0)
      (hsΘ.equivariant 0) hmono (fun _ (c : Θ 0 →₀ k) => augmentation (Θ 0) c = 1)
      (fun h _ c hc => by rw [augmentation_actionMap]; exact hc)
      (fun x => by
        obtain ⟨y, hy⟩ := hsΘ.nonempty (sΞ 0 x)
        exact ⟨single y 1, single_mem_piece hy 1, augmentation_single y 1⟩)
    have hε₀ : ∀ v, augmentation (Θ 0) (φ₀ v) = augmentation (Ξ 0) v := by
      intro v
      induction v using Finsupp.induction_linear with
      | zero => simp only [map_zero]
      | add v w hv hw => simp only [map_add, hv, hw]
      | single x c =>
        have e : (single x c : Ξ 0 →₀ k) = c • single x 1 := by
          rw [smul_single, smul_eq_mul, mul_one]
        rw [e, map_smul, map_smul, map_smul, hQ₀, augmentation_single]
    obtain ⟨φ₁, he₁, hc₁, hQ₁⟩ := exists_equivariant_lift (hfree 1) (hsΞ.equivariant 1)
      (hsΘ.equivariant 1) hmono (fun x c => dΘ 0 c = φ₀ (dΞ 0 (single x 1)))
      (fun h x c hc => by
        rw [hdΘ 0, hc, ← he₀, ← hdΞ 0, actionMap_single])
      (fun x => hsΘ.acyclic_zero _ _ (hc₀.map_mem (hsΞ.face 0 x))
        (by rw [hε₀, hεΞ]))
    exact ⟨φ₀, φ₁, hε₀, he₀, hc₀, he₁, hc₁,
      fun v => DFunLike.congr_fun (linearMap_ext_single (f := φ₀.comp (dΞ 0))
        (g := (dΘ 0).comp φ₁) fun x => (hQ₁ x).symm) v⟩
  · rintro n φ φ' ⟨he, hc, he', hc', hcomm⟩
    obtain ⟨φ'', he'', hc'', hQ''⟩ := exists_equivariant_lift (hfree (n + 2))
      (hsΞ.equivariant (n + 2)) (hsΘ.equivariant (n + 2)) hmono
      (fun x c => dΘ (n + 1) c = φ' (dΞ (n + 1) (single x 1)))
      (fun h x c hc => by
        rw [hdΘ (n + 1), hc, ← he', ← hdΞ (n + 1), actionMap_single])
      (fun x => hsΘ.acyclic_succ _ n _ (hc'.map_mem (hsΞ.face (n + 1) x))
        (by rw [← hcomm, hcΞ.apply, map_zero]))
    exact ⟨φ'', he', hc', he'', hc'',
      fun v => DFunLike.congr_fun (linearMap_ext_single (f := φ'.comp (dΞ (n + 1)))
        (g := (dΘ (n + 1)).comp φ'') fun x => (hQ'' x).symm) v⟩
  · obtain ⟨h0, hR⟩ := hφ
    exact ⟨φ, fun n => (hR n).1, fun n => (hR n).2.1,
      fun n => linearMap_ext_single fun x => (hR n).2.2.2.2 _, h0⟩

theorem exists_carried_homotopy (hmono : ∀ (h : H) {p q : P}, p ≤ q → h • p ≤ h • q)
    (hfree : ∀ n (h : H) (x : Ξ n), h • x = x → h = 1)
    (hdΞ : ∀ n, IsEquivariant (H := H) (dΞ n)) (hdΘ : ∀ n, IsEquivariant (H := H) (dΘ n))
    (hcΞ : IsComplex (C := fun n => Ξ n →₀ k) dΞ)
    (hsΞ : IsAcyclicCarrier (H := H) dΞ sΞ) (hsΘ : IsAcyclicCarrier (H := H) dΘ sΘ)
    {F G : ∀ n, (Ξ n →₀ k) →ₗ[k] (Θ n →₀ k)} (hFe : ∀ n, IsEquivariant (H := H) (F n))
    (hGe : ∀ n, IsEquivariant (H := H) (G n)) (hFc : ∀ n, IsCarried (F n) (sΞ n) (sΘ n))
    (hGc : ∀ n, IsCarried (G n) (sΞ n) (sΘ n)) (hF : IsChainMap dΞ dΘ F)
    (hG : IsChainMap dΞ dΘ G) (hFε : ∀ v, augmentation (Θ 0) (F 0 v) = augmentation (Ξ 0) v)
    (hGε : ∀ v, augmentation (Θ 0) (G 0 v) = augmentation (Ξ 0) v) :
    ∃ D : ∀ n, (Ξ n →₀ k) →ₗ[k] (Θ (n + 1) →₀ k), (∀ n, IsEquivariant (H := H) (D n)) ∧
      IsChainHomotopy dΞ dΘ F G D := by
  classical
  refine (exists_seq_of_step (A := fun n => (Ξ n →₀ k) →ₗ[k] (Θ (n + 1) →₀ k))
    (fun D => ∀ v, F 0 v - G 0 v = dΘ 0 (D v))
    (fun n D D' => IsEquivariant (H := H) D ∧ IsCarried D (sΞ n) (sΘ (n + 1)) ∧
      IsEquivariant (H := H) D' ∧ IsCarried D' (sΞ (n + 1)) (sΘ (n + 1 + 1)) ∧
      ∀ v, F (n + 1) v - G (n + 1) v = dΘ (n + 1) (D' v) + D (dΞ n v)) ?_ ?_).elim
    fun D hD => ?_
  · obtain ⟨D₀, he₀, hc₀, hQ₀⟩ := exists_equivariant_lift (hfree 0) (hsΞ.equivariant 0)
      (hsΘ.equivariant 1) hmono (fun x c => dΘ 0 c = F 0 (single x 1) - G 0 (single x 1))
      (fun h x c hc => by rw [hdΘ 0, hc, map_sub, ← hFe 0, ← hGe 0, actionMap_single])
      (fun x => hsΘ.acyclic_zero _ _ (Submodule.sub_mem _ (hFc 0 x) (hGc 0 x))
        (by rw [map_sub, hFε, hGε, sub_self]))
    have hP₀ : ∀ v, F 0 v - G 0 v = dΘ 0 (D₀ v) := fun v =>
      DFunLike.congr_fun (linearMap_ext_single (f := F 0 - G 0) (g := (dΘ 0).comp D₀)
        fun x => hQ₀ x |>.symm) v
    obtain ⟨D₁, he₁, hc₁, hQ₁⟩ := exists_equivariant_lift (hfree 1) (hsΞ.equivariant 1)
      (hsΘ.equivariant 2) hmono
      (fun x c => dΘ 1 c = F 1 (single x 1) - G 1 (single x 1) - D₀ (dΞ 0 (single x 1)))
      (fun h x c hc => by
        rw [hdΘ 1, hc, map_sub, map_sub, ← hFe 1, ← hGe 1, ← he₀, ← hdΞ 0, actionMap_single])
      (fun x => hsΘ.acyclic_succ _ 0 _ (Submodule.sub_mem _ (Submodule.sub_mem _ (hFc 1 x)
        (hGc 1 x)) (hc₀.map_mem (hsΞ.face 0 x)))
        (by rw [map_sub, map_sub, ← hF.apply, ← hG.apply, ← hP₀, sub_self]))
    refine ⟨D₀, D₁, hP₀, he₀, hc₀, he₁, hc₁, fun v => ?_⟩
    have h := DFunLike.congr_fun (linearMap_ext_single (f := F 1 - G 1 - D₀.comp (dΞ 0))
      (g := (dΘ 1).comp D₁) fun x => hQ₁ x |>.symm) v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at h
    exact sub_eq_iff_eq_add.1 h
  · rintro n D D' ⟨he, hc, he', hc', hrel⟩
    obtain ⟨D'', he'', hc'', hQ''⟩ := exists_equivariant_lift (hfree (n + 2))
      (hsΞ.equivariant (n + 2)) (hsΘ.equivariant (n + 3)) hmono
      (fun x c => dΘ (n + 2) c = F (n + 2) (single x 1) - G (n + 2) (single x 1) -
        D' (dΞ (n + 1) (single x 1)))
      (fun h x c hc => by
        rw [hdΘ (n + 2), hc, map_sub, map_sub, ← hFe (n + 2), ← hGe (n + 2), ← he',
          ← hdΞ (n + 1), actionMap_single])
      (fun x => hsΘ.acyclic_succ _ (n + 1) _ (Submodule.sub_mem _ (Submodule.sub_mem _
        (hFc (n + 2) x) (hGc (n + 2) x)) (hc'.map_mem (hsΞ.face (n + 1) x))) (by
          have h := hrel (dΞ (n + 1) (single x 1))
          rw [hcΞ.apply, map_zero, add_zero] at h
          rw [map_sub, map_sub, ← hF.apply, ← hG.apply, h, sub_self]))
    refine ⟨D'', he', hc', he'', hc'', fun v => ?_⟩
    have h := DFunLike.congr_fun (linearMap_ext_single
      (f := F (n + 2) - G (n + 2) - D'.comp (dΞ (n + 1))) (g := (dΘ (n + 2)).comp D'')
      fun x => hQ'' x |>.symm) v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at h
    exact sub_eq_iff_eq_add.1 h
  · obtain ⟨h0, hR⟩ := hD
    exact ⟨D, fun n => (hR n).1, h0, fun n v => (hR n).2.2.2.2 v⟩

theorem betti_descend_eq_of_carriers (Λ : Subgroup H)
    (hmono : ∀ (h : H) {p q : P}, p ≤ q → h • p ≤ h • q)
    (hfreeΞ : ∀ n (h : H) (x : Ξ n), h • x = x → h = 1)
    (hfreeΘ : ∀ n (h : H) (x : Θ n), h • x = x → h = 1)
    (hdΞ : ∀ n, IsEquivariant (H := H) (dΞ n)) (hdΘ : ∀ n, IsEquivariant (H := H) (dΘ n))
    (hcΞ : IsComplex (C := fun n => Ξ n →₀ k) dΞ) (hcΘ : IsComplex (C := fun n => Θ n →₀ k) dΘ)
    (hεΞ : ∀ v, augmentation (Ξ 0) (dΞ 0 v) = 0) (hεΘ : ∀ v, augmentation (Θ 0) (dΘ 0 v) = 0)
    (hsΞ : IsAcyclicCarrier (H := H) dΞ sΞ) (hsΘ : IsAcyclicCarrier (H := H) dΘ sΘ) (n : ℕ) :
    betti (C := fun n => MulAction.orbitRel.Quotient Λ (Ξ n) →₀ k)
        (fun n => descend Λ (dΞ n)) n =
      betti (C := fun n => MulAction.orbitRel.Quotient Λ (Θ n) →₀ k)
        (fun n => descend Λ (dΘ n)) n := by
  obtain ⟨κ, hκe, hκc, hκ, hκε⟩ := exists_carried_chainMap hmono hfreeΞ hdΞ hdΘ hcΞ hεΞ hsΞ hsΘ
  obtain ⟨μ, hμe, hμc, hμ, hμε⟩ := exists_carried_chainMap hmono hfreeΘ hdΘ hdΞ hcΘ hεΘ hsΘ hsΞ
  obtain ⟨D, hDe, hD⟩ := exists_carried_homotopy hmono hfreeΞ hdΞ hdΞ hcΞ hsΞ hsΞ
    (F := fun n => (μ n).comp (κ n)) (G := fun _ => LinearMap.id)
    (fun n h v => by simp only [LinearMap.comp_apply, hκe n h v, hμe n h]) (fun _ _ _ => rfl)
    (fun n x => (hμc n).map_mem (hκc n x)) (fun _ x => single_mem_piece le_rfl 1)
    (fun n => LinearMap.ext fun v => by
      simp only [LinearMap.comp_apply, hκ.apply, hμ.apply])
    (fun _ => rfl) (fun v => by simp only [LinearMap.comp_apply, hμε, hκε]) (fun _ => rfl)
  obtain ⟨D', hD'e, hD'⟩ := exists_carried_homotopy hmono hfreeΘ hdΘ hdΘ hcΘ hsΘ hsΘ
    (F := fun n => (κ n).comp (μ n)) (G := fun _ => LinearMap.id)
    (fun n h v => by simp only [LinearMap.comp_apply, hμe n h v, hκe n h]) (fun _ _ _ => rfl)
    (fun n x => (hκc n).map_mem (hμc n x)) (fun _ x => single_mem_piece le_rfl 1)
    (fun n => LinearMap.ext fun v => by
      simp only [LinearMap.comp_apply, hκ.apply, hμ.apply])
    (fun _ => rfl) (fun v => by simp only [LinearMap.comp_apply, hμε, hκε]) (fun _ => rfl)
  exact betti_descend_eq_of_homotopyEquiv Λ hdΞ hdΘ hκe hμe hDe hD'e hκ hμ hD hD' n

end Comparison

end

end B0096
