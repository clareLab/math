module

public import B0078.Pairs.Encode

@[expose] public section

open Module Matrix

namespace B0078

noncomputable section

namespace Pair

variable {S : Type*} [CommRing S] {n m : ℕ}

def map {T : Type*} [CommRing T] (f : S →+* T) (X : Pair S n) : Pair T n := fun i => (X i).map f

abbrev toPMod (X : Pair ℂ n) : PMod := ⟨Fin n → ℂ, fun i => Matrix.toLin' (X i)⟩

def homEquiv (X : Pair ℂ n) (Y : Pair ℂ m) :
    PMod.homSpace (toPMod X) (toPMod Y) ≃ₗ[ℂ] Hom X Y where
  toFun f := ⟨LinearMap.toMatrix' f.1, fun i => by
    have h := congrArg LinearMap.toMatrix' (f.2 i)
    change LinearMap.toMatrix' (f.1 ∘ₗ Matrix.toLin' (X i)) =
      LinearMap.toMatrix' (Matrix.toLin' (Y i) ∘ₗ f.1) at h
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin',
      LinearMap.toMatrix'_toLin'] at h⟩
  invFun F := ⟨Matrix.toLin' F.1, fun i => by
    change Matrix.toLin' F.1 ∘ₗ Matrix.toLin' (X i) = Matrix.toLin' (Y i) ∘ₗ Matrix.toLin' F.1
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, F.2 i]⟩
  map_add' f g := by ext; simp
  map_smul' c f := by ext; simp
  left_inv f := by ext; simp
  right_inv F := by ext; simp

lemma finrank_hom (X : Pair ℂ n) (Y : Pair ℂ m) :
    finrank ℂ (Hom X Y) = PMod.hdim (toPMod X) (toPMod Y) := (homEquiv X Y).finrank_eq.symm

end Pair

namespace Rep

variable {S : Type*} [CommRing S] {d₀ d₁ : ℕ}

lemma map_apply' {T : Type*} [CommRing T] (f : S →+* T) (Y : Rep S d₀ d₁) (j : Fin 3) (r : Fin d₁)
    (c : Fin d₀) : Y.map f j r c = f (Y j r c) := rfl

lemma encFirst_map {T : Type*} [CommRing T] (f : S →+* T) (x y : EncIdx d₀ d₁) :
    f (encFirst d₀ d₁ x y) = encFirst d₀ d₁ x y := by
  simp only [encFirst, Matrix.diagonal_apply]
  split_ifs <;> rcases x with _ | _ | _ | _ <;> simp [map_ofNat]

lemma encSecond_map {T : Type*} [CommRing T] (f : S →+* T) (Y : Rep S d₀ d₁) (x y : EncIdx d₀ d₁) :
    f (encSecond Y x y) = encSecond (Y.map f) x y := by
  rcases x with _ | _ | _ | _ <;> rcases y with _ | _ | _ | _ <;>
    simp only [encSecond, Matrix.of_apply, map_apply', map_zero] <;> split_ifs <;> simp

lemma enc_map {T : Type*} [CommRing T] (f : S →+* T) (Y : Rep S d₀ d₁) :
    (enc Y).map f = enc (Y.map f) := by
  funext i
  match i with
  | 0 =>
    ext r c
    show f (encFirst d₀ d₁ (encIdx d₀ d₁ r) (encIdx d₀ d₁ c)) =
      encFirst d₀ d₁ (encIdx d₀ d₁ r) (encIdx d₀ d₁ c)
    exact encFirst_map f _ _
  | 1 =>
    ext r c
    show f (encSecond Y (encIdx d₀ d₁ r) (encIdx d₀ d₁ c)) =
      encSecond (Y.map f) (encIdx d₀ d₁ r) (encIdx d₀ d₁ c)
    exact encSecond_map f Y _ _

def encArrow (d₀ d₁ : ℕ) :
    (EncIdx d₀ d₁ → ℂ) ≃ₗ[ℂ] (Fin d₀ → ℂ) × (Fin d₀ → ℂ) × (Fin d₀ → ℂ) × (Fin d₁ → ℂ) where
  toFun w := (fun a => w (.inl a), fun a => w (.inr (.inl a)), fun a => w (.inr (.inr (.inl a))),
    fun a => w (.inr (.inr (.inr a))))
  invFun x := fun k => match k with
    | .inl a => x.1 a
    | .inr (.inl a) => x.2.1 a
    | .inr (.inr (.inl a)) => x.2.2.1 a
    | .inr (.inr (.inr a)) => x.2.2.2 a
  map_add' w w' := rfl
  map_smul' c w := rfl
  left_inv w := by funext k; rcases k with _ | _ | _ | _ <;> rfl
  right_inv x := rfl

def encEquiv (d₀ d₁ : ℕ) :
    (Fin (d₀ + (d₀ + (d₀ + d₁))) → ℂ) ≃ₗ[ℂ] (Fin d₀ → ℂ) × (Fin d₀ → ℂ) × (Fin d₀ → ℂ) × (Fin d₁ →
        ℂ) :=
  (LinearEquiv.funCongrLeft ℂ ℂ (encIdx d₀ d₁).symm).trans (encArrow d₀ d₁)

lemma encEquiv_apply (v : Fin (d₀ + (d₀ + (d₀ + d₁))) → ℂ) :
    encEquiv d₀ d₁ v = encArrow d₀ d₁ (v ∘ (encIdx d₀ d₁).symm) := rfl

lemma encEquiv_mulVec (Mx : Matrix (EncIdx d₀ d₁) (EncIdx d₀ d₁) ℂ) (v : Fin (d₀ + (d₀ + (d₀ + d₁)))
    → ℂ) :
    encEquiv d₀ d₁ ((Mx.submatrix (encIdx d₀ d₁) (encIdx d₀ d₁)) *ᵥ v) =
      encArrow d₀ d₁ (Mx *ᵥ (v ∘ (encIdx d₀ d₁).symm)) := by
  rw [encEquiv_apply, Matrix.submatrix_mulVec_equiv]
  congr 1
  funext k
  simp

def isoEnc (Y : Rep ℂ d₀ d₁) : PMod.Iso (Pair.toPMod (enc Y)) (PMod.encK (Rep.toKMod Y)) where
  e := encEquiv d₀ d₁
  comm i := LinearMap.ext fun v => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.toLin'_apply]
    match i with
    | 0 =>
      show encEquiv d₀ d₁ ((encFirst d₀ d₁).submatrix (encIdx d₀ d₁) (encIdx d₀ d₁) *ᵥ v) =
        PMod.encX₁ (Rep.toKMod Y) (encEquiv d₀ d₁ v)
      rw [encEquiv_mulVec, encEquiv_apply]
      ext a <;> simp [encArrow, PMod.encX₁, encFirst, Matrix.mulVec_diagonal]
      rfl
    | 1 =>
      show encEquiv d₀ d₁ ((encSecond Y).submatrix (encIdx d₀ d₁) (encIdx d₀ d₁) *ᵥ v) =
        PMod.encX₂ (Rep.toKMod Y) (encEquiv d₀ d₁ v)
      rw [encEquiv_mulVec, encEquiv_apply]
      ext a <;> simp [encArrow, PMod.encX₂, encSecond, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type,
        Matrix.toLin'_apply] <;> first | rfl | ring

end Rep

def Aint : Pair ℤ 54 := enc Mint

def Bint : Pair ℤ 54 := enc Nint

def Apair : Pair ℂ 54 := Aint.map (Int.castRingHom ℂ)

def Bpair : Pair ℂ 54 := Bint.map (Int.castRingHom ℂ)

lemma Apair_eq : Apair = enc M := Rep.enc_map _ _

lemma Bpair_eq : Bpair = enc N := Rep.enc_map _ _

def isoA : PMod.Iso (Pair.toPMod Apair) (PMod.encK Curve.Mk) := by
  rw [Apair_eq]
  exact ⟨(Rep.isoEnc M).e.trans (PMod.encIso isoM).e, fun i => LinearMap.ext fun v => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply]
    rw [(Rep.isoEnc M).comm_apply, (PMod.encIso isoM).comm_apply]⟩

def isoB : PMod.Iso (Pair.toPMod Bpair) (PMod.encK Curve.Nk) := by
  rw [Bpair_eq]
  exact ⟨(Rep.isoEnc N).e.trans (PMod.encIso isoN).e, fun i => LinearMap.ext fun v => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply]
    rw [(Rep.isoEnc N).comm_apply, (PMod.encIso isoN).comm_apply]⟩

theorem pair_hom_in {n : ℕ} (X : Pair ℂ n) :
    finrank ℂ (Pair.Hom X Apair) ≤ finrank ℂ (Pair.Hom X Bpair) := by
  rw [Pair.finrank_hom, Pair.finrank_hom, isoA.hdim_right, isoB.hdim_right]
  exact Curve.pair_hom_order_in _

theorem pair_hom_out {n : ℕ} (X : Pair ℂ n) :
    finrank ℂ (Pair.Hom Apair X) ≤ finrank ℂ (Pair.Hom Bpair X) := by
  rw [Pair.finrank_hom, Pair.finrank_hom, isoA.hdim_left, isoB.hdim_left]
  exact Curve.pair_hom_order_out _

end

end B0078
