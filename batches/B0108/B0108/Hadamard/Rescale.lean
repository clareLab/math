module

public import B0039.Hadamard.Product

@[expose] public section

namespace B0108

open B0039

noncomputable section

def rescaleSpace (Y : HadamardSpace) (c : ℝ) (hc : 0 < c) : HadamardSpace :=
  letI : Fact (∀ _ : Unit, 0 < c) := ⟨fun _ => hc⟩
  ⟨WProd (fun _ : Unit => c) (fun _ => (Y : Type))⟩

namespace rescaleSpace

variable {Y : HadamardSpace} {c : ℝ} {hc : 0 < c}

def of (Y : HadamardSpace) (c : ℝ) (hc : 0 < c) (y : Y) : rescaleSpace Y c hc :=
  (⟨fun _ => y⟩ : WProd (fun _ : Unit => c) (fun _ => (Y : Type)))

def point (a : rescaleSpace Y c hc) : Y :=
  (a : WProd (fun _ : Unit => c) (fun _ => (Y : Type))).val ()

theorem point_of (y : Y) : point (of Y c hc y) = y := rfl

theorem of_point (a : rescaleSpace Y c hc) : of Y c hc (point a) = a := rfl

theorem dist_sq (a b : rescaleSpace Y c hc) : dist a b ^ 2 = c * dist (point a) (point b) ^ 2 := by
  let _ : Fact (∀ _ : Unit, 0 < c) := ⟨fun _ => hc⟩
  have h := WProd.dist_sq (w := fun _ : Unit => c) (X := fun _ => (Y : Type))
    (a : WProd (fun _ : Unit => c) (fun _ => (Y : Type))) b
  rw [Fintype.sum_unique] at h
  exact h

def isoMap (e : Y ≃ᵢ Y) (a : rescaleSpace Y c hc) : rescaleSpace Y c hc := of Y c hc (e (point a))

theorem point_isoMap (e : Y ≃ᵢ Y) (a : rescaleSpace Y c hc) : point (isoMap e a) = e (point a) :=
  rfl

def iso (e : Y ≃ᵢ Y) : rescaleSpace Y c hc ≃ᵢ rescaleSpace Y c hc where
  toFun := isoMap e
  invFun := isoMap e.symm
  left_inv a := by
    show of Y c hc (e.symm (e (point a))) = a
    rw [IsometryEquiv.symm_apply_apply, of_point]
  right_inv a := by
    show of Y c hc (e (e.symm (point a))) = a
    rw [IsometryEquiv.apply_symm_apply, of_point]
  isometry_toFun := Isometry.of_dist_eq fun a b => by
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
    rw [dist_sq, dist_sq, point_isoMap, point_isoMap, e.dist_eq]

def hom (Y : HadamardSpace) (c : ℝ) (hc : 0 < c) :
    (Y ≃ᵢ Y) →* (rescaleSpace Y c hc ≃ᵢ rescaleSpace Y c hc) where
  toFun := iso
  map_one' := IsometryEquiv.ext fun _ => rfl
  map_mul' _ _ := IsometryEquiv.ext fun _ => rfl

theorem point_hom (e : Y ≃ᵢ Y) (a : rescaleSpace Y c hc) : point (hom Y c hc e a) = e (point a) :=
  rfl

end rescaleSpace

end

end B0108
