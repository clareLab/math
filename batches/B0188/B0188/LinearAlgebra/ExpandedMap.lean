module

public import B0188.LinearAlgebra.ExpandedHomotopy
public import B0188.LinearAlgebra.TensorHomotopy

@[expose] public section

open B0176

noncomputable section

namespace B0188.Expansion

open LinearMap

variable {k X Y Z U V W : Type*} [Field k]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {n : ℕ} [NeZero n] (d : Y →ₗ[k] X) (e : Z →ₗ[k] Y) (D : V →ₗ[k] U) (E : W →ₗ[k] V)
  (s : X →ₗ[k] V) (t : Y →ₗ[k] W)

local notation "A" => Expansion n X Y Z
local notation "B" => Expansion n U V W

variable (f : X →ₗ[k] U) (g : Y →ₗ[k] V) (l : Z →ₗ[k] W)

def map (n : ℕ) (f : X →ₗ[k] U) (g : Y →ₗ[k] V) (l : Z →ₗ[k] W) :
    Expansion n X Y Z →ₗ[k] Expansion n U V W where
  toFun x := (f x.1, (fun i => g (x.2.1 i)), l x.2.2)
  map_add' _ _ := Prod.ext (map_add f _ _) (Prod.ext (funext fun _ => map_add g _ _)
    (map_add l _ _))
  map_smul' _ _ := Prod.ext (map_smul f _ _) (Prod.ext (funext fun _ => map_smul g _ _)
    (map_smul l _ _))

theorem differential_map (hg : ∀ y, D (g y) = f (d y)) (hl : ∀ z, E (l z) = g (e z)) :
    differential n D E ∘ₗ map n f g l = map n f g l ∘ₗ differential n d e := by
  refine LinearMap.ext fun x => Prod.ext (hg _) (Prod.ext (funext fun i => ?_) (map_zero l).symm)
  simp only [comp_apply, differential, map, coe_mk, AddHom.coe_mk]
  split
  · rfl
  · exact hl _

theorem map_sub_mem [Fact (n + 1).Prime] [CharP k (n + 1)] (a : X →ₗ[k] U)
    (h₀ : D ∘ₗ s = f - a) (h₁ : s ∘ₗ d + E ∘ₗ t = g) (h₂ : t ∘ₗ e = l) :
    map n f g l - map n a 0 0 ∈ range (commutatorMap (differential n d e)
      (differential n D E) ^ n) := by
  refine ⟨homotopy n s t, LinearMap.ext fun x => ?_⟩
  rw [homotopy_formula]
  refine Prod.ext (LinearMap.congr_fun h₀ x.1) (Prod.ext (funext fun i => ?_) ?_)
  · change E (t (x.2.1 i)) + s (d (x.2.1 i)) = g (x.2.1 i) - 0
    rw [add_comm, sub_zero]
    exact LinearMap.congr_fun h₁ _
  · change t (e x.2.2) = l x.2.2 - 0
    rw [sub_zero]
    exact LinearMap.congr_fun h₂ _

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

theorem tensor_map_mem [Fact (n + 1).Prime] [CharP k (n + 1)] (a : X →ₗ[k] U)
    (hg : ∀ y, D (g y) = f (d y)) (hl : ∀ z, E (l z) = g (e z))
    (ha : ∀ y, a (d y) = 0)
    (h₀ : D ∘ₗ s = f - a) (h₁ : s ∘ₗ d + E ∘ₗ t = g) (h₂ : t ∘ₗ e = l)
    (r : ℕ) (x : PiTensorProduct k (fun _ : ι => A))
    (hx : (tensorDifferential ι (differential n d e) ^ (r + 1)) x = 0)
    (hz : PiTensorProduct.map (fun _ : ι => map n a (0 : Y →ₗ[k] V) (0 : Z →ₗ[k] W)) x = 0) :
    PiTensorProduct.map (fun _ : ι => map n f g l) x ∈
      range (tensorDifferential ι (differential n D E) ^ (n - r)) := by
  have hh := tensor_homotopy (differential n d e) (differential n D E)
    (fun _ : ι => map n f g l) (fun _ => map n a 0 0)
    (fun _ => differential_map d e D E f g l hg hl)
    (fun _ => differential_map d e D E a 0 0 (by simp [ha]) (by simp)) n
    (fun _ => map_sub_mem d e D E s t f g l a h₀ h₁ h₂)
  obtain ⟨m, hm⟩ := hh
  have h := commutatorMap_pow_mem _ (tensorDifferential ι (differential n D E)) m x n r hx
  rw [hm] at h
  change PiTensorProduct.map (fun _ : ι => map n f g l) x -
    PiTensorProduct.map (fun _ : ι => map n a (0 : Y →ₗ[k] V) (0 : Z →ₗ[k] W)) x ∈ _ at h
  rwa [hz, sub_zero] at h

end B0188.Expansion
