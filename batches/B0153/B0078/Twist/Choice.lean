module

public import B0078.Twist.HomDimensions

@[expose] public section

open Module

namespace B0078

noncomputable section

namespace KMod

lemma prodMap_sub_smul {A B C D : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B]
    [Module ℂ B] [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D]
    (f f' : A →ₗ[ℂ] B) (g g' : C →ₗ[ℂ] D) (ε : ℂ) :
    (f - ε • f').prodMap (g - ε • g') = f.prodMap g - ε • f'.prodMap g' :=
  LinearMap.ext fun x => Prod.ext (by simp) (by simp)

def offDiag : Set (Matrix (Fin 3) (Fin 3) ℂ) := {Q | ∀ i j, i ≠ j → Q i j ≠ 0}

lemma add_single_mem_offDiag {Q : Matrix (Fin 3) (Fin 3) ℂ} (hQ : Q ∈ offDiag) (i : Fin 3)
    (ε : ℂ) : Q + ε • Matrix.single i i 1 ∈ offDiag := by
  intro a b hab
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  rw [ite_eq_right (fun h => hab (h.1.symm.trans h.2)), mul_zero, add_zero]
  exact hQ a b hab

lemma offDiag_nonempty : offDiag.Nonempty :=
  ⟨fun _ _ => 1, fun _ _ _ => one_ne_zero⟩

def DiagonalStable (T : KMod) (X : Type) [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (Q : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  (∀ i, ∀ g ∈ LinearMap.ker (Lmap T X Q),
    DL T X (Matrix.single i i 1) g ∈ LinearMap.range (Lmap T X Q)) ∧
  (∀ i, ∀ g ∈ LinearMap.ker (Rmap T X Q),
    DR T X (Matrix.single i i 1) g ∈ LinearMap.range (Rmap T X Q))

theorem exists_parameter {m : ℕ} (T : Fin m → KMod) (X Y : Type) [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y] :
    ∃ Q ∈ offDiag, ∀ l, DiagonalStable (T l) X Q ∧ DiagonalStable (T l) Y Q := by
  let φ : Matrix (Fin 3) (Fin 3) ℂ → ∀ l, _ := fun Q l =>
    ((Lmap (T l) X Q).prodMap (Rmap (T l) X Q)).prodMap
      ((Lmap (T l) Y Q).prodMap (Rmap (T l) Y Q))
  let DD : Fin 3 → ∀ l, _ := fun i l =>
    ((DL (T l) X (Matrix.single i i 1)).prodMap (DR (T l) X (Matrix.single i i 1))).prodMap
      ((DL (T l) Y (Matrix.single i i 1)).prodMap (DR (T l) Y (Matrix.single i i 1)))
  have key : ∀ Q i (ε : ℂ) l, φ (Q + ε • Matrix.single i i 1) l = φ Q l - ε • DD i l := by
    intro Q i ε l
    simp only [φ, DD, Lmap_add_smul, Rmap_add_smul, prodMap_sub_smul]
  let r : Matrix (Fin 3) (Fin 3) ℂ → ℕ := fun Q => ∑ l, finrank ℂ (LinearMap.range (φ Q l))
  obtain ⟨C, hC⟩ : ∃ C, ∀ Q, r Q ≤ C :=
    ⟨_, fun Q => Finset.sum_le_sum fun l _ => LinearMap.finrank_range_le (φ Q l)⟩
  have hbdd : BddAbove (r '' offDiag) := ⟨C, by rintro _ ⟨a, _, rfl⟩; exact hC a⟩
  obtain ⟨Q, hQ, hQr⟩ := Nat.sSup_mem (offDiag_nonempty.image r) hbdd
  have hmax : ∀ b ∈ offDiag, r b ≤ r Q := fun b hb => hQr ▸ le_csSup hbdd ⟨b, hb, rfl⟩
  refine ⟨Q, hQ, fun l => ?_⟩
  have hD : ∀ i (u : _), φ Q l u = 0 → DD i l u ∈ LinearMap.range (φ Q l) := by
    intro i u hu
    refine Perturbation.mem_range_of_max (φ Q) (DD i) (fun ε => ?_) l hu
    have := hmax _ (add_single_mem_offDiag hQ i ε)
    refine le_trans (le_of_eq ?_) this
    exact Finset.sum_congr rfl fun k _ => by rw [key]
  refine ⟨⟨fun i g hg => ?_, fun i g hg => ?_⟩, ⟨fun i g hg => ?_, fun i g hg => ?_⟩⟩
  · obtain ⟨w, hw⟩ := hD i ((g, 0), (0, 0)) (by
      simp only [φ, LinearMap.prodMap_apply, map_zero, LinearMap.mem_ker.mp hg]; rfl)
    exact ⟨w.1.1, congrArg (fun p => p.1.1) hw⟩
  · obtain ⟨w, hw⟩ := hD i ((0, g), (0, 0)) (by
      simp only [φ, LinearMap.prodMap_apply, map_zero, LinearMap.mem_ker.mp hg]; rfl)
    exact ⟨w.1.2, congrArg (fun p => p.1.2) hw⟩
  · obtain ⟨w, hw⟩ := hD i ((0, 0), (g, 0)) (by
      simp only [φ, LinearMap.prodMap_apply, map_zero, LinearMap.mem_ker.mp hg]; rfl)
    exact ⟨w.2.1, congrArg (fun p => p.2.1) hw⟩
  · obtain ⟨w, hw⟩ := hD i ((0, 0), (0, g)) (by
      simp only [φ, LinearMap.prodMap_apply, map_zero, LinearMap.mem_ker.mp hg]; rfl)
    exact ⟨w.2.2, congrArg (fun p => p.2.2) hw⟩

end KMod

namespace Curve

open KMod

def eMN₀ : Mk.V₀ ≃ₗ[ℂ] Nk.V₀ := isoM.e₀.symm.trans isoN.e₀

def eMN₁ : Mk.V₁ ≃ₗ[ℂ] Nk.V₁ := isoM.e₁.symm.trans isoN.e₁

theorem twist_hom_dims (T : KMod) (Q : Matrix (Fin 3) (Fin 3) ℂ) (hM : DiagonalStable T Mk.V₀ Q)
    (hN : DiagonalStable T Nk.V₀ Q) :
    hdim T (twist Q Mk) = hdim T (twist Q Nk) ∧ hdim (twist Q Mk) T = hdim (twist Q Nk) T := by
  constructor
  · rw [hdim_twist_left Mk (diagonal_stable_left Mk hM.1),
      hdim_twist_left Nk (diagonal_stable_left Nk hN.1), finrank_ker_Lmap eMN₀,
      finrank_ker_Lmap eMN₁]
  · rw [hdim_twist_right Mk (diagonal_stable_right Mk hM.2),
      hdim_twist_right Nk (diagonal_stable_right Nk hN.2), finrank_ker_Rmap eMN₀,
      finrank_ker_Rmap eMN₁]

end Curve

end

end B0078
