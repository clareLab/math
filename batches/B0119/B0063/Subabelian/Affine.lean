module

public import B0063.Subabelian.Character

@[expose] public section

namespace B0063

open Finset Function B0058 B0058.Nilspace Nilspace B0057 B0057.Statements

theorem IsDegreeLT.map {ι A B : Type*} [Fintype ι] [AddCommGroup A] [AddCommGroup B] {r : ℕ}
    {f : (ι → Fin 2) → A} (hf : IsDegreeLT ι r f) (φ : A →+ B) :
    IsDegreeLT ι r (fun v => φ (f v)) := by
  classical
  rw [isDegreeLT_iff] at hf ⊢
  intro S hS
  rw [mobius_map, hf S hS, map_zero]

variable {p : ℕ} [hp : Fact p.Prime]

theorem pow_ceilExponent_dvd_mobius_val {r d : ℕ} {c : (Fin d → Fin 2) → Fin r → ZMod p}
    (hc : IsDegreeLT (Fin d) 2 c) (t : Fin r) (S : Finset (Fin d)) :
    (p : ℤ) ^ ceilExponent p 1 S.card ∣ mobius (fun v => ((c v t).val : ℤ)) S := by
  classical
  obtain ⟨x, h, rfl⟩ := mem_degree_one_iff.1 (mem_degree_iff.2 hc)
  have e2 := mobius_parallelepiped_eq_cubeDiff
    (fun y : Fin r → ZMod p => ((Pi.evalAddMonoidHom (fun _ : Fin r => ZMod p) t y).val : ℤ))
    x h S
  simp only [Pi.evalAddMonoidHom_apply] at e2
  rw [e2]
  have := pow_ceilExponent_dvd
    (hasPadicDegree_val_comp (Pi.evalAddMonoidHom (fun _ : Fin r => ZMod p) t))
    (fun j => h (S.equivFin.symm j)) x
  simpa using this

variable {r : ℕ} {Y T : Type*} [AddCommGroup Y] [AddCommGroup T] {Yf : ℕ → AddSubgroup Y}

theorem eq_of_add_mem_two (hYf : IsFiltration Yf) {f : (Fin r → ZMod p) × Y → T}
    (hf : ∀ (d : ℕ) (γ : (Fin d → Fin 2) → (Fin r → ZMod p) × Y),
      IsHostKraCube (prodFiltration (degreeFiltration (Fin r → ZMod p) 1) Yf) γ →
        IsDegreeLT (Fin d) 2 (fun v => f (γ v)))
    (q a : (Fin r → ZMod p) × Y)
    (ha : a ∈ prodFiltration (degreeFiltration (Fin r → ZMod p) 1) Yf 2) : f (q + a) = f q := by
  have hG := (isFiltration_degreeFiltration (A := Fin r → ZMod p) le_rfl).prod hYf
  have h := isDegreeLT_sub_of_forall hG hf ha (n := 0) (c₀ := fun _ => q)
    (IsHostKraCube.of_card_le_one hG (by simp) _)
  exact sub_eq_zero.1 (IsDegreeLT.eq_zero_of_zero h 0)

theorem eq_affine (hYf : IsFiltration Yf) (hY2 : Yf 2 = ⊤) {f : (Fin r → ZMod p) × Y → T}
    (hf : ∀ (d : ℕ) (γ : (Fin d → Fin 2) → (Fin r → ZMod p) × Y),
      IsHostKraCube (prodFiltration (degreeFiltration (Fin r → ZMod p) 1) Yf) γ →
        IsDegreeLT (Fin d) 2 (fun v => f (γ v)))
    (q : (Fin r → ZMod p) × Y) :
    f q = f 0 + ∑ t, ((q.1 t).val : ℤ) • (f (Pi.single t 1, 0) - f 0) := by
  classical
  have hG := (isFiltration_degreeFiltration (A := Fin r → ZMod p) le_rfl).prod hYf
  have hLb : ∀ q q' a : (Fin r → ZMod p) × Y, f (q + a) - f q = f (q' + a) - f q' := by
    intro q q' a
    have ha : a ∈ prodFiltration (degreeFiltration (Fin r → ZMod p) 1) Yf 1 := by
      rw [hG.2.1]
      exact AddSubgroup.mem_top a
    have h := isDegreeLT_sub_of_forall hG hf ha (n := 1)
      (c₀ := fun w => if w 0 = 1 then q' else q) (IsHostKraCube.of_card_le_one hG (by simp) _)
    have := IsDegreeLT.eq_of_lt_one h 0 1
    simpa using this
  have hy : ∀ (x : Fin r → ZMod p) (y : Y), f (x, y) = f (x, 0) := by
    intro x y
    have := eq_of_add_mem_two hYf hf (x, 0) (0, y) (mem_prodFiltration_iff.2
      ⟨zero_mem _, by rw [hY2]; exact AddSubgroup.mem_top y⟩)
    simpa using this
  let g : (Fin r → ZMod p) →+ T := AddMonoidHom.mk' (fun x => f (x, 0) - f 0) (by
    intro x x'
    have h := hLb 0 (x', 0) (x, 0)
    rw [zero_add, show ((x', 0) : (Fin r → ZMod p) × Y) + (x, 0) = (x + x', 0) by
      ext <;> simp [add_comm]] at h
    have h2 : f (x + x', 0) = f (x, 0) - f 0 + f (x', 0) := by
      rw [h]
      abel
    show f (x + x', 0) - f 0 = f (x, 0) - f 0 + (f (x', 0) - f 0)
    rw [h2]
    abel)
  have hxs : q.1 = ∑ t, ((q.1 t).val : ℤ) • (Pi.single t 1 : Fin r → ZMod p) := by
    conv_lhs => rw [← Finset.univ_sum_single q.1]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Pi.single_smul, zsmul_one, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hg : g q.1 = ∑ t, ((q.1 t).val : ℤ) • (f (Pi.single t 1, 0) - f 0) := by
    conv_lhs => rw [hxs]
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_zsmul]
    rfl
  have h1 : f q = f (q.1, 0) := hy q.1 q.2
  have h2 : f (q.1, 0) = f 0 + g q.1 := by
    show f (q.1, 0) = f 0 + (f (q.1, 0) - f 0)
    abel
  rw [h1, h2, hg]

end B0063
