module

public import B0188.ProP.CyclicLayers

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra Module LinearMap

universe u v

variable {k : Type u} [Field k] {C : Type v} [Group C] [Finite C]
  {p : ℕ} [Fact p.Prime] [CharP k p]

theorem exists_mul_pow_of_cyclic (hc : IsPGroup p C) (g : C)
    (hg : ∀ t : C, t ∈ Subgroup.zpowers g) {a e : ℕ} (h : e + a ≤ Nat.card C)
    (x : MonoidAlgebra k C) (hx : x * (single g 1 - 1) ^ e = 0) :
    ∃ y, x = y * (single g 1 - 1) ^ a := by
  let _ := Fintype.ofFinite C
  let z := single g (1 : k) - 1
  let Z := LinearMap.mulRight k z
  have he (n : ℕ) (u : MonoidAlgebra k C) : (Z ^ n) u = u * z ^ n := by
    induction n with
    | zero => rw [pow_zero, pow_zero, mul_one]; rfl
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      change (Z ^ n) u * z = _
      rw [ih, pow_succ, mul_assoc]
  have hz : z ^ Nat.card C = 0 := by
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hc
    rw [hm]
    exact single_sub_pow_eq_zero g m (by rw [← hm]; exact pow_card_eq_one')
  let F := (mapDomainAlgHom k k (1 : C →* Unit)).toLinearMap
  have hk : ker F ≤ range Z := by
    intro u hu
    obtain ⟨y, hy⟩ := exists_mul_difference_of_kernel (1 : C →* Unit) g
      (fun x => ⟨1, Subsingleton.elim _ _⟩) (fun t _ => hg t) u (mem_ker.mp hu)
    exact ⟨y, hy.symm⟩
  have hn : Z ^ Nat.card C = 0 := by
    apply LinearMap.ext
    intro u
    rw [he, hz, mul_zero]
    rfl
  have hd : finrank k (MonoidAlgebra k C) =
      Nat.card C * finrank k (MonoidAlgebra k Unit) := by
    rw [(coeffLinearEquiv k).finrank_eq, (coeffLinearEquiv k (M := Unit)).finrank_eq,
      finrank_finsupp_self, finrank_finsupp_self, Nat.card_eq_fintype_card,
      Fintype.card_unit, mul_one]
  obtain ⟨n, hn'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := C)).ne'
  rw [hn'] at hn hd h
  have hker := ker_pow_eq_of_nilpotent Z F n hn hd hk
  induction a generalizing e x with
  | zero => exact ⟨x, by rw [pow_zero, mul_one]⟩
  | succ a ih =>
    have hx' : x ∈ ker (Z ^ n) := by
      rw [mem_ker, he, show n = e + (n - e) by omega, pow_add, ← mul_assoc]
      change x * z ^ e = 0 at hx
      rw [hx, zero_mul]
    rw [hker] at hx'
    obtain ⟨y, hy⟩ := hk hx'
    change y * z = x at hy
    have h₁ : y * z ^ (e + 1) = 0 := by
      rw [pow_succ', ← mul_assoc, hy]
      exact hx
    obtain ⟨w, hw⟩ := ih (e := e + 1) (x := y) (hx := h₁) (by omega)
    exact ⟨w, by rw [← hy, hw, pow_succ, mul_assoc]⟩

end B0188
