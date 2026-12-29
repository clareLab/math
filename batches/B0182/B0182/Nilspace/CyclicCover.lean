module

public import B0182.Nilspace.MinimalOrbit

@[expose] public section

namespace B0182

open B0058

variable {Γ Z : Type} [AddCommGroup Γ] [AddAction Γ Z] [TopologicalSpace Z]
  [CompactSpace Z] [T2Space Z] {N : Nilspace Z} {k m p r : ℕ}
  (hc : ∀ γ : Γ, Continuous fun x : Z => γ +ᵥ x)
  (he : ∀ n, N.cube n = dynamicalCubes Γ n) (hk : N.IsStep k)
  (H : AddSubgroup Γ) {z : Z} (hd : DenseRange (fun γ : Γ => γ +ᵥ z)) (t : Γ)
  (ht : m • t = 0) (hm : 0 < m) (hg : ∀ x : Γ, ∃ n : ℕ, x - n • t ∈ H)

include hc hd ht hm hg in
theorem exists_vadd_mem_orbitClosure (x : Z) :
    ∃ (i : Fin m) (y : orbitClosure H z), i.val • t +ᵥ y.val = x := by
  let f := fun u : Fin m × orbitClosure H z => u.1.val • t +ᵥ u.2.val
  have hf : Continuous f := by
    refine continuous_prod_of_discrete_left.mpr fun i => ?_
    exact (hc (i.val • t)).comp continuous_subtype_val
  have hs : Set.range (fun γ : Γ => γ +ᵥ z) ⊆ Set.range f := by
    rintro _ ⟨γ, rfl⟩
    obtain ⟨n, hn⟩ := hg γ
    have e : (n % m) • t = n • t := by
      conv_rhs => rw [← Nat.mod_add_div n m, add_smul, Nat.mul_comm m, mul_smul, ht, smul_zero,
        add_zero]
    have hy : (γ - n • t) +ᵥ z ∈ orbitClosure H z :=
      subset_closure ⟨⟨_, hn⟩, rfl⟩
    refine ⟨(⟨n % m, Nat.mod_lt _ hm⟩, ⟨_, hy⟩), ?_⟩
    change (n % m) • t +ᵥ (γ - n • t) +ᵥ z = _
    rw [e, ← add_vadd, add_sub_cancel]
  obtain ⟨⟨i, y⟩, e⟩ := closure_minimal hs (isCompact_range hf).isClosed (hd x)
  exact ⟨i, y, e⟩

omit [CompactSpace Z] [T2Space Z] [TopologicalSpace Z] in
theorem mapsTo_nsmul_vadd {S : Set Z} {a : Γ} (h : Set.MapsTo (a +ᵥ ·) S S)
    (n : ℕ) : Set.MapsTo (n • a +ᵥ ·) S S := by
  intro x hx
  induction n with
  | zero => simpa
  | succ n ih =>
    dsimp only
    rw [succ_nsmul', add_vadd]
    exact h ih

include hc he hk ht hm in
theorem exists_first_return (z : Z) :
    ∃ d : ℕ, 0 < d ∧ Set.MapsTo (d • t +ᵥ ·) (orbitClosure H z) (orbitClosure H z) ∧
      ∀ n : ℕ, ∀ x ∈ orbitClosure H z, n • t +ᵥ x ∈ orbitClosure H z → d ∣ n := by
  classical
  let Y := orbitClosure H z
  have hex : ∃ n : ℕ, 0 < n ∧ Set.MapsTo (n • t +ᵥ ·) Y Y :=
    ⟨m, hm, fun x hx => by simpa [ht]⟩
  let d := Nat.find hex
  have hd : 0 < d ∧ Set.MapsTo (d • t +ᵥ ·) Y Y := Nat.find_spec hex
  refine ⟨d, hd.1, hd.2, fun n x hx hn => Nat.dvd_of_mod_eq_zero ?_⟩
  have hy : (d * (n / d)) • t +ᵥ x ∈ Y := by
    rw [Nat.mul_comm, mul_smul]
    exact mapsTo_nsmul_vadd hd.2 _ hx
  have hm' : Set.MapsTo ((n % d) • t +ᵥ ·) Y Y := by
    refine mapsTo_orbitClosure_of_mem hc he hk H hy ?_
    rwa [← add_vadd, ← add_smul, Nat.mod_add_div]
  by_contra hne
  exact Nat.find_min hex (Nat.mod_lt n hd.1) ⟨Nat.pos_of_ne_zero hne, hm'⟩

end B0182
