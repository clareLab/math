module

public import B0188.ProP.PadicKernel
public import B0188.ProP.ClosedSubgroup

@[expose] public section

open B0176 B0183

namespace B0188

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {p : ℕ} [Fact p.Prime] (f : G →* Multiplicative ℤ_[p]) (t : Multiplicative ℤ_[p] →* G)
  (hf : Continuous f) (ht : Continuous t) (he : Function.LeftInverse f t)

include ht in
theorem padic_conjugation_mem (D : Subgroup G) (hc : IsClosed (D : Set G))
    (h : ∀ x ∈ D, t (Multiplicative.ofAdd 1) * x * (t (Multiplicative.ofAdd 1))⁻¹ ∈ D)
    (z : Multiplicative ℤ_[p]) (x : G) (hx : x ∈ D) : t z * x * (t z)⁻¹ ∈ D := by
  let c := fun a : ℤ_[p] => t (Multiplicative.ofAdd a) * x * (t (Multiplicative.ofAdd a))⁻¹
  have hc' : Continuous c := (ht.mul continuous_const).mul ht.inv
  have hz : z.toAdd ∈ closure (Set.range (Nat.cast : ℕ → ℤ_[p])) := PadicInt.denseRange_natCast _
  apply closure_minimal _ (hc.preimage hc') hz
  rintro _ ⟨n, rfl⟩
  change c n ∈ D
  induction n with
  | zero => simpa [c] using hx
  | succ n ih =>
    have hh := h _ ih
    simpa [c, add_comm (n : ℤ_[p]) 1, mul_assoc] using hh

include hf ht he in
theorem exists_dense_commutator_sequences (hfin : TopologicallyGeneratedByFiniteSet G) :
    ∃ (T : Finset G) (x : T → ℕ → G), (∀ i n, x i n ∈ f.ker) ∧
      (∀ i n, x i (n + 1) = t (Multiplicative.ofAdd 1) * x i n *
        (t (Multiplicative.ofAdd 1))⁻¹ * (x i n)⁻¹) ∧
      (Subgroup.closure (Set.range fun z : T × ℕ => x z.1 z.2)).topologicalClosure = f.ker := by
  obtain ⟨T, hd⟩ := hfin
  let g := t (Multiplicative.ofAdd 1)
  let r := fun y => y * (t (f y))⁻¹
  let x := fun i : T => Nat.rec (motive := fun _ => G) (r i.val)
    (fun _ y => g * y * g⁻¹ * y⁻¹)
  have heq (i : T) (n : ℕ) : x i (n + 1) = g * x i n * g⁻¹ * (x i n)⁻¹ := rfl
  have hx (i : T) (n : ℕ) : x i n ∈ f.ker := by
    rw [MonoidHom.mem_ker]
    induction n with
    | zero => change f (r i.val) = 1; simp [r, he _]
    | succ n ih => simp [heq, ih]
  refine ⟨T, x, hx, heq, ?_⟩
  let S := Set.range fun z : T × ℕ => x z.1 z.2
  let L := Subgroup.closure S
  let D := L.topologicalClosure
  have hc : IsClosed (D : Set G) := isClosed_closure
  have hs (i : T) (n : ℕ) : x i n ∈ D :=
    subset_closure (show x i n ∈ L from Subgroup.subset_closure ⟨(i, n), rfl⟩)
  have hg (y : G) (hy : y ∈ D) : g * y * g⁻¹ ∈ D := by
    let a := (MulAut.conj g).toMonoidHom
    have ha : Continuous a := (continuous_const.mul continuous_id).mul continuous_const
    have hL : L ≤ D.comap a := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨⟨i, n⟩, rfl⟩
      change g * x i n * g⁻¹ ∈ D
      have hh := D.mul_mem (hs i (n + 1)) (hs i n)
      rwa [heq, inv_mul_cancel_right] at hh
    exact closure_minimal (show (L : Set G) ⊆ a ⁻¹' (D : Set G) from hL)
      (hc.preimage ha) hy
  have htD := padic_conjugation_mem t ht D hc hg
  have hr : IsClosed {y | r y ∈ D} := hc.preimage (continuous_id.mul (ht.comp hf).inv)
  apply le_antisymm
  · have hL : L ≤ f.ker := (Subgroup.closure_le _).mpr (by rintro _ ⟨z, rfl⟩; exact hx _ _)
    exact closure_minimal hL (isClosed_eq hf continuous_const)
  intro y hy
  have hmem : r y ∈ D := by
    apply closure_minimal _ hr (hd y)
    intro w hw
    change r w ∈ D
    induction hw using Subgroup.closure_induction with
    | mem a ha => exact hs ⟨a, ha⟩ 0
    | one => simp [r]
    | mul a b _ _ ha hb =>
      have hh := D.mul_mem ha (htD (f a) _ hb)
      simpa [r, mul_assoc] using hh
    | inv a _ ha =>
      have hh := htD (f a)⁻¹ _ (D.inv_mem ha)
      simpa [r, mul_assoc] using hh
  simpa [r, MonoidHom.mem_ker.mp hy] using hmem

end B0188
