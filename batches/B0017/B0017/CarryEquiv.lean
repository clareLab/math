module

public import B0017.SevenSubgroups

@[expose] public section

namespace B0017.Z4Cube
open B0017.Statements
open Finset
noncomputable section

variable {p : ℕ} {G B E I : Type} [AddCommGroup G] [AddCommGroup B] [AddCommGroup E]

structure CarryCompatibleEquiv (p : ℕ) (f : G ≃ B) : Prop where
  positive : 0 < p
  torsion : ∀ x : B, p • x = 0
  zero : f 0 = 0
  add : ∀ x y, ∃ a b : ℕ, f (x+y+p • (a • x + b • y)) = f x + f y

namespace CarryCompatibleEquiv

variable {f : G ≃ B} (hf : CarryCompatibleEquiv p f)

theorem extend (exp : ∀ t : E, p • t = 0) (h : CarryCompatibleEquiv p f) :
    CarryCompatibleEquiv p (Equiv.prodCongr f (Equiv.refl E)) := by
  refine ⟨h.positive, fun x => Prod.ext (h.torsion x.1) (exp x.2),
    Prod.ext h.zero rfl, fun x y => ?_⟩
  obtain ⟨a, b, eq⟩ := h.add x.1 y.1
  refine ⟨a, b, Prod.ext eq ?_⟩
  change x.2 + y.2 + p • (a • x.2 + b • y.2) = x.2 + y.2
  rw [exp, add_zero]

include hf in
theorem plus (H : AddSubgroup G) {x y : B} (hx : x ∈ f '' (H : Set G))
    (hy : y ∈ f '' (H : Set G)) : x + y ∈ f '' (H : Set G) := by
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  obtain ⟨a, b, eq⟩ := hf.add x y
  exact ⟨_, H.add_mem (H.add_mem hx hy)
    (H.nsmul_mem (H.add_mem (H.nsmul_mem hx a) (H.nsmul_mem hy b)) p), eq⟩

def image (h : CarryCompatibleEquiv p f) (H : AddSubgroup G) : AddSubgroup B where
  carrier := f '' (H : Set G)
  zero_mem' := ⟨0, H.zero_mem, h.zero⟩
  add_mem' := h.plus H
  neg_mem' := by
    intro x hx
    have mul (n : ℕ) : n • x ∈ f '' (H : Set G) := by
      induction n with
      | zero => rw [zero_smul]; exact ⟨0, H.zero_mem, h.zero⟩
      | succ n ih => rw [succ_nsmul]; exact h.plus H ih hx
    have eq : (p-1) • x = -x := by
      rw [eq_neg_iff_add_eq_zero, ← succ_nsmul, Nat.sub_add_cancel h.positive, h.torsion]
    rw [← eq]
    exact mul _

include hf in
theorem realize [Finite B] (H : I → AddSubgroup G) : IsRepresentable p (logIndex p H) := by
  have eq : logIndex p H = logIndex p (fun i => hf.image (H i)) := by
    funext s
    have same : Nat.card ↥(s.inf H) = Nat.card ↥(s.inf (fun i => hf.image (H i))) := by
      apply Nat.card_congr
      apply f.subtypeEquiv
      intro x
      rw [mem_meet, mem_meet]
      exact forall_congr' fun i => forall_congr' fun _ => f.injective.mem_set_image.symm
    rw [logIndex, logIndex, same, Nat.card_congr f]
  rw [eq]
  exact of_exponent _ hf.torsion

include hf in
theorem with_tail [Finite B] [Finite E] (exp : ∀ t : E, p • t = 0)
    (H : I → AddSubgroup (G × E)) : IsRepresentable p (logIndex p H) :=
  (hf.extend exp).realize H

end CarryCompatibleEquiv

end
end B0017.Z4Cube
