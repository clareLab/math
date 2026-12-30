module

public import B0192.Tree.Extension
public import Mathlib.SetTheory.Cardinal.SchroederBernstein

public section

namespace B0192

universe u

variable {E P X : Type u} [Group E] [MulAction E X] [Nonempty X]

theorem exists_equiv_sequences (f : X → P) (hf : Function.Injective f) :
    Nonempty ((ℕ → P) ≃ X × (ℕ → P)) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  let g (z : X × (ℕ → P)) : ℕ → P
    | 0 => f z.1
    | n + 1 => z.2 n
  have hg : Function.Injective g := fun a b h =>
    Prod.ext (hf (congrFun h 0)) (funext fun n => congrFun h (n + 1))
  have hi : Function.Injective (fun y : ℕ → P => (x, y)) := fun _ _ h => congrArg Prod.snd h
  obtain ⟨e, he⟩ := Function.Embedding.schroeder_bernstein hi hg
  exact ⟨Equiv.ofBijective e he⟩

theorem exists_equiv_regular_action (f : X → P) (hf : Function.Injective f)
    (ht : ∀ (x : X) (a b : E), a • x = b • x → a = b) :
    ∃ e : E × (ℕ → P) ≃ X × (ℕ → P),
      ∀ a g z, e (a * g, z) = (a • (e (g, z)).1, (e (g, z)).2) := by
  let R := Set.range (orbitRep E : X → X)
  have he (r : R) : orbitRep E r.val = r.val := by
    obtain ⟨y, hy⟩ := r.2
    rw [← hy]
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (orbitRep_mem (H := E) y)
    exact (congrArg (orbitRep E) hg.symm).trans (orbitRep_smul g y)
  let t (w : E × R) := w.1 • w.2.val
  have hi : Function.Injective t := by
    rintro ⟨a, x⟩ ⟨b, y⟩ h
    change a • x.val = b • y.val at h
    have hh := congrArg (orbitRep E) h
    rw [orbitRep_smul, orbitRep_smul, he, he] at hh
    obtain rfl : x = y := Subtype.ext hh
    exact Prod.ext (ht _ _ _ h) rfl
  have hs : Function.Surjective t := fun x =>
    ⟨(transporter E x, ⟨_, x, rfl⟩), transporter_smul x⟩
  let _ : Nonempty R := ⟨⟨_, Classical.arbitrary X, rfl⟩⟩
  obtain ⟨d⟩ := exists_equiv_sequences (fun r : R => f r.val)
    (fun _ _ h => Subtype.ext (hf h))
  let e := ((Equiv.refl E).prodCongr d).trans
    ((Equiv.prodAssoc E R (ℕ → P)).symm.trans
      ((Equiv.ofBijective t ⟨hi, hs⟩).prodCongr (Equiv.refl _)))
  exact ⟨e, fun a g z => Prod.ext (mul_smul a g (d z).1.val) rfl⟩

end B0192
