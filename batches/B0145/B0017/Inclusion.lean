module

public import B0017.Rank
import Mathlib.Tactic.Abel

@[expose] public section

namespace B0017
open B0017.Statements
open Submodule
noncomputable section

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
variable (A B C D E F G X : Submodule K V)

def sides :=
  (D ⊓ (A ⊔ B) ⊓ (G ⊔ C)) ⊔ (E ⊓ (A ⊔ C) ⊓ (G ⊔ B)) ⊔ (F ⊓ (B ⊔ C) ⊓ (G ⊔ A))

def core :=
  G ⊓ ((D ⊓ (A ⊔ B)) ⊔ C) ⊓ ((E ⊓ (A ⊔ C)) ⊔ B) ⊓ ((F ⊓ (B ⊔ C)) ⊔ A)

theorem even_inclusion (two : (2 : K) = 0) :
    sides A B C D E F G ⊓ (A ⊔ B) ≤
      ((B ⊔ C) ⊓ ((A ⊔ C) ⊔ (G ⊓ (A ⊔ B)))) ⊔ (G ⊔ C) := by
  rintro x ⟨hx, hp⟩
  obtain ⟨u, hu, f, hf, rfl⟩ := mem_sup.mp hx
  obtain ⟨d, hd, e, he, rfl⟩ := mem_sup.mp hu
  obtain ⟨y, hy, b, hb, hye⟩ := mem_sup.mp he.2
  obtain ⟨z, hz, a, ha, hzf⟩ := mem_sup.mp hf.2
  have neg : -y = y := by
    apply neg_eq_of_add_eq_zero_right
    rw [← two_smul K y, two, zero_smul]
  have yz : z - y ∈ G ⊓ (A ⊔ B) := by
    refine ⟨G.sub_mem hz hy, ?_⟩
    rw [sub_eq_add_neg, neg]
    have diff := (A ⊔ B).sub_mem ((A ⊔ B).sub_mem hp hd.1.2) (add_mem_sup ha hb)
    rwa [show d + e + f - d - (a+b) = z+y by rw [← hye, ← hzf]; abel] at diff
  refine mem_sup.mpr ⟨b + f, ⟨(B ⊔ C).add_mem (mem_sup_left hb) hf.1.2, ?_⟩,
    d+y, (G ⊔ C).add_mem hd.2 (mem_sup_left hy), ?_⟩
  · have eq : b + f = (e + a) + (z-y) := by rw [← hye, ← hzf]; abel
    rw [eq]
    exact add_mem_sup ((A ⊔ C).add_mem he.1.2 (mem_sup_left ha)) yz
  · rw [← hye]; abel

theorem odd_inclusion (two : (2 : K) ≠ 0) :
    core A B C D E F G ≤ (D ⊔ E ⊔ F) ⊔ ((A ⊔ B) ⊓ ((B ⊔ C) ⊓ (A ⊔ C))) := by
  rintro x ⟨⟨⟨_, h₁⟩, h₂⟩, h₃⟩
  obtain ⟨d, hd, c, hc, dx⟩ := mem_sup.mp h₁
  obtain ⟨e, he, b, hb, ex⟩ := mem_sup.mp h₂
  obtain ⟨f, hf, a, ha, fx⟩ := mem_sup.mp h₃
  apply (smul_mem_iff _ two).mp
  rw [two_smul]
  have h : a + b + c - x ∈ (A ⊔ B) ⊓ ((B ⊔ C) ⊓ (A ⊔ C)) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← dx, show a+b+c-(d+c) = a+b-d by abel]
      exact (A ⊔ B).sub_mem (add_mem_sup ha hb) hd.2
    · rw [← fx, show a+b+c-(f+a) = b+c-f by abel]
      exact (B ⊔ C).sub_mem (add_mem_sup hb hc) hf.2
    · rw [← ex, show a+b+c-(e+b) = a+c-e by abel]
      exact (A ⊔ C).sub_mem (add_mem_sup ha hc) he.2
  refine mem_sup.mpr ⟨d+e+f, add_mem_sup (add_mem_sup hd.1 he.1) hf.1, a+b+c-x, h, ?_⟩
  calc
    _ = (d+c) + (e+b) + (f+a) - x := by abel
    _ = _ := by rw [dx, ex, fx]; abel

end
end B0017
