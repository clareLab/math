module

public import B0017.BinaryImage

@[expose] public section

namespace B0017.Threshold
open B0017.Statements
open Finset
noncomputable section

variable {I E : Type} [AddCommGroup E]

theorem mem_meet {G : Type} [AddCommGroup G] (H : I → AddSubgroup G)
    (s : Finset I) (x : G) : x ∈ s.inf H ↔ ∀ i ∈ s, x ∈ H i := by
  simp only [Finset.inf_eq_iInf, AddSubgroup.mem_iInf]

theorem recoding_intersections {H : I → AddSubgroup (W × E)} (r : BinaryRecoding H) :
    ∃ (_ : Module (ZMod 2) ((V × V) × E)) (U : I → Submodule (ZMod 2) ((V × V) × E)),
      ∀ s : Finset I, Nat.card ↥(s.inf H) = Nat.card ↥(s.inf U) := by
  obtain ⟨modu, f, U, h⟩ := r
  refine ⟨modu, U, fun s => Nat.card_congr (f.subtypeEquiv fun x => ?_)⟩
  change x ∈ s.inf H ↔ f x ∈ s.inf U
  rw [mem_meet, Finset.inf_eq_iInf]
  simp only [Submodule.mem_iInf, h]

def Hits (H : I → AddSubgroup (W × E)) :=
  ∀ i : Fin 7, ∃ j, (shadow (H j) : Set V) = plane i

theorem missing {H : I → AddSubgroup (W × E)}
    (exp : ∀ t : E, t + t = 0) (absent : ¬ Hits H) : BinaryRecoding H := by
  unfold Hits at absent
  push Not at absent
  obtain ⟨i, hi⟩ := absent
  obtain ⟨modu⟩ := binary_module exp
  exact ⟨modu, code E i, fun j => AddSubgroup.toZModSubmodule 2 (binary exp i (H j) (hi j)),
    fun j x => code_mem exp i (H j) (hi j) x⟩

theorem Hits.assign {H : I → AddSubgroup (W × E)} (hit : Hits H) :
    ∃ f : Fin 7 ↪ I, ∀ i, (shadow (H (f i)) : Set V) = plane i := by
  choose f hf using hit
  refine ⟨⟨f, fun {i j} eq => distinct ?_⟩, hf⟩
  rw [← hf, ← hf, eq]

theorem at_most_six [Fintype I] (exp : ∀ t : E, t+t = 0) (small : Fintype.card I ≤ 6)
    (H : I → AddSubgroup (W × E)) : BinaryRecoding H := by
  apply missing exp
  intro hit
  obtain ⟨f, _⟩ := hit.assign
  have large := Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_fin] at large
  omega

theorem Hits.label [Fintype I] {H : I → AddSubgroup (W × E)} (hit : Hits H)
    (small : Fintype.card I ≤ 7) :
    ∃ e : I ≃ Fin 7, ∀ j, (shadow (H j) : Set V) = plane (e j) := by
  obtain ⟨f, h⟩ := hit.assign
  have bij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨f.injective, ?_⟩
    exact le_antisymm (Fintype.card_le_of_injective f f.injective)
      (by simpa only [Fintype.card_fin] using small)
  let e := Equiv.ofBijective f bij
  refine ⟨e.symm, fun j => ?_⟩
  have he : f (e.symm j) = j := e.apply_symm_apply _
  simpa only [he] using h (e.symm j)

end
end B0017.Threshold
