module

public import B0199.Moment.Local.CubeTwist

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Finset

variable {D : Datum}

section Sums

variable {S M : Type} [Fintype S] [DecidableEq S] [AddCommMonoid M]

theorem sum_card_le_one (g : Finset S → M) (hg : ∀ K : Finset S, 1 < K.card → g K = 0) :
    ∑ K, g K = g ∅ + ∑ s, g {s} := by
  have hsub : insert ∅ (univ.image fun s : S => ({s} : Finset S)) ⊆ univ := subset_univ _
  have hnot : (∅ : Finset S) ∉ univ.image fun s : S => ({s} : Finset S) := by
    simp
  rw [← sum_subset hsub, sum_insert hnot, sum_image fun a _ b _ h => singleton_injective h]
  intro K _ hK
  apply hg
  by_contra hle
  push Not at hle
  simp only [mem_insert, mem_image, mem_univ, true_and, not_or] at hK
  rcases Nat.lt_or_ge K.card 1 with h0 | h1
  · exact hK.1 (card_eq_zero.mp (show K.card = 0 by omega))
  · obtain ⟨s, hs⟩ := card_eq_one.mp (show K.card = 1 by omega)
    exact hK.2 ⟨s, hs.symm⟩

theorem sum_compl_eq (f : Finset S → M) : ∑ J, f J = ∑ K, f (univ \ K) :=
  Fintype.sum_bijective (fun J => univ \ J)
    (Function.Involutive.bijective fun J => Finset.sdiff_sdiff_eq_self (subset_univ J)) _ _
    fun J => by rw [Finset.sdiff_sdiff_eq_self (subset_univ J)]

theorem sum_high (f : Finset S → M) (hf : ∀ J : Finset S, J.card + 1 < Fintype.card S → f J = 0) :
    ∑ J, f J = f univ + ∑ s, f (univ.erase s) := by
  rw [sum_compl_eq, sum_card_le_one, sdiff_empty]
  · congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    ext x
    simp [eq_comm]
  · intro K hK
    apply hf
    rw [card_sdiff_of_subset (subset_univ K), card_univ]
    have := card_le_univ K
    omega

end Sums

section Shapes

variable {m : ℕ}

@[expose] def emb (J : Finset (Fin (m - 2))) : Finset (Cube.Position m) :=
  J.map Function.Embedding.inl

theorem posA_ne_posB : Cube.posA m ≠ Cube.posB m := by
  simp [Cube.posA, Cube.posB]

theorem posA_not_mem_emb (J : Finset (Fin (m - 2))) : Cube.posA m ∉ emb J := by
  simp [emb, Cube.posA]

theorem posB_not_mem_emb (J : Finset (Fin (m - 2))) : Cube.posB m ∉ emb J := by
  simp [emb, Cube.posB]

theorem inl_mem_emb (i : Fin (m - 2)) (J : Finset (Fin (m - 2))) : Sum.inl i ∈ emb J ↔ i ∈ J := by
  simp [emb]

theorem prefixPart_emb (J : Finset (Fin (m - 2))) : Cube.prefixPart (emb J) = J := by
  ext i
  simp [Cube.prefixPart, emb]

theorem prefixPart_insert_inr (j : Fin 2) (X : Finset (Cube.Position m)) :
    Cube.prefixPart (insert (Sum.inr j) X) = Cube.prefixPart X := by
  ext i
  simp [Cube.prefixPart]

theorem emb_sdiff (J I : Finset (Fin (m - 2))) : emb J \ emb I = emb (J \ I) :=
  (Finset.map_sdiff _ _).symm

theorem univ_position : (univ : Finset (Cube.Position m)) =
    insert (Cube.posA m) (insert (Cube.posB m) (emb univ)) := by
  ext x
  rcases x with i | j
  · simp [emb, Cube.posA, Cube.posB]
  · fin_cases j <;> simp [emb, Cube.posA, Cube.posB]

theorem erase_inl (i : Fin (m - 2)) : (univ : Finset (Cube.Position m)).erase (Sum.inl i) =
    insert (Cube.posA m) (insert (Cube.posB m) (emb (univ.erase i))) := by
  ext x
  rcases x with k | j
  · simp [emb, Cube.posA, Cube.posB]
  · fin_cases j <;> simp [emb, Cube.posA, Cube.posB]

theorem erase_posA : (univ : Finset (Cube.Position m)).erase (Cube.posA m) =
    insert (Cube.posB m) (emb univ) := by
  ext x
  rcases x with k | j
  · simp [emb, Cube.posA, Cube.posB]
  · fin_cases j <;> simp [emb, Cube.posA, Cube.posB]

theorem erase_posB : (univ : Finset (Cube.Position m)).erase (Cube.posB m) =
    insert (Cube.posA m) (emb univ) := by
  ext x
  rcases x with k | j
  · simp [emb, Cube.posA, Cube.posB]
  · fin_cases j <;> simp [emb, Cube.posA, Cube.posB]

theorem singleton_inl (i : Fin (m - 2)) :
    ({Sum.inl i} : Finset (Cube.Position m)) = emb {i} := by
  simp [emb]

theorem singleton_posA : ({Cube.posA m} : Finset (Cube.Position m)) = insert (Cube.posA m)
    (emb ∅) := by
  simp [emb]

theorem singleton_posB : ({Cube.posB m} : Finset (Cube.Position m)) = insert (Cube.posB m)
    (emb ∅) := by
  simp [emb]

theorem empty_position : (∅ : Finset (Cube.Position m)) = emb ∅ := by
  simp [emb]

theorem sum_powerset_emb {M : Type} [AddCommMonoid M] (f : Finset (Cube.Position m) → M)
    (J : Finset (Fin (m - 2))) :
    ∑ I ∈ (emb J).powerset, f I = ∑ I ∈ J.powerset, f (emb I) := by
  classical
  induction J using Finset.induction_on generalizing f with
  | empty => simp [emb]
  | insert a J ha ih =>
    have he : emb (insert a J) = insert (Sum.inl a) (emb J) := by simp [emb]
    have hn : (Sum.inl a : Cube.Position m) ∉ emb J := by simpa [emb] using ha
    rw [he, sum_powerset_insert hn f, sum_powerset_insert ha (fun I => f (emb I)), ih f,
      ih (fun I => f (insert (Sum.inl a) I))]
    congr 1
    exact Finset.sum_congr rfl fun I _ => congrArg f (by simp [emb])

variable {d : LowDatum D} (K : Cube.ControlData D d m) (g : Gal(D.L/D.F))

theorem coeff_emb (J : Finset (Fin (m - 2))) : K.coeff g (emb J) = K.F g J := by
  simp [Cube.ControlData.coeff, posA_not_mem_emb, posB_not_mem_emb, prefixPart_emb]

theorem coeff_insertA (J : Finset (Fin (m - 2))) :
    K.coeff g (insert (Cube.posA m) (emb J)) = K.Y g J := by
  have hB : Cube.posB m ∉ insert (Cube.posA m) (emb J) := by
    simp [posA_ne_posB.symm, posB_not_mem_emb]
  simp only [Cube.ControlData.coeff, mem_insert_self, ↓reduceIte, hB]
  rw [Cube.posA, prefixPart_insert_inr, prefixPart_emb]

theorem coeff_insertB (J : Finset (Fin (m - 2))) :
    K.coeff g (insert (Cube.posB m) (emb J)) = K.Z g J := by
  have hA : Cube.posA m ∉ insert (Cube.posB m) (emb J) := by
    simp [posA_ne_posB, posA_not_mem_emb]
  simp only [Cube.ControlData.coeff, mem_insert_self, ↓reduceIte, hA]
  rw [Cube.posB, prefixPart_insert_inr, prefixPart_emb]

theorem coeff_insertAB (J : Finset (Fin (m - 2))) :
    K.coeff g (insert (Cube.posA m) (insert (Cube.posB m) (emb J))) = K.mixed g J := by
  have hB : Cube.posB m ∈ insert (Cube.posA m) (insert (Cube.posB m) (emb J)) := by simp
  simp only [Cube.ControlData.coeff, mem_insert_self, ↓reduceIte, hB]
  rw [Cube.posA, prefixPart_insert_inr, Cube.posB, prefixPart_insert_inr, prefixPart_emb]

end Shapes

section Expansion

variable {m : ℕ} {T : Set (SpaceP D.p D.n)} (g : Gal(D.L/D.F)) (c : Cube.Position m → ZMod D.p)
  (R : Finset (Cube.Position m) → Residue D T 1)

theorem sqActRes_emb (J : Finset (Fin (m - 2))) :
    sqActRes T g c R (emb J) = sqActRes T g (fun i => c (Sum.inl i)) (fun I => R (emb I)) J := by
  unfold sqActRes
  rw [sum_powerset_emb]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [emb_sdiff]
  congr 2
  simp [emb]

theorem sqActRes_insert (a : Fin 2) (X : Finset (Cube.Position m)) (hX : Sum.inr a ∉ X) :
    sqActRes T g c R (insert (Sum.inr a) X) =
      sqActRes T g c (fun I => R (insert (Sum.inr a) I)) X +
        (c (Sum.inr a)).val • sqActRes T g c R X := by
  unfold sqActRes
  rw [sum_powerset_insert hX (fun I => (∏ i ∈ I, c i).val •
    residueAct D T 1 g (R (insert (Sum.inr a) X \ I))), smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun I hI => ?_
    have hI' : Sum.inr a ∉ I := fun h => hX (mem_powerset.mp hI h)
    have e : insert (Sum.inr a) X \ I = insert (Sum.inr a) (X \ I) := by
      ext x
      simp only [mem_sdiff, mem_insert]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1, h2⟩
      · rintro (h1 | ⟨h1, h2⟩)
        · exact ⟨Or.inl h1, fun h => hI' (h1 ▸ h)⟩
        · exact ⟨Or.inr h1, h2⟩
    rw [e]
  · refine Finset.sum_congr rfl fun I hI => ?_
    have hI' : Sum.inr a ∉ I := fun h => hX (mem_powerset.mp hI h)
    have e : insert (Sum.inr a) X \ insert (Sum.inr a) I = X \ I := by
      ext x
      simp only [mem_sdiff, mem_insert, not_or]
      constructor
      · rintro ⟨h1 | h1, h2, h3⟩
        · exact absurd h1 h2
        · exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨Or.inr h1, fun h => hX (h ▸ h1), h3⟩
    rw [prod_insert hI', residue_val_mul_nsmul, e]

end Expansion

end B0199.Moment.Local
