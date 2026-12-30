module

public import B0190.Pictures.InterchangeEstimate

@[expose] public section

namespace B0190

noncomputable section

open scoped Classical

variable {V A B C W U T X Y R S Z I : Type*}

def splitCoordinates (e : A ⊕ B ≃ C) (a : T × X ≃ (A → V)) :
    T × X × (B → V) ≃ (C → V) where
  toFun p c := Sum.elim (a (p.1, p.2.1)) p.2.2 (e.symm c)
  invFun y :=
    let z := a.symm (fun i => y (e (.inl i)))
    (z.1, z.2, fun j => y (e (.inr j)))
  left_inv p := by simp
  right_inv y := by
    funext c
    obtain ⟨i | j, rfl⟩ := e.surjective c <;> simp

theorem splitCoordinates_left (e : A ⊕ B ≃ C) (a : T × X ≃ (A → V)) (p) (i : A) :
    splitCoordinates e a p (e (.inl i)) = a (p.1, p.2.1) i := by
  simp [splitCoordinates]

theorem splitCoordinates_right (e : A ⊕ B ≃ C) (a : T × X ≃ (A → V)) (p) (i : B) :
    splitCoordinates e a p (e (.inr i)) = p.2.2 i := by
  simp [splitCoordinates]

def changeContext (a : T × X × S ≃ W) (e : Z ≃ S) : T × X × Z ≃ W :=
  (Equiv.prodCongr (Equiv.refl T) (Equiv.prodCongr (Equiv.refl X) e)).trans a

variable [Fintype W] [Fintype U] [Fintype I] {M D : ℕ} {d : I → Fin (M + 1) → ℕ}
  {L : T → Type*} {f : T → I} {u : ∀ t, L t → X × LevelPoint d (f t)}
  {v : ∀ t, L t → Y × LevelPoint d (f t)} {a : T × X × S ≃ W} {b : T × Y × S ≃ U}
  {F : Configurations d W D ≃ Configurations d U D}

theorem RespectsFactors.change (h : RespectsFactors f u v a b F) (e : Z ≃ S) :
    RespectsFactors f u v (changeContext a e) (changeContext b e) F :=
  fun t l z p hp he => h t l (e z) p hp he

theorem exchange_coordinates {J K Q : Type*}
    (a : T × X ≃ (A → V)) (b : R × Y ≃ (B → V))
    (e : A ⊕ J ≃ C) (g : B ⊕ K ≃ C) (p : B ⊕ Q ≃ J) (q : A ⊕ Q ≃ K)
    (ha : ∀ i, e (.inl i) = g (.inr (q (.inl i))))
    (hb : ∀ j, e (.inr (p (.inl j))) = g (.inl j))
    (hc : ∀ k, e (.inr (p (.inr k))) = g (.inr (q (.inr k)))) :
    exchangePairs (changeContext (splitCoordinates e a) (splitCoordinates p b)) =
      changeContext (splitCoordinates g b) (splitCoordinates q a) := by
  apply Equiv.ext
  intro x
  funext c
  obtain ⟨r, y, t, z, s⟩ := x
  change splitCoordinates e a (t, z, splitCoordinates p b (r, y, s)) c =
    splitCoordinates g b (r, y, splitCoordinates q a (t, z, s)) c
  obtain ⟨i | j, rfl⟩ := e.surjective c
  · rw [splitCoordinates_left, ha, splitCoordinates_right]
    exact (splitCoordinates_left q a (t, z, s) i).symm
  · obtain ⟨k | k, rfl⟩ := p.surjective j
    · rw [splitCoordinates_right, hb, splitCoordinates_left]
      exact splitCoordinates_left p b (r, y, s) k
    · rw [splitCoordinates_right, hc, splitCoordinates_right]
      exact (splitCoordinates_right p b (r, y, s) k).trans
        (splitCoordinates_right q a (t, z, s) k).symm

end

end B0190
