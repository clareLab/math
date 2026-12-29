module

public import B0190.Pictures.CutSteps

@[expose] public section

namespace B0190.Statements.Diagram.CutStep

noncomputable section

open scoped Classical

variable {α V : Type*} {P : Presentation α} {G : α → Type*} {a b : List α}
  {Δ : Diagram P G a b} {i j : Fin Δ.cells} {S T U W : Finset (Fin Δ.cells)}
  {X Y Z R I : Type*} [Fintype I] [Fintype V] {M D N : ℕ}
  {d : I → Fin (M + 1) → ℕ} {L K : Fin N → Type*} {f g : Fin N → I}
  {u : ∀ t, L t → X × LevelPoint d (f t)} {v : ∀ t, L t → Z × LevelPoint d (f t)}
  {r : ∀ t, K t → Y × LevelPoint d (g t)} {s : ∀ t, K t → R × LevelPoint d (g t)}
  {x : Fin N × X ≃ (Fin (P.input (Δ.rule i)).length → V)}
  {z : Fin N × Z ≃ (Fin (P.output (Δ.rule i)).length → V)}
  {y : Fin N × Y ≃ (Fin (P.input (Δ.rule j)).length → V)}
  {w : Fin N × R ≃ (Fin (P.output (Δ.rule j)).length → V)}
  {F : Configurations d (Assignments Δ V S) D ≃ Configurations d (Assignments Δ V T) D}
  {B : Configurations d (Assignments Δ V S) D ≃ Configurations d (Assignments Δ V U) D}
  {H : Configurations d (Assignments Δ V T) D ≃ Configurations d (Assignments Δ V W) D}
  {J : Configurations d (Assignments Δ V U) D ≃ Configurations d (Assignments Δ V W) D}

private theorem filter_bound {A : Type*} [Fintype A] {p : A → Prop}
    {d₁ d₂ : DecidablePred p} {c : ℝ}
    (h : ((@Finset.filter A p d₁ Finset.univ).card : ℝ) ≤ c) :
    ((@Finset.filter A p d₂ Finset.univ).card : ℝ) ≤ c := by
  rw [Subsingleton.elim d₂ d₁]
  exact h

set_option maxHeartbeats 400000 in
theorem interchange [Fintype X] [Fintype Y] [Nonempty V] [NeZero N]
    {a₁ : Δ.CutStep S i T} {a₂ : Δ.CutStep S j U}
    {b₁ : Δ.CutStep U i W} {b₂ : Δ.CutStep T j W}
    (hd : IsCommonMultiple (Assignments Δ V S) (LevelFibre d) D)
    (hf : a₁.Realizes f x z u v F) (hb : a₂.Realizes g y w r s B)
    (hh : b₂.Realizes g y w r s H) (hj : b₁.Realizes f x z u v J)
    (hne : ∀ t t', t ≠ t' → f t ≠ g t')
    {l m : Fin (M + 1)} (hu : CoversLevels f u l) (hr : CoversLevels g r m) :
    ((Finset.univ.filter fun p => H (F p) ≠ J (B p)).card : ℝ) ≤
      (1 / (N : ℝ) + 2 / (M + 1 : ℝ)) * D := by
  let p := splitCoordinates (b₂.inputs a₂.ready) y
  let q := splitCoordinates (b₁.inputs a₁.ready) x
  let p' := splitCoordinates (a₂.outputs b₂) w
  let q' := splitCoordinates (a₁.outputs b₁) z
  unfold Realizes at hf hb hh hj
  have h₁ := hf.change p
  have h₂ := hj.change p'
  have h₃ := hb.change q
  have h₄ := hh.change q'
  have ht := interchange_estimate (l := l) (m := m)
    (G := B) (H := H) (F := F) (J := J)
    (a := changeContext (splitCoordinates (a₁.inputs a₁.ready) x) p)
    (b := changeContext (splitCoordinates (a₁.outputs a₁) z) p)
    (c := changeContext (splitCoordinates (b₁.inputs b₁.ready) x) p')
    (e := changeContext (splitCoordinates (b₁.outputs b₁) z) p')
    (S := Δ.Crossing S W → V) (X := X) (Y := Y) (Z := Z) (R := R)
    (f := f) (g := g) (u := u) (v := v) (r := r) (s := s) hd h₁
  rw [exchange_coordinates x y (a₁.inputs a₁.ready) (a₂.inputs a₂.ready) (b₂.inputs a₂.ready)
        (b₁.inputs a₁.ready)
        (fun _ => Subtype.ext rfl) (fun _ => Subtype.ext rfl) (fun _ => Subtype.ext rfl),
      exchange_coordinates x w (b₁.inputs b₁.ready) (a₂.outputs a₂) (a₂.outputs b₂)
        (b₁.inputs a₁.ready)
        (fun _ => Subtype.ext rfl) (fun _ => Subtype.ext rfl) (fun _ => Subtype.ext rfl)] at ht
  rw [exchange_coordinates z y (a₁.outputs a₁) (b₂.inputs b₂.ready) (b₂.inputs a₂.ready)
        (a₁.outputs b₁)
        (fun _ => Subtype.ext rfl) (fun _ => Subtype.ext rfl) (fun _ => Subtype.ext rfl),
      exchange_coordinates z w (b₁.outputs b₁) (b₂.outputs b₂) (a₂.outputs b₂)
        (a₁.outputs b₁)
        (fun _ => Subtype.ext rfl) (fun _ => Subtype.ext rfl) (fun _ => Subtype.ext rfl)] at ht
  have hfinal := ht h₃ h₄ h₂ hne hu hr
  exact filter_bound (p := fun p => H (F p) ≠ J (B p)) hfinal

end

end B0190.Statements.Diagram.CutStep
