module

public import B0193.Arithmetic.ContractionConjugacy
public import B0193.Arithmetic.FiniteRamification

public section

open NumberField

namespace B0193

theorem inertia_image_ne_bot {G D : Type} [Group G] [Group D] (π : G →* D)
    {I : Subgroup G} {w : G} (hw : w ∈ I) (h : π w ≠ 1) : I.map π ≠ ⊥ := by
  intro he
  have hm : π w ∈ I.map π := ⟨w, hw, rfl⟩
  rw [he] at hm
  exact h hm

theorem inertia_representatives : Statements.InertiaRepresentatives := by
  intro p hp K Ω _ _ _ _ _ π cπ G hw hI
  let C := Multiplicative (PadicInt p)
  let : T2Space C := inferInstanceAs (T2Space (PadicInt p))
  let a : C := .ofAdd 1
  let S := π ⁻¹' {a}
  have hs : IsCompact S := (isClosed_singleton.preimage cπ).isCompact
  have h1 : 1 ∉ S := by
    change π 1 ≠ a
    rw [map_one]
    exact fun h => zero_ne_one (α := PadicInt p) (congrArg Multiplicative.toAdd h)
  let V := {v : Ideal (𝓞 K) | ∃ P : Ideal (integralClosure ℤ Ω), P.IsMaximal ∧
    P.comap (integerEmbedding K Ω) = v ∧ (P.inertia G).map π = ⊤}
  have hf : V.Finite := by
    apply (finite_ramification K Ω S hs h1).subset
    rintro v ⟨P, hm, hv, he⟩
    have ha : a ∈ (P.inertia G).map π := by rw [he]; exact Subgroup.mem_top a
    obtain ⟨g, hg, heq⟩ := ha
    exact ⟨P, hm, hv, g, heq, hg⟩
  have hn : Nonempty V := by
    obtain ⟨w, ⟨P, hm, hi⟩, h⟩ := hw
    have hu := inertia_image_ne_bot π (I := P.inertia G) (Ideal.mem_inertia.mpr hi) h
    exact ⟨⟨_, P, hm, rfl, hI P hm hu⟩⟩
  choose P hm hv he using fun v : V => v.property
  refine ⟨V, hf, hn, P, ?_, fun i => ⟨hm i, he i⟩, ?_⟩
  · intro i j hij
    exact Subtype.ext ((hv i).symm.trans (hij.trans (hv j)))
  · intro Q hQ hu
    let i : V := ⟨_, Q, hQ, rfl, hI Q hQ hu⟩
    let : Q.IsMaximal := hQ
    let : (P i).IsMaximal := hm i
    exact ⟨i, (contraction_conjugacy K Ω Q (P i)).mp (hv i).symm⟩

end B0193
