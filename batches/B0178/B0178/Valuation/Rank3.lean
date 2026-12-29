module

public import B0178.Valuation.Exchange

@[expose] public section

noncomputable section

namespace B0178

variable {α R : Type} [DecidableEq α] [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
  {M : Matroid α} {ν : Finset α → R}

omit [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] in
theorem triple_swap₁₂ (a b c : α) : ({a, b, c} : Finset α) = {b, a, c} :=
  Finset.insert_comm a b {c}

omit [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] in
theorem triple_swap₂₃ (a b c : α) : ({a, b, c} : Finset α) = {a, c, b} :=
  congrArg (insert a) (Finset.pair_comm b c)

omit [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] in
theorem triple_swap₁₃ (a b c : α) : ({a, b, c} : Finset α) = {c, b, a} := by
  rw [triple_swap₁₂, triple_swap₂₃, triple_swap₁₂]

omit [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] in
theorem erase_triple_left {a b c : α} (hab : a ≠ b) (hac : a ≠ c) :
    ({a, b, c} : Finset α).erase a = {b, c} := by
  rw [Finset.erase_insert]
  simp [hab, hac]

omit [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] in
theorem erase_triple_mid {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).erase b = {a, c} := by
  rw [triple_swap₁₂, erase_triple_left hab.symm hbc]

omit [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] in
theorem erase_triple_right {a b c : α} (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).erase c = {a, b} := by
  rw [triple_swap₁₃, erase_triple_left hbc.symm hac.symm, Finset.pair_comm]

omit [IsOrderedAddMonoid R] in
theorem circuit_le_triple (hν : IsMatroidValuation M ν) {u v r s t e : α}
    (hru : r ≠ u) (hrv : r ≠ v) (hsu : s ≠ u) (hsv : s ≠ v) (htu : t ≠ u) (htv : t ≠ v)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) (her : e ≠ r) (hes : e ≠ s) (het : e ≠ t)
    (hr : M.IsBase ↑({r, u, v} : Finset α)) (hrst : ¬ M.IsBase ↑({r, s, t} : Finset α))
    (hest : M.IsBase ↑({e, s, t} : Finset α)) :
    (M.IsBase ↑({s, u, v} : Finset α) ∧ M.IsBase ↑({e, r, t} : Finset α) ∧
      ν {s, u, v} + ν {e, r, t} ≤ ν {r, u, v} + ν {e, s, t}) ∨
    (M.IsBase ↑({t, u, v} : Finset α) ∧ M.IsBase ↑({e, r, s} : Finset α) ∧
      ν {t, u, v} + ν {e, r, s} ≤ ν {r, u, v} + ν {e, s, t}) := by
  have hrX : r ∈ ({r, u, v} : Finset α) := by simp
  have hrY : r ∉ ({e, s, t} : Finset α) := by simp [her.symm, hrs, hrt]
  obtain ⟨y, hy, h1, h2, h3⟩ := hν {r, u, v} {e, s, t} hr hest r (Finset.mem_sdiff.2 ⟨hrX, hrY⟩)
  rw [Finset.mem_sdiff] at hy
  obtain ⟨hyY, hyX⟩ := hy
  rw [erase_triple_left hru hrv] at h1 h3
  simp only [Finset.mem_insert, Finset.mem_singleton] at hyY
  rcases hyY with rfl | rfl | rfl
  · rw [erase_triple_left hes het] at h2
    exact (hrst h2).elim
  · rw [erase_triple_mid hes hst] at h2 h3
    left
    rw [triple_swap₁₂ r e t] at h2 h3
    exact ⟨h1, h2, h3⟩
  · rw [erase_triple_right het hst] at h2 h3
    right
    rw [triple_swap₁₂ r e s] at h2 h3
    exact ⟨h1, h2, h3⟩

omit [IsOrderedAddMonoid R] in
theorem circuit_eq_triple (hν : IsMatroidValuation M ν) {u v r s t e : α}
    (hru : r ≠ u) (hrv : r ≠ v) (hsu : s ≠ u) (hsv : s ≠ v) (htu : t ≠ u) (htv : t ≠ v)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) (her : e ≠ r) (hes : e ≠ s) (het : e ≠ t)
    (hr : M.IsBase ↑({r, u, v} : Finset α)) (hs : M.IsBase ↑({s, u, v} : Finset α))
    (ht : ¬ M.IsBase ↑({t, u, v} : Finset α)) (hrst : ¬ M.IsBase ↑({r, s, t} : Finset α))
    (hest : M.IsBase ↑({e, s, t} : Finset α)) (hert : M.IsBase ↑({e, r, t} : Finset α)) :
    ν {r, u, v} + ν {e, s, t} = ν {s, u, v} + ν {e, r, t} := by
  have h₁ := circuit_le_triple hν hru hrv hsu hsv htu htv hrs hrt hst her hes het hr hrst hest
  have hsrt : ¬ M.IsBase ↑({s, r, t} : Finset α) := by rwa [triple_swap₁₂ s]
  have h₂ := circuit_le_triple hν hsu hsv hru hrv htu htv hrs.symm hst hrt hes her het hs hsrt
    hert
  rcases h₁ with ⟨-, -, h₁⟩ | ⟨h₁, -, -⟩
  · rcases h₂ with ⟨-, -, h₂⟩ | ⟨h₂, -, -⟩
    · exact le_antisymm h₂ h₁
    · exact (ht h₂).elim
  · exact (ht h₁).elim

omit [IsOrderedAddMonoid R] in
theorem exterior_exchange_le (hν : IsMatroidValuation M ν) {d d' u v x : α} (hdu : d ≠ u)
    (hux : u ≠ x) (hd'u : d' ≠ u) (hd'v : d' ≠ v) (hd'x : d' ≠ x) (hvx : v ≠ x) (huv : u ≠ v)
    (h1 : M.IsBase ↑({d, u, x} : Finset α)) (h4 : M.IsBase ↑({d', v, x} : Finset α))
    (huvx : ¬ M.IsBase ↑({u, v, x} : Finset α)) :
    ν {d, v, x} + ν {d', u, x} ≤ ν {d, u, x} + ν {d', v, x} := by
  have huX : u ∈ ({d, u, x} : Finset α) := by simp
  have huY : u ∉ ({d', v, x} : Finset α) := by
    simp [hd'u.symm, huv, hux]
  obtain ⟨y, hy, h2, h3, hle⟩ := hν {d, u, x} {d', v, x} h1 h4 u (Finset.mem_sdiff.2 ⟨huX, huY⟩)
  rw [Finset.mem_sdiff] at hy
  obtain ⟨hyY, hyX⟩ := hy
  rw [erase_triple_mid hdu hux] at h2 hle
  simp only [Finset.mem_insert, Finset.mem_singleton] at hyY hyX
  push Not at hyX
  rcases hyY with rfl | rfl | rfl
  · rw [erase_triple_left hd'v hd'x] at h3
    exact (huvx h3).elim
  · rw [erase_triple_mid hd'v hvx] at hle
    rwa [triple_swap₁₂ y d x, triple_swap₁₂ u d' x] at hle
  · exact (hyX.2.2 rfl).elim

omit [IsOrderedAddMonoid R] in
theorem exterior_exchange_eq (hν : IsMatroidValuation M ν) {d d' u v x : α} (hdu : d ≠ u)
    (hdv : d ≠ v) (hdx : d ≠ x) (hd'u : d' ≠ u) (hd'v : d' ≠ v) (hd'x : d' ≠ x) (hux : u ≠ x)
    (hvx : v ≠ x) (huv : u ≠ v)
    (h1 : M.IsBase ↑({d, u, x} : Finset α)) (h2 : M.IsBase ↑({d, v, x} : Finset α))
    (h3 : M.IsBase ↑({d', u, x} : Finset α)) (h4 : M.IsBase ↑({d', v, x} : Finset α))
    (huvx : ¬ M.IsBase ↑({u, v, x} : Finset α)) :
    ν {d, u, x} - ν {d, v, x} = ν {d', u, x} - ν {d', v, x} := by
  have e₁ := exterior_exchange_le hν hdu hux hd'u hd'v hd'x hvx huv h1 h4 huvx
  have e₂ := exterior_exchange_le hν hd'u hux hdu hdv hdx hvx huv h3 h2 huvx
  rw [sub_eq_sub_iff_add_eq_add]
  exact le_antisymm (by rw [add_comm (ν {d, u, x})]; exact e₂)
    (by rw [add_comm (ν {d', u, x})]; exact e₁)

omit [IsOrderedAddMonoid R] in
theorem gate_eq (hν : IsMatroidValuation M ν) {o u v a b p e : α}
    (hao : a ≠ o) (hau : a ≠ u) (hav : a ≠ v) (hbo : b ≠ o) (hbu : b ≠ u) (hbv : b ≠ v)
    (hpo : p ≠ o) (hpu : p ≠ u) (hpv : p ≠ v) (hab : a ≠ b) (hap : a ≠ p) (hbp : b ≠ p)
    (hea : e ≠ a) (heb : e ≠ b) (hep : e ≠ p)
    (h₁ : M.IsBase ↑({a, u, v} : Finset α)) (h₂ : M.IsBase ↑({b, u, v} : Finset α))
    (h₃ : ¬ M.IsBase ↑({p, u, v} : Finset α)) (h₄ : M.IsBase ↑({a, o, v} : Finset α))
    (h₅ : M.IsBase ↑({p, o, v} : Finset α)) (h₆ : ¬ M.IsBase ↑({b, o, v} : Finset α))
    (h₇ : M.IsBase ↑({b, o, u} : Finset α)) (h₈ : M.IsBase ↑({p, o, u} : Finset α))
    (h₉ : ¬ M.IsBase ↑({a, o, u} : Finset α)) (hc : ¬ M.IsBase ↑({a, b, p} : Finset α))
    (he₁ : M.IsBase ↑({e, b, p} : Finset α)) (he₂ : M.IsBase ↑({e, a, p} : Finset α))
    (he₃ : M.IsBase ↑({e, a, b} : Finset α)) :
    ν {p, o, u} - ν {p, o, v} = (ν {b, o, u} - ν {b, u, v}) - (ν {a, o, v} - ν {a, u, v}) := by
  have hO := circuit_eq_triple hν hau hav hbu hbv hpu hpv hab hap hbp hea heb hep h₁ h₂ h₃ hc
    he₁ he₂
  have hapb : ¬ M.IsBase ↑({a, p, b} : Finset α) := by rwa [triple_swap₂₃ a p]
  have hepb : M.IsBase ↑({e, p, b} : Finset α) := by rwa [triple_swap₂₃ e p]
  have hU := circuit_eq_triple hν hao hav hpo hpv hbo hbv hap hab hbp.symm hea hep heb h₄ h₅ h₆
    hapb hepb he₃
  have hbpa : ¬ M.IsBase ↑({b, p, a} : Finset α) := by
    rwa [triple_swap₁₃ b p a, triple_swap₂₃ a p b]
  have hepa : M.IsBase ↑({e, p, a} : Finset α) := by rwa [triple_swap₂₃ e p]
  have heba : M.IsBase ↑({e, b, a} : Finset α) := by rwa [triple_swap₂₃ e b]
  have hV := circuit_eq_triple hν hbo hbu hpo hpu hao hau hbp hab.symm hap.symm heb hep hea h₇ h₈
    h₉ hbpa hepa heba
  rw [triple_swap₂₃ e p b] at hU
  rw [triple_swap₂₃ e p a, triple_swap₂₃ e b a] at hV
  have eX := eq_sub_of_add_eq hV.symm
  have eY := eq_sub_of_add_eq hU.symm
  have eO := eq_sub_of_add_eq hO.symm
  rw [eX, eY, eO]
  abel

end B0178
