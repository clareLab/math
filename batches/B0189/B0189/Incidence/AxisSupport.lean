module

public import B0189.Incidence.FrameData

@[expose] public section

namespace B0189.Incidence.PlaneConfiguration

variable {ι : Type} {D : ι → ι → Prop} {R : Type} [Ring R]
  {d : IdempotentDimension R} {P : ι → R} {c : PlaneConfiguration D}

def OnAxes (c : PlaneConfiguration D) (s : Finset (Fin 5)) (v : ι) : Prop :=
  ∀ i, i ∉ s → D (c.axis i) v

def OnLine (c : PlaneConfiguration D) (i j k : Fin 5) (u v w : ι) : Prop :=
  c.OnAxes {i, j, k} w ∧
    ∃ n, c.OnAxes {i, j, k} n ∧ D n u ∧ D n v ∧ D n w

variable (h : Representation D d P) (g : Frame (P ∘ c.axis) (P (c.axis 2)))

include h

theorem on_axes {s : Finset (Fin 5)} {v : ι} (hv : c.OnAxes s v) :
    let T := ∑ i ∈ s, P (c.axis i)
    T * P v = P v ∧ P v * T = P v := by
  have he : ∑ i, P (c.axis i) = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using c.total h
  constructor
  · rw [Finset.sum_mul, Finset.sum_subset (Finset.subset_univ s)
      (fun i _ hi => (h.orthogonal _ _ (hv i hi)).left), ← Finset.sum_mul, he, one_mul]
  · rw [Finset.mul_sum, Finset.sum_subset (Finset.subset_univ s)
      (fun i _ hi => (h.orthogonal _ _ (hv i hi)).right), ← Finset.mul_sum, he, mul_one]

theorem on_pair {i j : Fin 5} (hij : i ≠ j) {v : ι} (hv : c.OnAxes {i, j} v) :
    let T := g.x i * g.a i + g.x j * g.a j
    T * P v = P v ∧ P v * T = P v := by
  simpa [g.xa, hij] using on_axes h hv

theorem on_triple {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {v : ι} (hv : c.OnAxes {i, j, k} v) :
    let T := (g.axes hij hik hjk).total
    T * P v = P v ∧ P v * T = P v := by
  simpa [g.total, hij, hik, hjk, add_assoc] using on_axes h hv

theorem on_line {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {u v w : ι} (hl : c.OnLine i j k u v w) :
    (g.axes hij hik hjk).Incident d (P u) (P v) (P w) := by
  obtain ⟨hw, n, hn, ha, hb, hc⟩ := hl
  obtain ⟨hw₁, hw₂⟩ := on_triple h g hij hik hjk hw
  obtain ⟨hn₁, hn₂⟩ := on_triple h g hij hik hjk hn
  obtain ⟨ha₁, ha₂⟩ := h.orthogonal _ _ ha
  obtain ⟨hb₁, hb₂⟩ := h.orthogonal _ _ hb
  obtain ⟨hc₁, hc₂⟩ := h.orthogonal _ _ hc
  exact ⟨hw₁, hw₂, P n, ⟨h.point _ _, hn₁, hn₂⟩, ha₁, hb₁, hc₁, ha₂, hb₂, hc₂⟩

theorem omitted_axis {i : Fin 5} {v : ι} (hv : D (c.axis i) v) :
    g.a i * P v = 0 ∧ P v * g.x i = 0 :=
  Coordinates.omitted (c := c) (i := i) h (g.xa i) (g.ax i) (g.ka i) (g.xk i) hv

end B0189.Incidence.PlaneConfiguration
