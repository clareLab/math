module

public import B0193.Algebra.LatticeCriterion
public import B0193.Algebra.UniformPlane

public section

namespace B0193

theorem lattice_specialization : Statements.LatticeSpecialization := by
  intro p d hp M _ _ _ _ _ _ _ _ _ ρ hc he S hs hdim
  let V := Fin (d + 2) → PadicInt p
  let s : Fin d → Fin (d + 2) := fun i => i.succ.succ
  constructor
  · intro hx
    obtain ⟨a, z, hr, hd, hw, hl, hf, ⟨n₀, hn⟩, hU⟩ :=
      (uniform_plane p d M s 1 S hs hdim).mp hx
    let c : Fin (d + 2) → V := Fin.cons 0
      (Fin.cons (fun j => (z j : PadicInt p)) (fun i j => (a i j : PadicInt p)))
    obtain ⟨b, hb⟩ := integral_basis p (d + 2) c
    let r := fun i => generatorProduct p (s i) (a i)
    let t := generatorProduct p (1 : Fin (d + 2)) z
    let v := fun i j => (b i j : Padic p)
    have hu : (fun i => v (s i)) = fun i => exponentVector p (s i) (a i) := by
      funext i
      unfold v
      rw [hb]
      exact (integral_action p (d + 2) M ρ he (s i) (a i)).1
    have ht : v 1 = exponentVector p (1 : Fin (d + 2)) z := by
      unfold v
      rw [hb]
      exact (integral_action p (d + 2) M ρ he 1 z).1
    have ha (i : Fin d) (x : M) : ρ (.ofAdd (b (s i))) x = r i • x := by
      rw [hb]
      exact (integral_action p (d + 2) M ρ he (s i) (a i)).2 x
    have hz (x : M) : ρ (.ofAdd (b 1)) x = t • x := by
      rw [hb]
      exact (integral_action p (d + 2) M ρ he 1 z).2 x
    refine ⟨b, r, t, ?_, ha, hz, n₀, fun n hne => ?_⟩
    · rw [← hu] at hr hd
      rw [← hu, ← ht] at hw hl
      unfold Statements.PlaneBasis
      exact ⟨fun i => ⟨c i, hb i⟩, hr, hd, hw, hl, hf, hU⟩
    · rw [(cyclotomic_relations p d M ρ hc he (fun i => b (s i)) (b 1) r t ha hz n).2]
      exact hn n hne
  · rintro ⟨b, r, t, _, _, _, n, hn⟩
    exact (lattice_criterion p d M ρ hc he).1.mpr
      ⟨fun i => b i.succ.succ, b 1, n, hn n le_rfl⟩

end B0193
