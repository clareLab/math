module

public import B0119.Twisted.Filtration

@[expose] public section

namespace B0119

open Finset Function B0058 B0063

attribute [local instance] neZero_of_prime

def IsTwistedCube (p b : ℕ) {ι : Type*} [Fintype ι]
    (c : (ι → Fin 2) → ZMod p × ZMod p × ZMod p) : Prop :=
  ∃ q, IsHostKraCube (twistFiltration p b) q ∧ ∀ v, c v = twistMap p (q v)

theorem isDiscreteCubeMorphism_insertNth {n : ℕ} (i : Fin (n + 1)) :
    IsDiscreteCubeMorphism (fun w : Fin n → Fin 2 => Fin.insertNth i (0 : Fin 2) w) := by
  refine IsDiscreteCubeMorphism.of_forall fun x => ?_
  by_cases hx : x = i
  · exact Or.inl ⟨0, fun w => by simp [hx]⟩
  · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hx
    exact Or.inr ⟨j, fun y => y, fun w => by simp [← hj]⟩

theorem insertNth_ne_one {n : ℕ} (i : Fin (n + 1)) (w : Fin n → Fin 2) :
    (Fin.insertNth i 0 w : Fin (n + 1) → Fin 2) ≠ 1 := by
  intro h
  have := congrFun h i
  simp at this

variable {p b : ℕ}

theorem mem_twistedCubes_iff {n : ℕ} {c : (Fin n → Fin 2) → ZMod p × ZMod p × ZMod p} :
    c ∈ (twistedCubes p b).cube n ↔ IsTwistedCube p b c := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, mem_filtered_iff.1 hq, fun v => rfl⟩
  · rintro ⟨q, hq, hc⟩
    exact ⟨q, mem_filtered_iff.2 hq, funext hc⟩

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem IsTwistedCube.comp (hb : 1 ≤ b) {c : (ι → Fin 2) → ZMod p × ZMod p × ZMod p}
    (hc : IsTwistedCube p b c) {φ : (κ → Fin 2) → ι → Fin 2} (hφ : IsDiscreteCubeMorphism φ) :
    IsTwistedCube p b (fun v => c (φ v)) := by
  obtain ⟨q, hq, hcq⟩ := hc
  exact ⟨fun v => q (φ v), hq.comp (isFiltration_twistFiltration hb).antitone hφ,
    fun v => hcq (φ v)⟩

theorem isTwistedCube_iff_equivFin (hb : 1 ≤ b) {c : (ι → Fin 2) → ZMod p × ZMod p × ZMod p} :
    IsTwistedCube p b c ↔ IsTwistedCube p b (fun v => c (v ∘ Fintype.equivFin ι)) := by
  constructor
  · intro hc
    exact hc.comp hb (IsDiscreteCubeMorphism.reindex _)
  · intro hc
    have h : IsTwistedCube p b
        (fun v : ι → Fin 2 => c ((v ∘ (Fintype.equivFin ι).symm) ∘ Fintype.equivFin ι)) :=
      hc.comp hb (IsDiscreteCubeMorphism.reindex (Fintype.equivFin ι).symm)
    have e : (fun v : ι → Fin 2 => c ((v ∘ (Fintype.equivFin ι).symm) ∘ Fintype.equivFin ι)) =
        c := by
      funext v
      congr 1
      funext i
      simp
    rwa [e] at h

variable [hp : Fact p.Prime]

theorem isTwistedCube_of_card_le_one (hb : 1 ≤ b) (h : Fintype.card ι ≤ 1)
    (c : (ι → Fin 2) → ZMod p × ZMod p × ZMod p) : IsTwistedCube p b c :=
  ⟨fun v => ((c v).1, liftDigit p (c v).2.1, (c v).2.2),
    IsHostKraCube.of_card_le_one (isFiltration_twistFiltration hb) h _,
    fun _ => (twistMap_liftDigit _ _ _).symm⟩

theorem isTwistedCube_zero_reduction {y : (ι → Fin 2) → ZMod (p ^ 2)}
    (hy : IsHostKraCube (zmodSquareFiltration p) y) :
    IsTwistedCube p b (fun v => ((0 : ZMod p), reduction p (y v), (0 : ZMod p))) := by
  refine ⟨fun v => (0, y v, 0), isHostKraCube_twistFiltration_iff.2
    ⟨IsDegreeLT.zero _, hy, IsDegreeLT.zero _⟩, fun v => ?_⟩
  simp only [twistMap_apply, zero_mul, sub_zero]

theorem IsTwistedCube.isDegreeLT_fst {c : (ι → Fin 2) → ZMod p × ZMod p × ZMod p}
    (hc : IsTwistedCube p b c) : IsDegreeLT ι (b + 1) (fun v => (c v).1) := by
  obtain ⟨q, hq, hcq⟩ := hc
  have h := (isHostKraCube_twistFiltration_iff.1 hq).1
  convert h using 1
  funext v
  simp only [hcq v, twistMap_apply]

theorem IsTwistedCube.isDegreeLT_snd {c : (ι → Fin 2) → ZMod p × ZMod p × ZMod p}
    (hc : IsTwistedCube p b c) : IsDegreeLT ι 3 (fun v => (c v).2.1) := by
  obtain ⟨q, hq, hcq⟩ := hc
  have h := isDegreeLT_reduction (isHostKraCube_twistFiltration_iff.1 hq).2.1
  convert h using 1
  funext v
  simp only [hcq v, twistMap_apply]

theorem IsTwistedCube.isDegreeLT_correction {c : (ι → Fin 2) → ZMod p × ZMod p × ZMod p}
    (hc : IsTwistedCube p b c) {y : (ι → Fin 2) → ZMod (p ^ 2)}
    (hy : IsHostKraCube (zmodSquareFiltration p) y) (h : ∀ v, reduction p (y v) = (c v).2.1) :
    IsDegreeLT ι (p + 1 + b + 1) (fun v => (c v).2.2 + (c v).1 * secondDigit p (y v)) := by
  obtain ⟨q, hq, hcq⟩ := hc
  have h' : ∀ v, reduction p (y v) = reduction p (q v).2.1 := by
    intro v
    simp only [h v, hcq v, twistMap_apply]
  have hd := isDegreeLT_twist_correction hq hy h'
  convert hd using 1
  funext v
  simp only [hcq v, twistMap_apply]

theorem exists_twisted_completion (hb : 1 ≤ b) {n : ℕ}
    (c : (Fin (n + 1) → Fin 2) → ZMod p × ZMod p × ZMod p)
    (hc : ∀ i : Fin (n + 1), IsTwistedCube p b (fun w => c (Fin.insertNth i 0 w))) :
    ∃ c', IsTwistedCube p b c' ∧ ∀ v, v ≠ 1 → c' v = c v := by
  classical
  obtain ⟨x, hx, hxc⟩ := exists_filtered_completion (isFiltration_degreeFiltration hb)
    (fun v => (c v).1) fun i => isHostKraCube_degreeFiltration_iff.2 (hc i).isDegreeLT_fst
  obtain ⟨u, hu, huc⟩ := exists_filtered_completion
    (isFiltration_degreeFiltration (A := ZMod p) (t := 2) (by omega))
    (fun v => (c v).2.1) fun i => isHostKraCube_degreeFiltration_iff.2 (hc i).isDegreeLT_snd
  obtain ⟨y, hy, hyu⟩ := exists_lift_of_isDegreeLT (isHostKraCube_degreeFiltration_iff.1 hu)
  have hx' := isHostKraCube_degreeFiltration_iff.1 hx
  obtain ⟨z, hz, hzc⟩ := exists_filtered_completion
    (isFiltration_degreeFiltration (A := ZMod p) (t := p + 1 + b) (by omega))
    (fun v => (c v).2.2 + x v * secondDigit p (y v)) fun i => by
      rw [isHostKraCube_degreeFiltration_iff]
      have hyi := hy.comp (isFiltration_zmodSquareFiltration).antitone
        (isDiscreteCubeMorphism_insertNth i)
      have hd := (hc i).isDegreeLT_correction hyi fun w => by
        simp only [hyu, huc _ (insertNth_ne_one i w)]
      convert hd using 1
      funext w
      simp only [hxc _ (insertNth_ne_one i w)]
  refine ⟨fun v => twistMap p (x v, y v, z v), ⟨fun v => (x v, y v, z v),
    isHostKraCube_twistFiltration_iff.2 ⟨hx', hy, isHostKraCube_degreeFiltration_iff.1 hz⟩,
    fun v => rfl⟩, fun v hv => ?_⟩
  simp only [twistMap_apply, hxc v hv, hyu, huc v hv, hzc v hv, add_sub_cancel_right,
    Prod.mk.eta]

def twistedNilspace (p b : ℕ) [Fact p.Prime] (hb : 1 ≤ b) :
    Nilspace (ZMod p × ZMod p × ZMod p) where
  toCubeStructure := twistedCubes p b
  comp_mem φ hφ c hc := mem_twistedCubes_iff.2 ((mem_twistedCubes_iff.1 hc).comp hb hφ)
  ergodic c := mem_twistedCubes_iff.2 (isTwistedCube_of_card_le_one hb (by simp) c)
  corner_completion n c hc := by
    obtain ⟨c', hc', h⟩ := exists_twisted_completion hb c fun i => mem_twistedCubes_iff.1 (hc i)
    exact ⟨c', mem_twistedCubes_iff.2 hc', h⟩

end B0119
