module

public import B0145.Fano.Obstruction

@[expose] public section

namespace B0145.Fano

open B0017.Statements B0017.Z4Cube Finset Module

noncomputable section

theorem plane_triple : ∀ x : Label, ∀ u v : V, ortho x u → ortho x v → u ≠ 0 → v ≠ 0 → u ≠ v →
    univ.filter (fun w => ortho x w ∧ w ≠ 0) = {u, v, u + v} := by
  decide +kernel

theorem pair_distinct : ∀ u v : V, u ≠ 0 → v ≠ 0 → u ≠ v → u ≠ u + v ∧ v ≠ u + v := by
  decide

theorem carry_zero_left : ∀ u : V, carry 0 u = 0 := by decide

theorem carry_shift : ∀ x : Label, ∀ u v : V, ortho x u → ortho x v → u ≠ 0 → v ≠ 0 → u ≠ v →
    ortho x (carry u v + carry (basisA x) (basisB x)) ∧
      ((x = 2 ∨ x = 4 ∨ x = 5) → phi x u * phi x v + phi x (basisA x) * phi x (basisB x) =
        phi x (carry u v + carry (basisA x) (basisB x))) := by
  decide +kernel

theorem third_point : ∀ i j : Label, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j ∧ k ∈ line (point i j) ∧
    ∀ x, ortho x (normal (point i j)) → x = i ∨ x = j ∨ x = k := by
  decide +kernel

theorem planeSum_triple {M : Type*} [AddCommMonoid M] {x : Label} {u v : V} (hu : ortho x u)
    (hv : ortho x v) (u0 : u ≠ 0) (v0 : v ≠ 0) (uv : u ≠ v) (f : V → M) :
    planeSum x f = f u + f v + f (u + v) := by
  obtain ⟨a, b⟩ := pair_distinct u v u0 v0 uv
  rw [planeSum, plane_triple x u v hu hv u0 v0 uv, sum_insert, sum_insert, sum_singleton,
    add_assoc]
  · simp only [mem_singleton]
    exact b
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨uv, a⟩

variable {E : Type} [AddCommGroup E]

theorem planeSum_bump (k : Label) {w : V} (hw : ortho k w) (w0 : w ≠ 0) (t : Digits E)
    (x : Label) : planeSum x (bump k w t x) = if x = k then t else 0 := by
  classical
  rw [planeSum]
  by_cases xk : x = k
  · subst xk
    have e : ∀ u, bump x w t x u = if w = u then t else 0 := fun u => by
      rw [bump]
      by_cases h : u = w
      · rw [ite_eq_left ⟨rfl, h⟩, ite_eq_left h.symm]
      · rw [ite_eq_right (fun h' => h h'.2), ite_eq_right (fun h' => h h'.symm)]
    simp only [e]
    rw [sum_ite_eq, ite_eq_left (mem_filter.mpr ⟨mem_univ _, hw, w0⟩)]
    simp
  · rw [ite_eq_right xk]
    apply sum_eq_zero
    intro u _
    rw [bump, ite_eq_right (fun h => xk h.1)]

variable (exp : ∀ t : E, t + t = 0) {H : Label → AddSubgroup (Ambient E)} (dc : DigitCondition H)

include exp in
theorem regroup (a b c d e f D T : Digits E) :
    a + b + c + d + e + f + D = a + b + c + (d + e + f) + T + (D + T) := by
  rw [show a + b + c + (d + e + f) + T + (D + T) = a + b + c + d + e + f + D + (T + T) by abel,
    digits_two exp, add_zero]

include exp in
theorem cancel_pairs (a b : Digits E) : a + a + b + b = 0 := by
  rw [digits_two exp, zero_add, digits_two exp]

include dc in
theorem cocycle_mem {k : Label} {w : V} (hw : ortho k w) (w0 : w ≠ 0) {t : Digits E}
    (β : V → Digits E) (β0 : β 0 = 0)
    (sol : ∀ x, planeSum x β + (if x = k then t else 0) + target x ∈ U exp H x) :
    ∀ x u v, ortho x u → ortho x v → cocycle β k w t x u v ∈ U exp H x := by
  intro x u v hu hv
  have b0 : bump k w t x 0 = 0 := by rw [bump, ite_eq_right (fun h => w0 h.2.symm)]
  by_cases u0 : u = 0
  · subst u0
    simp only [cocycle, zero_add, β0, b0, carry_zero_left, phi_zero, zero_mul, digitVec_zero,
      add_zero]
    rw [cancel_pairs exp]
    exact (U exp H x).zero_mem
  by_cases v0 : v = 0
  · subst v0
    simp only [cocycle, add_zero, β0, b0, carry_zero, phi_zero, mul_zero, digitVec_zero]
    rw [cancel_pairs exp]
    exact (U exp H x).zero_mem
  by_cases uv : u = v
  · subst uv
    simp only [cocycle, twice, β0, b0, add_zero, carry_self, mul_self_bit]
    rw [cancel_pairs exp, zero_add]
    exact plane_mem exp dc hu
  have e1 := planeSum_triple hu hv u0 v0 uv β
  have e2 := planeSum_triple hu hv u0 v0 uv (bump k w t x)
  rw [planeSum_bump k hw w0 t x] at e2
  have key : cocycle β k w t x u v = (planeSum x β + (if x = k then t else 0) + target x) +
      (digitVec (carry u v) (phi x u * phi x v) + target x) := by
    rw [cocycle, e1, e2]
    exact regroup exp _ _ _ _ _ _ _ _
  rw [key]
  refine (U exp H x).add_mem (sol x) ?_
  obtain ⟨o, c⟩ := carry_shift x u v hu hv u0 v0 uv
  rw [target, ← digitVec_add]
  exact min_mem exp dc o fun hx => c ((mem_line_six x).mp hx)

abbrev zmodModule (exp : ∀ t : E, t + t = 0) : Module (ZMod 2) (Digits E) :=
  AddCommGroup.zmodModule fun κ => by rw [two_nsmul]; exact digits_two exp κ

structure Obstruction (exp : ∀ t : E, t + t = 0) (H : Label → AddSubgroup (Ambient E))
    (i j k : Label) where
  l : Label → (Digits E →+ Fin 2)
  vanish : ∀ x, ∀ m ∈ U exp H x, l x m = 0
  lines : ∀ a m, ∑ x ∈ line a, l x m = 0
  std : ∀ x u c, l x (digitVec u c) = dot (normal x) u
  μ : Digits E →+ Fin 2
  ν : Digits E →+ Fin 2
  sum : ∀ κ, μ κ + ν κ = l k κ
  μi : ∀ m ∈ U exp H i, μ m = 0
  μk : ∀ m ∈ U exp H k, μ m = 0
  νj : ∀ m ∈ U exp H j, ν m = 0
  νk : ∀ m ∈ U exp H k, ν m = 0

include dc in
theorem representable_or_obstruction [Finite E] {i j : Label} (ij : i ≠ j)
    (hnp : normal (point i j) ∉ projImage (H i ⊓ H j)) :
    IsRepresentable 2 (logIndex 2 H) ∨ ∃ k, k ≠ i ∧ k ≠ j ∧ k ∈ line (point i j) ∧
      Nonempty (Obstruction exp H i j k) := by
  classical
  let _ := zmodModule exp
  obtain ⟨k, ki, kj, hk, hw⟩ := third_point i j ij
  have ok : ortho k (normal (point i j)) := (mem_line_iff).mp hk
  have w0 : normal (point i j) ≠ 0 := normal_ne _
  let Uz : Label → Submodule (ZMod 2) (Digits E) := fun x =>
    AddSubgroup.toZModSubmodule 2 (U exp H x)
  let T := (Uz i ⊔ Uz k) ⊓ (Uz j ⊔ Uz k)
  rcases solvable_or_dual Uz T k target with ⟨β, t, ht, sol⟩ | ⟨l, vanish, vanishT, lines, total⟩
  · left
    let β' : V → Digits E := fun u => if u = 0 then 0 else β u
    have β0 : β' 0 = 0 := ite_eq_left rfl
    have same : ∀ x, planeSum x β' = planeSum x β := fun x =>
      Finset.sum_congr rfl fun u hu => ite_eq_right (mem_filter.mp hu).2.2
    have sol' : ∀ x, planeSum x β' + (if x = k then t else 0) + target x ∈ U exp H x :=
      fun x => by rw [same]; exact sol x
    obtain ⟨hti, htj⟩ := Submodule.mem_inf.mp ht
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hti
    obtain ⟨a', ha', b', hb', hab'⟩ := Submodule.mem_sup.mp htj
    exact representable_of_cocycle exp dc w0 hw (Ne.symm ki) (Ne.symm kj) hnp β' β0
      (cocycle_mem exp dc ok w0 β' β0 sol') ⟨a, ha, b, hb, hab⟩ ⟨a', ha', b', hb', hab'⟩
  · right
    refine ⟨k, ki, kj, hk, ?_⟩
    let l' : Label → (Digits E →+ Fin 2) := fun x => (l x).toAddMonoidHom
    have vanish' : ∀ x, ∀ m ∈ U exp H x, l' x m = 0 := fun x m hm => vanish x m hm
    have lines' : ∀ a m, ∑ x ∈ line a, l' x m = 0 := fun a m => lines a m
    have std := standard_of_obstruction exp dc l' vanish' lines' total
    have mem : l k ∈ T.dualAnnihilator := (Submodule.mem_dualAnnihilator _).mpr vanishT
    rw [Subspace.dualAnnihilator_inf_eq] at mem
    obtain ⟨μ, hμ, ν, hν, hsum⟩ := Submodule.mem_sup.mp mem
    have hμ' := (Submodule.mem_dualAnnihilator _).mp hμ
    have hν' := (Submodule.mem_dualAnnihilator _).mp hν
    exact ⟨{
      l := l'
      vanish := vanish'
      lines := lines'
      std := std
      μ := μ.toAddMonoidHom
      ν := ν.toAddMonoidHom
      sum := fun κ => by
        change μ κ + ν κ = l k κ
        rw [← hsum]
        rfl
      μi := fun m hm => hμ' m (Submodule.mem_sup_left hm)
      μk := fun m hm => hμ' m (Submodule.mem_sup_right hm)
      νj := fun m hm => hν' m (Submodule.mem_sup_left hm)
      νk := fun m hm => hν' m (Submodule.mem_sup_right hm) }⟩

include exp dc in
theorem outside_representable [Finite E] {i j : Label} (ij : i ≠ j)
    (hnp : normal (point i j) ∉ projImage (H i ⊓ H j)) (out : point i j ≠ 6) :
    IsRepresentable 2 (logIndex 2 H) := by
  rcases representable_or_obstruction exp dc ij hnp with rep | ⟨k, ki, kj, hk, ⟨ob⟩⟩
  · exact rep
  · exact (not_obstructed exp dc (Ne.symm ki) (Ne.symm kj) ij hk out ob.l ob.std ob.μ ob.ν ob.sum
      ob.μi ob.μk ob.νj ob.νk).elim

end

end B0145.Fano
