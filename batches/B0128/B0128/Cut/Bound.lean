module

public import B0082.Certificate.Unique
public import B0128.Statements.Main
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

universe u

namespace B0128

open B0082 hiding Network
open B0073 hiding Network
open B0082.Network B0073.Network

namespace Network

variable {N : Network} {K : Type*} [Field K] {k n : ℕ}

theorem card_separated_mul (A : Finset N.V) :
    (Finset.univ.filter fun j : N.S × Fin k =>
      (N.src j.1 ∈ A ∧ N.snk j.1 ∉ A) ∨ (N.src j.1 ∉ A ∧ N.snk j.1 ∈ A)).card =
      k * N.separatedSessions A := by
  have h : (Finset.univ.filter fun j : N.S × Fin k =>
      (N.src j.1 ∈ A ∧ N.snk j.1 ∉ A) ∨ (N.src j.1 ∉ A ∧ N.snk j.1 ∈ A)) =
      (Finset.univ.filter fun i : N.S =>
        (N.src i ∈ A ∧ N.snk i ∉ A) ∨ (N.src i ∉ A ∧ N.snk i ∈ A)) ×ˢ Finset.univ := by
    ext j
    simp
  rw [h, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  rfl

theorem card_cutSlots (A : Finset N.V) :
    (Finset.univ.filter fun s : N.Slot n =>
      ((N.ends s.1).1 ∈ A ∧ (N.ends s.1).2 ∉ A) ∨ ((N.ends s.1).1 ∉ A ∧ (N.ends s.1).2 ∈ A)).card =
      n * N.cutCapacity A := by
  have h : (Finset.univ.filter fun s : N.Slot n =>
      ((N.ends s.1).1 ∈ A ∧ (N.ends s.1).2 ∉ A) ∨ ((N.ends s.1).1 ∉ A ∧ (N.ends s.1).2 ∈ A)).card =
      ((Finset.univ.filter fun e : N.E => ((N.ends e).1 ∈ A ∧ (N.ends e).2 ∉ A) ∨
        ((N.ends e).1 ∉ A ∧ (N.ends e).2 ∈ A)).sigma
          fun e => (Finset.univ : Finset (Fin (N.cap e * n)))).card :=
    Finset.card_bij (fun s _ => s)
      (fun s hs => Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (Finset.mem_filter.1 hs).2⟩, Finset.mem_univ _⟩) (fun _ _ _ _ h => h)
      (fun s hs => ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (Finset.mem_filter.1 (Finset.mem_sigma.1 hs).1).2⟩, rfl⟩)
  rw [h, Finset.card_sigma, cutCapacity, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.card_univ, Fintype.card_fin, mul_comm]

namespace LinearCertificate

theorem cut_bound (C : N.LinearCertificate K k n) (A : Finset N.V) :
    k * N.separatedSessions A ≤ n * N.cutCapacity A := by
  classical
  set J : Finset (N.S × Fin k) := Finset.univ.filter fun j =>
    (N.src j.1 ∈ A ∧ N.snk j.1 ∉ A) ∨ (N.src j.1 ∉ A ∧ N.snk j.1 ∈ A) with hJ
  set D : Finset (N.Slot n) := Finset.univ.filter fun s =>
    ((N.ends s.1).1 ∈ A ∧ (N.ends s.1).2 ∉ A) ∨ ((N.ends s.1).1 ∉ A ∧ (N.ends s.1).2 ∈ A)
    with hD
  rw [← card_separated_mul A, ← card_cutSlots A, ← hJ, ← hD]
  let W : Submodule K ((N.Slot n → K) × (N.S × Fin k → K)) :=
    { carrier := {p | C.Accepts p.1 p.2 p.2 ∧ ∀ j ∉ J, p.2 j = 0}
      add_mem' := fun {p q} hp hq =>
        ⟨hp.1.add hq.1, fun j hj => by
          show p.2 j + q.2 j = 0
          rw [hp.2 j hj, hq.2 j hj, add_zero]⟩
      zero_mem' := ⟨C.accepts_zero, fun _ _ => rfl⟩
      smul_mem' := fun r p hp =>
        ⟨hp.1.smul r, fun j hj => by
          show r * p.2 j = 0
          rw [hp.2 j hj, mul_zero]⟩ }
  let π : W →ₗ[K] (J → K) :=
    LinearMap.funLeft K K (fun j : J => j.1) ∘ₗ LinearMap.snd K _ _ ∘ₗ W.subtype
  let χ : W →ₗ[K] (D → K) :=
    LinearMap.funLeft K K (fun s : D => s.1) ∘ₗ LinearMap.fst K _ _ ∘ₗ W.subtype
  have hπ : ∀ p : W, ∀ j : J, π p j = p.1.2 j.1 := fun _ _ => rfl
  have hχ : ∀ p : W, ∀ s : D, χ p s = p.1.1 s.1 := fun _ _ => rfl
  have hsurj : LinearMap.range π = ⊤ := by
    refine LinearMap.range_eq_top.2 fun b => ?_
    let a : N.S × Fin k → K := fun j => if h : j ∈ J then b ⟨j, h⟩ else 0
    obtain ⟨x, hx⟩ := C.complete a
    refine ⟨⟨(x, a), hx, fun j hj => dite_eq_right hj⟩, funext fun j => ?_⟩
    rw [hπ]
    exact dite_eq_left j.2
  have hker : LinearMap.ker χ ≤ LinearMap.ker π := by
    intro p hp
    rw [LinearMap.mem_ker] at hp ⊢
    have hx0 : ∀ s ∈ D, p.1.1 s = 0 := fun s hs => by
      have := congrFun hp ⟨s, hs⟩
      rwa [hχ] at this
    obtain ⟨⟨x, a⟩, hacc, hsupp⟩ := p
    simp only at hx0
    let y : N.Slot n → K := fun s =>
      if (N.ends s.1).1 ∈ A ∧ (N.ends s.1).2 ∈ A then x s else 0
    let a' : N.S × Fin k → K := fun j => if N.src j.1 ∈ A then a j else 0
    let c : N.S × Fin k → K := fun j => if N.snk j.1 ∈ A then a j else 0
    have hacc' : C.Accepts y a' c := by
      intro v
      by_cases hv : v ∈ A
      · have he : N.view v y a' c = N.view v x a a := by
          funext t
          rcases t with ⟨s, hs⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
          · show y s = x s
            simp only [y]
            split_ifs with h
            · rfl
            · have hsD : s ∈ D := by
                refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
                rcases hs with hs | hs <;> rw [hs] at h ⊢ <;> tauto
              exact (hx0 s hsD).symm
          · show a' j = a j
            simp only [a']
            rw [ite_eq_left (by rw [hj]; exact hv)]
          · show c j = a j
            simp only [c]
            rw [ite_eq_left (by rw [hj]; exact hv)]
        rw [he]
        exact hacc v
      · have he : N.view v y a' c = 0 := by
          funext t
          rcases t with ⟨s, hs⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
          · show y s = 0
            simp only [y]
            rw [ite_eq_right]
            rintro ⟨h1, h2⟩
            rcases hs with hs | hs
            · exact hv (hs ▸ h1)
            · exact hv (hs ▸ h2)
          · show a' j = 0
            simp only [a']
            rw [ite_eq_right (by rw [hj]; exact hv)]
          · show c j = 0
            simp only [c]
            rw [ite_eq_right (by rw [hj]; exact hv)]
        rw [he]
        exact zero_mem _
    have hca := C.sound y a' c hacc'
    funext j
    rw [hπ]
    show a j.1 = 0
    have hj := congrFun hca j.1
    simp only [a', c] at hj
    rcases (Finset.mem_filter.1 j.2).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [ite_eq_right h2, ite_eq_left h1] at hj
      exact hj.symm
    · rw [ite_eq_left h2, ite_eq_right h1] at hj
      exact hj
  have e1 := LinearMap.finrank_range_add_finrank_ker π
  have e2 := LinearMap.finrank_range_add_finrank_ker χ
  have e3 : Module.finrank K (LinearMap.ker χ) ≤ Module.finrank K (LinearMap.ker π) :=
    Submodule.finrank_mono hker
  have e4 : Module.finrank K (LinearMap.range χ) ≤ Module.finrank K (D → K) :=
    Submodule.finrank_le _
  rw [hsurj, finrank_top, Module.finrank_fintype_fun_eq_card] at e1
  rw [Module.finrank_fintype_fun_eq_card] at e4
  rw [Fintype.card_coe] at e1 e4
  omega

end LinearCertificate

theorem certificate_cut_bound : ∀ (N : Network) (K : Type u) [Field K] (k n : ℕ),
    N.CertifiesRate K k n → ∀ A : Finset N.V, k * N.separatedSessions A ≤ n * N.cutCapacity A := by
  intro N K _ k n hc A
  obtain ⟨C⟩ := hc
  exact LinearCertificate.cut_bound C A

end Network

end B0128
