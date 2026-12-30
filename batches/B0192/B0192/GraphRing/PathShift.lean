module

public import B0192.GraphRing.ReducedPath

@[expose] public section

noncomputable section

namespace B0192.InvolutiveGraph

open Finsupp RingHNNExtension

universe u

variable {Γ : InvolutiveGraph.{u}} {E : Γ.A → Type u} {D : Γ.V → Type u}
  [∀ a, Ring (E a)] [∀ x, Ring (D x)] {f : ∀ a, E a →+* D (Γ.src a)}
  (l : ∀ a, LeftBasis (f a)) (o : Γ.V) {a b : Γ.A}

abbrev PathSpace (x : Γ.V) := Γ.ReducedPath (fun j => (l j).B) o x →₀ D x

def pathShift (hab : Γ.rev a = b) (e : E a ≃+* E b) :
    PathSpace l o (Γ.src a) ≃+ PathSpace l o (Γ.src b) :=
  (coordEquiv (l a) _).trans ((Finsupp.domCongr (crossing (fun j => (l j).B) o hab)).trans
    ((Finsupp.mapRange.addEquiv e.toAddEquiv).trans (coordEquiv (l b) _).symm))

theorem pathShift_apply (hab : Γ.rev a = b) (e : E a ≃+* E b)
    (x : PathSpace l o (Γ.src a)) (p : Γ.Coordinate (fun j => (l j).B) o a) :
    let q := crossing _ o hab p
    (l b).repr (pathShift l o hab e x q.1) q.2 = e ((l a).repr (x p.1) p.2) := by
  intro q
  have he : coordEquiv (l b) _ (pathShift l o hab e x) =
      Finsupp.mapRange.addEquiv e.toAddEquiv
        (Finsupp.domCongr (crossing (fun j => (l j).B) o hab) (coordEquiv (l a) _ x)) := by
    simp [pathShift]
  have hh := congrArg (fun y => y q) he
  have hc {j : Γ.A} {W : Type u} (x : W →₀ D (Γ.src j)) (p : W × Option (l j).B) :
      coordEquiv (l j) W x p = (l j).repr (x p.1) p.2 := by
    rcases p with ⟨p, k⟩
    simp [coordEquiv]
  simpa [q, Finsupp.domCongr, equivMapDomain_apply, hc] using hh

theorem pathShift_symm (hab : Γ.rev a = b) (hba : Γ.rev b = a) (e : E a ≃+* E b) :
    (pathShift l o hab e).symm = pathShift l o hba e.symm := by
  apply AddEquiv.ext
  intro x
  apply (pathShift l o hab e).injective
  rw [AddEquiv.apply_symm_apply]
  ext w
  apply (l b).repr.injective
  ext k
  let p : Γ.Coordinate (fun j => (l j).B) o b := (w, k)
  let q := crossing _ o hba p
  have h := pathShift_apply l o hab e (pathShift l o hba e.symm x) q
  have he : crossing _ o hab q = p := by
    unfold q
    rw [← crossing_symm hab hba, Equiv.apply_symm_apply]
  have hh := pathShift_apply l o hba e.symm x p
  dsimp only at h hh
  rw [he, show (l a).repr (pathShift l o hba e.symm x q.1) q.2 = _ from hh,
    RingEquiv.apply_symm_apply] at h
  exact h.symm

theorem pathShift_smul (hab : Γ.rev a = b) (e : E a ≃+* E b) (c : E a)
    (x : PathSpace l o (Γ.src a)) :
    pathShift l o hab e (mapRange (f a c * ·) (mul_zero _) x) =
      mapRange (f b (e c) * ·) (mul_zero _) (pathShift l o hab e x) := by
  obtain ⟨u, rfl⟩ := (coordEquiv (l a) _).symm.surjective x
  rw [← coordEquiv_symm_smul]
  simp only [pathShift, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  rw [← coordEquiv_symm_smul]
  congr 1
  ext q
  simp [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, map_mul]

theorem pathShift_maximal (hab : Γ.rev a = b) (e : E a ≃+* E b)
    (x : PathSpace l o (Γ.src a)) (p : Γ.ReducedPath (fun j => (l j).B) o (Γ.src a))
    (h : ∀ q : Γ.ReducedPath (fun j => (l j).B) o (Γ.src b),
      p.val.length < q.val.length → pathShift l o hab e x q = 0) :
    (∃ c, x p = f a c) ∧
      ((∀ t m, p.val ≠ ⟨b, t⟩ :: m) → x p = 0) := by
  have hx (k : Option (l a).B) (hk : k = none → ∀ t m, p.val ≠ ⟨b, t⟩ :: m) :
      (l a).repr (x p) k = 0 := by
    have hh := pathShift_apply l o hab e x (p, k)
    dsimp only at hh
    rw [h _ (crossing_length hab (p, k) hk), map_zero] at hh
    apply e.injective
    rw [map_zero]
    exact hh.symm
  refine ⟨⟨(l a).repr (x p) none, ?_⟩, fun hn => ?_⟩
  · apply (l a).repr.injective
    rw [← mul_one (f a _), (l a).repr_mul, (l a).repr_one, smul_single, smul_eq_mul, mul_one]
    ext (_ | k)
    · simp
    · simpa using hx (some k) (by simp)
  · apply (l a).repr.injective
    rw [map_zero]
    exact Finsupp.ext fun k => hx k (fun _ => hn)

end B0192.InvolutiveGraph

end
