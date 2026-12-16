module
public import P.SmallPlaneModels.SectionLatticeNorms.NatDegreeMonomialLeAsSumRange
public import P.SmallPlaneModels.ChartEquations.Arithmetic

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open NumberField AbcStatement Polynomial
open scoped Polynomial.Bivariate

variable {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}
  {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)]

def subringInProof_132 (x y : ∀ o, K o) (o : Ω) : (subringInProof_31 F H)[X][Y] →+* K o :=
  (aevalAeval (x o) (y o) : (F o)[X][Y] →ₐ[F o] K o).toRingHom.comp
    (mapRingHom (mapRingHom (subringInProof_31.valueImpl o)))

theorem subringEqAevalAeval (x y : ∀ o, K o) (o : Ω) (P : (subringInProof_31 F H)[X][Y]) :
    subringInProof_132 x y o P = aevalAeval (x o) (y o) (P.map (mapRingHom (subringInProof_31.valueImpl o))) := rfl

variable (F H) in
def subringInProof_64 (x y : ∀ o, K o) : Subring (∀ o, K o) where
  carrier := {w | ∃ P Q : (subringInProof_31 F H)[X][Y], ∀ o,
    subringInProof_132 x y o Q ≠ 0 ∧ w o * subringInProof_132 x y o Q = subringInProof_132 x y o P}
  zero_mem' := ⟨0, 1, fun o => by simp⟩
  one_mem' := ⟨1, 1, fun o => by simp⟩
  neg_mem' := fun ⟨P, Q, h⟩ => ⟨-P, Q, fun o => ⟨(h o).1, by simp [(h o).2]⟩⟩
  mul_mem' := fun ⟨P, Q, h⟩ ⟨P', Q', h'⟩ => ⟨P * P', Q * Q', fun o =>
    ⟨by rw [map_mul]; exact mul_ne_zero (h o).1 (h' o).1, by
      rw [map_mul, map_mul, ← (h o).2, ← (h' o).2, Pi.mul_apply]; ring⟩⟩
  add_mem' := fun ⟨P, Q, h⟩ ⟨P', Q', h'⟩ => ⟨P * Q' + P' * Q, Q * Q', fun o =>
    ⟨by rw [map_mul]; exact mul_ne_zero (h o).1 (h' o).1, by
      rw [map_add, map_mul, map_mul, map_mul, ← (h o).2, ← (h' o).2, Pi.add_apply]; ring⟩⟩

namespace subringInProof_64

variable {x y : ∀ o, K o}

theorem ringHomIffBind {w : ∀ o, K o} : w ∈ subringInProof_64 F H x y ↔ ∃ P Q : (subringInProof_31 F H)[X][Y], ∀ o,
    subringInProof_132 x y o Q ≠ 0 ∧ w o * subringInProof_132 x y o Q = subringInProof_132 x y o P := Iff.rfl

@[simp] theorem subringEqAlgebraMap_3 (o : Ω) (c : subringInProof_31 F H) :
    subringInProof_132 x y o (C (C c)) = algebraMap (F o) (K o) (c.1 o) := by
  simp [subringEqAevalAeval]

@[simp] theorem subringInProof_250 (o : Ω) : subringInProof_132 (F := F) (H := H) x y o (C X) = x o := by
  simp [subringEqAevalAeval]

@[simp] theorem subringInProof_312 (o : Ω) : subringInProof_132 (F := F) (H := H) x y o X = y o := by
  simp [subringEqAevalAeval]

private def indicatorInProof (p : Ω → Prop) [DecidablePred p] : subringInProof_31 F H :=
  ⟨fun o => if p o then 1 else 0, subringInProof_31.yMemSubring (fun _ : Unit => 1) fun o => by
    by_cases h : p o <;> simp [h]⟩

private theorem subringIndicator (p : Ω → Prop) [DecidablePred p] (o : Ω) :
    subringInProof_132 x y o (C (C (indicatorInProof (F := F) (H := H) p))) = if p o then 1 else 0 := by
  by_cases h : p o <;> simp [indicatorInProof, h]

private theorem sMembership_50 {R A : Type*} [Ring R] [CommRing A] (S : Subring R) (f : A[X] →+* R)
    (hC : ∀ a, f (C a) ∈ S) (hX : f X ∈ S) (p : A[X]) : f p ∈ S := by
  induction p using Polynomial.induction_on with
  | C a => exact hC a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a h => rw [pow_succ, ← mul_assoc, map_mul]; exact mul_mem h hX

theorem evalBoundInProof_2 (P : (subringInProof_31 F H)[X][Y]) : (fun o => subringInProof_132 x y o P) ∈ subringInProof_64 F H x y :=
  ⟨P, 1, fun o => by simp⟩

theorem algebraMapMembership (c : subringInProof_31 F H) :
    (fun o => algebraMap (F o) (K o) (c.1 o)) ∈ subringInProof_64 F H x y := by
  simpa using evalBoundInProof_2 (x := x) (y := y) (C (C c))

private theorem subringMembership_100 (p : Ω → Prop) [DecidablePred p] :
    (fun o => if p o then (1 : K o) else 0) ∈ subringInProof_64 F H x y := by
  convert evalBoundInProof_2 (x := x) (y := y) (C (C (indicatorInProof (F := F) (H := H) p))) using 1
  exact funext fun o => (subringIndicator p o).symm

theorem cardEqPow (c : subringInProof_31 F H) {w : ∀ o, K o} (hw : w ∈ subringInProof_64 F H x y) :
    (fun o => c.1 o • w o) ∈ subringInProof_64 F H x y := by
  convert mul_mem (algebraMapMembership c) hw using 1
  exact funext fun o => Algebra.smul_def _ _

theorem xMemSubring : x ∈ subringInProof_64 F H x y := by
  simpa using evalBoundInProof_2 (F := F) (H := H) (x := x) (y := y) (C X)

theorem yMemSubring_3 : y ∈ subringInProof_64 F H x y := by
  simpa using evalBoundInProof_2 (F := F) (H := H) (x := x) (y := y) X

theorem detDistinct {w : ∀ o, K o} (hw : w ∈ subringInProof_64 F H x y) :
    (fun o => (w o)⁻¹) ∈ subringInProof_64 F H x y := by
  classical
  obtain ⟨P, Q, h⟩ := hw
  set e := C (C (indicatorInProof (F := F) (H := H) fun o => w o = 0))
  refine ⟨(1 - e) * Q, P + e, fun o => ?_⟩
  have he : subringInProof_132 x y o e = if w o = 0 then 1 else 0 := subringIndicator _ o
  have hP := (h o).2
  by_cases hwo : w o = 0
  · have hXDistinct : subringInProof_132 x y o P = 0 := by rw [← hP, hwo, zero_mul]
    simp [he, hwo, hXDistinct]
  · have hXDistinct : subringInProof_132 x y o P ≠ 0 := hP ▸ mul_ne_zero hwo (h o).1
    simp only [map_add, map_mul, map_sub, map_one, he, hwo, ↓reduceIte, sub_zero, add_zero, one_mul]
    exact ⟨hXDistinct, by rw [← hP, ← mul_assoc, inv_mul_cancel₀ hwo, one_mul]⟩

theorem presheafMemLocalRing {w w' : ∀ o, K o} (hw : w ∈ subringInProof_64 F H x y) (hw' : w' ∈ subringInProof_64 F H x y) :
    (fun o => w o / w' o) ∈ subringInProof_64 F H x y := by
  convert mul_mem hw (detDistinct hw') using 1
  exact funext fun o => div_eq_mul_inv _ _

theorem subringMembership_22 {u v : ∀ o, K o} (hu : u ∈ subringInProof_64 F H x y) (hvImpl : v ∈ subringInProof_64 F H x y)
    (P : (subringInProof_31 F H)[X][Y]) : (fun o => subringInProof_132 u v o P) ∈ subringInProof_64 F H x y := by
  let f : (subringInProof_31 F H)[X][Y] →+* ∀ o, K o := RingHom.pi fun o => subringInProof_132 u v o
  refine sMembership_50 _ f (fun p => sMembership_50 _ (f.comp C) (fun c => ?_) ?_ p) ?_ P
  · show (fun o => subringInProof_132 u v o (C (C c))) ∈ _
    simpa using algebraMapMembership (x := x) (y := y) c
  · show (fun o => subringInProof_132 u v o (C X)) ∈ _
    simpa using hu
  · show (fun o => subringInProof_132 u v o X) ∈ _
    simpa using hvImpl

theorem subringBound_4 {u v : ∀ o, K o} (hu : u ∈ subringInProof_64 F H x y) (hvImpl : v ∈ subringInProof_64 F H x y) :
    subringInProof_64 F H u v ≤ subringInProof_64 F H x y := by
  rintro w ⟨P, Q, h⟩
  have hw : w = fun o => subringInProof_132 u v o P / subringInProof_132 u v o Q :=
    funext fun o => eq_div_of_mul_eq (h o).1 (h o).2
  rw [hw]
  exact presheafMemLocalRing (subringMembership_22 hu hvImpl P) (subringMembership_22 hu hvImpl Q)

theorem algebraMapEqX {α : Type*} [Finite α] (w : α → ∀ o, K o) (hw : ∀ a, w a ∈ subringInProof_64 F H x y)
    (c : Ω → α) : (fun o => w (c o) o) ∈ subringInProof_64 F H x y := by
  classical
  obtain ⟨_⟩ := nonempty_fintype α
  have h : (fun o => w (c o) o) = ∑ a, (fun o => if c o = a then (1 : K o) else 0) * w a := by
    funext o
    simp [Finset.sum_apply, ite_mul]
  rw [h]
  exact sum_mem fun a _ => mul_mem (subringMembership_100 fun o => c o = a) (hw a)

theorem mvPolynomialEqAlgebraMap {α : Type*} [Finite α] (w : α → ∀ o, K o)
    (hw : ∀ a, w a ∈ subringInProof_64 F H x y) :
    ∃ (P : α → (subringInProof_31 F H)[X][Y]) (Q : (subringInProof_31 F H)[X][Y]), ∀ o,
      subringInProof_132 x y o Q ≠ 0 ∧ ∀ a, w a o * subringInProof_132 x y o Q = subringInProof_132 x y o (P a) := by
  classical
  obtain ⟨_⟩ := nonempty_fintype α
  choose P Q h using fun a => ringHomIffBind.mp (hw a)
  refine ⟨fun a => P a * ∏ b ∈ Finset.univ.erase a, Q b, ∏ b, Q b, fun o =>
    ⟨by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun b _ => (h b o).1, fun a => ?_⟩⟩
  rw [map_mul, map_prod, map_prod, ← (h a o).2,
    ← Finset.mul_prod_erase Finset.univ (fun b => subringInProof_132 x y o (Q b)) (Finset.mem_univ a), mul_assoc]

end subringInProof_64

end Arithmetic.CurveReduction
