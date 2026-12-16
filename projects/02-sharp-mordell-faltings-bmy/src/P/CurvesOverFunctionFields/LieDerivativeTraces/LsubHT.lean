import P.CurvesOverFunctionFields.LieDerivativeTraces.ArithmeticCondition

noncomputable section

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open Module
open scoped Classical

namespace LsubCompAddTheory

variable {k X Y W : Type} [Field k] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup W] [Module k W]

theorem inlInProof_52 (hf : EndCondition_3) {E : X →ₗ[k] Y} (E' : Y →ₗ[k] W) (h : LinearMapRangeCondition_2 E) : LinearMapRangeCondition_2 (E' ∘ₗ E) :=
  (hf k X Y).2.1 W E E' (Or.inl h)

theorem inrInProof_33 (hf : EndCondition_3) (E : X →ₗ[k] Y) {E' : Y →ₗ[k] W} (h : LinearMapRangeCondition_2 E') : LinearMapRangeCondition_2 (E' ∘ₗ E) :=
  (hf k X Y).2.1 W E E' (Or.inr h)

theorem lsubInProof (hf : EndCondition_3) {E E' : X →ₗ[k] Y} (h : LinearMapRangeCondition_2 E) (h' : LinearMapRangeCondition_2 E') : LinearMapRangeCondition_2 (E + E') :=
  ((hf k X Y).1 E E' h h').1

theorem mvPolynomialEqZero_14 (hf : EndCondition_3) {E E' : X →ₗ[k] Y} (h : LinearMapRangeCondition_2 E) (h' : LinearMapRangeCondition_2 E') : LinearMapRangeCondition_2 (E - E') :=
  ((hf k X Y).1 E E' h h').2

theorem addIdentity_837 (hf : EndCondition_3) {E E' : End k X} (h : LinearMapRangeCondition_2 E) (h' : LinearMapRangeCondition_2 E') :
    linearMapTrace (E + E') = linearMapTrace E + linearMapTrace E' :=
  ((hf k X X).2.2.1 E E' 0 h h').1

theorem subIdentity_282 (hf : EndCondition_3) {E E' : End k X} (h : LinearMapRangeCondition_2 E) (h' : LinearMapRangeCondition_2 E') :
    linearMapTrace (E - E') = linearMapTrace E - linearMapTrace E' :=
  ((hf k X X).2.2.1 E E' 0 h h').2.1

theorem lsubEq (hf : EndCondition_3) (u : X →ₗ[k] Y) (v : Y →ₗ[k] X) (hu : LinearMapRangeCondition_2 u) :
    linearMapTrace (u ∘ₗ v) = linearMapTrace (v ∘ₗ u) :=
  (hf k X Y).2.2.2.1 u v hu

end LsubCompAddTheory

open LsubCompAddTheory in
theorem hTHe : EndConditionCondition_7 := by
  intro hf k A V _ _ _ _ _ p s T T' U U' hps hT hT'
  obtain ⟨he, heImpl⟩ := hps
  have topIdentity_21 : ∀ (T : End k A) (U : End k V), LinearMapRangeCondition_2 (p ∘ₗ T - U ∘ₗ p) → LinearMapRangeCondition_2 (p ∘ₗ T ∘ₗ s - U) := by
    intro T U h
    have eq : p ∘ₗ T ∘ₗ s - U = (p ∘ₗ T - U ∘ₗ p) ∘ₗ s - U ∘ₗ (LinearMap.id - p ∘ₗ s) := by
      ext x; simp
    rw [eq]
    exact mvPolynomialEqZero_14 hf (inrInProof_33 hf s h) (inlInProof_52 hf U heImpl)
  have key : ∀ (T T' : End k A) (U U' : End k V), LinearMapRangeCondition_2 (p ∘ₗ T - U ∘ₗ p) → LinearMapRangeCondition_2 (p ∘ₗ T' - U' ∘ₗ p) →
      LinearMapRangeCondition_2 (p ∘ₗ (T * T') ∘ₗ s - U * U') ∧
      ofSupportFiniteCoe_2 p s (T * T') (U * U') = linearMapTrace ((LinearMap.id - s ∘ₗ p) ∘ₗ T ∘ₗ T') +
        linearMapTrace ((LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ T) -
        linearMapTrace (((LinearMap.id - s ∘ₗ p) ∘ₗ T') ∘ₗ ((LinearMap.id - s ∘ₗ p) ∘ₗ T)) +
        linearMapTrace ((p ∘ₗ T ∘ₗ s - U) ∘ₗ (p ∘ₗ T' ∘ₗ s - U')) + linearMapTrace ((p ∘ₗ T ∘ₗ s - U) ∘ₗ U') +
        linearMapTrace (U ∘ₗ (p ∘ₗ T' ∘ₗ s - U')) := by
    intro T T' U U' h h'
    have hE := topIdentity_21 T U h
    have hEImpl := topIdentity_21 T' U' h'
    have eq : p ∘ₗ (T * T') ∘ₗ s - U * U' = (((p ∘ₗ T ∘ₗ s - U) ∘ₗ (p ∘ₗ T' ∘ₗ s - U') +
        (p ∘ₗ T ∘ₗ s - U) ∘ₗ U') + U ∘ₗ (p ∘ₗ T' ∘ₗ s - U')) +
        (p ∘ₗ T) ∘ₗ ((LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ s) := by
      ext x; simp; abel
    have h1 := inrInProof_33 hf (p ∘ₗ T' ∘ₗ s - U') hE
    have h2 := inrInProof_33 hf U' hE
    have h3 := inlInProof_52 hf U hEImpl
    have h4 := inrInProof_33 hf (T' ∘ₗ s) he
    have h5 := inlInProof_52 hf (p ∘ₗ T) h4
    refine ⟨eq ▸ lsubInProof hf (lsubInProof hf (lsubInProof hf h1 h2) h3) h5, ?_⟩
    have equivPerm : linearMapTrace ((p ∘ₗ T) ∘ₗ ((LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ s)) =
        linearMapTrace ((LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ T) -
        linearMapTrace (((LinearMap.id - s ∘ₗ p) ∘ₗ T') ∘ₗ ((LinearMap.id - s ∘ₗ p) ∘ₗ T)) := by
      rw [← lsubEq hf _ _ h4]
      have toFunInvFun_2 : ((LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ s) ∘ₗ (p ∘ₗ T) =
          (LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ T -
          ((LinearMap.id - s ∘ₗ p) ∘ₗ T') ∘ₗ ((LinearMap.id - s ∘ₗ p) ∘ₗ T) := by
        ext x; simp; abel
      rw [toFunInvFun_2, subIdentity_282 hf (inrInProof_33 hf (T' ∘ₗ T) he)
        (inlInProof_52 hf ((LinearMap.id - s ∘ₗ p) ∘ₗ T') (inrInProof_33 hf T he))]
    show linearMapTrace ((LinearMap.id - s ∘ₗ p) ∘ₗ T ∘ₗ T') + linearMapTrace (p ∘ₗ (T * T') ∘ₗ s - U * U') = _
    rw [eq, addIdentity_837 hf (lsubInProof hf (lsubInProof hf h1 h2) h3) h5, addIdentity_837 hf (lsubInProof hf h1 h2) h3,
      addIdentity_837 hf h1 h2, equivPerm]
    ring
  obtain ⟨k1Impl, r1⟩ := key T T' U U' hT hT'
  obtain ⟨k2Impl, r2⟩ := key T' T U' U hT' hT
  have hE := topIdentity_21 T U hT
  have hEImpl := topIdentity_21 T' U' hT'
  refine ⟨?_, ?_, ?_, ?_⟩
  · have lsub : ofSupportFiniteCoe_2 p s (T * T' - T' * T) (U * U' - U' * U) =
        ofSupportFiniteCoe_2 p s (T * T') (U * U') - ofSupportFiniteCoe_2 p s (T' * T) (U' * U) := by
      unfold ofSupportFiniteCoe_2
      have q1Impl : (LinearMap.id - s ∘ₗ p) ∘ₗ (T * T' - T' * T) =
          (LinearMap.id - s ∘ₗ p) ∘ₗ (T * T') - (LinearMap.id - s ∘ₗ p) ∘ₗ (T' * T) :=
        LinearMap.comp_sub _ _ _
      have q2Impl : p ∘ₗ (T * T' - T' * T) ∘ₗ s - (U * U' - U' * U) =
          (p ∘ₗ (T * T') ∘ₗ s - U * U') - (p ∘ₗ (T' * T) ∘ₗ s - U' * U) := by
        ext x; simp; abel
      rw [q1Impl, q2Impl, subIdentity_282 hf (inrInProof_33 hf _ he) (inrInProof_33 hf _ he), subIdentity_282 hf k1Impl k2Impl]
      ring
    have s1 := lsubEq hf ((LinearMap.id - s ∘ₗ p) ∘ₗ T) ((LinearMap.id - s ∘ₗ p) ∘ₗ T')
      (inrInProof_33 hf T he)
    have s2 := lsubEq hf (p ∘ₗ T' ∘ₗ s - U') (p ∘ₗ T ∘ₗ s - U) hEImpl
    have s3Impl := lsubEq hf (p ∘ₗ T ∘ₗ s - U) U' hE
    have s4Impl := lsubEq hf (p ∘ₗ T' ∘ₗ s - U') U hEImpl
    rw [lsub, r1, r2, s1, s2, ← s3Impl, s4Impl]
    ring
  · have eq : p ∘ₗ (T * T' - T' * T) - (U * U' - U' * U) ∘ₗ p =
        ((p ∘ₗ T - U ∘ₗ p) ∘ₗ T' + U ∘ₗ (p ∘ₗ T' - U' ∘ₗ p)) -
        ((p ∘ₗ T' - U' ∘ₗ p) ∘ₗ T + U' ∘ₗ (p ∘ₗ T - U ∘ₗ p)) := by
      ext x; simp; abel
    rw [eq]
    exact mvPolynomialEqZero_14 hf (lsubInProof hf (inrInProof_33 hf T' hT) (inlInProof_52 hf U hT'))
      (lsubInProof hf (inrInProof_33 hf T hT') (inlInProof_52 hf U' hT))
  · unfold ofSupportFiniteCoe_2
    have q1Impl : (LinearMap.id - s ∘ₗ p) ∘ₗ (T + T') =
        (LinearMap.id - s ∘ₗ p) ∘ₗ T + (LinearMap.id - s ∘ₗ p) ∘ₗ T' := LinearMap.comp_add _ _ _
    have q2Impl : p ∘ₗ (T + T') ∘ₗ s - (U + U') = (p ∘ₗ T ∘ₗ s - U) + (p ∘ₗ T' ∘ₗ s - U') := by
      ext x; simp; abel
    rw [q1Impl, q2Impl, addIdentity_837 hf (inrInProof_33 hf _ he) (inrInProof_33 hf _ he), addIdentity_837 hf hE hEImpl]
    ring
  · intro hGt_10 h
    unfold ofSupportFiniteCoe_2
    have q : p ∘ₗ T ∘ₗ s - hGt_10 = (p ∘ₗ T ∘ₗ s - U) + (U - hGt_10) := by abel
    rw [q, addIdentity_837 hf hE h]
    ring

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces
