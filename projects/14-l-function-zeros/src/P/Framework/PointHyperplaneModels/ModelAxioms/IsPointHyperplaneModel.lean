module
public import P.Framework.PointHyperplaneModels.ModelAxioms.PointHyperplaneModel
import P.Framework.PointHyperplaneModels.ModelAxioms.TendstoGeDist
import P.Framework.PointHyperplaneModels.ModelAxioms.HzBox
import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 ContTwoTheory
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N P : FiniteMassSubmoduleSystem.{0} K}
variable {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N} {c : Action (eventuallyFixingGL p) P}
structure IsPointHyperplaneModel (a : Action (eventuallyFixingGL p) M) (F : FpSpace p → M.F) (H : FpDual p → M.F) : Prop where
  smul_F : ∀ (g : eventuallyFixingGL p) d, d ≠ 0 → a.smul g (F d) = F (g.1 d)
  smul_H : ∀ (g : eventuallyFixingGL p) φ, IsNonzeroFinitelySupported p φ → a.smul g (H φ) = H (φ ∘ₗ g.1.symm.toLinearMap)
  F_smul : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  H_smul : ∀ (c : ZMod p) φ, c ≠ 0 → H (c • φ) = H φ
  mean : (F (e p 0)).firstMoment = 0
  antipodal : L2Filtration.IsOpposite (F (e p 0)) (H (coordFunctional p 0))
  conePairing_F_F_eq_zero : conePairing (F (e p 0)) (F (e p 1)) = 0
  conePairing_F_H_eq_zero : conePairing (F (e p 0)) (H (coordFunctional p 1)) = 0
  conePairing_H_H_eq_zero : conePairing (H (coordFunctional p 0)) (H (coordFunctional p 1)) = 0
  box_F_add_self_left : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
  box_H_add_self_left : H (coordFunctional p 0 + coordFunctional p 1) ⊞₂ H (coordFunctional p 1) = H (coordFunctional p 0) ⊞₂ H (coordFunctional p 1)
def IsPointHyperplaneModel.toModel {F H} (h : IsPointHyperplaneModel a F H) : PointHyperplaneModel a := { h with F := F, H := H }
def ZModSubAppLeComapData.DifferentiableOnIccCondition (d : ZModSubAppLeComapData a b) (X : PointHyperplaneModel a) : Prop := L2Filtration.IsOpposite (d.linearMapIff (X.f 0)) (d.linearMapIff (X.h 0))
def ZModSubAppLeComapData.NullCondition (d : ZModSubAppLeComapData a b) (X : PointHyperplaneModel a) (Y : PointHyperplaneModel b) : Prop :=
  Y.f 0 = d.linearMapIff (X.f 0) ∧ Y.h 0 = d.linearMapIff (X.h 0)
namespace PointHyperplaneModel
variable {X Y Z : PointHyperplaneModel a}
private theorem xEqY_53 (hF : ∀ d, X.F d = Y.F d) (hH : ∀ φ, X.H φ = Y.H φ) : X = Y := by
  cases X; cases Y; simp only [PointHyperplaneModel.mk.injEq]; exact ⟨funext hF, funext hH⟩
theorem meanMulZeroGt (t : ℝ≥0) (X : PointHyperplaneModel a) : IsPointHyperplaneModel a (fun d => t • X.F d) fun φ => t • X.H φ
    where
  smul_F g d hd := by rw [continuousContinuousEq_2, X.smul_F g d hd]
  smul_H g φ hφ := by rw [continuousContinuousEq_2, X.smul_H g φ hφ]
  F_smul c d hc := by rw [X.F_smul c d hc]
  H_smul c φ hc := by rw [X.H_smul c φ hc]
  mean := by rw [L2Filtration.mulIdentity_2, X.mean, mul_zero]
  antipodal := X.antipodal.smul t
  conePairing_F_F_eq_zero := by rw [matrixIdentity_9, X.conePairing_F_F_eq_zero, mul_zero]
  conePairing_F_H_eq_zero := by rw [matrixIdentity_9, X.conePairing_F_H_eq_zero, mul_zero]
  conePairing_H_H_eq_zero := by rw [matrixIdentity_9, X.conePairing_H_H_eq_zero, mul_zero]
  box_F_add_self_left := by rw [← boxIdentity, ← boxIdentity, X.box_F_add_self_left]
  box_H_add_self_left := by rw [← boxIdentity, ← boxIdentity, X.box_H_add_self_left]
def smul (t : ℝ≥0) (X : PointHyperplaneModel a) : PointHyperplaneModel a := (meanMulZeroGt t X).toModel
instance : SMul ℝ≥0 (PointHyperplaneModel a) := ⟨smul⟩
@[simp] theorem nullConditionEq (t : ℝ≥0) (X : PointHyperplaneModel a) (d) : (t • X).F d = t • X.F d := rfl
@[simp] theorem smulEqEq (t : ℝ≥0) (X : PointHyperplaneModel a) (φ) : (t • X).H φ = t • X.H φ := rfl
theorem meanAddZeroGt (h : Compatible X Y) : IsPointHyperplaneModel a (fun d => X.F d ⊞₂ Y.F d) fun φ => X.H φ ⊞₂ Y.H
    φ where
  smul_F g d hd := by rw [continuousContinuousEq, X.smul_F g d hd, Y.smul_F g d hd]
  smul_H g φ hφ := by rw [continuousContinuousEq, X.smul_H g φ hφ, Y.smul_H g φ hφ]
  F_smul c d hc := by rw [X.F_smul c d hc, Y.F_smul c d hc]
  H_smul c φ hc := by rw [X.H_smul c φ hc, Y.H_smul c φ hc]
  mean := by rw [L2Filtration.addIdentity, X.mean, Y.mean, add_zero]
  antipodal := Y.antipodal.box X.antipodal h.1 h.2.1
  conePairing_F_F_eq_zero := valueEqZero_237 X.antipodal Y.antipodal h.1 (eqOrNeElim_2 X.topConstSmul 0 1) (eqOrNeElim_2 h.symm 0 1)
    (eqOrNeElim_2 h 0 1) (eqOrNeElim_2 Y.topConstSmul 0 1) X.conePairing_F_F_eq_zero (valueEqZero_155 h zero_ne_one) (valueEqZero_155 h.symm
        zero_ne_one) Y.conePairing_F_F_eq_zero
  conePairing_F_H_eq_zero := valueEqZero_237 X.antipodal Y.antipodal h.1 (eqOrNeElim_3 X.topConstSmul 0 1) (eqOrNeElim_3 h.symm 0 1)
    (eqOrNeElim_3 h 0 1) (eqOrNeElim_3 Y.topConstSmul 0 1) X.conePairing_F_H_eq_zero (valueEqZero_255 h zero_ne_one) (valueEqZero_255 h.symm
        zero_ne_one) Y.conePairing_F_H_eq_zero
  conePairing_H_H_eq_zero := valueEqZero_237 X.antipodal.symm Y.antipodal.symm h.2.1.symm (eqOrNeElim_3 X.topConstSmul 0 1).symm
    (eqOrNeElim_3 h.symm 0 1).symm (eqOrNeElim_3 h 0 1).symm (eqOrNeElim_3 Y.topConstSmul 0 1).symm X.conePairing_H_H_eq_zero
    (valueEqZero_297 h zero_ne_one) (valueEqZero_297 h.symm zero_ne_one) Y.conePairing_H_H_eq_zero
  box_F_add_self_left := by
    rw [inrOneSmulEq h (eventuallyGtAtTopMono 0) (u := e p 0 + e p 1) (by simp) (valueNeZero_3 1) (by simp),
        X.box_F_add_self_left,
      Y.box_F_add_self_left, ← inrOneSmulEq h (eventuallyGtAtTopMono 0) (valueNeZero_137 0) (valueNeZero_3 1) (by simp)]
  box_H_add_self_left := by
    rw [inrOneSmulEq_2 h addIdentityZMod (u := e p 0) (by simp) (eventuallyGtAtTopMono 1) (by simp),
        X.box_H_add_self_left,
      Y.box_H_add_self_left, ← inrOneSmulEq_2 h (eventuallyGtAtTopMono 0) (valueNeZero_137 0) (eventuallyGtAtTopMono 1) (by simp)]
def box (X Y : PointHyperplaneModel a) (h : Compatible X Y) : PointHyperplaneModel a := (meanAddZeroGt h).toModel
@[simp] theorem boxIdentity_6 (h : Compatible X Y) (d) : (X.box Y h).F d = X.F d ⊞₂ Y.F d := rfl
@[simp] theorem boxIdentity_8 (h : Compatible X Y) (φ) : (X.box Y h).H φ = X.H φ ⊞₂ Y.H φ := rfl
def IsBoxSum (X Y Z : PointHyperplaneModel a) : Prop := Compatible X Y ∧ Z.f 0 = X.f 0 ⊞₂ Y.f 0 ∧ Z.h 0 = X.h 0 ⊞₂ Y.h 0
def Le (X Z : PointHyperplaneModel a) : Prop := ∃ Y, IsBoxSum X Y Z
theorem boxConditionBox (h : Compatible X Y) : IsBoxSum X Y (X.box Y h) := ⟨h, rfl, rfl⟩
theorem iteEqLeftGt_2 (X : PointHyperplaneModel a) :
    IsPointHyperplaneModel (a.comp (rankLeMinpoly p)) (fun d => X.H (finsuppLinearCombination d))
      fun φ => open Classical in if IsNonzeroFinitelySupported p φ then X.F (injectiveMono_2 φ) else 0 where
  smul_F g d hd := by
    rw [Action.subAppEq, X.smul_H _ _ (injectiveMono hd)]; exact congrArg X.H (eventuallyForallGeAtTopEq g d)
  smul_H g φ hφ := by
    rw [if_pos hφ, if_pos (hφ.toLinearMapOnePoint g), Action.subAppEq, X.smul_F _ _ (injectiveMonoNeZero hφ), injectiveMonoIdentity_2 g hφ]
  F_smul c d hc := by rw [finsuppLapplyIfCongrEq, X.H_smul c _ hc]
  H_smul c φ hc := by
    by_cases hφ : IsNonzeroFinitelySupported p φ
    · rw [if_pos (hφ.smul hc), if_pos hφ, convLhsSmulNeZeroEq hc hφ, X.F_smul c _ hc]
    · rw [if_neg (mt (iffSmulSmulInvMulCancel hc).1 hφ), if_neg hφ]
  mean := by rw [finsuppLapplyIdentity_3]; exact X.valueEqZero_89 (eventuallyGtAtTopMono 0)
  antipodal := by rw [finsuppLapplyIdentity_3, if_pos (eventuallyGtAtTopMono 0), injectiveMonoIdentity]; exact X.antipodal.symm
  conePairing_F_F_eq_zero := by rw [finsuppLapplyIdentity_3, finsuppLapplyIdentity_3]; exact X.conePairing_H_H_eq_zero
  conePairing_F_H_eq_zero := by rw [finsuppLapplyIdentity_3, if_pos (eventuallyGtAtTopMono 1), injectiveMonoIdentity,
              matrixIdentity];  exact valueEqZero_255 X.topConstSmul one_ne_zero
  conePairing_H_H_eq_zero := by rw [if_pos (eventuallyGtAtTopMono 0), if_pos (eventuallyGtAtTopMono 1), injectiveMonoIdentity,
       injectiveMonoIdentity];  exact X.conePairing_F_F_eq_zero
  box_F_add_self_left := by rw [addIdentity_239, finsuppLapplyIdentity_3, finsuppLapplyIdentity_3]; exact X.box_H_add_self_left
  box_H_add_self_left := by
    rw [if_pos addIdentityZMod, if_pos (eventuallyGtAtTopMono 1), if_pos (eventuallyGtAtTopMono 0),
        addIdentity_188, injectiveMonoIdentity,
      injectiveMonoIdentity]
    exact X.box_F_add_self_left
def evalIdentity_3 (X : PointHyperplaneModel a) : PointHyperplaneModel (a.comp (rankLeMinpoly p)) := (iteEqLeftGt_2 X).toModel
theorem evalIdentityIdentity_12 (X : PointHyperplaneModel a) (d) : X.evalIdentity_3.F d = X.H (finsuppLinearCombination d) := rfl
theorem evalIdentityIdentity_20 (X : PointHyperplaneModel a) {φ} (h : IsNonzeroFinitelySupported p φ) : X.evalIdentity_3.H φ = X.F (injectiveMono_2 φ) := if_pos h
private theorem evalIdentityEqZero_5 (X : PointHyperplaneModel a) {φ} (h : ¬IsNonzeroFinitelySupported p φ) : X.evalIdentity_3.H φ = 0 := if_neg h
@[simp] theorem evalIdentityIdentity (X : PointHyperplaneModel a) (i) : X.evalIdentity_3.f i = X.h i := congrArg X.H (finsuppLapplyIdentity_3 i)
@[simp] theorem evalIdentityIdentity_3 (X : PointHyperplaneModel a) (i) : X.evalIdentity_3.h i = X.f i :=
  (evalIdentityIdentity_20 X (eventuallyGtAtTopMono i)).trans (congrArg X.F (injectiveMonoIdentity i))
theorem zModGt_40 (X : PointHyperplaneModel a) (ι : ℕ ↪ ℕ) :
    IsPointHyperplaneModel (a.comp (valuationEqOne_7 p ι)) (fun d => X.F (zMod_14 ι d)) fun φ => X.H (finsuppLcomapDomain ι φ) := by
  obtain ⟨g, hvImpl, hφ⟩ := iciBound (p := p) ι
  exact
  { smul_F := fun g d hd => by
      rw [Action.subAppEq, X.smul_F _ _ ((map_ne_zero_iff _ (injectiveInProof_8 ι)).2 hd), zModIdentity_22]
    smul_H := fun g φ hφ => by rw [Action.subAppEq,
            X.smul_H _ _ (hφ.finsuppLcomapDomain ι)]; exact congrArg X.H (rangeLinearEquivEq ι g φ)
    F_smul := fun c d hc => by rw [map_smul, X.F_smul c _ hc]
    H_smul := fun c φ hc => by rw [smulSomeEqIteEq, X.H_smul c _ hc]
    mean := by rw [zModIdentity_10]; exact X.normIdentity (valueNeZero_3 _)
    antipodal := by rw [zModIdentity_10, finsuppLapplyIdentity]; exact eqOrNeElim X _
    conePairing_F_F_eq_zero := by rw [zModIdentity_10, zModIdentity_10]; exact valueEqZero_155 X.topConstSmul (ι.injective.ne zero_ne_one)
    conePairing_F_H_eq_zero := by rw [zModIdentity_10, finsuppLapplyIdentity]; exact valueEqZero_255 X.topConstSmul (ι.injective.ne zero_ne_one)
    conePairing_H_H_eq_zero := by rw [finsuppLapplyIdentity, finsuppLapplyIdentity]; exact valueEqZero_297 X.topConstSmul (ι.injective.ne zero_ne_one)
    box_F_add_self_left := by
      rw [← hvImpl _ (by simp), ← hvImpl (e p 1) (by simp), ← hvImpl (e p 0) (by simp),
          ← X.smul_F g _ addNeZero_3,
        ← X.smul_F g _ (valueNeZero_3 1), ← X.smul_F g _ (valueNeZero_3 0), ← continuousContinuousEq, ← continuousContinuousEq, X.box_F_add_self_left]
    box_H_add_self_left := by
      rw [← hφ _ (by simp), ← hφ (coordFunctional p 1) (by simp), ← hφ (coordFunctional p 0) (by simp),
        ← X.smul_H g _ addIdentityZMod, ← X.smul_H g _ (eventuallyGtAtTopMono 1),
            ← X.smul_H g _ (eventuallyGtAtTopMono 0), ← continuousContinuousEq,
        ← continuousContinuousEq, X.box_H_add_self_left] }
def finrankBound (X : PointHyperplaneModel a) (ι : ℕ ↪ ℕ) : PointHyperplaneModel (a.comp (valuationEqOne_7 p ι)) := (zModGt_40 X ι).toModel
@[simp] theorem coeffIdentity_10 (X : PointHyperplaneModel a) (ι i) : (X.finrankBound ι).f i = X.f (ι i) := congrArg X.F (zModIdentity_10 ι i)
@[simp] theorem finrankBoundIdentity_2 (X : PointHyperplaneModel a) (ι i) : (X.finrankBound ι).h i = X.h (ι i)
    := congrArg X.H (finsuppLapplyIdentity ι i)
theorem smulEqGt (d : ZModSubAppLeComapData a b) (h : d.DifferentiableOnIccCondition X) :
    IsPointHyperplaneModel b (fun v => d.linearMapIff (X.F v)) fun φ => d.linearMapIff (X.H φ) := by
  have k := fun {z} (hz : X.IsBalancedAt 0 z) => matrixIdentity_36 d.toLaxHom h hz
  exact
  { smul_F := fun g v hvImpl => by rw [← d.zModEq, X.smul_F g v hvImpl]
    smul_H := fun g φ hφ => by rw    [← d.zModEq, X.smul_H g φ hφ]
    F_smul := fun c v hc => by       rw [X.F_smul c v hc]
    H_smul := fun c φ hc => by       rw [X.H_smul c φ hc]
    mean := (matrixAntisymmEq d.toLaxHom      _).trans X.mean
    antipodal := h
    conePairing_F_F_eq_zero := (matrixIdentity _ _).trans    ((k (eqOrNeElim_2 X.topConstSmul 0 1)).2.1.trans ((matrixIdentity _ _).trans
        X.conePairing_F_F_eq_zero))
    conePairing_F_H_eq_zero := (matrixIdentity _ _).trans    ((k (eqOrNeElim_3 X.topConstSmul 0 1)).2.1.trans ((matrixIdentity _ _).trans
        X.conePairing_F_H_eq_zero))
    conePairing_H_H_eq_zero := (matrixIdentity _ _).trans    ((k (eqOrNeElim_3 X.topConstSmul 0 1)).2.2.trans ((matrixIdentity _ _).trans
        X.conePairing_H_H_eq_zero))
    box_F_add_self_left := by
      rw [boxMidIdentityEq, ← matrixIdentityConeEq          d h (eventuallyGtAtTopMono 0) (v := e p 0 + e p 1) (by simp)
        (X.topConstSmul.impTopSmulEq            (eventuallyGtAtTopMono 0) (by simp) (valueNeZero_3 1) (.inl (by simp))),
            boxMidIdentityEq (d.linearMapIff _),
        ← matrixIdentityConeEq d h (eventuallyGtAtTopMono        0) (valueNeZero_137 0) (eqOrNeElim_2 X.topConstSmul 0 1),
            boxMidIdentityEq _ (X.F _),
        X.box_F_add_self_left, boxMidIdentityEq]
    box_H_add_self_left := by
      rw [boxMidIdentityEq, ← matrixIdentityConeEq_2          d h addIdentityZMod (v := e p 0) (by simp)
        (X.topConstSmul.impTopLeftNeZeroOfSmul            addIdentityZMod (by simp) (eventuallyGtAtTopMono 1) (.inl (by simp))),
        boxMidIdentityEq (d.linearMapIff _),
            ← matrixIdentityConeEq_2 d h             (eventuallyGtAtTopMono 0) (valueNeZero_137 0) (eqOrNeElim_3 X.topConstSmul 0 1),
        boxMidIdentityEq _ (X.H _), X.box_H_add_self_left, boxMidIdentityEq] }
def map (X : PointHyperplaneModel a) (d : ZModSubAppLeComapData a b) (h : d.DifferentiableOnIccCondition X) : PointHyperplaneModel b := (smulEqGt d h).toModel
theorem topInProof_37 (i : SubAppZModLeComapData a b) (X : PointHyperplaneModel a) : i.valueNonnegPolynomialLe.DifferentiableOnIccCondition X :=
  (coneInProof_5 i.hom (i.logLeNatAbs Unit)).2 X.antipodal
def topNullCondition (X : PointHyperplaneModel a) (i : SubAppZModLeComapData a b) : PointHyperplaneModel b := X.map i.valueNonnegPolynomialLe (topInProof_37 i X)
@[simp] theorem nullConditionEq_3 (X : PointHyperplaneModel a) (i : SubAppZModLeComapData a b) (v) : (X.topNullCondition i).F v = i.linearMapIff (X.F v) := rfl
@[simp] theorem nullConditionEq_2 (X : PointHyperplaneModel a) (i : SubAppZModLeComapData a b) (φ) : (X.topNullCondition i).H φ = i.linearMapIff (X.H φ) := rfl
theorem nullCondition_6 (d : ZModSubAppLeComapData a b) (h : d.DifferentiableOnIccCondition X) : d.NullCondition X (X.map d h) := ⟨rfl, rfl⟩
theorem nullCondition_7 (i : SubAppZModLeComapData a b) (X : PointHyperplaneModel a) : i.valueNonnegPolynomialLe.NullCondition X (X.topNullCondition i) := ⟨rfl, rfl⟩
theorem evalIdentityFinrankBoundEq_2 (i : SubAppZModLeComapData a b) (t : ℝ≥0) (X : PointHyperplaneModel a) : (t • X).topNullCondition i = t • X.topNullCondition i :=
  xEqY_53 (fun _ => coneIdentity_2 i.hom (i.logLeNatAbs Unit) t _) fun _ => coneIdentity_2 i.hom (i.logLeNatAbs Unit) t _
theorem evalIdentityIdentity_18 (i : SubAppZModLeComapData a b) (X : PointHyperplaneModel a) : X.evalIdentity_3.topNullCondition (i.finrankBound (rankLeMinpoly p)) = (X.topNullCondition i).evalIdentity_3
    := by
  refine xEqY_53 (fun _ => rfl) fun φ => ?_
  by_cases hφ : IsNonzeroFinitelySupported p φ
  · rw [nullConditionEq_2, evalIdentityIdentity_20 _ hφ, evalIdentityIdentity_20 _ hφ, nullConditionEq_3]; rfl
  · rw [nullConditionEq_2, evalIdentityEqZero_5 _ hφ, evalIdentityEqZero_5 _ hφ]; exact coneEqZero _ _
theorem evalIdentityIdentity_6 (t : ℝ≥0) (X : PointHyperplaneModel a) : (t • X).evalIdentity_3 = t • X.evalIdentity_3 := by
  refine xEqY_53 (fun _ => rfl) fun φ => ?_
  by_cases hφ : IsNonzeroFinitelySupported p φ
  · rw [smulEqEq, evalIdentityIdentity_20 _ hφ, evalIdentityIdentity_20 _ hφ]; rfl
  · rw [smulEqEq, evalIdentityEqZero_5 _ hφ, evalIdentityEqZero_5 _ hφ, RadialMetricAction.valueEqZero_10]
theorem finrankBoundIdentity_4 (t : ℝ≥0) (X : PointHyperplaneModel a) (ι) : (t • X).finrankBound ι = t • X.finrankBound ι := rfl
theorem Compatible.smul (h : Compatible X Y) (s t : ℝ≥0) : Compatible (s • X) (t • Y) :=
  have k := fun {z} (hz : Y.IsBalancedAt 0 z) => Y.antipodal.smulStepCondition (Y.antipodal.smulStep hz s) t
  ⟨k h.1, k h.2.1, k h.2.2.1, k h.2.2.2⟩
private theorem IsBoxSum.comapAlgebraMap_2 (h : IsBoxSum X Y Z) : Eqv Z (X.box Y h.1) := h.2
private theorem IsBoxSum.eventuallyAllEventuallyAllFiniteGt (h : IsBoxSum X Y Z) (i) : Z.f i = X.f i ⊞₂ Y.f i := h.comapAlgebraMap_2.F (valueNeZero_3 i)
private theorem IsBoxSum.boxConditionTheoreEq (h : IsBoxSum X Y Z) (i) : Z.h i = X.h i ⊞₂ Y.h i
    := h.comapAlgebraMap_2.H (eventuallyGtAtTopMono i)
private theorem IsBoxSum.boxConditionEq (h : IsBoxSum X Y Z) (i) : Y.f i = Z.f i ⊞₂ X.h i ∧ Y.h i = Z.h i ⊞₂ X.f
    i :=
  ⟨by rw [h.eventuallyAllEventuallyAllFiniteGt, boxMidIdentityEq (X.f i), (eqOrNeElim X i).xIdentity_4 (eqOrNeElim_2 h.1.symm i i)],
    by rw [h.boxConditionTheoreEq, boxMidIdentityEq (X.h i), (eqOrNeElim X i).symm.xIdentity_4 (eqOrNeElim_3 h.1.symm i i).symm]⟩
theorem IsBoxSum.topBoxCondition {W} (h : IsBoxSum X Y Z) (hX : Compatible X W) (hY : Compatible Y W) : Compatible Z W := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h.eventuallyAllEventuallyAllFiniteGt]; exact W.antipodal.stepInProof hX.1 hY.1
  · rw [h.boxConditionTheoreEq]; exact W.antipodal.stepInProof hX.2.1 hY.2.1
  · rw [h.eventuallyAllEventuallyAllFiniteGt]; exact W.antipodal.stepInProof hX.2.2.1 hY.2.2.1
  · rw [h.boxConditionTheoreEq]; exact W.antipodal.stepInProof hX.2.2.2 hY.2.2.2
theorem IsBoxSum.topBoxCondition_2 {W} (h : IsBoxSum X Y Z) (hX : Compatible X W) (hZImpl : Compatible Z W) : Compatible Y W
    := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(h.boxConditionEq 0).1]; exact W.antipodal.stepInProof hZImpl.1 hX.2.1
  · rw [(h.boxConditionEq 0).2]; exact W.antipodal.stepInProof hZImpl.2.1 hX.1
  · rw [(h.boxConditionEq 1).1]; exact W.antipodal.stepInProof hZImpl.2.2.1 hX.2.2.2
  · rw [(h.boxConditionEq 1).2]; exact W.antipodal.stepInProof hZImpl.2.2.2 hX.2.2.1
theorem IsBoxSum.symm (h : IsBoxSum X Y Z) : IsBoxSum Y X Z := ⟨h.1.symm, by rw [h.2.1, boxMidIdentityEq],
    by rw [h.2.2, boxMidIdentityEq]⟩
theorem IsBoxSum.F (h : IsBoxSum X Y Z) {d} (hd : d ≠ 0) : Z.F d = X.F d ⊞₂ Y.F d := h.comapAlgebraMap_2.F hd
theorem IsBoxSum.H (h : IsBoxSum X Y Z) {φ} (hφ : IsNonzeroFinitelySupported p φ) : Z.H φ = X.H φ ⊞₂ Y.H φ := h.comapAlgebraMap_2.H hφ
theorem IsBoxSum.setoidInProof (h : IsBoxSum X Y Z) (s) : Z.pointFiltration s = X.pointFiltration s ⊞₂ Y.pointFiltration s := by
  rw [PointHyperplaneModel.pointFiltration, PointHyperplaneModel.pointFiltration, PointHyperplaneModel.pointFiltration, h.F (valueNeZero_5 s), h.H (linearMapZeroApply s),
    inrOneSmulEq_3 h.1 (valueNeZero_5 s) (linearMapZeroApply s) (iffSubgroupZModAtTop.2 rfl), boxIdentity]
theorem IsBoxSum.tendstoGtAtTop_4 {W} (h : IsBoxSum X Y Z) (hX : Compatible X W) (hY : Compatible Y W) :
    pairing Z W = pairing X W + pairing Y W := by
  show conePairing (Z.f 0) (W.f 0) = conePairing (X.f 0) (W.f 0) + conePairing (Y.f 0) (W.f 0)
  rw [h.2.1, matrixIdentity, W.antipodal.matrixIdentity_15 hX.1 hY.1, matrixIdentity, matrixIdentity (W.f 0)]
theorem IsBoxSum.differentiableGtEval (h : IsBoxSum X Y Z) : Y.f 0 = Z.f 0 ⊞₂ X.h 0 ∧ Y.h 0 = Z.h 0 ⊞₂ X.f 0
    := h.boxConditionEq 0
theorem IsBoxSum.smul (h : IsBoxSum X Y Z) (t : ℝ≥0) : IsBoxSum (t • X) (t • Y) (t • Z) :=
  ⟨h.1.smul t t, by show t • Z.f 0 = _; rw [h.2.1, boxIdentity]; rfl,
    by show t • Z.h 0 = _; rw [h.2.2, boxIdentity]; rfl⟩
theorem boxCondition_3 (X : PointHyperplaneModel a) (s t : ℝ≥0) : IsBoxSum (s • X) (t • X) ((s + t) • X) :=
  ⟨X.topConstSmul.smul s t, (addIdentity_5 s t _).symm, (addIdentity_5 s t _).symm⟩
theorem smulEqSetoid (t : ℝ≥0) (X : PointHyperplaneModel a) (s) : (t • X).pointFiltration s = t • X.pointFiltration s := by
  unfold PointHyperplaneModel.pointFiltration
  rw [nullConditionEq, smulEqEq, ← boxIdentity, _root_.smul_smul, _root_.smul_smul, mul_comm]
theorem mulIdentity_29 (s t : ℝ≥0) (X : PointHyperplaneModel a) : s • t • X = (s * t) • X :=
  xEqY_53 (fun _ => _root_.smul_smul _ _ _) fun _ => _root_.smul_smul _ _ _
theorem xIdentity_5 (X : PointHyperplaneModel a) : (1 : ℝ≥0) • X = X :=
  xEqY_53 (fun _ => _root_.one_smul _ _) fun _ => _root_.one_smul _ _
theorem Le.topBoxCondition (h : Le X Y) : Compatible X Y :=
  h.elim fun _ hW => (hW.topBoxCondition X.topConstSmul hW.1.symm).symm
theorem Le.reflImpl (X : PointHyperplaneModel a) : Le X X := by
  have := boxCondition_3 X 1 0
  rw [add_zero, PointHyperplaneModel.xIdentity_5] at this
  exact ⟨_, this⟩
theorem Le.trans (h : Le X Y) (h' : Le Y Z) (hc : Compatible X Z) : Le X Z := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨B, hB⟩ := h'
  have hBX : Compatible B X := hB.topBoxCondition_2 (hA.topBoxCondition X.topConstSmul hA.1.symm) hc.symm
  have hAB : Compatible A B := hA.topBoxCondition_2 hBX.symm hB.1
  refine ⟨A.box B hAB, ((boxConditionBox hAB).topBoxCondition hA.1.symm hBX).symm, ?_, ?_⟩
  · show Z.f 0 = X.f 0 ⊞₂ (A.f 0 ⊞₂ B.f 0)
    rw [hB.2.1, hA.2.1, B.antipodal.elimShiftEq hBX.symm.1 hAB.1]
  · show Z.h 0 = X.h 0 ⊞₂ (A.h 0 ⊞₂ B.h 0)
    rw [hB.2.2, hA.2.2, B.antipodal.symm.elimShiftEq hBX.symm.2.1.symm hAB.2.1.symm]
theorem Le.smul (h : Le X Y) (t : ℝ≥0) : Le (t • X) (t • Y) :=
  h.elim fun W hW => ⟨t • W, hW.smul t⟩
theorem Le.congr {X' Y'} (h : Le X Y) (hX : Eqv X X') (hY : Eqv Y Y') : Le X' Y' :=
  h.imp fun _ hW => ⟨hW.1.congr hX ⟨rfl, rfl⟩, by rw [← hY.1, hW.2.1, hX.1], by rw [← hY.2, hW.2.2,
    hX.2]⟩
theorem actSmul (X : PointHyperplaneModel a) {s t : ℝ≥0} (h : s ≤ t) : Le (s • X) (t • X) := by
  have := boxCondition_3 X s (t - s)
  rw [add_tsub_cancel_of_le h] at this
  exact ⟨_, this⟩
theorem Compatible.evalIdentity_3 (h : Compatible X Y) : Compatible X.evalIdentity_3 Y.evalIdentity_3 := by
  rw [Compatible, IsBalancedAt, IsBalancedAt, IsBalancedAt, IsBalancedAt]
  simp only [evalIdentityIdentity, evalIdentityIdentity_3]
  exact ⟨h.2.1.symm, h.1.symm, h.2.2.2.symm, h.2.2.1.symm⟩
theorem Compatible.finrankBound (h : Compatible X Y) (ι) : Compatible (X.finrankBound ι) (Y.finrankBound ι) := by
  rw [Compatible, IsBalancedAt, IsBalancedAt, IsBalancedAt, IsBalancedAt]
  simp only [coeffIdentity_10, finrankBoundIdentity_2]
  exact ⟨eqOrNeElim_2 h _ _, eqOrNeElim_3 h _ _, eqOrNeElim_2 h _ _, eqOrNeElim_3 h _ _⟩
theorem Le.evalIdentity_3 (h : Le X Y) : Le X.evalIdentity_3 Y.evalIdentity_3 :=
  h.elim fun W hW => ⟨W.evalIdentity_3, hW.1.evalIdentity_3, by rw [evalIdentityIdentity, evalIdentityIdentity, evalIdentityIdentity]; exact hW.2.2,
    by rw [evalIdentityIdentity_3, evalIdentityIdentity_3, evalIdentityIdentity_3]; exact hW.2.1⟩
private theorem iffAndCongrElim (i : SubAppZModLeComapData a b) : Compatible (X.topNullCondition i) (Y.topNullCondition i) ↔ Compatible X Y := by
  simp only [Compatible, IsBalancedAt, f, h, nullConditionEq_3, nullConditionEq_2, SubAppZModLeComapData.linearMapIff, coneInProof_4]
theorem Le.topNullCondition (h : Le X Y) (i : SubAppZModLeComapData a b) : Le (X.topNullCondition i) (Y.topNullCondition i) := by
  obtain ⟨W, hW⟩ := h
  exact ⟨W.topNullCondition i, (iffAndCongrElim i).2 hW.1,
      by show i.linearMapIff (Y.f 0) = i.linearMapIff (X.f 0) ⊞₂ i.linearMapIff (W.f 0); rw [hW.2.1]; exact coneIdentity _ _ _ _,
    by show i.linearMapIff (Y.h 0) = i.linearMapIff (X.h 0) ⊞₂ i.linearMapIff (W.h 0); rw [hW.2.2]; exact coneIdentity _ _ _ _⟩
theorem iffSetoidMatrix (i : SubAppZModLeComapData a b) : Compatible (X.topNullCondition i) (Y.topNullCondition i) ↔ Compatible X Y := iffAndCongrElim i
theorem setoidIdentity_5 (i : SubAppZModLeComapData a b) (X : PointHyperplaneModel a) (s) : (X.topNullCondition i).pointFiltration s = i.linearMapIff (X.pointFiltration s) := by
  unfold PointHyperplaneModel.pointFiltration
  simp only [nullConditionEq_3, nullConditionEq_2, SubAppZModLeComapData.linearMapIff, coneIdentity_2, coneIdentity]
private def matrixGeneralLinearGroup_6 : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -1; 1, 0] (by simp [Matrix.det_fin_two])
private theorem cDistinct_15 (s : OnePoint (ZMod p)) :
    ∃ c : ZMod p, c ≠ 0 ∧ finsuppLinearCombination (pointVector s) = c • pointCovector (matrixGeneralLinearGroup_6 (p := p) • s) := by
  induction s using OnePoint.rec with
  | infty =>
    refine ⟨-1, neg_ne_zero.2 one_ne_zero, ?_⟩
    rw [OnePoint.smul_infty_eq_ite]
    simp [matrixGeneralLinearGroup_6, Matrix.GeneralLinearGroup.mkOfDetNeZero, pointVector, pointCovector, finsuppLapplyIdentity_3]
  | coe t =>
    by_cases ht : t = 0
    · subst ht
      refine ⟨1, one_ne_zero, ?_⟩
      rw [OnePoint.smul_some_eq_ite]
      simp [matrixGeneralLinearGroup_6, Matrix.GeneralLinearGroup.mkOfDetNeZero, pointVector, pointCovector, finsuppLapplyIdentity_3]
    · refine ⟨-t, neg_ne_zero.2 ht, ?_⟩
      rw [OnePoint.smul_some_eq_ite]
      simp only [matrixGeneralLinearGroup_6, Matrix.GeneralLinearGroup.mkOfDetNeZero, pointVector, pointCovector]
      simp [ht, addIdentity_67, finsuppLapplyIfCongrEq, finsuppLapplyIdentity_3, smul_sub, _root_.smul_smul, div_eq_mul_inv]
private theorem rootSmulSmul (s : OnePoint (ZMod p)) : matrixGeneralLinearGroup_6 (p := p) • matrixGeneralLinearGroup_6 (p := p) • s = s
    := by
  rw [_root_.smul_smul]
  induction s using OnePoint.rec <;>
    simp [OnePoint.smul_infty_eq_ite, OnePoint.smul_some_eq_ite, matrixGeneralLinearGroup_6,
        Matrix.GeneralLinearGroup.mkOfDetNeZero]
private theorem cNeInjectiveMono (s : OnePoint (ZMod p)) :
    ∃ c : ZMod p, c ≠ 0 ∧ injectiveMono_2 (pointCovector s) = c • pointVector (matrixGeneralLinearGroup_6 (p := p) • s) := by
  obtain ⟨c, hc, h⟩ := cDistinct_15 (matrixGeneralLinearGroup_6 (p := p) • s)
  rw [rootSmulSmul] at h
  refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
  rw [← injectiveMonoEqU (valueNeZero_5 (matrixGeneralLinearGroup_6 • s)), h, convLhsSmulNeZeroEq hc (linearMapZeroApply s),
      inv_smul_smul₀ hc]
theorem evalIdentityEqSetoid : ∃ (γ : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)),
    ∀ {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} (X : PointHyperplaneModel a) s, X.evalIdentity_3.pointFiltration s = X.pointFiltration (γ • s) := by
  refine ⟨matrixGeneralLinearGroup_6, fun X s => ?_⟩
  obtain ⟨c, hc, hF⟩ := cDistinct_15 (p := p) s
  obtain ⟨c', hc', hH⟩ := cNeInjectiveMono (p := p) s
  unfold PointHyperplaneModel.pointFiltration
  rw [evalIdentityIdentity_12, evalIdentityIdentity_20 X (linearMapZeroApply s), hF, hH, X.H_smul c _ hc, X.F_smul c' _ hc', boxMidIdentityEq]
private theorem limUnderGt (X : ℕ → PointHyperplaneModel a) {x x' : M.F} (hx : Tendsto (fun n => (X n).f 0)
    atTop (𝓝 x))
    (hx' : Tendsto (fun n => (X n).h 0) atTop (𝓝 x')) :
    IsPointHyperplaneModel a (fun v => limUnder atTop fun n => (X n).F v) fun φ => limUnder atTop fun n => (X
        n).H φ := by
  have tFImpl := fun {v : FpSpace p} (hvImpl : v ≠ 0) =>
    tendsto_nhds_limUnder ⟨_, (yIdentity_21 hx hvImpl).choose_spec.1⟩
  have logInProof_18 := fun {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) =>
    tendsto_nhds_limUnder ⟨_, (yIdentity_22 hx' hφ).choose_spec.1⟩
  exact
  { smul_F := fun g d hd => tendsto_nhds_unique (((continuousInProof_19 a g).tendsto _).comp (tFImpl hd))
      ((tFImpl (by simpa using hd)).congr fun n => ((X n).smul_F g d hd).symm)
    smul_H := fun g φ hφ => tendsto_nhds_unique (((continuousInProof_19 a g).tendsto _).comp (logInProof_18 hφ))
      ((logInProof_18 (hφ.toLinearMapOnePoint g)).congr fun n => ((X n).smul_H g φ hφ).symm)
    F_smul := fun c d hc => congrArg (limUnder atTop) (funext fun n => (X n).F_smul c d hc)
    H_smul := fun c φ hc => congrArg (limUnder atTop) (funext fun n => (X n).H_smul c φ hc)
    mean := by
      rw [← L2Filtration.topIdentity_3]
      exact valueEqZero_286 tendsto_const_nhds (tFImpl (valueNeZero_3 0)) fun n => (L2Filtration.topIdentity_3 _).trans
          (X n).mean
    antipodal := tendsto_nhds_unique (tendstoGeDist (tFImpl (valueNeZero_3 0)) (logInProof_18 (eventuallyGtAtTopMono 0)))
      (tendsto_const_nhds.congr fun n => Eq.symm (X n).antipodal)
    conePairing_F_F_eq_zero := valueEqZero_286 (tFImpl (valueNeZero_3 0)) (tFImpl (valueNeZero_3 1)) fun n => (X n).conePairing_F_F_eq_zero
    conePairing_F_H_eq_zero := valueEqZero_286 (tFImpl (valueNeZero_3 0)) (logInProof_18 (eventuallyGtAtTopMono 1)) fun n => (X n).conePairing_F_H_eq_zero
    conePairing_H_H_eq_zero := valueEqZero_286 (logInProof_18 (eventuallyGtAtTopMono 0)) (logInProof_18 (eventuallyGtAtTopMono 1)) fun n => (X n).conePairing_H_H_eq_zero
    box_F_add_self_left := tendsto_nhds_unique (tendstoGeDist (tFImpl addNeZero_3) (tFImpl (valueNeZero_3 1)))
      ((tendstoGeDist (tFImpl (valueNeZero_3 0)) (tFImpl (valueNeZero_3 1))).congr fun n => (X n).box_F_add_self_left.symm)
    box_H_add_self_left := tendsto_nhds_unique (tendstoGeDist (logInProof_18 addIdentityZMod) (logInProof_18 (eventuallyGtAtTopMono 1)))
      ((tendstoGeDist (logInProof_18 (eventuallyGtAtTopMono 0)) (logInProof_18 (eventuallyGtAtTopMono 1))).congr fun n => (X n).box_H_add_self_left.symm)
          }
theorem existsLimSig (X : ℕ → PointHyperplaneModel a) (hc : ∀ m n,
    Compatible (X m) (X n)) (h : CauchySeq fun n => (X n).f 0) :
    ∃ Y : PointHyperplaneModel a,
        Tendsto (fun n => (X n).f 0) atTop (𝓝 (Y.f 0)) ∧ Tendsto (fun n => (X n).h 0) atTop (𝓝
        (Y.h 0)) ∧
      ∀ W, (∀ n, Compatible (X n) W) → Compatible Y W := by
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete h
  obtain ⟨x', hx'⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε =>
    (Metric.cauchySeq_iff.1 h ε hε).imp fun N hN m hm n hn => by
      rw [distIdentity_48 (hc m n)]; exact hN m hm n hn)
  have hf := tendsto_nhds_limUnder ⟨x, hx⟩
  have hh := tendsto_nhds_limUnder ⟨x', hx'⟩
  exact ⟨(limUnderGt X hx hx').toModel, hf, hh, fun W hW => yIdentityTop hf hh hW⟩
theorem Le.ecInProof {X Y : ℕ → PointHyperplaneModel a} {X' Y' : PointHyperplaneModel a} (h : ∀ n, Le (X n) (Y n))
    (ecInProof_2 : ∀ m n, Compatible (X m) (X n)) (hXY : ∀ m n, Compatible (X m) (Y n)) (ecInProof_3 : ∀ m n,
        Compatible (Y m) (Y n))
    (hX : Tendsto (fun n => (X n).f 0) atTop (𝓝 (X'.f 0)) ∧ Tendsto (fun n => (X n).h 0) atTop (𝓝
        (X'.h 0)))
    (hY : Tendsto (fun n => (Y n).f 0) atTop (𝓝 (Y'.f 0)) ∧ Tendsto (fun n => (Y n).h 0) atTop (𝓝
        (Y'.h 0))) :
    Le X' Y' := by
  choose D hD using h
  have aevalMemSubmodule_2 := (tendstoGeDist hY.1 hX.2).congr fun n => ((hD n).differentiableGtEval.1).symm
  have polynomialMvPolynomial := (tendstoGeDist hY.2 hX.1).congr fun n => ((hD n).differentiableGtEval.2).symm
  set L := (limUnderGt D aevalMemSubmodule_2 polynomialMvPolynomial).toModel
  have KInProof : L.f 0 = Y'.f 0 ⊞₂ X'.h 0 := aevalMemSubmodule_2.limUnder_eq
  have ConstantCoeffRingHomCondition : L.h 0 = Y'.h 0 ⊞₂ X'.f 0 := polynomialMvPolynomial.limUnder_eq
  have hYX : Compatible Y' X' :=
    yIdentityTop hY.1 hY.2 fun n => (yIdentityTop hX.1 hX.2 fun m => hXY m n).symm
  refine ⟨L, yIdentityTop hX.1 hX.2 fun n => (yIdentityTop (KInProof ▸ aevalMemSubmodule_2) (ConstantCoeffRingHomCondition ▸ polynomialMvPolynomial) fun m =>
    (hD m).topBoxCondition_2 (ecInProof_2 m n) (hXY n m).symm).symm, ?_, ?_⟩
  · rw [KInProof, boxMidIdentityEq, X'.antipodal.symm.xIdentity_4 hYX.1.symm]
  · rw [ConstantCoeffRingHomCondition, boxMidIdentityEq, X'.antipodal.xIdentity_4 hYX.2.1]
theorem existsIteEqLeft (Q : SubDegLowFlagData a) (Q' : SubDegLowFlagData (a.comp (rankLeMinpoly p))) (h : L2Filtration.IsOpposite (Q.F (e p 0)) (Q'.F
    (e p 0)))
    (h' : conePairing (Q.F (e p 0)) (Q'.F (e p 1)) = 0) :
    ∃ X : PointHyperplaneModel a, (∀ v, X.F v = Q.F v) ∧ ∀ φ, IsNonzeroFinitelySupported p φ → X.H φ = Q'.F (injectiveMono_2 φ) := by
  classical
  have m : IsPointHyperplaneModel a Q.F fun φ => if IsNonzeroFinitelySupported p φ then Q'.F (injectiveMono_2 φ) else 0 :=
  { smul_F := Q.subgroupZMod_4, F_smul := Q.smulEq, mean := Q.mean, conePairing_F_F_eq_zero := Q.hMatrixEqZero, box_F_add_self_left := Q.addIdentity_9
    smul_H := fun g φ hφ => by
      rw [if_pos hφ, if_pos (hφ.toLinearMapOnePoint g), ← injectiveMonoIdentity_2 g hφ, ← Q'.subgroupZMod_4 _ _ (injectiveMonoNeZero hφ),
          Action.subAppEq,
        starEqV]
    H_smul := fun c φ hc => by
      by_cases hφ : IsNonzeroFinitelySupported p φ
      · rw [if_pos (hφ.smul hc), if_pos hφ, convLhsSmulNeZeroEq hc hφ, Q'.smulEq c _ hc]
      · rw [if_neg (mt (iffSmulSmulInvMulCancel hc).1 hφ), if_neg hφ]
    antipodal := by rw [if_pos (eventuallyGtAtTopMono 0), injectiveMonoIdentity]; exact h
    conePairing_F_H_eq_zero := by rw [if_pos (eventuallyGtAtTopMono 1), injectiveMonoIdentity]; exact h'
    conePairing_H_H_eq_zero := by rw [if_pos (eventuallyGtAtTopMono 0), if_pos (eventuallyGtAtTopMono 1), injectiveMonoIdentity,
         injectiveMonoIdentity];  exact Q'.hMatrixEqZero
    box_H_add_self_left := by
      rw [if_pos addIdentityZMod, if_pos (eventuallyGtAtTopMono 1), if_pos (eventuallyGtAtTopMono 0),
          addIdentity_188,
        injectiveMonoIdentity, injectiveMonoIdentity]
      exact Q'.addIdentity_9 }
  exact ⟨m.toModel, fun _ => rfl, fun φ hφ => if_pos hφ⟩
end PointHyperplaneModel
namespace ZModSubAppLeComapData.NullCondition
open PointHyperplaneModel
variable {d : ZModSubAppLeComapData a b} {X Y Z : PointHyperplaneModel a} {X' Y' Z' : PointHyperplaneModel b}
theorem comapBound (h : d.NullCondition X X') : d.DifferentiableOnIccCondition X := by
  unfold ZModSubAppLeComapData.DifferentiableOnIccCondition; rw [← h.1, ← h.2]; exact X'.antipodal
theorem F (h : d.NullCondition X X') {v} (hvImpl : v ≠ 0) : X'.F v = d.linearMapIff (X.F v) :=
  (show Eqv X' (X.map d h.comapBound) from h).F hvImpl
theorem H (h : d.NullCondition X X') {φ} (hφ : IsNonzeroFinitelySupported p φ) : X'.H φ = d.linearMapIff (X.H φ) :=
  (show Eqv X' (X.map d h.comapBound) from h).H hφ
theorem setoidInProof (h : d.NullCondition X X') (s) : X'.pointFiltration s = d.linearMapIff (X.pointFiltration s) := by
  have z : ∀ {N : FiniteMassSubmoduleSystem.{0} K} {b : Action (eventuallyFixingGL p) N} (W : PointHyperplaneModel b),
      conePairing (W.F (pointVector s)) (W.H (pointCovector s)) = 0 :=
    fun W => by rw [W.topConstSmul.matrixEqIntegral_2 (linearMapZeroApply s) (valueNeZero_5 s),
        if_pos (iffSubgroupZModAtTop.2 rfl)]
  have e : conePairing (d.linearMapIff (X.F (pointVector s))) (d.linearMapIff (X.H (pointCovector s))) ≤ conePairing (X.F (pointVector s)) (X.H (pointCovector
      s)) := by
    rw [← h.F (valueNeZero_5 s), ← h.H (linearMapZeroApply s), z, z]
  unfold PointHyperplaneModel.pointFiltration
  rw [h.F (valueNeZero_5 s), h.H (linearMapZeroApply s)]
  exact (congrArg ((1 / 2 : ℝ≥0) • ·) (antisymmMatrixBoundEq d.toLaxHom e)).symm.trans (matrixEq d.toLaxHom _
      _).symm
theorem trans {d' : ZModSubAppLeComapData b c} {X'' : PointHyperplaneModel c} (h : d.NullCondition X X') (h' : d'.NullCondition X' X'') :
    (d.trans d').NullCondition X X'' :=
  ⟨by rw [ZModSubAppLeComapData.appEq, ← h.1, ← h'.1], by rw [ZModSubAppLeComapData.appEq, ← h.2, ← h'.2]⟩
theorem congr (h : d.NullCondition X X') (hX : Eqv X Y) (hY : Eqv X' Y') : d.NullCondition Y Y' :=
  ⟨by rw [← hY.1, ← hX.1]; exact h.1, by rw [← hY.2, ← hX.2]; exact h.2⟩
theorem topBoxCondition (h : d.NullCondition X X') (h' : d.NullCondition Y Y') (hc : Compatible X Y) :
    Compatible X' Y' ∧ pairing X' Y' = pairing X Y := by
  have k := fun {z} (hz : Y.IsBalancedAt 0 z) => matrixIdentity_36 d.toLaxHom h'.comapBound hz
  have f₁ : X'.f 1 = d.linearMapIff (X.f 1) := h.F (valueNeZero_3 1)
  have h₁ : X'.h 1 = d.linearMapIff (X.h 1) := h.H (eventuallyGtAtTopMono 1)
  rw [Compatible, IsBalancedAt, IsBalancedAt, IsBalancedAt, IsBalancedAt, pairing, pairing, h'.1, h'.2, h.1, h.2, f₁, h₁]
  exact ⟨⟨(k hc.1).1, (k hc.2.1).1, (k hc.2.2.1).1, (k hc.2.2.2).1⟩, (k hc.1).2.1⟩
theorem smul (h : d.NullCondition X X') (t : ℝ≥0) : d.NullCondition (t • X) (t • X') :=
  ⟨by show t • X'.f 0 = d.linearMapIff (t • X.f 0); rw [h.1]; exact (matrixEq d.toLaxHom t _).symm,
    by show t • X'.h 0 = d.linearMapIff (t • X.h 0); rw [h.2]; exact (matrixEq d.toLaxHom t _).symm⟩
theorem mprInProof (h : d.NullCondition X X') (h' : d.NullCondition Y Y') (hs : IsBoxSum X Y Z) (hs' : IsBoxSum X' Y' Z') :
    d.NullCondition Z Z' := by
  have k := fun {z} (hz : Y.IsBalancedAt 0 z) => matrixIdentity_36 d.toLaxHom h'.comapBound hz
  exact ⟨by rw [hs'.2.1, hs.2.1, h.1, h'.1]; exact (antisymmMatrixBoundEq d.toLaxHom (k hs.1.1).2.1.le).symm,
    by rw [hs'.2.2, hs.2.2, h.2, h'.2]; exact (antisymmMatrixBoundEq d.toLaxHom (k hs.1.2.1).2.2.le).symm⟩
theorem differentiableGtEval (h : d.NullCondition X X') (h' : d.NullCondition Z Z') (hs : IsBoxSum X Y Z) (hs' : IsBoxSum X' Y' Z') :
    d.NullCondition Y Y' := by
  have kf : X.IsBalancedAt 0 (Z.f 0)
      := by rw [hs.2.1]; exact X.antipodal.stepInProof X.antipodal.constSmul hs.1.symm.1
  have hMap : X.IsBalancedAt 0 (Z.h 0)
      := by rw [hs.2.2]; exact X.antipodal.stepInProof X.antipodal.constSmulConst hs.1.symm.2.1
  exact ⟨by rw [hs'.differentiableGtEval.1, hs.differentiableGtEval.1, h.2, h'.1,
      matrixIdentityConeEq_2 d h.comapBound (eventuallyGtAtTopMono 0) (valueNeZero_137 0) kf],
    by rw [hs'.differentiableGtEval.2, hs.differentiableGtEval.2, h.1, h'.2,
        matrixIdentityConeEq d h.comapBound (eventuallyGtAtTopMono 0) (valueNeZero_137 0) hMap]⟩
theorem evalIdentity_3 (h : d.NullCondition X X') : (d.finrankBound (rankLeMinpoly p)).NullCondition X.evalIdentity_3 X'.evalIdentity_3 := by
  unfold ZModSubAppLeComapData.NullCondition
  rw [evalIdentityIdentity, evalIdentityIdentity, evalIdentityIdentity_3, evalIdentityIdentity_3, ZModSubAppLeComapData.finrankBoundIdentity_6, ZModSubAppLeComapData.finrankBoundIdentity_6]
  exact ⟨h.2, h.1⟩
theorem finrankBound (h : d.NullCondition X X') (ι) : (d.finrankBound (valuationEqOne_7 p ι)).NullCondition (X.finrankBound ι) (X'.finrankBound ι) :=
  ⟨by rw [coeffIdentity_10, coeffIdentity_10, ZModSubAppLeComapData.finrankBoundIdentity_6]; exact h.F (valueNeZero_3 _),
    by rw [finrankBoundIdentity_2, finrankBoundIdentity_2, ZModSubAppLeComapData.finrankBoundIdentity_6]; exact h.H (eventuallyGtAtTopMono _)⟩
end ZModSubAppLeComapData.NullCondition
def SubDegLowFlagData.AtTopCondition_3 (Q : SubDegLowFlagData a) (G : PointHyperplaneModel a) : Prop
    := G.IsBalancedAt 0 (Q.F (e p 0)) ∧ G.IsBalancedAt 0 (Q.F (e p 1))
def SubDegLowFlagData.AtTopHQCondition (Q : SubDegLowFlagData a) : Prop :=
  ∀ ξ : M.F, (∀ᶠ n in atTop, a.smul (subgroupZMod_5 p 0 n) ξ = ξ) → conePairing (Q.F (e p 0)) ξ ≤ 0
theorem PointHyperplaneModel.hQInProof {X G : PointHyperplaneModel a} {Q : SubDegLowFlagData a} {Q' : SubDegLowFlagData (a.comp (rankLeMinpoly p))}
    (h : ∀ i, X.f i = Q.F (e p i)) (h' : ∀ i,
        X.h i = Q'.F (e p i)) (hQ : Q.AtTopCondition_3 G) (hQ' : Q'.AtTopCondition_3 G.evalIdentity_3) :
    X.Compatible G :=
  ⟨by rw [h 0]; exact hQ.1, by rw [h' 0]; simpa using hQ'.1.symm, by rw [h 1]; exact hQ.2,
    by rw [h' 1]; simpa using hQ'.2.symm⟩
end ArithmeticProofFramework.ResidueGeometry
