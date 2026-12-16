module

public import P.Framework.SubmoduleSystems.FiniteMassSystems.StepStrictBound
public import P.Framework.SubmoduleSystems.FiniteMassSystems.SubmoduleSystemSub

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u
open RadialMetricAction

theorem L2Filtration.IsOpposite.distIdentity_15 {L : Type*} [CompleteRankLattice L] {x x' : L2Filtration L} (h : L2Filtration.IsOpposite x x') (A : ℝ≥0) :
    dist x' (x'.truncate A) = dist x (x.truncate A) := by
  have e : ∀ z : L2Filtration L, dist z (z.truncate A) = √(∫ a, (max (|a| - A) 0) ^ 2 ∂z.rankMeasure) := fun z => by
    rw [← L2Filtration.distEqMax, Real.sqrt_sq dist_nonneg]
  rw [e, e, h.castGtNeSec, integral_map measurable_neg.aemeasurable (by fun_prop)]
  simp [abs_neg]

section Lattice
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteRankLattice (L i)] {N : Type u} [CompleteRankLattice N]
  {x x' : ∀ i, L2Filtration (L i)}

theorem L2Filtration.FilterDistCondition.topInProof (hx : L2Filtration.FilterDistCondition 𝒰 x) (h : ∀ i, L2Filtration.IsOpposite (x i) (x' i)) : L2Filtration.FilterDistCondition 𝒰 x' :=
  fun ε hε => (hx ε hε).imp fun _ hA => hA.mono fun i hi => by rwa [(h i).distIdentity_15]

theorem L2Filtration.FilterDistCondition.rootFilterEventuallyLeConst (hx : L2Filtration.FilterDistCondition 𝒰 x)
    (h : Tendsto (fun i => dist (x i) (x' i)) 𝒰 (𝓝 0)) : L2Filtration.FilterDistCondition 𝒰 x' :=
  L2Filtration.FilterDistCondition.rootFilter fun _ hε =>
    ⟨x, hx, (h.eventually (ge_mem_nhds hε)).mono fun _ hi => by rwa [dist_comm]⟩

namespace CompleteRankLattice.UltrafilterSubmoduleSystemProduct
variable (U : CompleteRankLattice.UltrafilterSubmoduleSystemProduct 𝒰 L N)

theorem distEqZeroTendstoNhdsUniqueEq (hx : L2Filtration.FilterDistCondition 𝒰 x)
    (h : Tendsto (fun i => dist (x i) (x' i)) 𝒰 (𝓝 0)) : U.mvPolynomialIffHyperfilter x = U.mvPolynomialIffHyperfilter x' :=
  dist_eq_zero.1 (tendsto_nhds_unique (U.tendstoGtDist hx (hx.rootFilterEventuallyLeConst h)) h)

theorem limIdentityConstIdentity (hx : L2Filtration.FilterDistCondition 𝒰 x) (h : ∀ i, L2Filtration.IsOpposite (x i) (x' i)) :
    L2Filtration.IsOpposite (U.mvPolynomialIffHyperfilter x) (U.mvPolynomialIffHyperfilter x') := by
  have e := (U.limIdentity hx (hx.topInProof h)).2
  rw [show (fun i => x i ⊞₂ x' i) = fun i => (L2Filtration.const 0 : L2Filtration (L i)) from
    funext fun i => (h i).trans L2Filtration.constIdentity_2, (U.constIdentity_4 0).2, ← L2Filtration.constIdentity_2] at e
  exact e.symm

theorem clsInProof_6 (hx : L2Filtration.FilterDistCondition 𝒰 x) (hx' : L2Filtration.FilterDistCondition 𝒰 x') {S : ∀ i, L i}
    (h : ∀ i, L2Filtration.PairingsCancelAt (x i) (x' i) (S i)) :
    L2Filtration.PairingsCancelAt (U.mvPolynomialIffHyperfilter x) (U.mvPolynomialIffHyperfilter x') (U.cls S) := by
  obtain ⟨hS, hS'⟩ := U.clsIdentity_3 S
  have t := (U.tendstoGtLim hS hx).add (U.tendstoGtLim hS hx')
  rw [hS'] at t
  exact tendsto_nhds_unique t (tendsto_const_nhds.congr fun i => Eq.symm (h i))
end CompleteRankLattice.UltrafilterSubmoduleSystemProduct
end Lattice

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]

theorem stepIdentityApplyIteEq_3 {M : FiniteMassSubmoduleSystem.{u} R} (x : M.F) (A : ℝ≥0) :
    (subInProof_49 ι x).truncate A = subInProof_49 ι (x.truncate A) :=
  L2Filtration.xEqY_3 dense_univ fun a _ => by
    simp only [L2Filtration.stepIdentity, stepIdentity_9]
    split_ifs <;> simp

theorem subIdentity_177 {M : FiniteMassSubmoduleSystem.{u} R} {J : Sort*} (U : J → M.Sub Unit) :
    ((⨅ j, U j).pow ι : M.Sub ι) = ⨅ j, ((U j).pow ι : M.Sub ι) := by
  simp only [SubmoduleSystem.Sub.powEqENNReal, FiniteMassSubmoduleSystem.comap_iInfImpl, Finset.inf_eq_iInf, Finset.mem_univ, iInf_true]
  exact iInf_comm

section Pow
variable {I : Type} {𝒰 : Ultrafilter I} {P : I → FiniteMassSubmoduleSystem.{u} R} {N : FiniteMassSubmoduleSystem.{u} R} {x : ∀ i, (P i).F}

theorem posCardGt (hx : L2Filtration.FilterDistCondition 𝒰 x) : L2Filtration.FilterDistCondition 𝒰 fun i => subInProof_49 ι (x i) := by
  intro ε hε
  obtain ⟨A, hA⟩ := hx (ε / (√(Fintype.card ι) + 1)) (div_pos hε (by positivity))
  refine ⟨A, hA.mono fun i hi => ?_⟩
  rw [le_div_iff₀ (by positivity)] at hi
  rw [stepIdentityApplyIteEq_3]
  refine (L2Filtration.distBound_67 _ _ _ _ _ _ _).trans ?_
  nlinarith [dist_nonneg (x := x i) (y := (x i).truncate A)]

theorem UltrafilterSubmoduleSystemProduct.subIdentityPowGt (U : UltrafilterSubmoduleSystemProduct 𝒰 P N) (hx : L2Filtration.FilterDistCondition 𝒰 x) :
    subInProof_49 ι (U.mvPolynomialIffHyperfilter x) = (U.subInProof_35 ι).mvPolynomialIffHyperfilter fun i => subInProof_49 ι (x i) :=
  L2Filtration.xEqY_3 dense_univ fun a _ => by
    simp only [FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.mvPolynomialIffHyperfilter, stepIdentity_9, (U.subInProof_35 Unit).stepEqIio hx,
      (U.subInProof_35 ι).stepEqIio (posCardGt hx), subIdentity_177, UltrafilterSubmoduleSystemProduct.clsEqIdealInclusion, ← U.idealInclusionIdentity_9]
end Pow

theorem LaxHom.distBound_241 {M N : FiniteMassSubmoduleSystem.{u} R} {d : LaxHom M N} {V : M.F} {V' : N.F}
    (topInProof : L2Filtration.IsOpposite (d.mapFiltration V) V') (comapBound : ∀ x, L2Filtration.PairingsCancelOnSteps (d.mapFiltration V) V' (d.mapFiltration x))
    (lowIdentity : ∀ x, conePairing (d.mapFiltration x) (d.mapFiltration V) = conePairing x V) (x y : M.F) (t : ℝ≥0) :
    dist (d.mapFiltration x) (d.mapFiltration y) ≤ dist (x ⊞₂ t • V) (y ⊞₂ t • V) := by
  have hb : ∀ z, d.mapFiltration (z ⊞₂ t • V) = d.mapFiltration z ⊞₂ t • d.mapFiltration V := fun z => by
    rw [← d.continuousContinuousEq_2]
    exact d.continuousContinuousEq (by rw [d.continuousContinuousEq_2, matrixIdentity_2, matrixIdentity_2, lowIdentity])
  rw [← (topInProof.smul t).distBound (topInProof.smulStepCondition (comapBound x) t) (topInProof.smulStepCondition (comapBound y) t), ← hb,
    ← hb]
  simpa using d.lipschitzWithInProof_2.dist_le_mul (x ⊞₂ t • V) (y ⊞₂ t • V)

theorem tendstoGeDist_3 {M : FiniteMassSubmoduleSystem.{u} R} (V x y : M.F) :
    Tendsto (fun r : ℝ≥0 => dist (r • V ⊞₂ x) (r • V ⊞₂ y)) atTop
      (𝓝 (⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V))) := by
  exact (tendsto_atTop_ciInf (antitoneGeDist V x y) ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩
    ).congr fun r => by rw [boxMidIdentityEq x, boxMidIdentityEq y]

private theorem stepConditionGt {I : Type} {𝒰 : Ultrafilter I} {M : FiniteMassSubmoduleSystem.{u} R} (C : I → M.SubAntiAntitoneCastSuccLeSuccData)
    (x : M.F) : L2Filtration.FilterDistCondition 𝒰 fun i => (C i).stepCondition_4 x :=
  L2Filtration.FilterDistCondition.boxLimIdentity (μ := x.rankMeasure) (Eventually.of_forall fun i => by
    rw [← SubAntiAntitoneCastSuccLeSuccData.appGt]; exact LaxHom.matrixEq_2 _ x)

section Limit
variable {M N : FiniteMassSubmoduleSystem.{u} R} {I : Type} {𝒰 : Ultrafilter I} {C : I → M.SubAntiAntitoneCastSuccLeSuccData}
  (U : UltrafilterSubmoduleSystemProduct 𝒰 (fun i => (C i).grImpl) N) {V : M.F} {v : ∀ i, Fin (C i).n → ℝ}
  (isOpenMemTarget : Tendsto (fun i => dist ((C i).stepCondition_4 V) ((C i).univTopIdentity (v i))) 𝒰 (𝓝 0))
include isOpenMemTarget

theorem powGt_52 : L2Filtration.FilterDistCondition 𝒰 fun i => (C i).univTopIdentity (v i) :=
  (stepConditionGt C V).rootFilterEventuallyLeConst isOpenMemTarget

theorem topGt_4 : L2Filtration.FilterDistCondition 𝒰 fun i => (C i).univTopIdentity fun j => -v i j :=
  (powGt_52 isOpenMemTarget).topInProof fun i => (C i).matrixFiniteRangeGt (v i)

theorem UltrafilterSubmoduleSystemProduct.appGtGt_2 :
    (U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).mapFiltration V = U.mvPolynomialIffHyperfilter fun i => (C i).univTopIdentity (v i) := by
  simpa only [U.appGt, SubAntiAntitoneCastSuccLeSuccData.appGt] using
    (U.subInProof_35 Unit).distEqZeroTendstoNhdsUniqueEq (stepConditionGt C V) isOpenMemTarget

theorem UltrafilterSubmoduleSystemProduct.topGtClsGt (S : M.Sub ι) :
    L2Filtration.PairingsCancelAt (subInProof_49 ι ((U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).mapFiltration V))
      (subInProof_49 ι (U.mvPolynomialIffHyperfilter fun i => (C i).univTopIdentity fun j => -v i j))
      ((U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).app ι S) := by
  have h1 := powGt_52 isOpenMemTarget
  have h2 := topGt_4 isOpenMemTarget
  rw [U.appGtGt_2 isOpenMemTarget, U.subIdentityPowGt h1, U.subIdentityPowGt h2, U.idealInclusionIdentity_8]
  exact (U.subInProof_35 ι).clsInProof_6 (posCardGt h1) (posCardGt h2) fun i =>
    (C i).stepIdentityLeTotalGt_2 (v i) S

theorem UltrafilterSubmoduleSystemProduct.lamGtTopGt (hC : ∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) :
    TopComapBoundLowIdentityCastSuccLe (U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe) V (U.mvPolynomialIffHyperfilter fun i => (C i).univTopIdentity fun j => -v i j) := by
  have h1 := powGt_52 isOpenMemTarget
  have h2 := topGt_4 isOpenMemTarget
  have topInProof : L2Filtration.IsOpposite ((U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).mapFiltration V)
      (U.mvPolynomialIffHyperfilter fun i => (C i).univTopIdentity fun j => -v i j) := by
    rw [U.appGtGt_2 isOpenMemTarget]
    exact (U.subInProof_35 Unit).limIdentityConstIdentity h1 fun i => (C i).matrixFiniteRangeGt (v i)
  have comapBound : ∀ x, L2Filtration.PairingsCancelOnSteps ((U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).mapFiltration V)
      (U.mvPolynomialIffHyperfilter fun i => (C i).univTopIdentity fun j => -v i j) ((U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).mapFiltration x) :=
    fun x a => by
      rw [U.appGtGt_2 isOpenMemTarget, LaxHom.stepEqApp, U.idealInclusionIdentity_8]
      exact (U.subInProof_35 Unit).clsInProof_6 h1 h2 fun i => (C i).stepIdentityLeTotalGt (v i) (x.step a)
  have lowIdentity : ∀ x, conePairing ((U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).mapFiltration x)
      ((U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).mapFiltration V) = conePairing x V := fun x => by
    simp only [U.appGt, SubAntiAntitoneCastSuccLeSuccData.appGt]
    exact tendsto_nhds_unique ((U.subInProof_35 Unit).tendstoGtLim (stepConditionGt C x) (stepConditionGt C V))
      (tendsto_const_nhds.congr fun i => ((C i).matrixIdentity_371 (hC i) x).symm)
  refine ⟨topInProof, comapBound, lowIdentity, fun x y => ?_⟩
  convert tendstoGeDist_3 V x y using 2
  refine le_antisymm (le_ciInf fun t => LaxHom.distBound_241 topInProof comapBound lowIdentity x y t) ?_
  simp only [U.appGt, SubAntiAntitoneCastSuccLeSuccData.appGt]
  exact ge_of_tendsto ((U.subInProof_35 Unit).tendstoGtDist (stepConditionGt C x) (stepConditionGt C y))
    (Eventually.of_forall fun i => (C i).distGe (hC i) x y)
end Limit

theorem ultrafilterLeAtTop_2 (M : FiniteMassSubmoduleSystem.{u} R) (V : M.F) {G : Type} [Group G] (a : ClosedAppSubAppData G M)
    (hV : ∀ g, a.linearMapIff g V = V) : ∃ (C : ℕ → M.SubAntiAntitoneCastSuccLeSuccData) (𝒰 : Ultrafilter ℕ) (N : FiniteMassSubmoduleSystem.{u} R)
      (U : UltrafilterSubmoduleSystemProduct 𝒰 (fun i => (C i).grImpl) N) (V' : N.F) (b : ClosedAppSubAppData G N),
      (∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) ∧ (𝒰 : Filter ℕ) ≤ atTop ∧
      TopComapBoundLowIdentityCastSuccLe (U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe) V V' ∧ (U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).SubAppCondition_2 a b ∧
      (∀ g, b.linearMapIff g V' = V') ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), L2Filtration.PairingsCancelAt (subInProof_49 ι ((U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).mapFiltration V))
        (subInProof_49 ι V') ((U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).app ι S) := by
  choose C v hC valuationAlgebraMap_5 using fun n : ℕ =>
    stepStrictBound V (Nat.one_div_pos_of_nat : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have hle : (𝒰 : Filter ℕ) ≤ atTop := hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop
  obtain ⟨N, ⟨U⟩⟩ := subGt 𝒰 (fun i => (C i).grImpl) M.mass fun i => (LaxHom.eNNRealLeMetric (C i).valueNonnegPolynomialLe).le
  have isOpenMemTarget : Tendsto (fun i => dist ((C i).stepCondition_4 V) ((C i).univTopIdentity (v i))) 𝒰 (𝓝 0) :=
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (valuationAlgebraMap_5 n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat).mono_left hle
  have isCartanSubalgebraEqC : ∀ i g j, (a.hom g).app Unit ((C i).c j) = (C i).c j := fun i g j => by
    rcases hC i j with h | h | ⟨t, h⟩ <;> rw [h]
    exacts [map_top _, map_bot _, by simpa using congrArg (fun z : M.F => z.step t) (hV g)]
  choose bbImpl hbe hbl using fun i => (C i).subEqApp a (isCartanSubalgebraEqC i)
  obtain ⟨B, hB⟩ := U.appEqIdealInclusion bbImpl
  refine ⟨C, 𝒰, N, U, U.mvPolynomialIffHyperfilter fun i => (C i).univTopIdentity fun j => -v i j, B, hC, hle,
    U.lamGtTopGt isOpenMemTarget hC, U.idealInclusionSubmoduleSystem _ hbe hB, fun g => ?_, fun ι _ S => U.topGtClsGt isOpenMemTarget S⟩
  rw [U.srcEqLim (fun i => (bbImpl i).coneStep g) (fun S => hB g Unit S) (topGt_4 isOpenMemTarget)]
  exact congrArg U.mvPolynomialIffHyperfilter (funext fun i => (C i).injectiveSubAppEq (isCartanSubalgebraEqC i) (hbl i) g _)
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
