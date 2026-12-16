module

public import P.Framework.PointHyperplaneModels.ModelConstruction.InitCondition
public import P.Framework.PointHyperplaneModels.ModelConstruction.LeAntisymmSqLeSq
public import P.Framework.PointHyperplaneModels.ModelConstruction.SuppBack
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MatrixIdentity

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingOnePointTheory
open RadialMetricAction IsCompleteCAT0 PointHyperplaneModel

theorem matrixEqZero_31 {L : Type*} [CompleteRankLattice L] {x y : L2Filtration L}
    (h : ∀ t, conePairing (L2Filtration.ofLatticeElement (x.step t)) y = 0) (hy : y.firstMoment = 0) : conePairing x y = 0 := by
  rw [L2Filtration.integrableEqStep]; simp [h, hy]

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N} {Y : PointHyperplaneModel a} (Φ : ZModTailDistSigData Y 0)
def hat : M.F := Φ.H₀ ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0
theorem topLeAntisymm : IdealIndRenameBindData (Y.f 0) (Y.h 0) Φ.H₀ := by
  have h := Φ.comapBoundZeroLeOneLe 0 (by norm_num)
  rw [polynomialMvPolynomial_2] at h; exact le_antisymm (Y.antipodal.matrixNonpos _) (by linarith)

theorem powIdentity_248 : ((p : ℝ) + 1) ^ 2 * radius (hat Φ) ^ 2 = (p + 1) ^ 2 * Y.aevalIdentity_4 -
    2 * p * (p + 1) * ((p + 1) * radius (Y.f 0) ^ 2 / 2 + Φ.g) + p ^ 2 * radius (Y.f 0) ^ 2 := by
  have h : conePairing Φ.H₀ (Y.f 0) + conePairing Φ.H₀ (Y.h 0) = 0 := topLeAntisymm Φ
  rw [hat, powEqMatrix, valuationIdentity_3, matrixIdentity_2, Φ.powEqAevalIdentity, Y.matrixEqMatrixEq (eventuallyGtAtTopMono 0),
    eq_neg_of_add_eq_zero_right h, ZModTailDistSigData.g]
  push_cast; field_simp; ring

theorem addIdentity_368 (s : OnePoint (ZMod p)) :
    a.smul (valuationEqOne_7 p succSuccInjective (onePointZMod_29 s)) (hat Φ) =
      Φ.H (pointVector s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0 := by
  rw [hat, Action.smul, coneIdentity, coneIdentity_2, ← Action.smul, ← Action.smul, Φ.hToLinearMapIdentity _ _ (valueNeZero_3 0), onePointZModEq,
    Y.smul_H _ _ (eventuallyGtAtTopMono 0)]
  exact congrArg (fun φ => _ ⊞₂ _ • Y.H φ) (finsuppLapplyIdentity_5 succSuccInjective _ (by simp [succSuccInjective]))

variable {d : ZModSubAppLeComapData a b} {Y' : PointHyperplaneModel b} (hY : d.NullCondition Y Y')
include hY
theorem comapBoundTopEq {u : N.F} (hu : L2Filtration.PairingsCancelOnSteps (Y'.f 0) (Y'.h 0) u) (h0 : conePairing u (Y'.h 0) = 0) :
    conePairing (d.linearMapIff (hat Φ)) u = conePairing (d.linearMapIff Φ.H₀) u := by
  rw [hY.1, hY.2] at hu; rw [hY.2] at h0
  have ho : L2Filtration.IsOpposite (d.linearMapIff (Y.f 0)) (d.linearMapIff (Y.h 0)) := by rw [← hY.1, ← hY.2]; exact Y'.antipodal
  have hp : conePairing Φ.H₀ (Y.f 0) + conePairing Φ.H₀ (Y.h 0) = 0 := topLeAntisymm Φ
  obtain ⟨-, e₁, e₂⟩ : _ ∧ conePairing (d.linearMapIff Φ.H₀) (d.linearMapIff (Y.f 0)) = _ ∧
      conePairing (d.linearMapIff Φ.H₀) (d.linearMapIff (Y.h 0)) = _ :=
    matrixIdentity_36 d.toLaxHom ho (Y.antipodal.iffStepAddComm.2 hp)
  have hu' : conePairing u (d.linearMapIff (Y.f 0)) + conePairing u (d.linearMapIff (Y.h 0)) = 0 := ho.iffStepAddComm.1 hu
  rw [hat]
  set t : ℝ≥0 := (p : ℝ≥0) / (p + 1)
  have ht := (ho.smul t).symm
  have key := ht.matrixBound (x := d.linearMapIff Φ.H₀) (z := u)
    (ht.iffStepAddComm.2 (by simp only [IdealIndRenameBindData, matrixIdentity_2]; linear_combination t * (e₁ + e₂ + hp)))
    (ht.iffStepAddComm.2 (by simp only [IdealIndRenameBindData, matrixIdentity_2]; linear_combination t * hu'))
  have hb := antisymmMatrixBoundEq d.toLaxHom (x := Φ.H₀) (y := t • Y.h 0) (by
    rw [matrixEq, matrixIdentity_2, matrixIdentity_2]; exact (congrArg _ e₂).le)
  rw [matrixEq] at hb
  rw [show d.linearMapIff (Φ.H₀ ⊞₂ t • Y.h 0) = d.linearMapIff Φ.H₀ ⊞₂ t • d.linearMapIff (Y.h 0) from hb, matrixIdentity, key,
    matrixIdentity_2, h0, mul_zero, add_zero, matrixIdentity]

theorem addIdentity_588 {W : PointHyperplaneModel b} (hW : Compatible W Y') (i : ℕ) :
    conePairing (d.linearMapIff (hat Φ)) (W.f (i + 1)) = conePairing (d.linearMapIff Φ.H₀) (W.f (i + 1)) := by
  have hn : (coordFunctional p 0) (e p (i + 1)) = 0 := by simp
  refine comapBoundTopEq Φ hY (hW.impTopSmulEq (eventuallyGtAtTopMono 0) (by simp) (valueNeZero_3 _) (.inl hn)) ?_
  simpa only [hn, ↓reduceIte] using hW.matrixEqIntegral_2 (eventuallyGtAtTopMono 0) (valueNeZero_3 (i + 1))

theorem addIdentity_517 {W : PointHyperplaneModel b} (hW : Compatible W Y') (i : ℕ) :
    conePairing (d.linearMapIff (hat Φ)) (W.h (i + 1)) = conePairing (d.linearMapIff Φ.H₀) (W.h (i + 1)) := by
  have hn : (coordFunctional p (i + 1)) (e p 0) = 0 := by simp
  have hk := hW.impTopLeftNeZeroOfSmul (eventuallyGtAtTopMono 0) (by simp) (eventuallyGtAtTopMono (i + 1)) (.inl hn)
  refine comapBoundTopEq Φ hY hk ?_
  have h := hW.symm.matrixEqIntegral_2 (eventuallyGtAtTopMono (i + 1)) (valueNeZero_3 0)
  simp only [hn, ↓reduceIte] at h
  have hp : conePairing (W.h (i + 1)) (Y'.f 0) + conePairing (W.h (i + 1)) (Y'.h 0) = 0 := Y'.antipodal.iffStepAddComm.1 hk
  rw [matrixIdentity] at h
  change conePairing (W.h (i + 1)) (Y'.f 0) = 0 at h
  linarith

theorem powBoundInProof_706 : (p + 1) * radius (Y.f 0) ^ 2 / 2 - Φ.g ≤ conePairing (d.linearMapIff (hat Φ)) (Y'.f 1) := by
  rw [addIdentity_588 Φ hY Y'.topConstSmul 0, show Y'.f (0 + 1) = d.linearMapIff (Y.f 1) from hY.F (valueNeZero_3 1),
    ← Φ.matrixIdentity_201]
  exact matrixBound_10 d.toLaxHom _ _

omit hY
variable [IsAlgClosed K] (hM : M.mass = 1) (hN : N.mass = 1)
include hM in
theorem boxGt : (p ^ 2 + p + 1) * (Y.aevalIdentity_4 - p * radius (Y.f 0) ^ 2) ≤
    matrixInProof_54 (existsSubmoduleAnalyticAt (b.comp (valuationEqOne_7 p succSuccInjective)) (d.linearMapIff (hat Φ))) ^ 2 := by
  refine (Φ.finsuppEqAdd.trans_eq (add_zero _)).trans (pow_le_pow_left₀ (valueNonneg _)
    ((matrixBound_16 hM d.toLaxHom _).trans_eq (congrArg matrixInProof_54 (funext fun s => ?_))) 2)
  rw [existsSubmoduleAnalyticAt, Action.subAppEq, ← ZModSubAppLeComapData.zModEq, addIdentity_368]; rfl

variable {X : PointHyperplaneModel a} {X' : PointHyperplaneModel b} (hX : d.NullCondition X X') (B : SpectralRepresentation X')
  (hK : polynomialMvPolynomial_2 (X.f 2) (X.h 2) Φ.H₀ ≤ 0)
include hX hK in
theorem finrankBoundIdentity_36 (δ) : conePairing (d.linearMapIff Φ.H₀) (((B.finrankBound hN succSuccInjective).ofWeight δ).f 1) = 0 ∧
    conePairing (d.linearMapIff Φ.H₀) (((B.finrankBound hN succSuccInjective).ofWeight δ).h 1) = 0 := by
  have signIdentity := fun t => (B.finrankBound hN succSuccInjective).matrixIdentity_400 hN 1 ((d.linearMapIff Φ.H₀).step t) (fun v φ hφ h0 hvImpl => by
    have hu : zMod_14 succSuccInjective v ≠ 0 := fun h => hvImpl (by rw [← zModIdentity_18 succSuccInjective, h, map_zero])
    have ho := X'.valueEqZero_32 (hφ.finsuppLcomapDomain succSuccInjective) (d := zMod_14 succSuccInjective v) (by rwa [zModIdentity_18])
    rw [hX.F hu, hX.H (hφ.finsuppLcomapDomain succSuccInjective)] at ho
    show L2Filtration.PairingsCancelAt (X'.F (zMod_14 succSuccInjective v)) (X'.H (finsuppLcomapDomain succSuccInjective φ)) _
    rw [hX.F hu, hX.H (hφ.finsuppLcomapDomain succSuccInjective)]
    exact (matrixIdentity_36 d.toLaxHom ho (Φ.zModEqZero_7 hK hφ (h0 0 one_pos) hvImpl).1).1 t)
    δ (e p 1) (coordFunctional p 1) (eventuallyGtAtTopMono 1) (by simp) (by simp)
  exact ⟨matrixEqZero_31 (fun t => (signIdentity t).1) (normIdentity _ (valueNeZero_3 1)),
    matrixEqZero_31 (fun t => (signIdentity t).2) (valueEqZero_89 _ (eventuallyGtAtTopMono 1))⟩

include hM in
theorem powBoundInProof_218 (d : ZModSubAppLeComapData a b) (B₁ : SpectralRepresentation (X'.finrankBound succSuccInjective)) (c) :
    linearIndependentInProof B₁ (existsSubmoduleAnalyticAt (b.comp (valuationEqOne_7 p succSuccInjective)) (d.linearMapIff (hat Φ))) c ≤
      p * ((p + 1) ^ 2 * radius (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g -
        radius ((B₁.ofWeight c).f 0) ^ 2) := by
  rw [powIdentity_98, show radius (d.linearMapIff (hat Φ)) = radius (hat Φ) from matrixIdentityLipschitzWithEq d.toLaxHom _]
  nlinarith [boxGt Φ hM (d := d), powIdentity_248 Φ, redIdentity_5 hM Y]

variable {γ : BoundedWeight (p := p)} (hγ : d.NullCondition Y (B.ofWeight γ))
include hX hK hγ in
theorem initConditionFinrankBound : InitCondition (B.finrankBound hN succSuccInjective) (d.linearMapIff (hat Φ)) := by
  intro δ
  have h₀ := finrankBoundIdentity_36 Φ hN hX B hK δ
  simp only [SpectralRepresentation.finrankBoundIdentity_3, coeffIdentity_10, finrankBoundIdentity_2] at h₀ ⊢
  exact ⟨(addIdentity_588 Φ hγ (B.topBoxCondition δ γ) 1).trans h₀.1, (addIdentity_517 Φ hγ (B.topBoxCondition δ γ) 1).trans h₀.2⟩

theorem finrankBoundIdentity_47 (δ) : ((B.finrankBound hN succSuccInjective).ofWeight δ).f 0 = (B.ofWeight δ).f 1 := by
  rw [SpectralRepresentation.finrankBoundIdentity_3, coeffIdentity_10]; rfl

include hγ in
theorem finrankBoundIdentity_29 : γ.measureLogbPrime B.m = (p + 1) ^ 2 * radius (Y.f 0) ^ 2 / 2 -
    2 * (p + 1) * pairing ((B.finrankBound hN succSuccInjective).ofWeight γ) ((B.finrankBound hN succSuccInjective).ofWeight γ.primeLogbPrime) +
      2 * radius (((B.finrankBound hN succSuccInjective).ofWeight γ.primeLogbPrime).f 0) ^ 2 := by
  have hf : radius (((B.finrankBound hN succSuccInjective).ofWeight γ).f 0) = radius (Y.f 0) := by
    rw [finrankBoundIdentity_47, powIdentity_12 _ (valueNeZero_3 1), hγ.1]
    exact matrixIdentityLipschitzWithEq d.toLaxHom _
  have e : γ.measureLogbPrime B.m =
      2 * ∫ μ, (((p : ℝ) + 1) / 2 * γ.1 μ - 1 * γ.primeLogbPrime.1 μ) ^ 2 ∂B.m := by
    rw [BoundedWeight.measureLogbPrime, ← integral_const_mul]
    exact B.integralIdentity_9 fun μ hμ => by rw [icoCoeToNNReal γ hμ]; ring
  have h := (B.finrankBound hN succSuccInjective).constMul ((p + 1) / 2) 1 γ γ.primeLogbPrime
  rw [SpectralRepresentation.finrankBoundIdentity_5] at h; rw [e, h]; simp only [pairing, matrixEqPow, hf]; ring

include hM hN hX hK hγ
theorem tendstoAtTop_4 : Y.S ^ 2 = γ.measureLogbPrime B.m := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hupImpl : Y.S ^ 2 ≤ γ.measureLogbPrime B.m := by
    rw [← B.powIdentity_49 hN γ]
    exact pow_le_pow_left₀ (valueNonneg _) (matrixIdentitySetoidLe hM hγ) 2
  have h₁ := (initConditionFinrankBound Φ hN hX B hK hγ).exactsInlIcoSmul hN γ
  have h₂ := powBoundInProof_218 Φ hM d (B.finrankBound hN succSuccInjective) γ.primeLogbPrime
  have h₃ := mul_le_mul_of_nonneg_left (powBoundInProof_706 Φ hγ) (by positivity : (0 : ℝ) ≤ p + 1)
  have h₄ := finrankBoundIdentity_29 hN B hγ
  rw [finrankBoundIdentity_47 hN B γ] at h₁
  have h₅ := le_of_mul_le_mul_left (h₁.trans h₂) hp
  exact le_antisymm hupImpl (by linarith)

omit hγ in
theorem constEqPow {l : ℝ≥0} (hl : LogbPrimePrimeCondition p B.m l) (hγ : d.NullCondition Y (B.ofWeight (.const l))) :
    radius ((B.ofWeight (BoundedWeight.const l).primeLogbPrime).f 1) ^ 2 ≤
            conePairing (d.linearMapIff Φ.H₀) ((B.ofWeight (BoundedWeight.const l).primeLogbPrime).f 1) ∧
      radius ((B.ofWeight (BoundedWeight.const l).primeLogbPrime).f 1) ^ 2 =
        (p + 1) ^ 2 * radius (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g := by
  have hS := tendstoAtTop_4 Φ hM hN hX B hK hγ
  have hx := finrankBoundIdentity_29 hN B hγ
  have hI := powBoundInProof_706 Φ hγ
  rw [← finrankBoundIdentity_47 hN B] at hI
  have hl' : LogbPrimePrimeCondition p (B.finrankBound hN succSuccInjective).m l := by rwa [SpectralRepresentation.finrankBoundIdentity_5]
  have hcap := powBoundInProof_218 Φ hM d (B.finrankBound hN succSuccInjective) (BoundedWeight.const l).primeLogbPrime
  have e := ((initConditionFinrankBound Φ hN hX B hK hγ).constEqZero_5 hN hl'
    (E := (p + 1) * radius (Y.f 0) ^ 2 / 2 - Φ.g -
      pairing ((B.finrankBound hN succSuccInjective).ofWeight (.const l)) ((B.finrankBound hN succSuccInjective).ofWeight (BoundedWeight.const l).primeLogbPrime)) (by linarith)
    (hcap.trans_eq (by rw [hS, hx]; ring)))
  rw [finrankBoundIdentity_47 hN B, addIdentity_588 Φ hγ (B.topBoxCondition (BoundedWeight.const l).primeLogbPrime _) 0] at e
  rw [finrankBoundIdentity_47 hN B] at hx
  exact ⟨e.1, by rw [hS, hx]; linear_combination (-(p : ℝ) - 1) * e.2⟩

end ArithmeticProofFramework.ResidueGeometry.PerfectRingOnePointTheory
