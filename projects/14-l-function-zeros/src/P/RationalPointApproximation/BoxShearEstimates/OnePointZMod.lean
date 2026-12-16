module

public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec
import P.RationalPointApproximation.BoxShearEstimates.PowLeMul
import P.RationalPointApproximation.BoxShearEstimates.SigmaLeDist
import P.RationalPointApproximation.BoxShearEstimates.ResLeSum
import P.RationalPointApproximation.FamilyOperations.CastFin
import P.RationalPointApproximation.BoxShearEstimates.PowBound
import P.RationalPointApproximation.RationalPointSteps.OnePoint
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.AppRangeCondition
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OneCoordSub
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.RBound
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.InjectiveGtMatrix
import P.ResidueGeometry.UnipotentAveraging.DistBound
import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono
import P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
import P.Framework.SubmoduleSystems.L2Filtrations.CompStep

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ShiftedCoefficientFamilies.MeasureTheoryBigOperatorsTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations ArtinLSeries.ShiftedCoefficientFamilies ArtinLSeries.DivLeDivIffDistTriangleTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

def onePointZMod_37 (P : ℕ) (pt : ℤ × ℤ) : OnePoint (ZMod P) :=
  if ((pt.2 : ℤ) : ZMod P) = 0 then OnePoint.infty
  else OnePoint.some (((pt.1 : ℤ) : ZMod P) * (((pt.2 : ℤ) : ZMod P))⁻¹)

private theorem coreIdentity_14 (w : ZeroFreeHalfPlane.PairMemDomUpperData) (P : Nat.Primes) (C : Finset (OnePoint (ZMod P)))
    (Z : OnePoint (ZMod P) → (w.core P).W'.M.F) (r : OnePoint (ZMod P)) :
    (w.core P).evalEqZero_2 (fibZMod (P : ℕ) C Z r) = frobeniusLimit (P : ℕ) (C.map (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)))
      (fun s => (w.core P).evalEqZero_2 (Z (Function.invFun (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)) s))) (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ) r) := by
  unfold fibZMod Core.evalEqZero_2
  rw [appRangeCondition]

private theorem subIff_85 (P : Nat.Primes) (x y : ℤ) : (x : AlgebraicClosureZMod P) = (y : AlgebraicClosureZMod P) ↔ ((P : ℕ) : ℤ) ∣ x - y := by
  rw [← sub_eq_zero, ← Int.cast_sub, CharP.intCast_eq_zero_iff (AlgebraicClosureZMod P) (P : ℕ)]

private theorem injectiveEqSupportMonomial (P : Nat.Primes) {k : ℕ} {ν : Fin k → ℤ} {pt : ℤ × ℤ}
    (hd : ∀ v v', v ≠ v' → ¬ ((P : ℕ) : ℤ) ∣ ν v - ν v') (ho : ∀ v, ¬ ((P : ℕ) : ℤ) ∣ pt.1 - ν v * pt.2) :
    (Function.Injective fun v => ((ν v : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) ∧
      (∀ v, mvPolynomialInProof_32 (matrixInProof_13 (ν v)) (BinaryForms.homogeneousCoords ((ν v : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) = 0) ∧
      ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ) (onePointZMod_37 (P : ℕ) pt) ∉ Set.range (fun v => ((ν v : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) ∧
      (BinaryForms.homogeneousCoords (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ) (onePointZMod_37 (P : ℕ) pt))).1 * (pt.2 : AlgebraicClosureZMod P) =
        (BinaryForms.homogeneousCoords (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ) (onePointZMod_37 (P : ℕ) pt))).2 * (pt.1 : AlgebraicClosureZMod P) ∧
      (∀ v, ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ) (SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (ν v))) = ((ν v : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) ∧
      Function.Injective fun v => SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (ν v)) := by
  have logHeightLeNum : ∀ a : ℤ, ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ) (SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some a)) = ((a : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) :=
    fun a => by simp [ArithmeticProofFramework.ResidueGeometry.onePointEmbedding, SpecAlgebraicClosureCarrier.idealInclusion]
  have hinj : Function.Injective fun v => ((ν v : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) := by
    intro v v' h
    by_contra hNeInProof
    exact hd v v' hNeInProof ((subIff_85 P _ _).1 (OnePoint.coe_injective h))
  refine ⟨hinj, fun v => ?_, ?_, ?_, fun v => logHeightLeNum (ν v), ?_⟩
  · simp [mvPolynomialInProof_32, matrixInProof_13, BinaryForms.homogeneousCoords]
  · rintro ⟨v, hvImpl⟩
    unfold onePointZMod_37 at hvImpl
    split_ifs at hvImpl with h0
    · simp [ArithmeticProofFramework.ResidueGeometry.onePointEmbedding] at hvImpl
    · have h2 : (pt.2 : AlgebraicClosureZMod P) ≠ 0 := by
        intro h; apply h0
        apply (algebraMap (ZMod (P : ℕ)) (AlgebraicClosureZMod P)).injective
        simpa using h
      simp [ArithmeticProofFramework.ResidueGeometry.onePointEmbedding] at hvImpl
      apply ho v
      rw [← subIff_85]
      push_cast
      rw [hvImpl]
      field_simp
  · unfold onePointZMod_37
    split_ifs with h0
    · have h2 : (pt.2 : AlgebraicClosureZMod P) = 0 := by
        have := congrArg (algebraMap (ZMod (P : ℕ)) (AlgebraicClosureZMod P)) h0
        simpa using this
      simp [ArithmeticProofFramework.ResidueGeometry.onePointEmbedding, BinaryForms.homogeneousCoords, h2]
    · have h2 : (pt.2 : AlgebraicClosureZMod P) ≠ 0 := by
        intro h; apply h0
        apply (algebraMap (ZMod (P : ℕ)) (AlgebraicClosureZMod P)).injective
        simpa using h
      simp [ArithmeticProofFramework.ResidueGeometry.onePointEmbedding, BinaryForms.homogeneousCoords]
      field_simp
  · intro v v' h
    apply hinj
    have := congrArg (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ) (K := AlgebraicClosureZMod P)) h
    simp only [logHeightLeNum] at this
    exact this

open Classical in
theorem coreLeDist {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) (hk : 3 ≤ k) (hkT : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {pt : ℤ × ℤ}
    (hptImpl : GcdCondition ν pt) (heightLeFinrank : (∀ v, (|ν v| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧ (|pt.1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      (|pt.2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (t : ℝ≥0) (htT : sc.T ≤ t) (realInProof_49 : (t : ℝ) ≤ sc.G) (R : ℕ) (isOfFinAddOrderInProof_5 : (R : ℝ) ≤ sc.G ^ 4)
    (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) (z : Fin k → FamImpl w Γ) {o : ℝ} (ho : ∀ v, CoeffCondition_3 (z v) (R / t) o)
    (hz : ∀ v, FamilyOperations.RationalPointInProof (z v) (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T)) (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) :
    sc.ω.EvalGtNcardCondition (1 / sc.T) fun P =>
      (Function.Injective fun v => SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (ν v))) ∧
      ∀ (y : Fin k → (w.core P).W'.M.F) (Z : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F),
        (∀ v, Z (SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (ν v))) = t • y v) →
        dist (w.A.reduceFiltration P ((aevalEqAlgebraMap hν pt t R z).Y X))
          ((w.core P).evalEqZero_2 (((k : ℝ≥0) * t)⁻¹ •
            fibZMod (P : ℕ) (Finset.univ.image fun v => SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (ν v))) Z (onePointZMod_37 (P : ℕ) pt))) ≤
          2 * (∑ v, dist (w.A.reduceFiltration P ((z v).Y X)) ((w.core P).evalEqZero_2 (y v))) / k + 10 * o + 20 / t + 10 / sc.T := by
  classical
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hLtOfLtOfLeIdentity : (0 : ℝ) < sc.T := by linarith
  have hGT : sc.T ≤ sc.G := sc.maxBound
  have htposImpl : (0 : ℝ) < t := lt_of_lt_of_le hLtOfLtOfLeIdentity htT
  have ht0Impl : 0 < t := by exact_mod_cast htposImpl
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0Impl : (0 : ℝ) < k := by linarith
  set H : ℝ := sc.T ^ (1 / 1000 : ℝ) with hPInProof_3
  have expInProof_149 : 1 ≤ H := Real.one_le_rpow (by linarith) (by norm_num)
  have hHT : H ≤ sc.T := by
    calc H ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hONonneg_2 : 0 ≤ o := by
    obtain ⟨u, -, hud⟩ := ho ⟨0, by omega⟩ X hX
    exact dist_nonneg.trans hud
  have weierstrassCurve_31 : ∀ v, ∃ sigmaInProof : w.A.M.F, w.A.IsFiniteStepGenerated sigmaInProof ∧ BinaryForms.IsIntegerStepWithin sigmaInProof (2 * R + 2) ∧ w.d.D sigmaInProof ≤ t * sc.G ^ 20 ∧
      dist sigmaInProof (t • (z v).Y X) ≤ 2 + 2 * (t * (1 / sc.T)) + 4 * (t * o) := by
    intro v
    obtain ⟨u, hSpecEqFromSpec, hud⟩ := ho v X hX
    exact sigmaLeDist w ((z v).mean X hX) ht0Impl hSpecEqFromSpec hud (hz v X hX)
  choose sigmaInProof hRangeEqRangeStep hIsIntegralIdentity_10 hDerivativeEqPos sigmaInProof_6 using weierstrassCurve_31
  have hℓ : ∀ v, dist (BinaryForms.roundedTruncation R (t • (z v).Y X)) (t • (z v).Y X) ≤ 2 * (t * o) + 1 := by
    intro v
    obtain ⟨u, hSpecEqFromSpec, hud⟩ := ho v X hX
    exact distLeOne ht0Impl hSpecEqFromSpec hud
  set existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) ℤ := fun v => matrixInProof_13 (ν v) with hgzImpl
  have hdetImpl : ∀ v, (existsIsUnitFactorial v).det = 1 := fun v => onePointNeZero (ν v)
  have hap : Pairwise fun v v' => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial v' 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial v' 0 0 ≠ 0 := pairwiseNeOnePoint hν
  set D₂ := supportMonomialData existsIsUnitFactorial hdetImpl hap sigmaInProof (2 * R + 2) hIsIntegralIdentity_10 with hPowBound_75
  set F₂ := D₂.saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ)) with hF₂
  have hp : IsCoprime pt.1 pt.2 := Int.isCoprime_iff_gcd_eq_one.2 hptImpl.1
  have hq0Impl : ((pt.1 : ℚ), (pt.2 : ℚ)) ≠ 0 := valueNeZero_106 0 zero_ne_one hp
  set cc : ℝ≥0 := ((k : ℝ≥0) * t)⁻¹ with hcc
  have hCoeToNNRealIdentity_5 : (cc : ℝ) = ((k : ℝ) * t)⁻¹ := by rw [hcc]; push_cast; ring
  have hY : (aevalEqAlgebraMap hν pt t R z).Y X = cc • ((supportMonomialData_2 hν t R z X).saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))).shiftByNegFirstMoment := rfl
  have hSLeUniv := BinaryForms.distBound_11 (supportMonomialData_2 hν t R z X) D₂ rfl _ hq0Impl
  have hzcImpl : ∀ v, (supportMonomialData_2 hν t R z X).z v = BinaryForms.roundedTruncation R (t • (z v).Y X) := fun v => rfl
  have distMvPolynomial : ∀ v, D₂.z v = sigmaInProof v := fun v => rfl
  simp only [hzcImpl, distMvPolynomial] at hSLeUniv
  have hlab : ∀ v, dist (BinaryForms.roundedTruncation R (t • (z v).Y X)) (sigmaInProof v) ≤ 3 + 2 * (t * (1 / sc.T)) + 6 * (t * o) := by
    intro v
    have := dist_triangle (BinaryForms.roundedTruncation R (t • (z v).Y X)) (t • (z v).Y X) (sigmaInProof v)
    linarith [hℓ v, sigmaInProof_6 v, dist_comm (sigmaInProof v) (t • (z v).Y X)]
  have hDistBound_11 : dist ((aevalEqAlgebraMap hν pt t R z).Y X) (cc • F₂.shiftByNegFirstMoment) ≤
      (cc : ℝ) * (k * (3 + 2 * (t * (1 / sc.T)) + 6 * (t * o))) := by
    rw [hY, ArithmeticProofFramework.RadialMetricAction.distIdentity]
    gcongr
    calc _ ≤ _ := L2Filtration.distBound_2 (subEqOne w.A) _ _
      _ ≤ _ := hSLeUniv
      _ ≤ ∑ _v : Fin k, (3 + 2 * (t * (1 / sc.T)) + 6 * (t * o)) := Finset.sum_le_sum fun v _ => hlab v
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hG1Impl : (1 : ℝ) ≤ sc.G := by linarith
  set Hn : ℕ := ⌈H⌉₊ with hHn
  have hOneLeHn : 1 ≤ Hn := Nat.one_le_iff_ne_zero.2 (by
    rw [hHn]; exact (Nat.ceil_pos.2 (by linarith)).ne')
  have hPowEqLeAddOfNonnegRight : (Hn : ℝ) ≤ H + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hsup : ∀ v, maxEntryNatAbs (existsIsUnitFactorial v) ≤ Hn := by
    intro v
    have hν' : (ν v).natAbs ≤ Hn := by
      have h1 : ((ν v).natAbs : ℝ) ≤ H := by rw [Nat.cast_natAbs, Int.cast_abs]; exact heightLeFinrank.1 v
      exact_mod_cast h1.trans (Nat.le_ceil H)
    unfold maxEntryNatAbs
    apply Finset.sup_le
    rintro ⟨i, j⟩ -
    fin_cases i <;> fin_cases j <;> simp [existsIsUnitFactorial, matrixInProof_13, hOneLeHn, hν']
  have hoff : ∀ v, existsIsUnitFactorial v 0 0 * pt.1 + existsIsUnitFactorial v 0 1 * pt.2 ≠ 0 := by
    intro v h
    apply hptImpl.2 v
    simp [existsIsUnitFactorial, matrixInProof_13] at h
    linarith
  have hB : ∑ v, w.d.D (sigmaInProof v) ≤ k * (t * sc.G ^ 20) := by
    calc _ ≤ ∑ _v : Fin k, t * sc.G ^ 20 := Finset.sum_le_sum fun v _ => hDerivativeEqPos v
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hKMembership_2 : (k : ℝ) ≤ sc.G := hkT.trans (hHT.trans hGT)
  have hQ : (k : ℝ) * ((2 * R + 2 : ℕ) : ℝ) ≤ 4 * sc.G ^ 5 := by
    have h4 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ hG1Impl
    have hR2Impl : ((2 * R + 2 : ℕ) : ℝ) ≤ 4 * sc.G ^ 4 := by push_cast; linarith
    calc (k : ℝ) * ((2 * R + 2 : ℕ) : ℝ) ≤ sc.G * (4 * sc.G ^ 4) := by gcongr
      _ = 4 * sc.G ^ 5 := by ring
  have hbasisApply : (k : ℝ) * (t * sc.G ^ 20) ≤ sc.G ^ 22 := by
    calc (k : ℝ) * (t * sc.G ^ 20) ≤ sc.G * (sc.G * sc.G ^ 20) := by gcongr
      _ = sc.G ^ 22 := by ring
  have hL : Real.log (2 * Hn * ((k : ℝ) * ((2 * R + 2 : ℕ) : ℝ))) ≤ 16 * sc.G ^ 6 := by
    refine (Real.log_le_self (by positivity)).trans ?_
    have h1 : (Hn : ℝ) ≤ 2 * sc.G := by linarith
    calc 2 * (Hn : ℝ) * ((k : ℝ) * ((2 * R + 2 : ℕ) : ℝ)) ≤ 2 * (2 * sc.G) * (4 * sc.G ^ 5) := by gcongr
      _ = 16 * sc.G ^ 6 := by ring
  have hSmoothHypersurfacesEqIdx := powBoundInProof_318 hTBound_2 hGT hΛ (by positivity) hQ hbasisApply hL
  have hM1 := resLeDist_3 w.bGt sc.ω (by positivity : (0 : ℝ) < 1 / (2 * sc.T)) existsIsUnitFactorial hdetImpl hap hOneLeHn hsup hp hoff sigmaInProof
    hIsIntegralIdentity_10 hRangeEqRangeStep hB hSmoothHypersurfacesEqIdx
  have hM2 := mulDivisibility_4 sc.ω hν hptImpl expInProof_149 hkT heightLeFinrank.1 heightLeFinrank.2.1 heightLeFinrank.2.2
  have hn := powLeMul_29 hTBound_2 hGT hΛ (by linarith) hHT
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω hM2 hM1) (by
    have : 1 / (2 * sc.T) + 1 / (2 * sc.T) = 1 / sc.T := by field_simp; ring
    linarith) ?_
  intro P _ hPQ
  obtain ⟨⟨hd, ofMulPow_3⟩, hfP⟩ := hPQ
  obtain ⟨hInjectiveEqAlgebraMap, mulLeAdd, hCore_35, hslImpl, hOnePointIdentity_3, hInjectiveIdentity_8⟩ := injectiveEqSupportMonomial P hd ofMulPow_3
  refine ⟨hInjectiveIdentity_8, fun y Z hZImpl => ?_⟩
  set nd : Fin k → OnePoint (AlgebraicClosureZMod P) := fun v => ((ν v : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) with hnd
  set s : OnePoint (AlgebraicClosureZMod P) := ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ) (onePointZMod_37 (P : ℕ) pt) with hs
  set kInProof_2 : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F :=
    fun u => (w.core P).evalEqZero_2 (Z (Function.invFun (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)) u)) with complexInProof_12
  have hCoreIdentity_20 : ∀ v, kInProof_2 (nd v) = t • (w.core P).evalEqZero_2 (y v) := by
    intro v
    simp only [complexInProof_12, hnd]
    rw [← hOnePointIdentity_3 v, Function.leftInverse_invFun (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)).injective, hZImpl v, Core.isometryDistEqEq]
  have hC : (Finset.univ.image fun v => SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (ν v))).map (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)) =
      Finset.univ.image nd := by
    rw [Finset.map_eq_image, Finset.image_image]
    congr 1
  have htarget : (w.core P).evalEqZero_2 (cc • fibZMod (P : ℕ) (Finset.univ.image fun v => SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (ν v))) Z
      (onePointZMod_37 (P : ℕ) pt)) = cc • frobeniusLimit (P : ℕ) (Finset.univ.image nd) kInProof_2 s := by
    rw [Core.isometryDistEqEq, coreIdentity_14, hC]
  rw [htarget]
  have hResEqMatrixIdentity : totalRank ((w.A.res P).M.Sub Unit) = 1 := MatrixTranslateIsSymmPhaseCases.matrixIdentity_7 (w.A.res P)
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  set H₀ := frobeniusLimit (P : ℕ) (Finset.univ.image nd) kInProof_2 s with memSpanPair
  set natDegreeBound : Fin k → ℝ := fun v => dist (w.A.reduceFiltration P ((z v).Y X)) ((w.core P).evalEqZero_2 (y v)) with hRangeNotMem
  have hCore := hfP nd hInjectiveEqAlgebraMap mulLeAdd s hCore_35 hslImpl kInProof_2
  have hCoreEqBy_3 : ∀ v, |((w.core P).evalEqZero_2 (y v)).firstMoment| ≤ natDegreeBound v := by
    intro v
    have h := L2Filtration.subLeDist_2 hResEqMatrixIdentity (w.A.reduceFiltration P ((z v).Y X)) ((w.core P).evalEqZero_2 (y v))
    rw [(resIdentity_2 P _).1, (z v).mean X hX, zero_sub, abs_neg] at h
    exact h
  have hUnivEqSum : |H₀.firstMoment| ≤ t * ∑ v, natDegreeBound v := by
    rw [memSpanPair, sumIdentity_12 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := kInProof_2) (s := s),
      Finset.sum_image (fun a _ b _ h => hInjectiveEqAlgebraMap h)]
    simp only [hCoreIdentity_20, L2Filtration.mulIdentity_2]
    rw [← Finset.mul_sum, abs_mul, abs_of_nonneg htposImpl.le]
    gcongr
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => hCoreEqBy_3 v)
  have hctr : dist (w.A.reduceFiltration P F₂).shiftByNegFirstMoment H₀ ≤ dist (w.A.reduceFiltration P F₂) H₀ + |H₀.firstMoment| := by
    set G₀ := w.A.reduceFiltration P F₂
    have h1 := L2Filtration.distIdentity_12 hResEqMatrixIdentity G₀.shiftByNegFirstMoment H₀
    rw [L2Filtration.midEq hResEqMatrixIdentity, L2Filtration.valueEqZero_13 hResEqMatrixIdentity] at h1
    have h2 := L2Filtration.distBound_2 hResEqMatrixIdentity G₀ H₀
    have h3 := dist_nonneg (x := G₀.shiftByNegFirstMoment) (y := H₀.shiftByNegFirstMoment)
    have h4 := dist_nonneg (x := G₀.shiftByNegFirstMoment) (y := H₀)
    have h5 := dist_nonneg (x := G₀) (y := H₀)
    have h6Impl := abs_nonneg H₀.firstMoment
    have h7 := sq_abs H₀.firstMoment
    have hb2 : dist G₀.shiftByNegFirstMoment H₀.shiftByNegFirstMoment ^ 2 ≤ dist G₀ H₀ ^ 2 := by nlinarith only [h2, h3]
    have ha2Impl : dist G₀.shiftByNegFirstMoment H₀ ^ 2 ≤ (dist G₀ H₀ + |H₀.firstMoment|) ^ 2 := by nlinarith only [h1, hb2, h7, h5, h6Impl]
    nlinarith only [ha2Impl, h4, h5, h6Impl]
  have hDistEqBy_19 : ∀ v, dist (w.A.reduceFiltration P (sigmaInProof v)) (kInProof_2 (nd v)) ≤ (2 + 2 * (t * (1 / sc.T)) + 4 * (t * o)) + t * natDegreeBound v := by
    intro v
    rw [hCoreIdentity_20 v]
    have h1 : dist (w.A.reduceFiltration P (sigmaInProof v)) (w.A.reduceFiltration P (t • (z v).Y X)) ≤ 2 + 2 * (t * (1 / sc.T)) + 4 * (t * o) :=
      (distBound_3 P _ _).trans (sigmaInProof_6 v)
    have h2 : dist (w.A.reduceFiltration P (t • (z v).Y X)) (t • (w.core P).evalEqZero_2 (y v)) = t * natDegreeBound v := by
      rw [ArithmeticGaussianGeometry.resIdentity, ArithmeticProofFramework.RadialMetricAction.distIdentity]
    linarith [dist_triangle (w.A.reduceFiltration P (sigmaInProof v)) (w.A.reduceFiltration P (t • (z v).Y X)) (t • (w.core P).evalEqZero_2 (y v))]
  have hsum : ∑ v, dist (w.A.reduceFiltration P (sigmaInProof v)) (kInProof_2 (nd v)) ≤
      k * (2 + 2 * (t * (1 / sc.T)) + 4 * (t * o)) + t * ∑ v, natDegreeBound v := by
    calc _ ≤ ∑ v, ((2 + 2 * (t * (1 / sc.T)) + 4 * (t * o)) + t * natDegreeBound v) := Finset.sum_le_sum fun v _ => hDistEqBy_19 v
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Finset.mul_sum]
  have hDistBound_26 : dist (w.A.reduceFiltration P (cc • F₂.shiftByNegFirstMoment)) (cc • H₀) ≤
      (cc : ℝ) * (1 / (2 * sc.T) / 2 + (k * (2 + 2 * (t * (1 / sc.T)) + 4 * (t * o)) + t * ∑ v, natDegreeBound v) +
        t * ∑ v, natDegreeBound v) := by
    rw [ArithmeticGaussianGeometry.resIdentity, Lift.resIdentity_6, ArithmeticProofFramework.RadialMetricAction.distIdentity]
    gcongr
    linarith
  have hDistBound_25 : dist (w.A.reduceFiltration P ((aevalEqAlgebraMap hν pt t R z).Y X)) (w.A.reduceFiltration P (cc • F₂.shiftByNegFirstMoment)) ≤
      (cc : ℝ) * (k * (3 + 2 * (t * (1 / sc.T)) + 6 * (t * o))) := (distBound_3 P _ _).trans hDistBound_11
  have htriImpl := dist_triangle (w.A.reduceFiltration P ((aevalEqAlgebraMap hν pt t R z).Y X)) (w.A.reduceFiltration P (cc • F₂.shiftByNegFirstMoment)) (cc • H₀)
  set mvPowerSeries_3 := ∑ v, natDegreeBound v with hSd
  have zeroLeCardDistinct : (0 : ℝ) < k * t := by positivity
  have e1 : (cc : ℝ) * (k * (3 + 2 * (t * (1 / sc.T)) + 6 * (t * o))) = 3 / t + 2 / sc.T + 6 * o := by
    rw [hCoeToNNRealIdentity_5]; field_simp
  have e2 : (cc : ℝ) * (1 / (2 * sc.T) / 2 + (k * (2 + 2 * (t * (1 / sc.T)) + 4 * (t * o)) + t * mvPowerSeries_3) + t * mvPowerSeries_3) =
      1 / (4 * sc.T * (k * t)) + (2 / t + 2 / sc.T + 4 * o) + 2 * mvPowerSeries_3 / k := by
    rw [hCoeToNNRealIdentity_5]; field_simp; ring
  have e3Impl : 1 / (4 * sc.T * (k * t)) ≤ 1 / t := by
    apply one_div_le_one_div_of_le htposImpl
    have h1 : (1 : ℝ) ≤ 4 * sc.T * k := by nlinarith only [hTBound_2, hk3]
    calc (t : ℝ) = 1 * t := (one_mul _).symm
      _ ≤ (4 * sc.T * k) * t := by gcongr
      _ = 4 * sc.T * (k * t) := by ring
  have e4 : 2 * mvPowerSeries_3 / k = 2 * (∑ v, dist (w.A.reduceFiltration P ((z v).Y X)) ((w.core P).evalEqZero_2 (y v))) / k := rfl
  have hitImpl : 0 ≤ 1 / (t : ℝ) := by positivity
  have hiTImpl : 0 ≤ 1 / sc.T := by positivity
  have f1 : 20 / (t : ℝ) = 20 * (1 / t) := by ring
  have f2 : 10 / sc.T = 10 * (1 / sc.T) := by ring
  have f3Impl : 3 / (t : ℝ) = 3 * (1 / t) := by ring
  have f4 : 2 / (t : ℝ) = 2 * (1 / t) := by ring
  have f5 : 2 / sc.T = 2 * (1 / sc.T) := by ring
  linarith only [htriImpl, hDistBound_25, hDistBound_26, e1, e2, e3Impl, e4, hitImpl, hiTImpl, f1, f2, f3Impl, f4, f5]

end ArtinLSeries.ShiftedCoefficientFamilies.MeasureTheoryBigOperatorsTheory_2
