module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.EntropyEstimates.ScaleWindowEstimates.IdealInclusion
import P.RationalPointApproximation.BoxShearEstimates.ResLeDist
import P.GaloisPrimeEstimates.DigitExpansions.IsRatLeDist2
import P.RationalPointApproximation.FamilyOperations.CastFin
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.AppRangeCondition
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Core
import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.ExistsFinZeroSuccOneEqTwoTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

namespace ExistsFinZeroSuccOneEqTwoTheory_2

theorem hsdefRpowPosOfPosLe (sc : UltrafilterTendstoAtTopRepData) {t : ℝ} (ht : sc.T ≤ t) : 6 / t ≤ ResidueFamilyEstimates.oneInProof sc 2 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  set s : ℝ := sc.T ^ ((1 : ℝ) / 9) with hsdef
  have hs0 : 0 < s := Real.rpow_pos_of_pos hT0Impl _
  have hPowIdentity_972 : s ^ (9 : ℕ) = sc.T := by
    rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    norm_num
  have hErrBound : ResidueFamilyEstimates.oneInProof sc 2 = s⁻¹ := by
    rw [ResidueFamilyEstimates.oneInProof, Real.rpow_neg hT0Impl.le, hsdef]
    norm_num
  have hLe_89 : (3 / 2 : ℝ) ≤ s := by
    by_contra h
    push_neg at h
    have h9Impl : s ^ (9 : ℕ) < (3 / 2 : ℝ) ^ (9 : ℕ) := pow_lt_pow_left₀ h hs0.le (by norm_num)
    rw [hPowIdentity_972] at h9Impl
    norm_num at h9Impl
    linarith
  have hPowEqInvAnti_2 : (6 : ℝ) ≤ s ^ (8 : ℕ) := by
    have h8Impl : (3 / 2 : ℝ) ^ (8 : ℕ) ≤ s ^ (8 : ℕ) := pow_le_pow_left₀ (by norm_num) hLe_89 8
    norm_num at h8Impl
    linarith
  have ht0Impl : 0 < t := by linarith
  rw [hErrBound, div_le_iff₀ ht0Impl]
  have h1 : s ^ (8 : ℕ) = s⁻¹ * s ^ (9 : ℕ) := by
    field_simp
  have h2 : s⁻¹ * s ^ (9 : ℕ) ≤ s⁻¹ * t := mul_le_mul_of_nonneg_left (by rw [hPowIdentity_972]; exact ht) (inv_nonneg.2 hs0.le)
  linarith

theorem stepIdentityStepBoundGe {A : ArithmeticGaussianGeometry} {u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : StepCondition u (R / t)) : (t • u).truncate (R : ℝ≥0) = t • u := by
  have ht0Impl : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  apply L2Filtration.ext
  funext a
  rw [L2Filtration.stepIdentity, L2Filtration.stepBoundInProof (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ ht0Impl, neg_mul, div_mul_cancel₀ _ ht0Impl.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) ht0Impl

theorem aEqB_112 {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {a b : ℤ} (ha0 : 0 ≤ a) (ha2Impl : a ≤ 2)
    (hb0Impl : 0 ≤ b) (hb2 : b ≤ 2) (h : ((a : ℤ) : AlgebraicClosureZMod P) = ((b : ℤ) : AlgebraicClosureZMod P)) : a = b := by
  have e : ∀ c : ℤ, ((c : ℤ) : AlgebraicClosureZMod P) = algebraMap (ZMod (P : ℕ)) (AlgebraicClosureZMod P) (c : ZMod (P : ℕ)) :=
    fun c => (map_intCast _ c).symm
  rw [e a, e b] at h
  have h' := (algebraMap (ZMod (P : ℕ)) (AlgebraicClosureZMod P)).injective h
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b (P : ℕ)).1 h'
  have hz : b - a = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd hd ?_
    have : |b - a| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have hMulLeMulOfNonnegLeftIdentity : (7 : ℤ) ≤ (P : ℕ) := by exact_mod_cast h7
    linarith
  linarith

end ExistsFinZeroSuccOneEqTwoTheory_2

open ExistsFinZeroSuccOneEqTwoTheory_2

open Classical in
theorem coreIdentity_12 : ∃ c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (t : ℝ≥0) (R : ℕ), sc.T ≤ t → (t : ℝ) ≤ g.β * sc.T → (t : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ {Γ : Type} [Fintype Γ] (z : Fin 3 → FamImpl w Γ) {o : ℝ}, 0 ≤ o → o ≤ 1 → (∀ i, FamilyOperations.CoeffCondition_3 (z i) (R / t) o) →
    ∀ {D : ℝ}, (∀ i, FamilyOperations.RationalPointInProof (z i) (R / t) D o) → D ≤ sc.G ^ 20 →
    ∀ X : MixedSampleSpace → Γ, IsUniformLocal X → sc.ω.EvalGtNcardCondition (1 / 16) fun P => 7 ≤ (P : ℕ) →
      ∀ (y : Fin 3 → (w.core P).W'.M.F) (z' : (OnePoint (ZMod (P : ℕ))) → (w.core P).W'.M.F),
        (∀ i, (y i).firstMoment = 0) →
        z' ((0 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = t • y 0 → z' ((1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = t • y 1 →
        z' ((2 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = t • y 2 →
        dist (w.A.reduceFiltration P ((FamilyOperations.aevalEqAlgebraMap injectiveInProof_2 (1, 0) t R z).Y X))
          ((w.core P).evalEqZero_2 ((3 * t)⁻¹ • fibZMod (P : ℕ) {((0 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))), ((1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))),
            ((2 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ))))} z' OnePoint.infty)) ≤
          ∑ i, dist (w.A.reduceFiltration P ((z i).Y X)) ((w.core P).evalEqZero_2 (y i)) + 2 * o + ResidueFamilyEstimates.oneInProof sc 2 := by
  classical
  refine ⟨460, ?_⟩
  intro w sc g hE t R tendstoFilter_6 hSubEqBy normAddLe isOfFinAddOrderInProof_5 Γ _ z o hONonneg_2 hPrimrecSuccIdentity hLogLeR_2 D hzDImpl hcompG X hX
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hIndepGt : sc.T ≤ sc.G := sc.maxBound
  have hG1Impl : (1 : ℝ) ≤ sc.G := by linarith
  have hG0Impl : (0 : ℝ) < sc.G := by linarith
  have ht0Impl : (0 : ℝ) < t := by linarith
  have htposImpl : (0 : ℝ≥0) < t := by exact_mod_cast ht0Impl
  have hPowEqBy_575 : (t : ℝ) ≤ sc.G ^ 2 := by
    have h1 : (t : ℝ) * sc.G ^ 2 ≤ sc.G ^ 2 * sc.G ^ 2 := by
      have := normAddLe.trans isOfFinAddOrderInProof_5
      nlinarith
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hz : ∀ i, w.IsHomogeneousSubalgebraCondition ((z i).Y X) (R / t) D o := fun i => hzDImpl i X hX
  choose u hu hud using hz
  have hr : ∀ i, ∃ y' : w.A.M.F, w.A.IsFiniteStepGenerated y' ∧ StepLogCondition y' 1 (t * (R / t) + 2 * 1) ∧ w.d.D y' ≤ t * D ∧
      dist y' (t • u i) ≤ 2 * 1 := by
    intro i
    obtain ⟨y', h1, h2, h3, h4, -, -, -⟩ :=
      AbsLtOfSqLtSqIntegralSubRightEqTheory.addLeDist w.bGt ((hu i).smul w.bGt t) one_pos
    exact ⟨y', h1, h2, h3, h4⟩
  choose mvPolynomialInProof_7 hfin realInProof_63 hD hdu using hr
  have hMulEqFieldSimp_17 : (t : ℝ) * (R / t) = R := by field_simp
  have hlab : ∀ i, BinaryForms.IsIntegerStepWithin (mvPolynomialInProof_7 i) (R + 2) := by
    intro i
    obtain ⟨m1, prodEqMul, maxLeMaxRightMap⟩ := realInProof_63 i
    rw [hMulEqFieldSimp_17] at prodEqMul maxLeMaxRightMap
    refine ⟨fun a => by simpa using m1 a, ?_, ?_⟩
    · convert prodEqMul using 2
      push_cast
      ring
    · apply maxLeMaxRightMap
      push_cast
      linarith
  have hDistStrictBound : ∀ i, dist (mvPolynomialInProof_7 i) (t • (z i).Y X) ≤ t * o + 2 := by
    intro i
    calc dist (mvPolynomialInProof_7 i) (t • (z i).Y X) ≤ dist (mvPolynomialInProof_7 i) (t • u i) + dist (t • u i) (t • (z i).Y X) :=
          dist_triangle _ _ _
      _ ≤ 2 * 1 + t * o := by
          rw [ArithmeticProofFramework.RadialMetricAction.distIdentity]
          exact add_le_add (hdu i) (mul_le_mul_of_nonneg_left (hud i) t.2)
      _ = t * o + 2 := by ring
  have hDistEqBy_9 : ∀ i, dist (BinaryForms.roundedTruncation R (t • (z i).Y X)) (mvPolynomialInProof_7 i) ≤ t * o + 3 := by
    intro i
    set x := t • (z i).Y X with hx
    have e1 : dist (x.truncate (R : ℝ≥0)) (BinaryForms.roundedTruncation R x) ≤ 1 := by
      have h1 := L2Filtration.distLeMul (δ := 1) (θ := 0) one_pos (x.truncate (R : ℝ≥0))
      rw [hm, Real.sqrt_one, mul_one] at h1
      exact h1
    have hclImpl : (t • u i).truncate (R : ℝ≥0) = t • u i := stepIdentityStepBoundGe htposImpl (hu i).range
    have e2 : dist (x.truncate (R : ℝ≥0)) (t • u i) ≤ t * o := by
      calc dist (x.truncate (R : ℝ≥0)) (t • u i) = dist (x.truncate (R : ℝ≥0)) ((t • u i).truncate (R : ℝ≥0)) := by
            rw [hclImpl]
        _ ≤ dist x (t • u i) := by simpa using (L2Filtration.lipschitzWithGtLam (R : ℝ≥0)).dist_le_mul x (t • u i)
        _ = t * dist ((z i).Y X) (u i) := by rw [hx, ArithmeticProofFramework.RadialMetricAction.distIdentity]
        _ ≤ t * o := by rw [dist_comm]; exact mul_le_mul_of_nonneg_left (hud i) t.2
    have e1' : dist (BinaryForms.roundedTruncation R x) (x.truncate (R : ℝ≥0)) ≤ 1 := by rw [dist_comm]; exact e1
    have e3Impl : dist (t • u i) (mvPolynomialInProof_7 i) ≤ 2 * 1 := by rw [dist_comm]; exact hdu i
    have e4 := dist_triangle4 (BinaryForms.roundedTruncation R x) (x.truncate (R : ℝ≥0)) (t • u i) (mvPolynomialInProof_7 i)
    linarith
  have hcop : IsCoprime (((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).1 (((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).2 := isCoprime_one_left
  have hoff' : ∀ v, FamilyOperations.matrixInProof_13 ((![0, 1, 2] : Fin 3 → ℤ) v) 0 0 * (((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).1 +
      FamilyOperations.matrixInProof_13 ((![0, 1, 2] : Fin 3 → ℤ) v) 0 1 * (((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).2 ≠ 0 := by
    intro v
    simp [FamilyOperations.matrixInProof_13]
  set E := supportMonomialData (fun v => FamilyOperations.matrixInProof_13 ((![0, 1, 2] : Fin 3 → ℤ) v)) (fun v => FamilyOperations.onePointNeZero _)
    (FamilyOperations.pairwiseNeOnePoint injectiveInProof_2) mvPolynomialInProof_7 (R + 2) hlab with hBallIdentity_2
  have hDivisorsImageNeCur : E.subalgebraMvPolynomial (atTopElim ((1 : ℤ), (0 : ℤ))) :=
    zeroNeOneMatrix (fun v => FamilyOperations.onePointNeZero _) (FamilyOperations.pairwiseNeOnePoint injectiveInProof_2) hcop hoff' mvPolynomialInProof_7 (R + 2) hlab
  have hq0Impl : atTopElim ((1 : ℤ), (0 : ℤ)) ≠ 0 := hDivisorsImageNeCur.1
  have hF : E.saturatedFiltration.fiber (atTopElim ((1 : ℤ), (0 : ℤ))) = E.ringHomBound (atTopElim ((1 : ℤ), (0 : ℤ))) := BinaryForms.Data.stepIdentityUnusedVariablesEq E hDivisorsImageNeCur
  set subalgebraInProof_4 := FamilyOperations.supportMonomialData_2 injectiveInProof_2 t R z X with hE0
  have hd1Impl := BinaryForms.distBound_11 subalgebraInProof_4 E rfl (atTopElim ((1 : ℤ), (0 : ℤ))) hq0Impl
  have hd2Impl : ∑ v, dist (subalgebraInProof_4.z v) (E.z v) ≤ 3 * (t * o + 3) := by
    calc ∑ v, dist (subalgebraInProof_4.z v) (E.z v) ≤ ∑ _v : Fin 3, ((t : ℝ) * o + 3) := Finset.sum_le_sum fun v _ => hDistEqBy_9 v
      _ = 3 * (t * o + 3) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  set S : ℝ := sc.G ^ 23 with hS
  have hScEqLeTrans : (100 : ℝ) ≤ sc.G := by linarith
  have hBallMembership_3 : sc.G ≤ S := le_self_pow₀ hG1Impl (by norm_num)
  have hPowEqPowLePowRight_160 : sc.G ^ 5 ≤ S := pow_le_pow_right₀ hG1Impl (by norm_num)
  have hPowEqBy_428 : 3 * sc.G ^ 22 ≤ S := by
    have : sc.G ^ 23 = sc.G * sc.G ^ 22 := by ring
    rw [hS, this]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hSBound_3 : (100 : ℝ) ≤ S := hScEqLeTrans.trans hBallMembership_3
  have hSBound_5 : 1 / S ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hH : ∀ v, maxEntryNatAbs (FamilyOperations.matrixInProof_13 ((![0, 1, 2] : Fin 3 → ℤ) v)) ≤ 2 := by
    intro v
    unfold maxEntryNatAbs
    refine Finset.sup_le fun q _ => ?_
    rcases q with ⟨i, j⟩
    fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [FamilyOperations.matrixInProof_13]
  have differentiableOnEqExp : Real.log ((2 : ℕ) : ℝ) ≤ S := by
    have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    push_cast
    linarith
  have hρ : ((3 : ℕ) : ℝ) * ((R + 2 : ℕ) : ℝ) ≤ S := by
    push_cast
    have subgroupInProof_13 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ hG1Impl
    have h9Impl : 9 * sc.G ^ 4 ≤ sc.G ^ 5 := by
      have : sc.G ^ 5 = sc.G * sc.G ^ 4 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hB : ∑ v, w.d.D (mvPolynomialInProof_7 v) ≤ S := by
    have honeImpl : ∀ v, w.d.D (mvPolynomialInProof_7 v) ≤ sc.G ^ 22 := by
      intro v
      refine (hD v).trans ?_
      rcases le_total D 0 with hD0 | hD0
      · have : (t : ℝ) * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos t.2 hD0
        have : (0 : ℝ) ≤ sc.G ^ 22 := by positivity
        linarith
      · have : sc.G ^ 22 = sc.G ^ 2 * sc.G ^ 20 := by ring
        rw [this]
        exact mul_le_mul hPowEqBy_575 hcompG hD0 (by positivity)
    calc ∑ v, w.d.D (mvPolynomialInProof_7 v) ≤ ∑ _v : Fin 3, sc.G ^ 22 := Finset.sum_le_sum fun v _ => honeImpl v
      _ = 3 * sc.G ^ 22 := by simp
      _ ≤ S := hPowEqBy_428
  have hΛ : S ^ 20 ≤ sc.ω.Λ := by
    have : S ^ 20 = sc.G ^ 460 := by rw [hS, ← pow_mul]
    rw [this]
    exact hE.hPowBound
  have hDepGtIdentity := ArtinLSeries.BoxShearEstimates.MeasureTheoryBigOperatorsTheory_2.resLeDist_2 w.bGt sc.ω hSBound_3 hSBound_5
    (fun v => FamilyOperations.matrixInProof_13 ((![0, 1, 2] : Fin 3 → ℤ) v)) (fun v => FamilyOperations.onePointNeZero _) (FamilyOperations.pairwiseNeOnePoint injectiveInProof_2) hH hcop
    (by norm_num) differentiableOnEqExp mvPolynomialInProof_7 hlab hfin hρ hB hΛ
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω hDepGtIdentity le_rfl ?_
  intro P _ hQ h7 y z' hy0 hz0Impl hz1Impl hz2
  set nd : Fin 3 → OnePoint (AlgebraicClosureZMod P) := fun v => ((((![0, 1, 2] : Fin 3 → ℤ) v : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))
    with hnd
  have hInjectiveEqBy_53 : Function.Injective nd := by
    intro a b hab
    have h := OnePoint.coe_injective hab
    have hν : ∀ v : Fin 3, 0 ≤ (![0, 1, 2] : Fin 3 → ℤ) v ∧ (![0, 1, 2] : Fin 3 → ℤ) v ≤ 2 := by
      intro v; fin_cases v <;> simp
    exact injectiveInProof_2 (aEqB_112 h7 (hν a).1 (hν a).2 (hν b).1 (hν b).2 h)
  have mulLeAdd : ∀ v, mvPolynomialInProof_32 (FamilyOperations.matrixInProof_13 ((![0, 1, 2] : Fin 3 → ℤ) v)) (BinaryForms.homogeneousCoords (nd v)) = 0 := by
    intro v
    simp [mvPolynomialInProof_32, FamilyOperations.matrixInProof_13, BinaryForms.homogeneousCoords, nd]
  have hs' : (OnePoint.infty : OnePoint (AlgebraicClosureZMod P)) ∉ Set.range nd := by
    rintro ⟨v, hvImpl⟩
    exact OnePoint.coe_ne_infty _ hvImpl
  have hLogBound_36 : (BinaryForms.homogeneousCoords (OnePoint.infty : OnePoint (AlgebraicClosureZMod P))).1 * (((((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).2 : ℤ) : AlgebraicClosureZMod P) =
      (BinaryForms.homogeneousCoords (OnePoint.infty : OnePoint (AlgebraicClosureZMod P))).2 * (((((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).1 : ℤ) : AlgebraicClosureZMod P) := by
    simp [BinaryForms.homogeneousCoords]
  have key := hQ nd hInjectiveEqBy_53 mulLeAdd OnePoint.infty hs' hLogBound_36
    (fun s => (w.core P).evalEqZero_2 (z' (Function.invFun (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)) s)))
  have hOnePointIdentity_3 : ∀ v, nd v = ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)
      ((((![0, 1, 2] : Fin 3 → ℤ) v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) := by
    intro v
    simp [ArithmeticProofFramework.ResidueGeometry.onePointEmbedding, nd]
  have hZImpl : ∀ v, (w.core P).evalEqZero_2 (z' (Function.invFun (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)) (nd v))) =
      t • (w.core P).evalEqZero_2 (y v) := by
    intro v
    rw [hOnePointIdentity_3 v, Function.leftInverse_invFun (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)).injective, ← Core.isometryDistEqEq]
    congr 1
    fin_cases v
    · simpa using hz0Impl
    · simpa using hz1Impl
    · simpa using hz2
  have hC : (({((0 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))), ((1 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))),
      ((2 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))} : Finset (OnePoint (ZMod (P : ℕ)))).map
        (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ))) = Finset.univ.image nd := by
    ext x
    simp only [Finset.map_insert, Finset.map_singleton, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ, Fin.exists_fin_zero]
    have e0 : ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ) ((0 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = nd 0 := by
      rw [hOnePointIdentity_3 0]
      have h0 : ((![0, 1, 2] : Fin 3 → ℤ) 0) = 0 := rfl
      rw [h0, Int.cast_zero]
    have e1 : ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ) ((1 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = nd 1 := by
      rw [hOnePointIdentity_3 1]
      have h1 : ((![0, 1, 2] : Fin 3 → ℤ) 1) = 1 := rfl
      rw [h1, Int.cast_one]
    have e2 : ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ) ((2 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = nd 2 := by
      rw [hOnePointIdentity_3 2]
      have h2 : ((![0, 1, 2] : Fin 3 → ℤ) 2) = 2 := rfl
      rw [h2, Int.cast_ofNat]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    rw [e0, e1, e2]
    tauto
  have hMvPolynomialEqK : (w.core P).evalEqZero_2 (fibZMod (P : ℕ) {((0 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))),
        ((1 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))), ((2 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))} z'
        OnePoint.infty) =
      frobeniusLimit (P : ℕ) (Finset.univ.image nd)
        (fun s => (w.core P).evalEqZero_2 (z' (Function.invFun (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)) s))) OnePoint.infty := by
    rw [← hC]
    unfold fibZMod Core.evalEqZero_2
    rw [appRangeCondition]
    rfl
  have hY : (FamilyOperations.aevalEqAlgebraMap injectiveInProof_2 (1, 0) t R z).Y X = (3 * t)⁻¹ • (subalgebraInProof_4.saturatedFiltration.fiber (atTopElim ((1 : ℤ), (0 : ℤ)))).shiftByNegFirstMoment := by
    show (((3 : ℕ) : ℝ≥0) * t)⁻¹ • _ = _
    rw [Nat.cast_ofNat]
    rfl
  rw [hY, ArithmeticGaussianGeometry.resIdentity, Core.isometryDistEqEq, ArithmeticProofFramework.RadialMetricAction.distIdentity, hMvPolynomialEqK]
  have hA1 : dist (w.A.reduceFiltration P (subalgebraInProof_4.saturatedFiltration.fiber (atTopElim ((1 : ℤ), (0 : ℤ)))).shiftByNegFirstMoment) (w.A.reduceFiltration P (E.ringHomBound (atTopElim ((1 : ℤ), (0 : ℤ)))).shiftByNegFirstMoment)
      ≤ 3 * (t * o + 3) := by
    refine (distBound_3 P _ _).trans ((L2Filtration.distBound_2 hm _ _).trans ?_)
    rw [← hF]
    exact hd1Impl.trans hd2Impl
  have hPrimrecSuccEqTotalDegree_2 : ∑ v, dist (w.A.reduceFiltration P (mvPolynomialInProof_7 v))
      ((w.core P).evalEqZero_2 (z' (Function.invFun (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)) (nd v)))) ≤
      ∑ v, ((t : ℝ) * o + 2 + t * dist (w.A.reduceFiltration P ((z v).Y X)) ((w.core P).evalEqZero_2 (y v))) := by
    refine Finset.sum_le_sum fun v _ => ?_
    rw [hZImpl v]
    calc dist (w.A.reduceFiltration P (mvPolynomialInProof_7 v)) (t • (w.core P).evalEqZero_2 (y v))
        ≤ dist (w.A.reduceFiltration P (mvPolynomialInProof_7 v)) (w.A.reduceFiltration P (t • (z v).Y X)) +
          dist (w.A.reduceFiltration P (t • (z v).Y X)) (t • (w.core P).evalEqZero_2 (y v)) := dist_triangle _ _ _
      _ ≤ (t * o + 2) + t * dist (w.A.reduceFiltration P ((z v).Y X)) ((w.core P).evalEqZero_2 (y v)) := by
          refine add_le_add ((distBound_3 P _ _).trans (hDistStrictBound v)) (le_of_eq ?_)
          rw [ArithmeticGaussianGeometry.resIdentity, ArithmeticProofFramework.RadialMetricAction.distIdentity]
  have spanUniv_33 : ∑ v, ((w.core P).evalEqZero_2 (z' (Function.invFun (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)) (nd v)))).firstMoment = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [hZImpl v, L2Filtration.mulIdentity_2, ((w.core P).submoduleLocEq_2 (y v)).2, hy0 v, mul_zero]
  rw [spanUniv_33, abs_zero, add_zero] at key
  have hK := hA1
  set A₀ := ∑ i, dist (w.A.reduceFiltration P ((z i).Y X)) ((w.core P).evalEqZero_2 (y i)) with hA₀
  have hA0Impl : 0 ≤ A₀ := Finset.sum_nonneg fun i _ => dist_nonneg
  have hs2Impl : ∑ v, ((t : ℝ) * o + 2 + t * dist (w.A.reduceFiltration P ((z v).Y X)) ((w.core P).evalEqZero_2 (y v))) =
      3 * (t * o + 2) + t * A₀ := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  have coeffInProof_52 : dist (w.A.reduceFiltration P (subalgebraInProof_4.saturatedFiltration.fiber (atTopElim ((1 : ℤ), (0 : ℤ)))).shiftByNegFirstMoment)
      (frobeniusLimit (P : ℕ) (Finset.univ.image nd)
        (fun s => (w.core P).evalEqZero_2 (z' (Function.invFun (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)) s))) OnePoint.infty) ≤
      3 * (t * o + 3) + (3 * (t * o + 2) + t * A₀) + 1 / 16 := by
    have := dist_triangle (w.A.reduceFiltration P (subalgebraInProof_4.saturatedFiltration.fiber (atTopElim ((1 : ℤ), (0 : ℤ)))).shiftByNegFirstMoment)
      (w.A.reduceFiltration P (E.ringHomBound (atTopElim ((1 : ℤ), (0 : ℤ)))).shiftByNegFirstMoment)
      (frobeniusLimit (P : ℕ) (Finset.univ.image nd)
        (fun s => (w.core P).evalEqZero_2 (z' (Function.invFun (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)) s))) OnePoint.infty)
    linarith
  have hErrBound := hsdefRpowPosOfPosLe sc tendstoFilter_6
  have hcoe : (((3 * t)⁻¹ : ℝ≥0) : ℝ) = (3 * (t : ℝ))⁻¹ := by push_cast; ring
  rw [hcoe]
  have e : (3 * (t : ℝ))⁻¹ * (3 * (t * o + 3) + (3 * (t * o + 2) + t * A₀) + 1 / 16) =
      2 * o + A₀ / 3 + (5 + 1 / 48) / t := by
    field_simp
    ring
  have h6Impl : (5 + 1 / 48 : ℝ) / t ≤ 6 / t := div_le_div_of_nonneg_right (by norm_num) ht0Impl.le
  calc (3 * (t : ℝ))⁻¹ * dist _ _ ≤ (3 * (t : ℝ))⁻¹ * (3 * (t * o + 3) + (3 * (t * o + 2) + t * A₀) + 1 / 16) :=
        mul_le_mul_of_nonneg_left coeffInProof_52 (by positivity)
    _ = 2 * o + A₀ / 3 + (5 + 1 / 48) / t := e
    _ ≤ A₀ + 2 * o + ResidueFamilyEstimates.oneInProof sc 2 := by linarith

end ArtinLSeries.Filter.ExistsFinZeroSuccOneEqTwoTheory
