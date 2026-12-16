import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryEstimates.PrimeResidueTransfer.ArithmeticArithmeticFilter
import P.GaussianGeometryMethod.RandomIntegerVariables.ArithmeticElimInr2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField

private theorem sumBound_57 {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    Ultralimits.eNNRealLeMetric n κ a ≤ n * κ * ∑ j, (a j : ℝ) := by
  unfold Ultralimits.eNNRealLeMetric
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have ha : (0 : ℝ) ≤ a j := (a j).2
  nlinarith [mul_nonneg (mul_nonneg ha hκ) (sub_nonneg.2 hj)]

private theorem filterLeCard_3 (sigmaInProof_5 : NumberFieldPrimesCondition) {A : SubmoduleMaskElimMaskData} (W : Finset A.PrImpl)
    (B : Finset Nat.Primes) : ((W.filter fun P => P.1 ∈ B).card : ℝ) ≤ B.card * A.dim := by
  classical
  have key : (W.filter fun P => P.1 ∈ B).card ≤ B.card * Module.finrank ℚ A.F := by
    have hmaps : ((W.filter fun P => P.1 ∈ B : Finset A.PrImpl) : Set A.PrImpl).MapsTo Sigma.fst B :=
      fun P hP => (Finset.mem_filter.1 (Finset.mem_coe.1 hP)).2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ q ∈ B, ((W.filter fun P => P.1 ∈ B).filter fun P => P.1 = q).card
        ≤ ∑ _q ∈ B, Module.finrank ℚ A.F := Finset.sum_le_sum fun q _ => ?_
      _ = B.card * Module.finrank ℚ A.F := by rw [Finset.sum_const, smul_eq_mul]
    have hinj : Function.Injective (Sigma.mk q : _ → A.PrImpl) := sigma_mk_injective
    refine le_trans (Finset.card_le_card (t := (W.preimage (Sigma.mk q)
      (hinj.injOn)).map ⟨Sigma.mk q, hinj⟩) ?_) ?_
    · rintro ⟨q', τ⟩ hx
      simp only [Finset.mem_filter] at hx
      obtain ⟨⟨hW, -⟩, rfl⟩ := hx
      exact Finset.mem_map_of_mem _ (Finset.mem_preimage.2 hW)
    · rw [Finset.card_map]
      exact (sigmaInProof_5 A.F).1 q _
  unfold SubmoduleMaskElimMaskData.dim
  exact_mod_cast key

private theorem expLePow_11 {t J : ℝ} (hJImpl : 100 ≤ J) (hexpImpl : Real.exp (-t) ≤ J⁻¹) :
    100 * Real.exp (-10 * t) ≤ J ^ (-1 / 3 : ℝ) := by
  have hIdealEqBy : 0 < J := by linarith
  have hInvNonnegIdentity_5 : 0 ≤ J⁻¹ := inv_nonneg.2 hIdealEqBy.le
  have hJi : J⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hJImpl
  have e1 : Real.exp (-10 * t) = Real.exp (-t) ^ 10 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e2 : Real.exp (-t) ^ 10 ≤ J⁻¹ ^ 10 := pow_le_pow_left₀ (Real.exp_pos _).le hexpImpl 10
  have e3Impl : 100 * J⁻¹ ^ 10 ≤ J⁻¹ :=
    calc 100 * J⁻¹ ^ 10 = 100 * (J⁻¹ * J⁻¹ ^ 9) := by ring
      _ ≤ 100 * (J⁻¹ * (1 / 100) ^ 9) := by gcongr
      _ ≤ J⁻¹ := by linarith
  have e4 : J⁻¹ ≤ J ^ (-1 / 3 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [e1]
  linarith

private theorem powBoundInProof_120 {J : ℝ} (hJImpl : 4 ≤ J) : J ^ 5 ≤ J ^ (11 / 2 : ℝ) / 2 := by
  have hIdealEqBy : 0 < J := by linarith
  have hsJImpl : 2 ≤ √J := (Real.le_sqrt (by norm_num) hIdealEqBy.le).2 (by linarith)
  have e : J ^ (11 / 2 : ℝ) = J ^ 5 * √J := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hIdealEqBy]
    congr 1
    norm_num
  rw [e]
  nlinarith [pow_pos hIdealEqBy 5]

private theorem numberFieldNonneg {t U n : ℝ} (hU : 100 ≤ U) (hMulLeU_2 : 10 * n ≤ U) (hUt : U ^ 60 ≤ t) :
    4 / t ^ 3 + 2 / t ^ 4 + √(2 * n) / t ^ 2 ≤ 1 / (2 * U ^ 5) := by
  have hInfinitePlaceIdentity_2 : 0 < U := by linarith
  have extInProof : 1 ≤ U := by linarith
  have ht1Impl : 1 ≤ t := (one_le_pow₀ extInProof).trans hUt
  have htposImpl : 0 < t := by linarith
  have hsq : √(2 * n) ≤ U :=
    Real.sqrt_le_iff.2
      ⟨hInfinitePlaceIdentity_2.le, (show 2 * n ≤ U by linarith).trans (le_self_pow₀ extInProof (by norm_num))⟩
  have e1 : 4 / t ^ 3 ≤ 4 / t :=
    div_le_div_of_nonneg_left (by norm_num) htposImpl (le_self_pow₀ ht1Impl (by norm_num))
  have e2 : 2 / t ^ 4 ≤ 2 / t :=
    div_le_div_of_nonneg_left (by norm_num) htposImpl (le_self_pow₀ ht1Impl (by norm_num))
  have e3Impl : √(2 * n) / t ^ 2 ≤ U / t :=
    div_le_div₀ hInfinitePlaceIdentity_2.le hsq htposImpl (le_self_pow₀ ht1Impl (by norm_num))
  have hPowEqLeSelfPow_43 : (4 : ℝ) ≤ U ^ 54 := by linarith [le_self_pow₀ extInProof (by norm_num : 54 ≠ 0)]
  have h5 : 0 < U ^ 5 := pow_pos hInfinitePlaceIdentity_2 5
  have f1 : (6 + U) * (2 * U ^ 5) ≤ 4 * U ^ 6 := by
    have e : U ^ 6 = U * U ^ 5 := by ring
    rw [e]
    nlinarith
  have f2 : 4 * U ^ 6 ≤ U ^ 60 :=
    calc 4 * U ^ 6 ≤ U ^ 54 * U ^ 6 := mul_le_mul_of_nonneg_right hPowEqLeSelfPow_43 (by positivity)
      _ = U ^ 60 := by ring
  have e4 : (6 + U) / t ≤ 1 / (2 * U ^ 5) := by
    rw [div_le_div_iff₀ htposImpl (by positivity)]
    linarith
  have e5 : 4 / t + 2 / t + U / t = (6 + U) / t := by ring
  linarith

private theorem exceptionalLeLogHeight {t U n κ l J V z M : ℝ} (hU : 100 ≤ U) (hMulLeU_2 : 10 * n ≤ U) (hUt : U ≤ t)
    (hValueNonneg_22 : 0 ≤ κ) (hκ : κ ≤ 2 / 5 * l ^ 2) (hJImpl : 0 ≤ J) (hV : 1 ≤ V) (hz0Impl : 0 ≤ z)
    (hzUImpl : z ≤ V * J / U ^ 4) (hM : M ≤ n * κ * z) :
    (1 + 3 / √t) * M + l ^ 2 * J / t ^ 13 ≤ l ^ 2 * (V * J) / U ^ 3 / 2 := by
  have hInfinitePlaceIdentity_2 : 0 < U := by linarith
  have ht1Impl : 1 ≤ t := by linarith
  have htposImpl : 0 < t := by linarith
  have hVJ : l ^ 2 * J / t ^ 13 ≤ l ^ 2 * (V * J) / t ^ 13 := by
    gcongr
    nlinarith
  suffices h : (1 + 3 / √t) * M + l ^ 2 * (V * J) / t ^ 13 ≤ l ^ 2 * (V * J) / U ^ 3 / 2 by linarith
  have hJImpl : 0 ≤ V * J := by positivity
  set X : ℝ := l ^ 2 * (V * J) with hX
  have hClosedBallMembership : 0 ≤ X := by positivity
  have hY0Impl : 0 ≤ X / U ^ 3 := by positivity
  have hNNRealEqBy : 3 ≤ √t := (Real.le_sqrt (by norm_num) htposImpl.le).2 (by linarith)
  have hLogIdentity_29 : 0 ≤ 1 + 3 / √t := by positivity
  have hfac : 1 + 3 / √t ≤ 2 := by
    have : 3 / √t ≤ 1 := (div_le_one (by linarith)).2 hNNRealEqBy
    linarith
  have hCoefBound : n * κ * z ≤ 1 / 25 * (X / U ^ 3) :=
    calc n * κ * z ≤ (U / 10 * (2 / 5 * l ^ 2)) * (V * J / U ^ 4) :=
          mul_le_mul (mul_le_mul (by linarith) hκ hValueNonneg_22 (by positivity)) hzUImpl hz0Impl (by positivity)
      _ = 1 / 25 * (X / U ^ 3) := by rw [hX]; field_simp; ring
  have hLamEqZeroLe : 50 * U ^ 3 ≤ t ^ 13 :=
    calc 50 * U ^ 3 ≤ U * U ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = U ^ 4 := by ring
      _ ≤ t ^ 4 := pow_le_pow_left₀ hInfinitePlaceIdentity_2.le hUt 4
      _ ≤ t ^ 13 := pow_le_pow_right₀ ht1Impl (by norm_num)
  have hMonomialIdentity_2 : X / t ^ 13 ≤ 1 / 50 * (X / U ^ 3) :=
    calc X / t ^ 13 ≤ X / (50 * U ^ 3) := div_le_div_of_nonneg_left hClosedBallMembership (by positivity) hLamEqZeroLe
      _ = 1 / 50 * (X / U ^ 3) := by ring
  have h1 : (1 + 3 / √t) * M ≤ (1 + 3 / √t) * (1 / 25 * (X / U ^ 3)) :=
    mul_le_mul_of_nonneg_left (hM.trans hCoefBound) hLogIdentity_29
  have h2 : (1 + 3 / √t) * (1 / 25 * (X / U ^ 3)) ≤ 2 * (1 / 25 * (X / U ^ 3)) :=
    mul_le_mul_of_nonneg_right hfac (by positivity)
  linarith

theorem dsimpPar : ArithmeticAllDegreesFormCondition_51 := by
  classical
  intro sigmaInProof_5 realInProof_89 logNonneg_4 A n S₀ S b C Q V U p j₀ J t G Ω hpre z hz j Z hZImpl
  dsimp only [expLogFinrank, LiftData.h, LiftData.ε]
  obtain ⟨-, -, hexpImpl, ⟨hLogNonneg_6, -, -⟩, -, -, -, -, -, -, -, -⟩ := logNonneg_4 hpre
  obtain ⟨hzt, -, hzUImpl⟩ := (realInProof_89 A.F n Q V U p j₀ J t G hpre.par).1 z hz
  obtain ⟨hParIdentity_2, -, hNLeQ, hParIdentity, hUt⟩ := hpre.par.hLe_4
  have mvPowerSeriesPderiv_2 : Q ^ 100 ≤ U := (Nat.le_mul_of_pos_right _ (by omega)).trans hLogNonneg_6
  have hMulLeU_2 : 10 * n ≤ U :=
    calc 10 * n ≤ Q * Q := Nat.mul_le_mul (by omega) hNLeQ
      _ = Q ^ 2 := (sq Q).symm
      _ ≤ Q ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ U := mvPowerSeriesPderiv_2
  have hleInProof : Q ≤ Q ^ 100 := Nat.le_self_pow (by norm_num) Q
  have hSigma : (100 : ℝ) ≤ U := by exact_mod_cast (show 100 ≤ U by omega)
  have extInProof : (1 : ℝ) ≤ U := by linarith
  have hMulIdentity_199 : 10 * (n : ℝ) ≤ U := by exact_mod_cast hMulLeU_2
  have hLeSelfPowIdentity_12 : (U : ℝ) ≤ t := (le_self_pow₀ extInProof (by norm_num)).trans hUt
  have ht1Impl : (1 : ℝ) ≤ t := by linarith
  have hKW : E.WidthExponentTheory.maxInProof_5 n * 530 ≠ 0 := by unfold E.WidthExponentTheory.maxInProof_5; omega
  have htJ : t ≤ J := (le_self_pow₀ ht1Impl hKW).trans hpre.par.level.2.1
  have hSigma_2 : (100 : ℝ) ≤ J := by linarith
  have hIdealEqBy : (0 : ℝ) < J := by linarith
  set a : Unit × Fin n → ℝ≥0 := Pi.single ((), j) 1 with ha
  have hsum : ∑ x, (a x : ℝ) = 1 := by
    rw [← NNReal.coe_sum, ha, Finset.sum_pi_single']
    simp
  have hcnImpl : (Fintype.card Unit : ℝ) * n ≤ t ^ 7 := by
    rw [Fintype.card_unit, Nat.cast_one, one_mul]
    exact (show (n : ℝ) ≤ t by linarith).trans (le_self_pow₀ ht1Impl (by norm_num))
  have hst : ∑ x, (a x : ℝ) ≤ t ^ 3 := by rw [hsum]; exact one_le_pow₀ ht1Impl
  have hSizesIdentity : z ∈ S₀.sizes := by rw [hpre.sizes]; exact hz
  obtain ⟨y₀, onePointData, cInProof_3, -, hD, hunitInProof_4⟩ := E.InlCondition.arithmeticArithmeticFilter.2 S₀ b C J t Z (fun _ => z) 0 a hpre.num
    hpre.factorialBound (fun _ => ⟨hSizesIdentity, E.arithmeticElimInr.2.1 Z _ 0 hZImpl ()⟩) (Real.rpow_nonneg hIdealEqBy.le _) hcnImpl hst
  obtain ⟨hHDBGt_2, hHDBGt, hD'⟩ := S.bGt.box.ext y₀ _ onePointData cInProof_3
  have hlam : S.lam = S₀.lam := hpre.above.eq.2.2.2.1
  refine ⟨A.B.derivationInProof_8 y₀, _, ⟨hHDBGt_2, hHDBGt, hD'.trans ?_⟩, ?_⟩
  · rw [hlam]
    have hz0Impl : 0 ≤ z := (sq_nonneg t).trans hzt
    have hENNRealGt : ∑ α : Unit, Ultralimits.eNNRealLeMetric n S₀.κ (fun j' => a (α, j')) * z ≤ n * S₀.κ * z := by
      rw [Fintype.sum_unique]
      have h1 : ∑ j', (a ((default : Unit), j') : ℝ) = 1 := by
        rw [← hsum, Fintype.sum_prod_type, Fintype.sum_unique fun x : Unit => ∑ y, (a (x, y) : ℝ)]
      have h2 := sumBound_57 S₀.hValueNonneg_3 (fun j' => a ((default : Unit), j'))
      rw [h1, mul_one] at h2
      exact mul_le_mul_of_nonneg_right h2 hz0Impl
    have hV1 : (1 : ℝ) ≤ V := by exact_mod_cast (show 1 ≤ V by omega)
    exact hD.trans (exceptionalLeLogHeight hSigma hMulIdentity_199 hLeSelfPowIdentity_12 S₀.hValueNonneg_3
      (hpre.num.zilberPinkHeightsIdentity.2.1.trans hpre.num.zilberPinkHeightsIdentity.2.2.2) hIdealEqBy.le hV1 hz0Impl hzUImpl hENNRealGt)
  · obtain ⟨B, hBcard, hB⟩ := hunitInProof_4
    refine ⟨S.W.filter fun P => P.1 ∈ B, ?_, fun P hP logHeightInProof_8 => ⟨?_, fun H hH => ?_⟩⟩
    · have hdim : (0 : ℝ) ≤ A.dim := zero_le_one.trans A.one_le_dim
      calc ((S.W.filter fun P => P.1 ∈ B).card : ℝ) ≤ B.card * A.dim :=
            filterLeCard_3 sigmaInProof_5 S.W B
        _ ≤ J ^ 5 * A.dim := mul_le_mul_of_nonneg_right hBcard hdim
        _ ≤ J ^ (11 / 2 : ℝ) / 2 * A.dim :=
            mul_le_mul_of_nonneg_right (powBoundInProof_120 (by linarith)) hdim
    · unfold MatrixCondition_2 OrthonormalCondition
      rw [linearIndependent_unique_iff]
      intro h
      have h1 := congrFun h ()
      simp at h1
    · have hP₀ : P.1 ∈ S₀.W := hpre.above.mem P hP
      have hMemInsertOfMemIdentity : P.1 ∉ B := fun h => logHeightInProof_8 (Finset.mem_filter.2 ⟨hP, h⟩)
      have hZModConditionIdentity : E.ZModCondition ((P.1 : ℕ) ^ n) Z H (J ^ (-1 / 3 : ℝ)) :=
        ⟨hH.1, hH.2.trans (expLePow_11 hSigma_2 hexpImpl)⟩
      have h1 : dist (A.A₀.reduceFiltration P.1 y₀) (S₀.ζ P.1 H a) ≤
          S₀.lam * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + ∑ x, (a x : ℝ)) / t ^ 4) :=
        hB P.1 hP₀ hMemInsertOfMemIdentity H hZModConditionIdentity
      have h2 : dist (S₀.ζ' P.1 H a) (S₀.ζ P.1 H a) ≤ S₀.eXImpl * ∑ x, (a x : ℝ) :=
        S₀.isOpenMemTarget P.1 hP₀ H a hH.1
      have hptImpl : S.mvPolynomialEqAeval (fun _ _ => (1 : A.idealMvPowerSeries)) a P H = S₀.ζ' P.1 H a := by
        have hmat : (Matrix.of fun (_ : Unit) (_ : Unit) => P.2 (1 : A.idealMvPowerSeries)) = 1 := by
          ext
          simp
        rw [SubReadSurjReadData.mvPolynomialEqAeval, hmat, (S.cont P hP).matrixNeZero.base H a hH.1, hpre.above.zeta]
      rw [SubmoduleMaskElimMaskData.resIdentity_27, hptImpl, hlam]
      have h1Impl : dist (A.A₀.reduceFiltration P.1 y₀) (S₀.ζ P.1 H a) ≤ S₀.lam * (4 / t ^ 3 + 2 / t ^ 4) :=
        h1.trans_eq (by rw [← Finset.sum_div, hsum]; ring)
      rw [hsum, mul_one] at h2
      have hX : S₀.eXImpl ≤ √(2 * n) * S₀.lam / t ^ 2 := hpre.num.eXImpl.2
      have hL0Impl : (0 : ℝ) ≤ S₀.lam := S₀.lam.2
      have key := mul_le_mul_of_nonneg_left (numberFieldNonneg hSigma hMulIdentity_199 hUt) hL0Impl
      have e : (S₀.lam : ℝ) * (4 / t ^ 3 + 2 / t ^ 4 + √(2 * (n : ℝ)) / t ^ 2) =
          S₀.lam * (4 / t ^ 3 + 2 / t ^ 4) + √(2 * n) * S₀.lam / t ^ 2 := by ring
      have e' : (S₀.lam : ℝ) * (1 / (2 * (U : ℝ) ^ 5)) = S₀.lam / (U : ℝ) ^ 5 / 2 := by ring
      have h3 := dist_triangle (A.A₀.reduceFiltration P.1 y₀) (S₀.ζ P.1 H a) (S₀.ζ' P.1 H a)
      rw [dist_comm (S₀.ζ P.1 H a)] at h3
      linarith only [h1Impl, h2, hX, key, e, e', h3]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
