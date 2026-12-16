module
public import P.GaloisResidueFamilies.DepthFamilyDistances.ZModLePow
public import P.GaloisPrimeEstimates.ModulusChanges.TotalDegree
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.ScaleParameters.ExistsPrimesTowerConstants
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.LeDivSelfDivDivEqMulDivTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L}

theorem powGtDist (sc : UltrafilterTendstoAtTopRepData) (hω : w.subalgebraInProof sc.ω) (hc : w.algebraMapInProof ≤ sc.T) {x y : w.W.M.F} (hx0 : x.firstMoment = 0)
    (hy0 : y.firstMoment = 0) (hx : w.IsHomogeneousSubalgebraCondition x sc.G sc.G (sc.e / sc.T ^ 2)) (hy : w.IsHomogeneousSubalgebraCondition y sc.G sc.G (sc.e / sc.T ^ 2)) :
    w.IsHomogeneousSubalgebraCondition (x ⊞₂ y) (5 * sc.G) (100 * sc.G ^ 5 / sc.e) (sc.e / sc.T) ∧
      sc.ω.EvalGtNcardCondition sc.e fun P => dist (w.polynomialIdentity P (x ⊞₂ y)) (w.polynomialIdentity P x ⊞₂ w.polynomialIdentity P y) ≤ 2 * sc.e := by
  have hT := sc.tEqLeSelfPowLe
  have hIndepGt := sc.maxBound
  have he := sc.valuePos
  have hLtOfLtOfLeIdentity : 0 < sc.T := by linarith
  have he1 : sc.e ≤ 1 := sc.addLeLog.trans (by rw [div_le_one hLtOfLtOfLeIdentity]; linarith)
  have hG : 100 ≤ sc.G := hT.trans hIndepGt
  have hG0Impl : 0 < sc.G := by linarith
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have hdc : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := w.cardLeAlgebraMap
  have rangeConst : w.algebraMapInProof ≤ sc.G := hc.trans hIndepGt
  have hc0 : 0 ≤ w.algebraMapInProof := by linarith
  set e₀ := sc.e / sc.T ^ 2 with divLeDivOfNonnegRight
  set S : ℝ := 2 * (sc.G + 2) with hSdef
  have he₀ : 0 < e₀ := by positivity
  have hT2Impl : 10000 ≤ sc.T ^ 2 := by nlinarith
  have hOneBound_35 : e₀ ≤ 1 := by rw [divLeDivOfNonnegRight, div_le_one (by positivity)]; linarith
  have hS0 : 0 < S := by rw [hSdef]; positivity
  have hPowEqLeRfl : 2 * S ≤ 5 * sc.G := by rw [hSdef]; linarith
  have frameInProof_2 : S ≤ 3 * sc.G := by rw [hSdef]; linarith
  have hq1Impl : 1 ≤ 2 * S / e₀ := by rw [le_div_iff₀ he₀]; nlinarith
  have hLogNonneg : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg hq1Impl
  have differentiableOnEqExp : Real.log (2 * S / e₀) ≤ 5 * sc.G ^ 3 / sc.e := by
    have h1 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos hq1Impl)
    have h2 : 2 * S / e₀ = 2 * S * sc.T ^ 2 / sc.e := by rw [divLeDivOfNonnegRight, div_div_eq_mul_div]
    have hTT : sc.T ^ 2 ≤ sc.G ^ 2 := pow_le_pow_left₀ hLtOfLtOfLeIdentity.le hIndepGt 2
    have h3 : 2 * S * sc.T ^ 2 ≤ 5 * sc.G ^ 3 := by
      calc 2 * S * sc.T ^ 2 ≤ (5 * sc.G) * sc.G ^ 2 :=
            mul_le_mul hPowEqLeRfl hTT (by positivity) (by positivity)
        _ = 5 * sc.G ^ 3 := by ring
    have h4 : 2 * S * sc.T ^ 2 / sc.e ≤ 5 * sc.G ^ 3 / sc.e := div_le_div_of_nonneg_right h3 he.le
    linarith
  set H : ℝ := 2 * sc.G + w.algebraMapInProof * 2 * S * Real.log (2 * S / e₀) with hPInProof_3
  have hH0 : 0 ≤ H := by rw [hPInProof_3]; positivity
  have hH : H ≤ 27 * sc.G ^ 5 / sc.e := by
    have mvPolynomialInProof_45 : sc.G ≤ sc.G ^ 5 / sc.e := by
      rw [le_div_iff₀ he]
      have : sc.G ≤ sc.G ^ 5 := by
        calc sc.G = sc.G ^ 1 := (pow_one _).symm
          _ ≤ sc.G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    have hm : w.algebraMapInProof * 2 * S ≤ sc.G * (5 * sc.G) := by
      calc w.algebraMapInProof * 2 * S = w.algebraMapInProof * (2 * S) := by ring
        _ ≤ sc.G * (5 * sc.G) := mul_le_mul rangeConst       hPowEqLeRfl (by positivity) hG0Impl.le
    have hb : w.algebraMapInProof * 2 * S * Real.log (2 * S / e₀) ≤ sc.G * (5 * sc.G) * (5 * sc.G ^ 3 / sc.e) :=
      mul_le_mul hm differentiableOnEqExp hLogNonneg (by positivity)
    have hb' : sc.G * (5 * sc.G) * (5 * sc.G ^ 3 / sc.e) = 25 * (sc.G ^ 5 / sc.e) := by ring
    have : 27 * sc.G ^ 5 / sc.e = 27 * (sc.G ^ 5 / sc.e) := by ring
    rw [hPInProof_3]; linarith
  have hΛ : (Fintype.card w.D : ℝ) * (8 * S * (2 : ℝ) ^ 3 * H) / sc.e ^ 3 ≤ sc.ω.Λ := by
    refine le_trans ?_ sc.hPowBound
    have hy : 100 ≤ sc.G / sc.e := hG.trans (le_div_self hG0Impl.le he he1)
    have hnum : (Fintype.card w.D : ℝ) * (8 * S * (2 : ℝ) ^ 3 * H) ≤
        sc.G * (8 * (3 * sc.G) * 8 * (27 * sc.G ^ 5 / sc.e)) := by
      have hinImpl : 8 * S * (2 : ℝ) ^ 3 * H ≤ 8 * (3 * sc.G) * 8 * (27 * sc.G ^ 5 / sc.e) := by
        have : 8 * S * (2 : ℝ) ^ 3 * H = 8 * S * 8 * H := by norm_num
        rw [this]
        have h8Impl : 8 * S * 8 ≤ 8 * (3 * sc.G) * 8 := by linarith
        exact mul_le_mul h8Impl hH hH0 (by positivity)
      exact mul_le_mul (hdc.trans rangeConst) hinImpl (by positivity) hG0Impl.le
    have heq : sc.G * (8 * (3 * sc.G) * 8 * (27 * sc.G ^ 5 / sc.e)) / sc.e ^ 3 =
        5184 * (sc.G ^ 7 / sc.e ^ 4) := by ring
    have h7 : sc.G ^ 7 / sc.e ^ 4 ≤ (sc.G / sc.e) ^ 7 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_of_le_one he.le he1 (by norm_num))
    have memComplSingletonIff : 5184 * (sc.G / sc.e) ^ 7 ≤ (sc.G / sc.e) ^ 20 := by
      have hy0 : 0 ≤ sc.G / sc.e := by linarith
      have h13 : (5184 : ℝ) ≤ (sc.G / sc.e) ^ 13 := by
        calc (5184 : ℝ) ≤ 100 ^ 13 := by norm_num
          _ ≤ (sc.G / sc.e) ^ 13 := pow_le_pow_left₀ (by norm_num) hy 13
      calc 5184 * (sc.G / sc.e) ^ 7 ≤ (sc.G / sc.e) ^ 13 * (sc.G / sc.e) ^ 7 :=
            mul_le_mul_of_nonneg_right h13 (pow_nonneg hy0 7)
        _ = (sc.G / sc.e) ^ 20 := by ring
    calc (Fintype.card w.D : ℝ) * (8 * S * (2 : ℝ) ^ 3 * H) / sc.e ^ 3
        ≤ sc.G * (8 * (3 * sc.G) * 8 * (27 * sc.G ^ 5 / sc.e)) / sc.e ^ 3 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = 5184 * (sc.G ^ 7 / sc.e ^ 4) := heq
      _ ≤ 5184 * (sc.G / sc.e) ^ 7 := by linarith
      _ ≤ _ := memComplSingletonIff
  have hsum := w.spanGtDist (ι := Fin 2) Finset.univ (N := 2) (by simp) (by norm_num) ![x, y]
    (fun _ => 1) sc.ω hω (R₀ := sc.G) (B₀ := sc.G) (e₀ := e₀) (e₁ := sc.e) (S := S)
    (fun i _ => by fin_cases i <;> simpa) (fun i _ => by fin_cases i <;> simpa)
    (fun _ _ => le_rfl) (by linarith) hG0Impl.le he₀ hOneBound_35 he (by rw [hSdef]; push_cast; ring)
    (by push_cast; exact hΛ)
  have prodMulDistribHprod : (boxSum Finset.univ fun i : Fin 2 => (1 : ℝ≥0) • (![x, y] : Fin 2 → w.W.M.F) i) = x ⊞₂ y := by
    rw [ZeroFreeHalfPlane.spanIdentity_67]; simp
  have hSpanUniv_2 : ∀ P, (boxSum Finset.univ fun i : Fin 2 => (1 : ℝ≥0) • w.polynomialIdentity P ((![x, y] : Fin 2 → w.W.M.F) i)) =
      w.polynomialIdentity P x ⊞₂ w.polynomialIdentity P y := fun P => by rw [ZeroFreeHalfPlane.spanIdentity_67]; simp
  obtain ⟨h1, h2⟩ := hsum
  push_cast at h1 h2
  have hDivLeOneIdentity_7 : 40 / sc.T ≤ 1 := by rw [div_le_one hLtOfLtOfLeIdentity]; linarith
  have hE : 40 * e₀ ≤ sc.e / sc.T := by
    rw [divLeDivOfNonnegRight, show 40 * (sc.e / sc.T ^ 2) = sc.e / sc.T * (40 / sc.T) by ring]
    exact mul_le_of_le_one_right (by positivity) hDivLeOneIdentity_7
  have hEImpl : 40 * e₀ ≤ sc.e := hE.trans (div_le_self he.le (by linarith))
  have hHImpl := hH
  rw [hPInProof_3] at hHImpl
  have hfin : 27 * sc.G ^ 5 / sc.e ≤ 100 * sc.G ^ 5 / sc.e :=
    div_le_div_of_nonneg_right (by nlinarith [pow_pos hG0Impl 5]) he.le
  refine ⟨?_, ?_⟩
  · rw [prodMulDistribHprod] at h1
    exact ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w h1 (by linarith) (by linarith) (by linarith)
  · refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω h2 le_rfl fun P _ hP => ?_
    rw [prodMulDistribHprod, hSpanUniv_2] at hP
    linarith
end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.LeDivSelfDivDivEqMulDivTheory
