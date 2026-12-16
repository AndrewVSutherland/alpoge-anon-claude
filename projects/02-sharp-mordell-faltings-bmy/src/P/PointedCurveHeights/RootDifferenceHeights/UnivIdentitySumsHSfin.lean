import P.PointedCurveHeights.RootDifferenceHeights.MahlerMeasurePrimeFactors
import P.PointedCurveHeights.RootDifferenceHeights.IoiProdNonneg
import P.PointedCurveHeights.RootDifferenceHeights.CoeffCondition
import P.PointedCurveHeights.RootDifferenceHeights.PointsCondition
import P.PointedCurveHeights.RootDifferenceHeights.SumsPoints
import P.PointedCurveHeights.RootDifferenceHeights.Bound
import P.PointedCurveHeights.RootDifferenceHeights.ZMemRange
import P.PointedCurveHeights.RootDifferenceHeights.MaxHdisc
import P.PointedCurveHeights.RootDifferenceHeights.DenNzHomogenize
import P.PointedCurveHeights.RootDifferenceHeights.DiscrHsize
import P.PointedCurveHeights.RootDifferenceHeights.UniformCondition
import P.PointedCurveHeights.RootDifferenceHeights.LeadingCoeffMvPolynomial
import P.PointedCurveHeights.RootDifferenceHeights.DiscrHroots
import P.PointedCurveHeights.RootDifferenceHeights.HrootsInjective
import P.PointedCurveHeights.RootDifferenceHeights.HeightOneSpectrumNatGenerator
import P.PointedCurveHeights.RootDifferenceHeights.AlgebraMapLogHeightZero
import P.PointedCurveHeights.RootDifferenceHeights.SumsHSfin
import P.PointedCurveHeights.RootDifferenceHeights.PointsCondition2
import P.PointedCurveHeights.RootDifferenceHeights.HstabIsUnramifiedInIffForall
import P.PointedCurveHeights.RootDifferenceHeights.EqZeroOrPos
import P.PointedCurveHeights.RootDifferenceHeights.MaxMapZero
import P.PointedCurveHeights.RootDifferenceHeights.HmUnderHspanUnder
import P.PointedCurveHeights.RootDifferenceHeights.LiftConditionCondition

noncomputable section

namespace Arithmetic.MilnorWood.TupleHeightInequality

open NumberField Height Module Polynomial Arithmetic.V.EffectiveForm
open CoversAndRothBounds

namespace univIdentitySumsHSfin

theorem bStrictBound_2 {G : ℕ → ℕ} (hG : V.EffectiveForm.ValuationCondition G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_add_of_pos_right two_pos)
    (Nat.le_self_pow (by omega) _)) (hG.2 b)

theorem monotoneGtPow {G : ℕ → ℕ} (hG : V.EffectiveForm.ValuationCondition G) (b : ℕ) : Monotone fun n => G^[n] b := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [Function.iterate_succ_apply']
  exact (bStrictBound_2 hG _).le

theorem cardBound_9 {g d : ℕ} (hd : d ≤ g) : 2 * g * d ^ d ≤ (g + 2) ^ (g + 2) := by
  have h1 : d ^ d ≤ (g + 2) ^ g :=
    le_trans (Nat.pow_le_pow_left (by omega) d) (Nat.pow_le_pow_right (by omega) hd)
  have h2 : 2 * g ≤ (g + 2) ^ 2 := by nlinarith
  calc 2 * g * d ^ d ≤ (g + 2) ^ 2 * (g + 2) ^ g := Nat.mul_le_mul h2 h1
    _ = (g + 2) ^ (g + 2) := by ring

theorem logBound_5 {G G' : ℕ → ℕ} (hL : V.EffectiveForm.Lift G G') {g d : ℕ} (hd : d ≤ g) {ε : ℝ}
    (hSubMemPow : ε ≤ 1) :
    (1 + ε) * g * Real.log ((d : ℝ) ^ d) + |((G (G g) : ℕ) : ℝ)| ≤ G' g := by
  have hG := hL.1
  have differentiableOnEqExp : Real.log ((d : ℝ) ^ d) ≤ (d : ℝ) ^ d := Real.log_le_self (by positivity)
  have hn : 2 * g * d ^ d ≤ G (G g) :=
    le_trans (cardBound_9 hd) (le_trans (hG.2 g) (bStrictBound_2 hG _).le)
  have hn' : ((2 * g * d ^ d : ℕ) : ℝ) ≤ (G (G g) : ℝ) := by exact_mod_cast hn
  push_cast at hn'
  have h2 : 2 * G (G g) ≤ G (G (G g)) := by
    have := hG.2 (G (G g))
    have h3 : 2 * G (G g) ≤ (G (G g) + 2) ^ (G (G g) + 2) := by
      calc 2 * G (G g) ≤ (G (G g) + 2) ^ 2 := by nlinarith
        _ ≤ (G (G g) + 2) ^ (G (G g) + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hPowEqLeTrans_5 : G^[3] g ≤ G^[99] g := monotoneGtPow hG g (by norm_num)
  have h4 : G (G (G g)) ≤ G' g := le_trans hPowEqLeTrans_5 (hL.2 g)
  have h4Impl : ((2 * G (G g) : ℕ) : ℝ) ≤ (G' g : ℝ) := by exact_mod_cast le_trans h2 h4
  push_cast at h4Impl
  rw [abs_of_nonneg (by positivity)]
  have e1 : (1 + ε) * g * Real.log ((d : ℝ) ^ d) ≤ 2 * g * (d : ℝ) ^ d := by
    have hAlgebraMapNeZero : 0 ≤ Real.log ((d : ℝ) ^ d) := by
      rcases Nat.eq_zero_or_pos d with rfl | hd0Impl
      · simp
      · exact Real.log_nonneg (one_le_pow₀ (by exact_mod_cast hd0Impl))
    have hg0 : (0 : ℝ) ≤ g := by positivity
    calc (1 + ε) * g * Real.log ((d : ℝ) ^ d) ≤ 2 * g * Real.log ((d : ℝ) ^ d) := by
          apply mul_le_mul_of_nonneg_right _ hAlgebraMapNeZero
          nlinarith
      _ ≤ 2 * g * (d : ℝ) ^ d := mul_le_mul_of_nonneg_left differentiableOnEqExp (by positivity)
  linarith

theorem logNonneg_69 {F : Type} [Field F] [NumberField F] (S : Set (FinitePlace F)) :
    0 ≤ primeSum S + Real.log |(NumberField.discr F : ℝ)| := by
  have h1 : 0 ≤ primeSum S :=
    finsum_nonneg fun w => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have h2 : (1 : ℝ) ≤ |(NumberField.discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
  linarith [Real.log_nonneg h2]

end univIdentitySumsHSfin

theorem univIdentitySumsHSfin : LiftConditionCondition_8 := by
  intro G G' hL hP g d hd
  have hG := hL.1
  have hmonicInProof := univIdentity_4
  have himageInProof := sumsHSfin (AbelianHeights.hspanUnder AbelianHeights.subgroupSubgroup
    AbelianHeights.differentIdealDifferentIdealNeBot AbelianHeights.algebraMapUnder AbelianHeights.hmUnder) hmonicInProof
  have hgood := pointsCondition_2 hrootsInjective hmonicInProof
  have hIsUnramifiedInEqBy := hstabIsUnramifiedInIffForall
  have fIdentity := algebraMapLogHeightZero
  have hgg : g ≤ G g := (univIdentitySumsHSfin.bStrictBound_2 hG g).le
  have hdegImpl : g * d ^ d ≤ G g := by
    have := univIdentitySumsHSfin.cardBound_9 hd
    have := hG.2 g
    nlinarith [Nat.zero_le (g * d ^ d)]
  set ε' : ℝ := 1 / ((G g : ℕ) + 1 : ℝ) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hSubMemPow_2 : ε' ≤ 1 := by
    rw [hε', div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg (G g) : (0 : ℝ) ≤ _)]
  have hLe_73 : ε' ≤ 1 / ((g : ℝ) + 1) := by
    rw [hε']
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hgg 1
  have hB' : ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ g * d ^ d →
      ∀ y : Fin d → L, Function.Injective y →
        diffHeight y ≤ (1 + ε') * (primeSum (finitePlace y) + Real.log |(NumberField.discr L : ℝ)|) +
          ((G (G g) : ℕ) : ℝ) := by
    intro L _ _ hL y hy
    exact hP (G g) d (le_trans hd hgg) L (le_trans hL hdegImpl) y hy
  intro F E _ _ _ _ _ hF f α hinj hf
  classical
  have hprodImpl : (∏ i, (X - C (α i))).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hne' : f ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hf
    exact hprodImpl.ne_zero hf.symm
  have oneLeExpExp : f.rootSet E = Set.range α := by
    ext x
    rw [mem_rootSet_of_ne hne', aeval_def, eval₂_eq_eval_map, hf, eval_prod,
      Finset.prod_eq_zero_iff]
    simp [sub_eq_zero, eq_comm]
  set K : IntermediateField F E := IntermediateField.adjoin F (f.rootSet E) with hK
  have hmem : ∀ i, α i ∈ K := fun i => IntermediateField.subset_adjoin F _ (oneLeExpExp ▸ ⟨i, rfl⟩)
  let β : Fin d → K := fun i => ⟨α i, hmem i⟩
  have hInjectiveEqSubtype_4 : Function.Injective β := fun i j h => hinj (congrArg Subtype.val h)
  have : NumberField K := NumberField.of_intermediateField K
  have : IsSplittingField F K f := IntermediateField.adjoin_rootSet_isSplittingField
    (by rw [hf]; exact Splits.prod fun i _ => Splits.X_sub_C _)
  have hCDistinct : f.map (algebraMap F K) = ∏ i, (X - C (β i)) := by
    apply map_injective (algebraMap K E) (algebraMap K E).injective
    rw [map_map, ← IsScalarTower.algebraMap_eq, hf, Polynomial.map_prod]
    simp [β]
  have : IsGalois F K := IsGalois.of_separable_splitting_field (p := f)
    ((separable_map (algebraMap F K)).1 (by rw [hCDistinct]; exact separable_prod_X_sub_C_iff.2 hInjectiveEqSubtype_4))
  have htop : IntermediateField.adjoin F (Set.range β) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    change IntermediateField.adjoin F (Set.range α) = K
    rw [← oneLeExpExp]
  have hmainImpl := CoversAndRothBounds.pointsCondition_7.finrankLeFinitePlace hmonicInProof himageInProof hgood hIsUnramifiedInEqBy hε'0 hB' hF f β hInjectiveEqSubtype_4
    hCDistinct htop
  have hh : diffHeight α = finrank K E * diffHeight β := by
    unfold diffHeight
    rw [← fIdentity K E (Fin d × Fin d)]
    congr 1
  have : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite ℚ K E
  have hm : (0 : ℝ) < finrank K E := by exact_mod_cast Module.finrank_pos
  rw [hh, ← Module.finrank_mul_finrank F K E, Nat.cast_mul, mul_comm (finrank F K : ℝ),
    mul_div_mul_left _ _ hm.ne']
  have hc := univIdentitySumsHSfin.logBound_5 hL hd hSubMemPow_2
  have hs := univIdentitySumsHSfin.logNonneg_69 (F := F) {w : FinitePlace F | ¬ MvPolynomialSubtypeCondition f w}
  have hx := mul_le_mul_of_nonneg_right hLe_73 hs
  nlinarith

end Arithmetic.MilnorWood.TupleHeightInequality
