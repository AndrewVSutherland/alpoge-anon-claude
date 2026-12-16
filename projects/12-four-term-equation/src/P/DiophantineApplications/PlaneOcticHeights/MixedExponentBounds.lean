import P.DiophantineApplications.DirectionalValuations.CurvesLevelSeven
import P.DiophantineApplications.PolynomialValueRadicals.NatAbsBound
import P.DiophantineApplications.PolynomialValueRadicals.PowIdentity
import P.EffectiveVojtaInequality.ModelProximityRelations.PrimrecNatAdd
import P.EffectiveVojtaInequality.RestrictionOfScalars.AbcStatementComputableRelativeAbc
import P.EffectiveLogDerivatives.AckermannBounds.VojtaBoundBlockSize
import P.DiophantineApplications.PolynomialValueRadicals.Corollaries4
import P.DiophantineApplications.BoundedHeightCurvePoints.ArithmeticEffectiveForm
import P.DiophantineApplications.BoundedHeightCurvePoints.AdjoinSimpleGen
import P.DiophantineApplications.CrossRatioHeights.HGFinrank
import P.DiophantineApplications.PolynomialValueRadicals.AddGt
import P.DiophantineApplications.PolynomialValueRadicals.NumberFieldBoxConditionCondition
import P.DiophantineApplications.PolynomialValueRadicals.PowEqUniv
import P.DiophantineApplications.PlaneOcticHeights.ExpInjWithZero
import P.DiophantineApplications.PolynomialValueRadicals.Reduce
import P.DiophantineApplications.PolynomialValueRadicals.CenterInvariant
import P.DiophantineApplications.PolynomialValueRadicals.InitIrreducible
import P.DiophantineApplications.PolynomialValueRadicals.ExpLeY
import P.DiophantineApplications.PolynomialValueRadicals.ConstantZero
import P.DiophantineApplications.PolynomialValueRadicals.MultiplicativeOfAdd
import P.DiophantineApplications.PolynomialValueRadicals.Submodule
import P.DiophantineApplications.PolynomialValueRadicals.ExistsLift
import P.DiophantineApplications.PolynomialValueRadicals.ReduceFinMkHWW
import P.DiophantineApplications.PolynomialValueRadicals.MapDvdInductionOn
import P.DiophantineApplications.PolynomialValueRadicals.ArithmeticCondition
import P.DiophantineApplications.PolynomialValueRadicals.LeRflPowNeZero
import P.DiophantineApplications.PolynomialValueRadicals.ISupNonnegOfNonnegHomClassArchAbsVal
import P.DiophantineApplications.PolynomialValueRadicals.CountCondition

namespace Arithmetic.SubIffFamCondition
open Arithmetic.V.EffectiveForm Corollaries Arithmetic.LevelSeven Arithmetic.LevelSeven.Field VojtaEffective.ClosedImpl NumberField IsDedekindDomain Height Module

theorem sumEqZero_48 {R : Type} [Field R] {u : Fin 4 → R} (h : TwoAdicEighthPowers.BoxCondition_2 u) : ∑ i, u i = 0 := by
  obtain ⟨σ, α, A, B, C, E, a, h0, h1, h2, h3, e, e'⟩ := h
  have p : ∀ x y : R, x ^ 8 + y ^ 8 =
      (x ^ 2 + y ^ 2) ^ 4 - 4 * (x * y) ^ 2 * (x ^ 2 + y ^ 2) ^ 2 + 2 * (x * y) ^ 4 := fun x y => by ring
  have p1 := p A B
  have p2 := p C E
  rw [e] at p1
  rw [e'] at p2
  rw [← Equiv.sum_comp σ, Fin.sum_univ_four]
  linear_combination p1 - p2 - h0 - h1 + h2 + h3 + ((C * E) ^ 4 - (A * B) ^ 4) * a

def factorialInProof_11 : ℕ → ℕ := jump^[2] fun b => (b + 2) ^ (b + 2)

theorem ackBound_47 (b : ℕ) : factorialInProof_11 b ≤ ack 12 b :=
  (jumpLeAck ExplicitInequalitiesImpl.powLeAck_8 2 b).trans ((ExplicitInequalitiesImpl.ackBound_23 6 5 b).trans (ExplicitInequalitiesImpl.ackBound_38 7 b 5))

theorem explicitInequalitiesGtJump {G : ℕ → ℕ} (h : ValuationCondition G) :
    ExplicitInequalitiesImpl.MvPolynomialCardCondition_15 (jump^[2] G) ∧ PlaceValuationSubringCondition fun m => jump^[2] G m * (2 * m + 3) :=
  have j0Impl : ClosedConditionDimCondition 1 G (jump^[1] G) := ⟨h, fun _ => le_rfl⟩
  have j1Impl : ClosedConditionDimCondition 1 (jump^[1] G) (jump^[2] G) := ⟨h.valuationConditionEffectiveForm 1, fun _ => le_rfl⟩
  ⟨IntegralPointsOnCurves.hcardCard_5 _ _ j1Impl (Curves.hGFinrank _ _ j0Impl.lift) (IntegralPointsOnCurves.arithmeticEffectiveForm_2 _ _ j0Impl.lift),
    addGt_108 (h.valuationConditionEffectiveForm 2).1 (Curves.hGFinrank _ _ j1Impl.lift)⟩

theorem rootIff_3 : ArithmeticCondition_3 ackInProof_2 (atSum ackInProof_2) factorialInProof_11 (fun m => factorialInProof_11 m * (2 * m + 3))
    (corollariesInProof_48 corollariesInProof_24 corollariesInProof_27 E.A0Impl) :=
  have j := explicitInequalitiesGtJump (G := fun b => (b + 2) ^ (b + 2)) ⟨fun a b h =>
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)), fun _ => le_rfl⟩
  countCondition _ _ _ _ _ (corollariesInProof_334 ackInProof_14.2.2.1) (arithmeticLevelSeven_2 (corollariesInProof_85 abcStatementRelativeInequalityAt_4)) j.1 j.2 letIToAlgebra_4
    sumUnivFourInl totalDegreeSum hcountCountable localInProof_3 (andAssoc polynomialMvPolynomial_2 corollariesCurvesArithmeticHstep curvesLevelSeven) fieldInfCoeffFinsupp
    hGGAsSum hformRec hfHg toAlgebraCount leRflPowNeZero numberFieldArithmetic

theorem ackIdentity_3 : ackInProof_2 3 = ack 12 8 := congrArg (ack 12) (rfl : 3 + 5 = 8)

theorem arithmeticRoth_102 : NumberFieldBoxConditionCondition :=
  impRightLeTrans ackBound_47 (fun d n => (E.towerBoundInProof_4 d n).trans (towerLeAck 9 _)) ackIdentity_3
    (fun d => congrArg (ack 12) (by omega : 3 + d + 5 = d + 8)) rootIff_3

theorem corollariesInProof_398 : NumberFieldHeightOneSpectrum_43 := equivIdentityAlgebraMap _ (arithmeticLevelSeven_2 (corollariesInProof_85 abcStatementRelativeInequalityAt_4))

theorem boxConditionLeAck (F : Type) [Field F] [NumberField F] (s : Fin 4 → F) (h : IsNondegenerateZeroSum s) :
    (TwoAdicEighthPowers.BoxCondition_2 fun i => algebraMap F (AlgebraicClosure F) (s i)) ∨
      logHeight s ≤ ack 13 28 * countHeightOneSpectrum s + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|) :=
  arithmeticRoth_102 F s h

theorem rootIff_19 : Field.ContainsSpecialLinearTopCondition := heightOneSpectrumSupport_2 _ _ _ _ _ rootIff_3 corollariesInProof_398

theorem boxConditionLeAck_2 (F : Type) [Field F] [NumberField F] (N : ℕ) (hN : 7 ≤ N) (c x : Fin 4 → F)
    (h : IsNondegenerateZeroSum fun i => c i * x i ^ N) :
    (TwoAdicEighthPowers.BoxCondition_2 fun i => algebraMap F (AlgebraicClosure F) (c i * x i ^ N)) ∨ logHeight (fun i => c i * x i ^ N) ≤
      ack 13 28 * (count fun v : HeightOneSpectrum (𝓞 F) => ∃ i, v.valuation F (c i) ≠ 1) +
        ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|) :=
  (boxConditionLeAck F _ h).imp_right fun a => a.trans (add_le_add (mul_le_mul_of_nonneg_left (by
    simpa only [div_one] using countNeOne (t := 1) hN fun i => (div_one _).trans_ne (h.2.1 i))
      (Nat.cast_nonneg _)) le_rfl)

theorem powIdentity_978 (F : Type) [Field F] [NumberField F] (N : ℕ) (hN : 7 ≤ N) (h8Impl : N ≠ 8) (c : Fin 4 → F) :
    {x : Fin 4 → F | x 0 = 1 ∧ IsNondegenerateZeroSum fun i => c i * x i ^ N}.Finite :=
  powIdentity_291 (Nat.cast_nonneg _) corollariesInProof_398 hN h8Impl (boxConditionLeAck F)

theorem logHeightLeAdd_2 {A : ℕ} {B : ℕ → ℕ} {s : Fin 4 → ℚ} (p : IsNondegenerateZeroSum s)
    (h : (TwoAdicEighthPowers.BoxCondition_2 fun i => algebraMap ℚ (AlgebraicClosure ℚ) (s i)) ∨
      logHeight s ≤ A * countHeightOneSpectrum s + B (finrank ℚ ℚ + 28) * (1 + Real.log |(discr ℚ : ℝ)|)) :
    logHeight s ≤ A * countHeightOneSpectrum s + B 29 := by
  simpa [discr_rat] using h.resolve_left (by simpa only [eq_ratCast] using ExplicitInequalitiesImpl.betaReduceEquiv _ s p)

theorem powBoundInProof_45 {A B R n : ℕ} (hA : A ≤ B) (hR : R ≠ 0) (h : n ≤ 3 ^ B * R ^ A) : n ≤ (3 * R) ^ B :=
  h.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hR) hA)).trans_eq (mul_pow 3 R B).symm)

theorem natAbsLeExplicitInequalities (s : Fin 4 → ℤ) (h : IsNondegenerateZeroSum s) (hg : Finset.univ.gcd s = 1) (i : Fin 4) :
    (s i).natAbs ≤ (3 * ExplicitInequalitiesImpl.tendstoGtCompletion_2 s) ^ ack 13 29 :=
  powBoundInProof_45 (ack_mono_right 13 (Nat.le_succ 28)) (Finset.prod_ne_zero_iff.2 fun l hl =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter l hl)).ne_zero)
    (natAbsLePow_4 (fun s p => logHeightLeAdd_2 (B := ack 13) p (boxConditionLeAck ℚ s p)) s h hg i)

theorem fourTermMixedExponents_natAbs_le (c x : Fin 4 → ℤ) (k : Fin 4 → ℕ) (hk : ∀ i, 7 ≤ k i) (h : IsNondegenerateZeroSum fun i => c i * x i ^ k i)
    (hg : Finset.univ.gcd x = 1) (i : Fin 4) : (c i * x i ^ k i).natAbs ≤ (3 * (∏ j, c j).natAbs) ^ ack 13 29 :=
  powBoundInProof_45 (Nat.succ_le_of_lt (ack_strictMono_right 13 (Nat.lt_succ_self 28)))
    (Int.natAbs_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => left_ne_zero_of_mul (h.2.1 j)))
    (natAbsBound_9 (fun s p => logHeightLeAdd_2 (B := ack 13) p (boxConditionLeAck ℚ s p)) c x k hk h hg i)

end Arithmetic.SubIffFamCondition
