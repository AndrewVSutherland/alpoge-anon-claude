import P.AbcPolynomialMethod.NumberFieldAtomBounds.NumberFieldPrimeCondition
import P.AbcPolynomialMethod.AllDegreesAbc.DerivativeConstant
import P.AbcPolynomialMethod.NullSpaceVanishing.EvalDistinctCardCondition
import P.AbcPolynomialMethod.NumberFieldAtomBounds.PrimeCharPCondition
import P.AbcPolynomialMethod.NumberFieldAtomBounds.CastNeZeroNeZero
import P.AbcPolynomialMethod.NullSpaceVanishing.Bottom
import P.AbcPolynomialMethod.NumberFieldAtomBounds.Subfield
import P.AbcPolynomialMethod.NullSpaceVanishing.IteratedPreimage
import P.AbcPolynomialMethod.WittCoordinatePolynomials.Hcong
import P.NumberFieldHouses.IdealNormBounds.ConstantSizeC
import P.AbcPolynomialMethod.NullSpaceVanishing.ArithmeticConstantTuple
import P.AbcPolynomialMethod.NullSpaceVanishing.ArithmeticConstantTupleCondition
import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
import P.AbcPolynomialMethod.NumberFieldAtomBounds.MonomialMemSubmoduleDep
import P.AbcPolynomialMethod.NumberFieldAtomBounds.MemMapLengthMap
import P.AbcPolynomialMethod.TowerConstants.CardCondition2
import P.AbcPolynomialMethod.NullSpaceVanishing.DepTotalDegree
import P.AbcPolynomialMethod.NumberFieldAtomBounds.DepWittVector
import P.AbcPolynomialMethod.NullSpaceVanishing.DepHJ
import P.AbcPolynomialMethod.NullSpaceVanishing.OneLePow
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
import P.AbcPolynomialMethod.WittCoordinatePolynomials.EvalEqZero
import P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep
import P.AbcPolynomialMethod.NullSpaceVanishing.TwoFamGenSymData
import P.AbcPolynomialMethod.NullSpaceVanishing.ConstantSizeCUnfold
import P.AbcPolynomialMethod.NullSpaceVanishing.DepSubmoduleDep
import P.AbcPolynomialMethod.NullSpaceVanishing.MvPolynomialCastRingHom
import P.AbcPolynomialMethod.TowerConstants.FactorialBoundPowLePowRight
import P.AbcPolynomialMethod.AllDegreesAbcConstants.HzeroZMODHkillKeyDep
import P.AbcPolynomialMethod.TowerConstants.ConstantH
import P.AbcPolynomialMethod.NumberFieldAtomBounds.NumberFieldLogCondition
import P.AbcPolynomialMethod.NumberFieldAtomBounds.Bottom
import P.AbcPolynomialMethod.NumberFieldAtomBounds.MulNeZeroProdNeZeroIff
import P.AbcPolynomialMethod.AllDegreesAbc.NumberFieldLogFinrankCondition

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple.RuleSystem.Over
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
  Arithmetic.AllDegreesForm.KeepKeepData modularFormCard

private theorem logNonneg_3 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ normFinrank x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)

private theorem algebraMapLeTotalDegree {ι R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial ι R) : (MvPolynomial.map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

theorem letITransLeGt {e₀ n a : ℕ} {B : ℕ → ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hM : CardCondition_10 e₀ n (5 * a ^ 2) (B (5 * a ^ 2))) :
    NumberFieldCardCondition_4 (fun F _ _ ι κ _ _ => NormFinrankPrimeCondition_2 F ι κ) e₀ n a (towerConstantsMax n B a) := by
  intro F _ _ ι κ _ _ s k J hAlgebraMapEqPowerSeries hLtInProof_12 hsa hak hJImpl pl w g τ γ M hτ hplImpl hM0Impl hMJ
  letI := RationalAbc.factorialBoundPowLePowRight a a n
  have a1 : 1 ≤ a := hn.trans_le hna
  have hL : toAffinePoint_2 ι κ Unit n s k := RationalAbc.powBoundLeRfl hAlgebraMapEqPowerSeries hLtInProof_12 (by simpa using a1) a1 hak hn
      (hna.trans hak)
    (hsa.trans hak) (E := (4 * a + 14) * ((2 * a + 3) * a * n) + 10 * (a + 2)) rfl (by gcongr)
    (min_le_left (WittCoordinateVanishing.arithmeticExplicitInequalities (Fintype.card ι) n (intermediateFieldInProof_7 k s))
        (arithmeticConstantTuple_2 (Fintype.card ι) n (intermediateFieldInProof_7 k s)))
  have card : Fintype.card (subgroupInProof ι κ Unit s) ≤ 5 * a ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hsa hAlgebraMapEqPowerSeries]
  have hι := hAlgebraMapEqPowerSeries.trans hak
  have hκ := hLtInProof_12.trans hak
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  have hk1Impl : 1 ≤ k := le_trans hn hnk
  have hU : Fintype.card Unit ≤ k := by simpa using hk1Impl
  obtain ⟨hk, hwf⟩ := factorialBoundMulLeMul ι κ Unit n s k hι hκ hU hn hnk hL
  have hLeTransIdentity_20 : 1 ≤ CardNatAbsCondition.sz k := le_trans hk1Impl hk.le
  have hcqImpl : ((towerConstantsMax n B a k : ℕ) : ℝ) ≤ J := le_trans ((logBound_18 e₀ F).2.2.1 _) hJImpl
  have hIdealEqBy : (0 : ℝ) < J := lt_of_lt_of_le (by
    exact_mod_cast (show 0 < towerConstantsMax n B a k from Nat.mul_pos (Nat.succ_pos _) hLeTransIdentity_20)) hcqImpl
  obtain ⟨x, hA, hG, -⟩ := oneLePow_2 ι Unit s k hι hU hk1Impl hs (fun j _ => g j) τ γ
      (fun j _ => normFinrank (w j) / J) hτ
    (fun j hj => ⟨fun _ => ⟨(hplImpl j hj).1, div_nonneg
        (logNonneg_3 _) hIdealEqBy.le, by rw [div_le_iff₀ hIdealEqBy]; linarith [(hplImpl j hj).2.2.1]⟩,
      (hplImpl j hj).2.2.2.1, by simpa using (hplImpl j hj).2.2.2.2⟩)
  have hBle : B (5 * a ^ 2) (CardNatAbsCondition.sz k) ≤ towerConstantsMax n B a k :=
      le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hLeTransIdentity_20)
  have hJ0Impl : existsLogCard e₀ (B (5 * a ^ 2) (subgroupElim_2 ι κ Unit n s k x).k) F ≤ J :=
      le_trans ((logBound_18 e₀ F).2.1 _ _ hBle) hJImpl
  have hM' : normFinrank M ≤ ((subgroupElim_2 ι κ Unit n s k x).k : ℝ) * J :=
    hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hIdealEqBy.le)
  obtain ⟨q, hq, realInProof_60, hallImpl⟩ := hM F _ J (hwf x) (memMapLengthMap ι κ n s k x)
      (constantSizeCUnfold ι κ Unit n s k x hk1Impl) rfl card hJ0Impl M hM0Impl hM'
  refine ⟨q, hq, realInProof_60, ?_⟩
  intro y e ρ hyeImpl hρ hQQ_2
  obtain ⟨p, hp, σ, N, hpq, hCardIdentity_15, hkp, hkN, hPowBound_4, hThree⟩ := hallImpl _ _
    (cardConstantSizeC leTransMulNonneg_2 F ι κ n s k hι hκ hn hnk hL
        (B (5 * a ^ 2) (CardNatAbsCondition.sz k)) J pl w g τ γ M q y e ρ x hcqImpl hτ
      (fun j hj => ⟨(hplImpl j hj).1, (hplImpl j hj).2.1, (hplImpl j hj).2.2.1⟩) hyeImpl
          (fun i => (hρ i).1) hQQ_2 hA)
  refine ⟨p, hp, σ, hpq, hCardIdentity_15, lt_trans hk hkp, ?_⟩
  intro z hz
  obtain ⟨hrep, oneLeExpExp⟩ := castNeZeroNeZero F ι κ n s k p σ q pl y e ρ z hq hpq (fun i => (hρ i).2) hz
  exact leIffValLeVal depX depSubfield_2 depInProof_46 minGt_2
    (cardHk depInProof_46 ltOfLtOfLeUnfold mvPolynomialSubfield_4 transLeSubgroup oneLeCastInl supIdentitySubfield) hspanValuePos ι κ n s k hι hκ hn
        hnk hL p z (fun c => MvPolynomial.map σ (ρ c)) pl g τ γ x N
    (fun v l => normFinrank (elimTraceEnd (s := s) (k := k) n y ρ pl v l) / J) (fun i _ => normFinrank (w i) / J)
    (fun c => ⟨(algebraMapLeTotalDegree σ (ρ c)).trans (hρ c).1.1, oneLeExpExp c⟩) hkp hkN hPowBound_4
    (fun i => by show normFinrank (y (pl i)) / J = normFinrank (w i) / J; rw [hQQ_2 i i.2]) hG
        (hThree _ hrep) hA

end Arithmetic.ConstantTuple.RuleSystem.Over

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.KeepKeepData
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField
open Arithmetic.modularFormCard (varLocalHeight)
open Arithmetic.E.ConstantHAbcStatementCondition (ArithmeticCarrier ArithmeticCarrier_3 aevalIff_5 inrInProof mvPolynomialSupport zilberPinkHeightsIdentity traceEqMul mvPolynomialSupport_2 subgroupInProof_14 inlSubgroup inrAevalIff_2 inrAevalIff logMvPolynomial)
open Arithmetic.E.ConstantHAbcStatementCondition (mvPolynomialSupport_3)
open Module WeightedHomogenization
variable {e₀ : ℕ} (he : 1 ≤ e₀)
include he

open LogDivLogPosTheory in
theorem logBound_183 : ∀ (F : Type) [Field F] [NumberField F] (k Q' q : ℕ) (J : ℝ), 1 ≤ k →
  existsLogCard e₀ ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → q.Prime → (q : ℝ) ≤ 2 * (mvPolynomialSupport_2 k * J) ^ 10 →
  0 < J ∧ 0 < Real.log q ∧ (traceEqMul k : ℝ) * (Q' + 1) * Real.log q ≤ mvPolynomialSupport_2 k * J ∧ Real.log q ≤
      mvPolynomialSupport_3 k * J ∧
    Q' * Real.log q ≤ mvPolynomialSupport_2 k * J ∧ Q' * Real.log (3 + finrankExp_2 F) ≤ mvPolynomialSupport_2 k * J := by
  intro F _ _ k Q' q J hk hJImpl hq realInProof_60
  obtain ⟨hL0Impl, -, hB, hBc, -⟩ := logBound_18 e₀ F
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hKBound_2 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1Impl
  have hAevalGtElim : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  set a : ℝ := 10 ^ 4 * (k : ℝ) ^ 8 * (Q' + 1) with ha
  have hOneLePow : (((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) : ℝ) = a ^ 2 := by rw [ha]; push_cast; ring
  have ha1Impl : 10 ^ 4 * (Q' + 1) ≤ a := by rw [ha]; nlinarith
  have hInrEqEval : a ^ 2 ≤ J := hOneLePow ▸ (hB _).trans hJImpl
  have hJ0Impl : 0 < J := by nlinarith
  have hscImpl : ((mvPolynomialSupport_2 k : ℕ) : ℝ) = 4 * k := by simp [mvPolynomialSupport_2]
  have hkH : ((traceEqMul k : ℕ) : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [traceEqMul]
  have hBoundedDegreeIdentity : (mvPolynomialSupport_2 k : ℝ) * J = 4 * k * J := by rw [hscImpl]
  have hLogLeAbcStatement : J ≤ (mvPolynomialSupport_2 k : ℝ) * J := by rw [hBoundedDegreeIdentity]; nlinarith
  have hMulLeMulLeftIdentity : 4 * a ^ 2 ≤ (mvPolynomialSupport_2 k : ℝ) * J := by rw [hBoundedDegreeIdentity]; nlinarith
  have hq1Impl : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hmainImpl := logLeX_2 a ((mvPolynomialSupport_2 k : ℝ) * J) q (by nlinarith) hMulLeMulLeftIdentity hq realInProof_60
  have hAddIdentity_75 : (traceEqMul k : ℝ) * (Q' + 1) = a / 10 := by rw [hkH, ha]; ring
  refine ⟨hJ0Impl, hq1Impl, by rw [hAddIdentity_75]; exact hmainImpl, ?_, ?_, ?_⟩
  · have h1 : 1000 * (k : ℝ) ^ 8 * Real.log q ≤ 4 * k * J := by
      have hle : 1000 * (k : ℝ) ^ 8 ≤ a / 10 := by rw [ha]; nlinarith
      calc 1000 * (k : ℝ) ^ 8 * Real.log q ≤ a / 10 * Real.log q :=
            mul_le_mul_of_nonneg_right hle hq1Impl.le
        _ ≤ (mvPolynomialSupport_2 k : ℝ) * J := hmainImpl
        _ = 4 * k * J := hBoundedDegreeIdentity
    have h2 : 4 * (k : ℝ) * J ≤ 25 * (k : ℝ) ^ 2 * J := by nlinarith
    have h3 : 40 * (k : ℝ) ^ 6 * Real.log q ≤ J := by
      have hpos : 0 < 25 * (k : ℝ) ^ 2 := by positivity
      by_contra hc
      rw [not_le] at hc
      have := mul_lt_mul_of_pos_left hc hpos
      nlinarith
    rw [mvPolynomialSupport_3, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  · have hle : (Q' : ℝ) ≤ a / 10 := by rw [ha]; nlinarith
    calc (Q' : ℝ) * Real.log q ≤ a / 10 * Real.log q := mul_le_mul_of_nonneg_right hle hq1Impl.le
      _ ≤ (mvPolynomialSupport_2 k : ℝ) * J := hmainImpl
  · have hr := logBound_141 F hL0Impl
    have hc := hBc ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) 1 he
    rw [hOneLePow, pow_one] at hc
    have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have differentiableOnEqExp : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
    have hprodImpl : 1 + Real.log (finrank ℚ F) + cfInProof F ≤
        (1 + Real.log (finrank ℚ F) + cfInProof F) := by nlinarith
    have matrixInProof_965 : 4 * (Q' : ℝ) ≤ a ^ 2 := by nlinarith
    have hS : 0 ≤ 1 + Real.log (finrank ℚ F) + cfInProof F := by linarith
    calc (Q' : ℝ) * Real.log (3 + finrankExp_2 F)
          ≤ Q' * (4 * (1 + Real.log (finrank ℚ F) + cfInProof F)) :=
          mul_le_mul_of_nonneg_left hr hAevalGtElim
      _ = 4 * Q' * (1 + Real.log (finrank ℚ F) + cfInProof F) := by ring
      _ ≤ a ^ 2 * (1 + Real.log (finrank ℚ F) + cfInProof F) :=
          mul_le_mul matrixInProof_965 hprodImpl hS (by positivity)
      _ ≤ existsLogCard e₀ ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F := hc
      _ ≤ J := hJImpl
      _ ≤ (mvPolynomialSupport_2 k : ℝ) * J := hLogLeAbcStatement

omit he in
private theorem logNonneg_5 {F : Type} [Field F] [NumberField F] {x : 𝓞 F} {t J : ℝ} (hJImpl : 0 < J)
    (h : varLocalHeight x ≤ t * J) : 0 ≤ t := by
  have h1 : 0 ≤ varLocalHeight x := Real.log_nonneg (le_max_left _ _)
  by_contra h2
  rw [not_le] at h2
  have : t * J < 0 := mul_neg_of_neg_of_pos h2 hJImpl
  linarith

theorem hVal : ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (n s k : ℕ),
  Fintype.card ι ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F),
    existsLogCard e₀ ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → (∀ l, varLocalHeight (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, z (u j) ≠ 0 ∧ ∀ φ : F →+* ℂ, house (z (u j) : F) ≤ 3 * ‖φ (z (u j))‖) →
    q.Prime → (q : ℝ) ≤ 2 * (mvPolynomialSupport_2 k * J) ^ 10 →
    (∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (logMvPolynomial n k q J + eeInProof q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤
          finrankExp_2 F * w (z (u j) : F)) →
  (∀ l : ArithmeticCarrier ι Unit s, inlInr_20 n k q J τ z u l * Real.log q ≤ mvPolynomialInProof_70 n k τ u l * (mvPolynomialSupport_2 k * J) ∧
    Q' * (varLocalHeight (inlInr_19 n k q J z u c l) - inlInr_20 n k q J τ z u l * Real.log q) ≤ mvPolynomialSupport_2 k * J) ∧
  (traceEqMul k : ℝ) * (Q' + 1) * Real.log q ≤ mvPolynomialSupport_2 k * J := by
  intro F _ _ ι _ n s k _ hn hnk _ Q' J z u τ q c hJImpl hz hbal_2 hq hq2Impl hc
  have hk : 1 ≤ k := le_trans hn hnk
  obtain ⟨hJ0Impl, -, hkeyImpl, hLe_65, hQq, negYInProof⟩ := logBound_183 he F k Q' q J hk hJImpl hq hq2Impl
  have hz' : ∀ l, varLocalHeight (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4 :=
    fun l => ⟨(hz l).1, logNonneg_5 hJ0Impl (hz l).1, (hz l).2⟩
  have hO' := logLogPos_2 F ι n s k hn hnk Q' J z u τ q c hJ0Impl hq hLe_65 hz'
  have hFinrankIdentity_14 := logLogPos_3 finrankFinrankPos F ι n s k hn hnk Q' J z u τ q c hJ0Impl hq hLe_65 hQq hz'
      (fun j => (hbal_2 j j.2).1)
  have hHzIdentity_2 := ltOfLtOfLeUnfold_3 finrankFinrankPos F ι n s k hn hnk Q' J z u τ q c hJ0Impl hq hLe_65 hQq negYInProof hz'
      (fun j => hbal_2 j j.2)
    (fun j => hc j j.2)
  refine ⟨?_, hkeyImpl⟩
  rintro (l | ⟨⟩ | ⟨⟨j, ⟨⟩⟩, a⟩)
  · exact hO'.1 l
  · exact hO'.2
  · fin_cases a
    · exact hFinrankIdentity_14 j 0 (Or.inl rfl)
    · exact hFinrankIdentity_14 j 1 (Or.inr rfl)
    · exact hHzIdentity_2 j 2 (Or.inl rfl)
    · exact hHzIdentity_2 j 3 (Or.inr rfl)

theorem constantHGt (hR : NumberFieldInfinitePlaceCondition) {n a : ℕ} {B : ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hA : NumberFieldCardCondition_4 (fun F _ _ ι κ _ _ => NormFinrankPrimeCondition_2 F ι κ) e₀ n (6 * a ^ 2) B) :
    NumberFieldCardCondition_4 (fun F _ _ ι κ _ _ => HouseCondition F ι κ) e₀ n a (E.constantH B) := by
  intro F _ _ ι κ _ _ s k J hAlgebraMapEqPowerSeries hLtInProof_12 hsa hak hJImpl z ρ u g τ γ M hz hρ hu hM0Impl hMJ
  have hι := hAlgebraMapEqPowerSeries.trans hak
  have hκ := hLtInProof_12.trans hak
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  obtain ⟨hι', hκ', -, -, hs', hRels⟩ := TowerConstantsImpl.cardBound_51 (φ := Unit) hAlgebraMapEqPowerSeries hLtInProof_12
      (by simp only [Fintype.card_unit]; omega) hn hna hsa hak
  classical
  obtain ⟨-, hmono, hgeImpl, -, -⟩ := logBound_18 e₀ F
  obtain ⟨-, -, -, -, -, hkkImpl, hk1Impl⟩ :=
    Arithmetic.E.ConstantHAbcStatementCondition.cardCondition ι κ Unit n s k hι hκ (by simp only [Fintype.card_unit]; omega) hn hnk hs
  have hBle : B (traceEqMul k) + 1 ≤ E.constantH B k := by
    unfold E.constantH traceEqMul
    have hA1 : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc B (1000 * k ^ 8) + 1 ≤ 10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1) :=
          Nat.le_mul_of_pos_left _ hA1
      _ ≤ (10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hIdealEqBy : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast (Nat.succ_pos _).trans_le hBle) ((hgeImpl _).trans hJImpl)
  have hscImpl : (1 : ℝ) ≤ mvPolynomialSupport_2 k := by exact_mod_cast (show 1 ≤ mvPolynomialSupport_2 k by unfold mvPolynomialSupport_2; omega)
  have hJ' : existsLogCard e₀ (B (traceEqMul k)) F ≤ mvPolynomialSupport_2 k * J :=
    ((hmono _ _ (Nat.le_of_succ_le hBle)).trans hJImpl).trans (le_mul_of_one_le_left hIdealEqBy.le hscImpl)
  obtain ⟨inlInProof_57, hτ', hplImpl, hValueNonneg_63, hLogNonneg_7⟩ := logNonneg_4 F ι n s k hι hn hnk hs J z u g τ γ M hIdealEqBy hz
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) hM0Impl hMJ
  obtain ⟨q, hq, hq2Impl, hallImpl⟩ := hA F (ArithmeticCarrier ι Unit s) (ArithmeticCarrier_3 κ Unit s) s (traceEqMul k)
      (mvPolynomialSupport_2 k * J) hι' hκ' hs' hRels hJ'
    (arithmeticAllDegreesForm_6 s) (fun j => z (u j)) g (mvPolynomialInProof_70 n k τ u) (inrAevalIff_2 k γ) (arithmeticAllDegreesForm_3 s z u M) hτ'
    (fun j hj => ⟨(hplImpl j hj).1, (hplImpl j hj).2.2.1, (hplImpl j hj).2.2.2.1, (hplImpl j hj).2.2.2.2.1,
        (hplImpl j hj).2.2.2.2.2.1⟩)
    hValueNonneg_63 hLogNonneg_7
  have hDiv := arithmeticAllDegreesForm_29 hR
  let c : ℕ → 𝓞 F := fun j => if h : z (u j) ≠ 0 then
    Classical.choose (hDiv F ((q : 𝓞 F) ^ (logMvPolynomial n k q J + eeInProof q (z (u j)) + 1)) (z (u j)) h) else 0
  have hc : ∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (logMvPolynomial n k q J + eeInProof q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤
          finrankExp_2 F * w (z (u j) : F) := by
    intro j hj w
    have h := (hplImpl j hj).2.1
    simp only [c, ne_eq, h, not_false_eq_true, ↓reduceDIte]
    exact Classical.choose_spec (hDiv F _ _ h) w
  have hFieldTermLeMul : existsLogCard e₀ ((10 ^ 4 * k ^ 8 * (B (traceEqMul k) + 1)) ^ 2) F ≤ J := hJImpl
  obtain ⟨hadm, -⟩ := hVal he F ι n s k hι hn hnk hs (B (traceEqMul k)) J z u τ q c hFieldTermLeMul hz
    (fun j hj => ⟨(hplImpl j hj).2.1, (hu j hj).2.1⟩) hq hq2Impl hc
  have hInjectiveEqRingHom : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨inlInProof_57 l, (hz l).2⟩
  obtain ⟨hrel, hConstantHHJ⟩ := arithmeticAllDegreesForm F ι κ n s k hι hκ hn hnk hs (E.constantH B k)
      (B (traceEqMul k)) J z ρ u τ q c hIdealEqBy hBle hInjectiveEqRingHom hρ hq
  obtain ⟨p, hp, σ, hpq, hunit, hkp, hkill⟩ := hallImpl (inlInr_19 n k q J z u c) (inlInr_20 n k q J τ z u)
    (relativeLogHeightImpl n k τ (supportSup_2 n k τ ρ) ρ u) hadm hrel hConstantHHJ
  obtain ⟨aLePow, hLogBound_46⟩ := wittVectorIsUnitOfCoeffZeroNeZero_2 p q ((Nat.coprime_primes hq hp.out).2 (Ne.symm hpq))
  let z' : ArithmeticCarrier ι Unit s → WittVectorSubfieldCarrier p := fun l =>
      (↑aLePow⁻¹ : WittVectorSubfieldCarrier p) ^ inlInr_20 n k q J τ z u l * σ (inlInr_19 n k q J z u c l)
  have hz' : ∀ l, ((q : ℕ) : WittVectorSubfieldCarrier p) ^ inlInr_20 n k q J τ z u l * z' l = σ (inlInr_19 n k q J z u c l) := by
    intro l
    simp only [z']
    rw [← hLogBound_46, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  have hmapImpl := tagInProof_3 F ι κ n s k τ ρ u (WittVectorSubfieldCarrier p) σ hInjectiveEqRingHom (fun i => (hρ i).1.1)
  have hK2 : SubmoduleSubfieldSubfieldCondition p n s (traceEqMul k) z' (relativeLogHeightImpl n k τ (supportSup_2 n k τ ρ)
      (fun i => MvPolynomial.map σ (ρ i)) u)
      (arithmeticAllDegreesForm_6 s) g (mvPolynomialInProof_70 n k τ u) (inrAevalIff_2 k γ) := by
    have e : (fun i => MvPolynomial.map σ (relativeLogHeightImpl (s := s) n k τ (supportSup_2 n k τ ρ) ρ u i)) =
        relativeLogHeightImpl n k τ (supportSup_2 n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u := funext hmapImpl.1
    rw [← e]
    exact hkill z' hz'
  have hmt : ((q : ℕ) : WittVectorSubfieldCarrier p) ^ logMvPolynomial n k q J * z' aevalIff_5 = 1 := (hz' aevalIff_5).trans (map_one σ)
  have subgroupInProof_124 := hzeroZMODHkillKeyDep ι κ n s k hι hκ hn hnk hs τ γ u g p (fun i => MvPolynomial.map σ (ρ i))
      (supportSup_2 n k τ ρ) hInjectiveEqRingHom
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hplImpl j hj).2.2.2.2.2.2⟩) hmapImpl.2 _ z' hmt hK2
  have hptImpl : (fun l => (((q : ℕ) : WittVectorSubfieldCarrier p) ^ logMvPolynomial n k q J) ^ zilberPinkHeightsIdentity n k τ l * z' (Sum.inl l)) = fun l =>
      σ (z l) := by
    funext l
    rw [← pow_mul]
    exact hz' (Sum.inl l)
  rw [hptImpl] at subgroupInProof_124
  refine ⟨p, hp, σ, ?_, hkkImpl.trans hkp, subgroupInProof_124⟩
  have e : σ (arithmeticAllDegreesForm_3 s z u M) = σ M * σ (∏ j : Fin s, z (u j)) := by rw [arithmeticAllDegreesForm_3, map_mul]
  rw [e] at hunit
  exact isUnit_of_mul_isUnit_left hunit

end Arithmetic.AllDegreesForm.KeepKeepData

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.KeepKeepData
open ArithmeticProofFramework MvPolynomial NumberField modularFormCard Module WeightedHomogenization.SizeCondition

private theorem elimIdentity_40 {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι : Type} {s : ℕ}
    (z : ι → R)
    (U V : Fin s → R) : (fun l => σ (elimInProof_25 z U V l)) =
        elimInProof_25 (fun l => σ (z l)) (fun j => σ (U j)) fun j => σ (V j) := by
  funext l
  rcases l with l | j | j <;> rfl

private theorem mvPolynomialIdentity_179 {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι κ : Type} {s : ℕ}
    (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) (m : Fin s → R) :
    (fun i => MvPolynomial.map σ (mvPolynomialInProof_129 ρ u m i)) =
        mvPolynomialInProof_129 (fun i => MvPolynomial.map σ (ρ i)) u fun j => σ (m j) := by
  funext i
  rcases i with i | j
  · simp [mvPolynomialInProof_129, map_rename]
  · simp [mvPolynomialInProof_129]

private theorem isUnitInProof_33 {S : Type} [CommRing S] {s : ℕ} (f : Fin s → S)
    (h : IsUnit (∏ j, f j))
    (j : Fin s) : IsUnit (f j) := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)] at h
  exact isUnit_of_mul_isUnit_left h

variable {e₀ : ℕ} (he : 1 ≤ e₀)
include he

open WeightedHomogenization.SizeCondition.AffineOpensIdealSheafDataTheory in
theorem logBound_454 :
  ∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) (k : ℕ) (J : ℝ), 1 ≤ k →
    existsLogCard e₀ (arithmeticAllDegreesForm_9 B k) F ≤ J →
    2 ≤ finrankExp_3 F ∧ 0 < J ∧ existsLogCard e₀ (B (arithmeticAllDegreesForm_12 k)) F ≤ 2 * J ∧
    (B (arithmeticAllDegreesForm_12 k) : ℝ) * Real.log (9 * finrankExp_3 F ^ 2) ≤ 2 * J ∧
    k * Real.log (9 * finrankExp_3 F ^ 2) ≤ J ∧ Real.log (9 * finrankExp_3 F) ≤ J / 4 := by
  intro F _ _ B k J hk hJImpl
  obtain ⟨hb, hmono, -, hlowImpl, -⟩ := logBound_18 e₀ F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have ha : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hβ : (0 : ℝ) ≤ B (arithmeticAllDegreesForm_12 k) := Nat.cast_nonneg _
  have hq : (arithmeticAllDegreesForm_9 B k : ℝ) = 100 * (k : ℝ) ^ 2 * (B (arithmeticAllDegreesForm_12 k) + 1) := by
    simp only [arithmeticAllDegreesForm_9, arithmeticAllDegreesForm_12]
    push_cast
    ring
  have hq1Impl : 100 * ((B (arithmeticAllDegreesForm_12 k) : ℝ) + 1) ≤ arithmeticAllDegreesForm_9 B k := by
    rw [hq]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (B (arithmeticAllDegreesForm_12 k) : ℝ) + 1)
        (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2 - 1)]
  have hq2Impl : 100 * (k : ℝ) ≤ arithmeticAllDegreesForm_9 B k := by
    rw [hq]
    nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2) hβ]
  have hFinrank := hlowImpl (arithmeticAllDegreesForm_9 B k) 1 he
  rw [pow_one] at hFinrank
  have hab : 0 ≤ Real.log (finrank ℚ F) * cfInProof F := mul_nonneg ha hb
  have hP1 : 1 + Real.log (finrank ℚ F) + cfInProof F ≤
      (1 + Real.log (finrank ℚ F) + cfInProof F) := by
    nlinarith
  have hqPImpl : (arithmeticAllDegreesForm_9 B k : ℝ) * (1 + Real.log (finrank ℚ F) + cfInProof F) ≤ J := by
    linarith
  have realInProof_31 : 100 * (1 + Real.log (finrank ℚ F) + cfInProof F) ≤
      (arithmeticAllDegreesForm_9 B k : ℝ) * (1 + Real.log (finrank ℚ F) + cfInProof F) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hJ0Impl : 0 < J := by linarith
  have hμ := valuePos_53 F
  have hLogIdentity_23 := logIdentity_44 F
  have hLogIdentity_3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hLogEqBy_34 : Real.log 9 ≤ 8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)
    linarith
  have hL : Real.log (9 * finrankExp_3 F ^ 2) ≤
      10 * (1 + Real.log (finrank ℚ F) + cfInProof F) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have hL1Impl : Real.log (9 * finrankExp_3 F) ≤ 9 * (1 + Real.log (finrank ℚ F) + cfInProof F) := by
    rw [Real.log_mul (by norm_num) hμ.ne']
    nlinarith
  refine ⟨?_, hJ0Impl, ?_, ?_, ?_, by linarith⟩
  · have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : (1 : ℝ) ≤ Real.exp (cfInProof F) := Real.one_le_exp hb
    unfold finrankExp_3
    nlinarith
  · have hle : B (arithmeticAllDegreesForm_12 k) ≤ arithmeticAllDegreesForm_9 B k := by
      have : (B (arithmeticAllDegreesForm_12 k) : ℝ) ≤ arithmeticAllDegreesForm_9 B k := by linarith
      exact_mod_cast this
    have := hmono _ _ hle
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL hβ
    have h2 : 10 * (B (arithmeticAllDegreesForm_12 k) : ℝ) * (1 + Real.log (finrank ℚ F) + cfInProof F) ≤
        (arithmeticAllDegreesForm_9 B k : ℝ) * (1 + Real.log (finrank ℚ F) + cfInProof F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL (by linarith : (0 : ℝ) ≤ k)
    have h2 : 10 * (k : ℝ) * (1 + Real.log (finrank ℚ F) + cfInProof F) ≤
        (arithmeticAllDegreesForm_9 B k : ℝ) * (1 + Real.log (finrank ℚ F) + cfInProof F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith

theorem transLeHBGt (hE : NumberFieldFractionalIdealCondition) {n a : ℕ} {B : ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hB : NumberFieldCardCondition_4 (fun F _ _ ι κ _ _ => HouseCondition F ι κ) e₀ n (3 * a) B) :
    NumberFieldCardCondition_4 (fun F _ _ ι κ _ _ => ArithmeticAllDegreesFormCondition_6 F ι κ) e₀ n a (arithmeticAllDegreesForm_9 B) := by
  intro F _ _ ι κ _ _ s k J hι hκ hsa hak hJImpl
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  intro z ρ u g τ γ M hz hρ hu hM hMJ
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨-, hJ0Impl, hFieldTermLeMul, hB', hKStrictBound, frameInProof_13⟩ := logBound_454 he F B k J hk hJImpl
  have hMonomialIdentity : ∀ j : Fin s, ∃ U V m : 𝓞 F, m * z (u j) = U * V ∧ m ≠ 0 ∧
      (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ normFinrank (z (u j)) ≤ normFinrank U ∧
      varLocalHeight U ≤ varLocalHeight (z (u j)) + Real.log (9 * finrankExp_3 F) ∧ varLocalHeight V ≤
          varLocalHeight (z (u j)) + Real.log (9 * finrankExp_3 F) ∧
      varLocalHeight m ≤ Real.log (9 * finrankExp_3 F ^ 2) ∧ normFinrank m ≤ Real.log (9 * finrankExp_3 F ^ 2) :=
    fun j => expOneLeExp (fractionalIdealSpanSingleton hE) hconjInfinitePlace F (z (u j)) (hu j j.2).2.1
  choose U V m isUnitOfMulIsUnitLeft using hMonomialIdentity
  have hKBound : k ≤ arithmeticAllDegreesForm_12 k := by unfold arithmeticAllDegreesForm_12; nlinarith
  have hMulEqUnfold : 3 * k ≤ arithmeticAllDegreesForm_12 k := by unfold arithmeticAllDegreesForm_12; nlinarith
  have hCardEqHbound : Fintype.card (ArithmeticAllDegreesFormCarrier_2 ι s) ≤ 3 * a := by
    simp only [ArithmeticAllDegreesFormCarrier_2, Fintype.card_sum, Fintype.card_fin]
    omega
  have hCardIdentity_8 : Fintype.card (ArithmeticAllDegreesFormCarrier_3 κ s) ≤ 3 * a := by
    simp only [ArithmeticAllDegreesFormCarrier_3, Fintype.card_sum, Fintype.card_fin]
    omega
  have hQ : B (arithmeticAllDegreesForm_12 k) ≤ arithmeticAllDegreesForm_9 B k := by
    unfold arithmeticAllDegreesForm_9 arithmeticAllDegreesForm_12
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _
        (Nat.mul_pos (by norm_num) (pow_pos hk 2)))
  have heightLeFinrank := arithmeticAllDegreesForm_19 F ι s J z u τ U V hJ0Impl frameInProof_13 hz fun j =>
      ⟨(isUnitOfMulIsUnitLeft j).2.2.2.2.1, (isUnitOfMulIsUnitLeft j).2.2.2.2.2.1⟩
  have hslImpl := renameInlMvPolynomial F ι κ s k (arithmeticAllDegreesForm_9 B k)
      (B (arithmeticAllDegreesForm_12 k)) J z ρ u U V m hk hQ hJ0Impl hρ fun j =>
    ⟨(isUnitOfMulIsUnitLeft j).1, (mul_le_mul_of_nonneg_left (isUnitOfMulIsUnitLeft j).2.2.2.2.2.2.1 (Nat.cast_nonneg _)).trans hB'⟩
  obtain ⟨hst, hM', hLogNonneg_7⟩ := mulNeZeroProdNeZeroIff_2 F ι s k J z u g γ M U V m hk hs hJ0Impl hKStrictBound
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) hM hMJ
    fun j => ⟨(isUnitOfMulIsUnitLeft j).2.1, (isUnitOfMulIsUnitLeft j).2.2.1, (isUnitOfMulIsUnitLeft j).2.2.2.1, (isUnitOfMulIsUnitLeft j).2.2.2.2.2.2.2⟩
  obtain ⟨p, hp, σ, hunit, hkp, hkill⟩ :=
      hB F (ArithmeticAllDegreesFormCarrier_2 ι s) (ArithmeticAllDegreesFormCarrier_3 κ s) s (arithmeticAllDegreesForm_12 k) (2 * J) hCardEqHbound hCardIdentity_8
    (by omega) (by omega) hFieldTermLeMul (elimInProof_25 z U V) (mvPolynomialInProof_129 ρ u m) (inrInl_11 u s) g (elimInProof_28 τ)
    (fun j => γ j / 2) (M * ∏ j, m j) heightLeFinrank hslImpl hst hM' hLogNonneg_7
  rw [map_mul] at hunit
  refine ⟨p, hp, σ, isUnit_of_mul_isUnit_left hunit, lt_of_le_of_lt hKBound hkp, ?_⟩
  rw [elimIdentity_40, mvPolynomialIdentity_179] at hkill
  refine subfieldInl keyNull memRestrictSupportIffFinsupp
      (zeroLeOneOneMul memRestrictSupportIffFinsupp aevalRename) depIdentityCoeff aevalRename grpOverAevalX
    mvPolynomialInductionOn_2 p ι κ n s k (arithmeticAllDegreesForm_12 k) (fun l => σ (z l))
        (fun i => MvPolynomial.map σ (ρ i)) u g τ γ (fun j => σ (U j))
    (fun j => σ (V j)) (fun j => σ (m j)) hn hMulEqUnfold ?_ (fun j hj => (hu j hj).1) hkill
  have hprodImpl : IsUnit (∏ j, σ (m j)) := by
    rw [← map_prod]
    exact isUnit_of_mul_isUnit_right hunit
  exact isUnitInProof_33 _ hprodImpl

end Arithmetic.AllDegreesForm.KeepKeepData

end

end
