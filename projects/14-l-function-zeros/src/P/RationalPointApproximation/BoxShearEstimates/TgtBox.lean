module

public import P.ResidueBoxFamilies.OrderReduction.BoxValCastOfLt
public import P.RationalPointApproximation.BoxShearEstimates.ResLeSum
public import P.RationalPointApproximation.BoxShearEstimates.SubmoduleBound
public import P.RationalPointApproximation.BoxShearEstimates.ResEqDist
public import P.RationalPointApproximation.BoxShearEstimates.AddBound
public import P.RationalPointApproximation.BoxShearEstimates.LogNeZMod
public import P.RationalPointApproximation.BoxShearEstimates.SqrtBound
public import P.RationalPointApproximation.FamilyOperations.PointsHy
public import P.GaloisPrimeEstimates.ScaleParameters.DistHS
public import P.RationalPointApproximation.BoxShearEstimates.EvalAddMonoidHomModEqOfLt
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.InjectiveElimCondition

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def zModMatrix_4 (e : InjectiveElimCondition Unit Empty σ) {Q : σ → ℕ} (a : ℕ) (X' : Box (e.matrixInProof_10 a Q)) : ZMod (e.matrixInProof_10 a Q (e.up ())) :=
  X' (e.up ())

theorem projMatrix_2 (e : InjectiveElimCondition Unit Empty σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.matrixInProof_10 a Q α)] (ha : e.SignIdentityWittVectorCondition a Q) : SubmoduleCondition_3 (e.zModMatrix_4 (Q := Q) a) := by
  exact RangeEqTopOfSurjectiveEvalAddTheory_2.projInProof_2 (Q := e.matrixInProof_10 a Q) (e.up ())

def zMod_139 (e : InjectiveElimCondition Unit Empty σ) {Q : σ → ℕ} (a : ℕ) (X' : Box (e.matrixInProof_10 a Q)) : ZMod (Q (e.lo ())) :=
  ((e.boxInProof_2 a X' () : ℕ) : ZMod (Q (e.lo ())))

theorem zMod_142 (e : InjectiveElimCondition Unit Empty σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.matrixInProof_10 a Q α)] (ha : e.SignIdentityWittVectorCondition a Q) : SubmoduleCondition_3 (e.zMod_139 (Q := Q) a) := by
  exact RangeEqTopOfSurjectiveEvalAddTheory_2.zMod_44 e ha ()

set_option maxHeartbeats 800000 in
open Classical in
theorem addBound_415 : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} (e : InjectiveElimCondition Unit Empty σ) {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a Q α)] (ha : e.SignIdentityWittVectorCondition a Q), a ≤ 2 →
    ∀ {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) → ∀ {Hn : ℝ},
    (∀ v, 1 ≤ ν v ∧ (ν v : ℝ) ≤ Hn) → ∀ wi : ℤ, 0 ≤ wi → (wi : ℝ) ≤ Hn →
    (∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0) → Real.log Hn ≤ sc.T ^ (1 / 100 : ℝ) →
    Hn * sc.T ^ 4 * Q (e.lo ()) ≤ Q (e.up ()) → ∀ t : ℝ≥0, 1 ≤ t → ((t : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ → ∀ R : ℕ, (t : ℝ) * (2 * sc.G + 1) + 4 ≤ R →
    ∀ {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) {X Y : ℕ → ℝ → ℝ≥0}
      (idealMvPowerSeries_5 : w.AtTopMeasureCondition sc (e.matrixInProof_10 a Q (e.up ())) X) (famZMod_32 : w.AtTopMeasureCondition sc (Q (e.lo ())) Y) (δ₀ : ℝ),
    sc.ω.EvalGtNcardCondition (1 / 8) (fun P =>
      ∀ E₁ E₂ : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal (pairVariables E₁ E₂) →
        (Function.Injective fun v => ((ν v : ℤ) : AlgebraicClosureZMod P)) → ((a : ℕ) : AlgebraicClosureZMod P) ≠ 0 →
        (∀ v, (((a : ℤ) * (wi - ν v) + 1 : ℤ) : AlgebraicClosureZMod P) ≠ 0) →
        ∀ z : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F,
          (∀ v, z (((ν v : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) =
            t • (w.coneImpl P sc.n (st (e.up ())) (fun ω => E₁ ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) ⊞₂
              w.coneImpl P sc.n (st (e.lo ())) E₂)) →
          dist (((k : ℝ≥0) * t)⁻¹ • frobeniusLimit (P : ℕ)
              (Finset.univ.image fun v => (((ν v : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) z
              ((((wi : ℤ) : AlgebraicClosureZMod P) + ((a : ℕ) : AlgebraicClosureZMod P)⁻¹ : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)))
            (w.coneImpl P sc.n X (fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
                (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω) ⊞₂ w.coneImpl P sc.n Y E₂) ≤ δ₀) →
    sc.e ≤ (sc.T ^ c)⁻¹ →
      CondSuccCondition (comapSubmodule (e.ex a wi) (e.bijectiveBijectiveIffInjectiveAnd ha wi)
          (aevalEqAlgebraMap hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v =>
            comapSubmodule (e.mvPolynomialDvdAeval (ν v)) (e.submoduleCondition_3 (ν v)) (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)))
        (add (comapSubmodule (e.zModMatrix_4 a) (e.projMatrix_2 ha) idealMvPowerSeries_5.toNeZeroSubmoduleZModDigitsData.toFamImpl)
          (comapSubmodule (e.zMod_139 a) (e.zMod_142 ha) famZMod_32.toNeZeroSubmoduleZModDigitsData.toFamImpl))
        (δ₀ + sc.T ^ (-((1 / 3 : ℝ) ^ 5)) + 30 / t) := by
  refine ⟨1000, ?_⟩
  intro w sc e Q _ a _ ha ha2Impl k ν hν hk3 hkT Hn realInProof_57 wi hw0 hwH hoff logInProof_157 hQ t ht hΛ R hR st J nonnegativeStarIdentity sY idealMvPowerSeries_5 famZMod_32 δ₀
    hyp he X' hX'
  open MeasureTheoryBigOperatorsTheory_2 in
  have hT : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have hIndepGt : sc.T ≤ sc.G := sc.maxBound
  have hT0Impl : 0 < sc.T := by linarith
  have he0 : 0 < sc.e := sc.valuePos
  have ht1Impl : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have htposImpl : 0 < t := lt_of_lt_of_le one_pos ht
  have hk0Impl : 0 < k := by omega
  have ha1Impl : 1 ≤ a := ha.1
  have expInProof_149 : 1 ≤ Hn := le_trans (by exact_mod_cast (realInProof_57 ⟨0, hk0Impl⟩).1) (realInProof_57 ⟨0, hk0Impl⟩).2
  have hPowEqPowLePowRight_4 : sc.T ^ 2 ≤ sc.T ^ 1000 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have he2Impl : sc.e ≤ (sc.T ^ 2)⁻¹ := he.trans (inv_anti₀ (by positivity) hPowEqPowLePowRight_4)
  obtain ⟨hLogIdentity_37, -, -, hMulLeMulOfNonnegRightIdentity_37⟩ := sqrtBound hT hIndepGt ht1Impl hΛ
  set submoduleZMod_4 : MixedSampleSpace → Box Q := fun o => e.ex a wi (X' o) with submoduleZModSubmodule_4
  have hXv : IsUniformLocal submoduleZMod_4 := comapGt (e.bijectiveBijectiveIffInjectiveAnd ha wi) X' hX'
  obtain ⟨hAddBoundHX, hlowImpl, hInrGt_2, redInProof_15⟩ := addBound_428 e ha ha2Impl hw0 expInProof_149 hwH (T := sc.T) (by linarith) hQ hX'
  set z : Fin k → FamImpl w (Box Q) := fun v =>
    comapSubmodule (e.mvPolynomialDvdAeval (ν v)) (e.submoduleCondition_3 (ν v)) (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) with ratFunc_83
  set pt : ℤ × ℤ := ((a : ℤ) * wi + 1, (a : ℤ)) with rInProof_5
  have hptImpl : GcdCondition ν pt :=
    ⟨Int.isCoprime_iff_gcd_eq_one.1 ⟨1, -wi, by simp [rInProof_5]; ring⟩,
      fun v h => hoff v (by simp only [rInProof_5] at h; linear_combination h)⟩
  set S₁ : ℝ := sc.G * sc.T ^ 2 with hS₁
  have hPowEqPowSucc_12 : sc.T ^ 3 ≤ S₁ := by rw [hS₁, pow_succ']; nlinarith [pow_pos hT0Impl 2]
  have hPowLePowLeftIdentity_2 : 100 ≤ S₁ := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hT 3]
  have hPowLePowLeftIdentity_7 : sc.G ≤ S₁ := by rw [hS₁]; nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hT 2]
  set R₁ : ℝ := sc.G + sc.G + 1 / S₁ with hR₁
  set D₁ : ℝ := sc.G + sc.G + 10 ^ 4 * (sc.G + sc.G + 1) * Real.log S₁ with hPowBound_73
  set o : ℝ := sc.e + sc.e + 1 / S₁ with ho
  have hCastGtIdentity : ∀ {tgtInProof mvPolynomialInProof_1060 : ℕ} [NeZero tgtInProof] [NeZero mvPolynomialInProof_1060] {a' c' : ℕ → ℝ → ℝ≥0} (submoduleSubmoduleZMod : w.AtTopMeasureCondition sc tgtInProof a')
      (Jy : w.AtTopMeasureCondition sc mvPolynomialInProof_1060 c') {B : MixedSampleSpace → ZMod tgtInProof} {V : MixedSampleSpace → ZMod mvPolynomialInProof_1060}, IsUniformLocal B → IsUniformLocal V →
      w.IsHomogeneousSubalgebraCondition (submoduleSubmoduleZMod.Y B ⊞₂ Jy.Y V) R₁ D₁ o := by
    intro tgtInProof mvPolynomialInProof_1060 _ _ a' c' submoduleSubmoduleZMod Jy B V hB hV
    exact logInProof_56 sc.ω hPowLePowLeftIdentity_2 hPowLePowLeftIdentity_7 hPowLePowLeftIdentity_7 hPowLePowLeftIdentity_7 hPowLePowLeftIdentity_7 (hLogIdentity_37.trans' (by rw [hS₁])) (submoduleSubmoduleZMod.approx _ hB) (Jy.approx _ hV)
  have hlab : ∀ X : MixedSampleSpace → Box Q, IsUniformLocal X → ∀ v, w.IsHomogeneousSubalgebraCondition ((z v).Y X) R₁ D₁ o := by
    intro X hX v
    rw [ratFunc_83, matrixEqFamBox e J (ν v) X]
    exact hCastGtIdentity (J _) (J _) (coordGt (comapGt (e.submoduleCondition_3 (ν v)) X hX) _)
      (coordGt hX _)
  have hLtOfLtOfLeIdentity_29 : 0 < S₁ := by linarith
  have hPowEqBy_565 : 1 / S₁ ≤ (sc.T ^ 2)⁻¹ := by
    rw [one_div]; exact inv_anti₀ (by positivity) (by rw [hS₁]; exact le_mul_of_one_le_left (by positivity) (by linarith))
  have hPowEqBy_316 : (sc.T ^ 2)⁻¹ ≤ 1 / 10000 := by
    rw [one_div]; refine inv_anti₀ (by norm_num) ?_
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 2; norm_num at this ⊢; linarith
  have hTgt_4 : 0 ≤ 1 / S₁ := by positivity
  have hONonneg_2 : 0 ≤ o := by rw [ho]; linarith
  have hPowIdentity_59 : o ≤ 3 * (sc.T ^ 2)⁻¹ := by rw [ho]; linarith
  have hPrimrecSuccIdentity : o ≤ 1 := by linarith
  have hOneLeIffNeZeroIdentity_4 : 1 ≤ R₁ := by rw [hR₁]; linarith
  have hLogEqLogNonneg_42 : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have hLeTransIdentity_24 : 0 ≤ D₁ := by
    rw [hPowBound_73]; have : 0 ≤ 10 ^ 4 * (sc.G + sc.G + 1) * Real.log S₁ := mul_nonneg (by linarith) hLogEqLogNonneg_42
    linarith
  have hAddEqBy_213 : R₁ + o ≤ 2 * sc.G + 1 := by
    have h1 : sc.e ≤ 1 / 100 := sc.addLeLog.trans (by rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hT)
    rw [hR₁, ho]; linarith
  set R₀ : ℕ := ⌈(t : ℝ) * (R₁ + o) + 4⌉₊ with hR₀
  have hOneBound_53 : (t : ℝ) * (R₁ + o) + 4 ≤ R₀ := Nat.le_ceil _
  have hAddEqBy_16 : (R₀ : ℝ) ≤ t * (R₁ + o) + 5 := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (t : ℝ) * (R₁ + o) + 4); linarith
  have hByIdentity_309 : R₀ ≤ R := by
    apply Nat.ceil_le.2
    have : (t : ℝ) * (R₁ + o) ≤ t * (2 * sc.G + 1) := mul_le_mul_of_nonneg_left hAddEqBy_213 (by positivity)
    linarith
  have hCoeffConditionFam : ∀ v, CoeffCondition_3 (z v) ((R₀ : ℝ) / t) o := by
    intro v Z hZImpl
    obtain ⟨u, hu, hdu⟩ := hlab Z hZImpl v
    refine ⟨u, StepCondition.mono hu.range ?_, hdu⟩
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < t)]
    have h1 : (0 : ℝ) ≤ t * o := mul_nonneg (by positivity) hONonneg_2
    linarith
  have hHtposIdentity := pointsInProof_2 hν hptImpl hk0Impl htposImpl hByIdentity_309 z hCoeffConditionFam submoduleZMod_4 hXv
  set u : ℝ := sc.T ^ (1 / 100 : ℝ) with hu
  have hu3 : 3 ≤ u := le_trans (by exact_mod_cast hk3) hkT
  have hOneDivIdentity_2 : u ^ (100 : ℕ) = sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]; norm_num
  have hPowEqLeTrans_98 : (100 : ℝ) ≤ u ^ (99 : ℕ) := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hu3 99)
  have hTuImpl : 100 * u ≤ sc.T := by
    rw [← hOneDivIdentity_2, show (100 : ℕ) = 99 + 1 from rfl, pow_succ]
    have := mul_le_mul_of_nonneg_right hPowEqLeTrans_98 (by linarith : (0 : ℝ) ≤ u); linarith
  have hExpEqBy_9 : (k : ℝ) ≤ sc.T := by linarith
  set H3Impl : ℝ := 3 * Hn with hAevalIdentity_15
  have hTgt_3 : 1 ≤ H3Impl := by rw [hAevalIdentity_15]; linarith
  have hTgt_5 : ∀ v, |(ν v : ℝ)| ≤ H3Impl := fun v => by
    have h0 : (0 : ℝ) ≤ ν v := by exact_mod_cast (by linarith [(realInProof_57 v).1] : (0 : ℤ) ≤ ν v)
    rw [abs_of_nonneg h0, hAevalIdentity_15]; linarith [(realInProof_57 v).2]
  have hLogIdentity_5 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hLogEqBy_250 : Real.log H3Impl ≤ sc.T := by
    rw [hAevalIdentity_15, Real.log_mul (by norm_num) (by linarith)]; linarith
  have hHrEqHw : (0 : ℝ) ≤ wi := by exact_mod_cast hw0
  have hOneBound_43 : (1 : ℝ) ≤ a := by exact_mod_cast ha1Impl
  have hIdealEqHa_2 : (a : ℝ) ≤ 2 := by exact_mod_cast ha2Impl
  have realInProof_168 : |(pt.1 : ℝ)| ≤ H3Impl ∧ |(pt.2 : ℝ)| ≤ H3Impl := by
    have hMulEqMulNonneg_67 : (0 : ℝ) ≤ a * wi := mul_nonneg (by linarith) hHrEqHw
    have hMulEqMulLeMulOfNonnegRight_18 : (a : ℝ) * wi ≤ 2 * Hn := (mul_le_mul_of_nonneg_right hIdealEqHa_2 hHrEqHw).trans (by linarith)
    show |((((a : ℤ) * wi + 1 : ℤ)) : ℝ)| ≤ 3 * Hn ∧ |(((a : ℤ)) : ℝ)| ≤ 3 * Hn
    push_cast
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  obtain ⟨r, hBox_40, hr1, hr2Impl⟩ := resEqDist (w := w) (sc := sc) (Γ := Box Q) hk0Impl hExpEqBy_9 hν hTgt_3 hTgt_5
    hLogEqBy_250 hptImpl realInProof_168 ht hOneLeIffNeZeroIdentity_4 hLeTransIdentity_24 hONonneg_2 hPrimrecSuccIdentity hOneBound_53 hAddEqBy_16 (sqrtBound hT hIndepGt ht1Impl hΛ).2.1 z submoduleZMod_4 hXv (hlab submoduleZMod_4 hXv)
  have hUp : IsUniformLocal fun o => e.zModMatrix_4 a (X' o) := comapGt (e.projMatrix_2 ha) X' hX'
  have finrankLog_3 : IsUniformLocal fun o => e.zMod_139 a (X' o) := comapGt (e.zMod_142 ha) X' hX'
  set tgt := idealMvPowerSeries_5.Y (fun o => e.zModMatrix_4 a (X' o)) ⊞₂ famZMod_32.Y (fun o => e.zMod_139 a (X' o)) with hTargetEqMapSource
  have hTgtIdentity : w.IsHomogeneousSubalgebraCondition tgt R₁ D₁ o := hCastGtIdentity idealMvPowerSeries_5 famZMod_32 hUp finrankLog_3
  have hZModEqSubmoduleZMod : (fun o => e.zMod_139 a (X' o)) = fun o => submoduleZMod_4 o (e.lo ()) := funext fun o => hlowImpl o
  have hB : ∀ v, IsUniformLocal fun o => e.mvPolynomialDvdAeval (ν v) (submoduleZMod_4 o) (e.up ()) := fun v =>
    coordGt (comapGt (e.submoduleCondition_3 (ν v)) submoduleZMod_4 hXv) _
  have hSubmoduleZModEqCoordGt : IsUniformLocal fun o => submoduleZMod_4 o (e.lo ()) := coordGt hXv _
  have hZInProof := sc.ω.inductionOnEmptyMem Finset.univ (fun _ => 3 / sc.T) _ (fun v _ =>
    submoduleBound_57 he2Impl (J (e.up ())) (J (e.lo ())) (hB v) hSubmoduleZModEqCoordGt)
  have flipCondition_12 := submoduleBound_57 he2Impl idealMvPowerSeries_5 famZMod_32 hUp finrankLog_3
  have hMaxEqMaxLe := logNeZMod sc.ω hν expInProof_149 realInProof_57 ha1Impl ha2Impl hw0 hwH hoff
  have hτ : sc.τ ≤ (sc.T ^ 4)⁻¹ / 16 := by
    have hOneDivIdentity : sc.e ≤ 1 / 2 := sc.addLeLog.trans (by rw [one_div, one_div]; exact inv_anti₀ (by norm_num) (by linarith))
    have h1 : sc.e / sc.T ≤ 1 / (2 * sc.T) := by
      rw [div_le_div_iff₀ hT0Impl (by positivity)]; nlinarith only [hOneDivIdentity, hT0Impl]
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.hPowBound_2
      _ ≤ (1 / (2 * sc.T)) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
      _ = (sc.T ^ 4)⁻¹ / 16 := by field_simp; ring
  have hcoordEach_2 : 0 ≤ (sc.T ^ 4)⁻¹ := by positivity
  haveI : Nonempty (Fin k) := ⟨⟨0, hk0Impl⟩⟩
  have parInProof_21 := TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω
      (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω hr2Impl hyp) hZInProof) flipCondition_12) hMaxEqMaxLe) le_rfl (Q' := fun P =>
      dist (w.A.reduceFiltration P r) (w.A.reduceFiltration P tgt) ≤ 15 / sc.T + o + 10 / t + δ₀) (by
    rintro P errInProof_14 ⟨⟨⟨⟨hP1, hP2⟩, hdimLe⟩, modularGroup⟩, hinj, hAsIdealIffValuation, hAddEqBy_35⟩
    obtain ⟨E₁, E₂, hE, hCoeffMemExpBound, monicInProof_35⟩ := zModLeSubmodule_6 e J hXv errInProof_14
    have hTgt : IsUniformLocal E₂ := submoduleHASubmodule hE
    set y : Fin k → (w.A.res P).M.F := fun v =>
      w.coneImpl P sc.n (st (e.up ())) (fun ω => E₁ ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) ⊞₂
        w.coneImpl P sc.n (st (e.lo ())) E₂ with hy
    have hyv : ∀ v, dist (w.A.reduceFiltration P ((z v).Y submoduleZMod_4)) (y v) ≤ 5 / sc.T := by
      intro v
      have hlab' := matrixEqFamBox e J (ν v) submoduleZMod_4
      rw [show (z v).Y submoduleZMod_4 = _ from hlab']
      refine hdimLe v (Finset.mem_univ _) _ E₂ ?_ hTgt ?_ (monicInProof_35.trans (by linarith))
      · have := zModGt_6 hE (c₁ := 1) ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) isUnit_one
        simpa only [one_mul] using this
      · have h1 := zModLeSubmodule_7 (M := (P : ℕ) ^ sc.n) (E₁ := E₁) (E₂ := E₂) (V₁ := lieLeNorm fun o => submoduleZMod_4 o (e.up ()))
          (V₂ := lieLeNorm fun o => submoduleZMod_4 o (e.lo ())) (W := lieLeNorm fun o => e.mvPolynomialDvdAeval (ν v) (submoduleZMod_4 o) (e.up ())) 1 (ν v)
        have h3 : eventProbability (fun o => lieLeNorm (fun o => e.mvPolynomialDvdAeval (ν v) (submoduleZMod_4 o) (e.up ())) o ≠
            1 * lieLeNorm (fun o => submoduleZMod_4 o (e.up ())) o + ν v * lieLeNorm (fun o => submoduleZMod_4 o (e.lo ())) o) ≤ (sc.T ^ 4)⁻¹ := by
          simp only [one_mul]
          exact redInProof_15 (ν v) (by linarith [(realInProof_57 v).1]) (realInProof_57 v).2
        simp only [Int.cast_one, one_mul] at h1 h3
        linarith
    have spanUniv_33 : ∀ v, |(y v).firstMoment| ≤ 5 / sc.T := by
      intro v
      have h0 : (w.A.reduceFiltration P ((z v).Y submoduleZMod_4)).firstMoment = 0 := by
        rw [RangeEqTopOfSurjectiveEvalAddTheory_2.resIdentity_35]; exact (z v).mean submoduleZMod_4 hXv
      have := L2Filtration.subLeDist_2 (L := (w.A.res P).M.Sub Unit) (by exact (w.A.res P).mass)
        (w.A.reduceFiltration P ((z v).Y submoduleZMod_4)) (y v)
      rw [h0, zero_sub, abs_neg] at this
      exact this.trans (hyv v)
    have hinjImpl : Function.Injective fun v : Fin k => (((ν v : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) :=
      fun v v' h => hinj (OnePoint.coe_injective h)
    set z' : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F := fun p =>
      t • y (Function.invFun (fun v : Fin k => (((ν v : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) p) with hz'
    have hOnePointIdentity_8 : ∀ v, z' (((ν v : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) = t • y v := fun v =>
      congrArg (fun x => t • y x) (Function.leftInverse_invFun hinjImpl v)
    set s : AlgebraicClosureZMod P := ((wi : ℤ) : AlgebraicClosureZMod P) + ((a : ℕ) : AlgebraicClosureZMod P)⁻¹ with hs
    have zMod_271 : ∀ v, s ≠ ((ν v : ℤ) : AlgebraicClosureZMod P) := by
      intro v h
      apply hAddEqBy_35 v
      push_cast
      rw [← h, hs]
      field_simp
      ring
    have hIdealEqIsLocalRing : s * (pt.2 : AlgebraicClosureZMod P) = (pt.1 : AlgebraicClosureZMod P) := by
      rw [rInProof_5, hs]; push_cast; field_simp
    have hA := hP1 hinj s zMod_271 hIdealEqIsLocalRing y z' hOnePointIdentity_8
    have hH := hP2 E₁ E₂ hE hinj hAsIdealIffValuation hAddEqBy_35 z' hOnePointIdentity_8
    have hunit : IsUnit ((a : ℤ) : ZMod ((P : ℕ) ^ sc.n)) := by
      have hnd : ¬ (P : ℕ) ∣ a := fun hd => hAsIdealIffValuation ((CharP.cast_eq_zero_iff (AlgebraicClosureZMod P) (P : ℕ) a).2 hd)
      have hcop : Nat.Coprime a ((P : ℕ) ^ sc.n) :=
        Nat.Coprime.pow_right sc.n ((Nat.Prime.coprime_iff_not_dvd P.2).2 hnd).symm
      rw [Int.cast_natCast]; exact (ZMod.isUnit_iff_coprime a _).2 hcop
    have hEX : IsUniformLocal fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
        (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω := by
      have := zModGt_6 hE (((a : ℤ) * wi + 1 : ℤ) : ZMod ((P : ℕ) ^ sc.n)) hunit
      convert this using 2 with ω
      push_cast; ring
    have hZModGt_5 : eventProbability (fun o => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
        (E₁ o + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ o) + E₂ o ≠
          submoduleInProof_2 _ (lieLeNorm fun o => e.zModMatrix_4 a (X' o)) o) ≤ 3 * (sc.T ^ 4)⁻¹ := by
      have h1 := zModLeSubmodule_7 (M := (P : ℕ) ^ sc.n) (E₁ := E₁) (E₂ := E₂) (V₁ := lieLeNorm fun o => submoduleZMod_4 o (e.up ()))
        (V₂ := lieLeNorm fun o => submoduleZMod_4 o (e.lo ())) (W := lieLeNorm fun o => e.zModMatrix_4 a (X' o)) (a : ℤ) ((a : ℤ) * wi + 1)
      have h3 : eventProbability (fun o => lieLeNorm (fun o => e.zModMatrix_4 a (X' o)) o ≠ (a : ℤ) * lieLeNorm (fun o => submoduleZMod_4 o (e.up ())) o +
          ((a : ℤ) * wi + 1) * lieLeNorm (fun o => submoduleZMod_4 o (e.lo ())) o) ≤ 2 * (sc.T ^ 4)⁻¹ := by
        refine le_of_eq_of_le ?_ hInrGt_2
        congr 1; funext o; congr 1; simp only [lieLeNorm, InjectiveElimCondition.zModMatrix_4]; ring
      have h2 : eventProbability (fun o => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
          (E₁ o + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ o) + E₂ o ≠ submoduleInProof_2 _ (lieLeNorm fun o => e.zModMatrix_4 a (X' o)) o) =
          eventProbability (fun o => ((a : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₁ o +
            (((a : ℤ) * wi + 1 : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ o ≠ submoduleInProof_2 _ (lieLeNorm fun o => e.zModMatrix_4 a (X' o)) o) := by
        congr 1; funext o; congr 1; push_cast; ring
      rw [h2]; linarith
    have hZModIdentity_25 : eventProbability (fun o => E₂ o ≠ submoduleInProof_2 _ (lieLeNorm fun o => e.zMod_139 a (X' o)) o) ≤ 3 * (sc.T ^ 4)⁻¹ := by
      rw [hZModEqSubmoduleZMod]; linarith
    have hT' := modularGroup _ E₂ hEX hTgt hZModGt_5 hZModIdentity_25
    have hsum : (∑ v, (dist (w.A.reduceFiltration P ((z v).Y submoduleZMod_4)) (y v) + |(y v).firstMoment|)) / k ≤ 10 / sc.T := by
      have hMatrixIdentity_3 : (0 : ℝ) < k := by exact_mod_cast hk0Impl
      rw [div_le_iff₀ hMatrixIdentity_3]
      calc (∑ v, (dist (w.A.reduceFiltration P ((z v).Y submoduleZMod_4)) (y v) + |(y v).firstMoment|)) ≤ ∑ _v : Fin k, 10 / sc.T :=
            Finset.sum_le_sum fun v _ => (add_le_add (hyv v) (spanUniv_33 v)).trans_eq (by ring)
        _ = 10 / sc.T * k := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    calc dist (w.A.reduceFiltration P r) (w.A.reduceFiltration P tgt)
        ≤ dist (w.A.reduceFiltration P r) (((k : ℝ≥0) * t)⁻¹ • frobeniusLimit (P : ℕ)
              (Finset.univ.image fun v => (((ν v : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) z' (s : OnePoint (AlgebraicClosureZMod P))) +
            dist (((k : ℝ≥0) * t)⁻¹ • frobeniusLimit (P : ℕ)
              (Finset.univ.image fun v => (((ν v : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) z' (s : OnePoint (AlgebraicClosureZMod P)))
              (w.coneImpl P sc.n nonnegativeStarIdentity (fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
                (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω) ⊞₂ w.coneImpl P sc.n sY E₂) +
            dist (w.coneImpl P sc.n nonnegativeStarIdentity (fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
                (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω) ⊞₂ w.coneImpl P sc.n sY E₂)
              (w.A.reduceFiltration P tgt) := dist_triangle4 _ _ _ _
      _ ≤ (10 / sc.T + o + 10 / t) + δ₀ + 5 / sc.T := by
          rw [dist_comm _ (w.A.reduceFiltration P tgt)]
          gcongr
          exact hA.trans (by linarith)
      _ = 15 / sc.T + o + 10 / t + δ₀ := by ring)
  have hValueNonneg_23 : 0 < sc.ω.Λ := by have h6Impl := pow_pos hT0Impl 6; linarith
  have hSmoothHypersurfacesEqIdx : 1 / sc.T + 1 / 8 + ∑ _v : Fin k, 3 / sc.T + 3 / sc.T +
      ((k : ℝ) + 1) ^ 2 * Real.log (6 * Hn) / sc.ω.Λ ≤ 1 / 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : 1 / sc.T ≤ 1 / 100 := by rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hT
    have h2 : (k : ℝ) * (3 / sc.T) ≤ 3 / 100 := by
      have hMulIdentity_166 : (k : ℝ) * 100 ≤ sc.T := by linarith only [hkT, hTuImpl]
      rw [mul_div_assoc', div_le_div_iff₀ hT0Impl (by norm_num)]; linarith only [hMulIdentity_166]
    have hLogLePow_17 : Real.log (6 * Hn) ≤ sc.T := by
      rw [Real.log_mul (by norm_num) (by linarith only [expInProof_149])]
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6), logInProof_157, hTuImpl, hu3]
    have hOneBound_36 : 0 ≤ Real.log (6 * Hn) := Real.log_nonneg (by linarith only [expInProof_149])
    have h3 : ((k : ℝ) + 1) ^ 2 * Real.log (6 * Hn) ≤ sc.ω.Λ / 100 := by
      have hk1Impl : ((k : ℝ) + 1) ^ 2 ≤ (2 * sc.T) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith only [hkT, hTuImpl, hT, hu3]) 2
      have idealInProof_69 : (4 : ℝ) ≤ sc.T ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3; norm_num at this; linarith
      have coefficientNormMvPolynomial : 4 * sc.T ^ 3 ≤ sc.T ^ 6 := by
        calc 4 * sc.T ^ 3 ≤ sc.T ^ 3 * sc.T ^ 3 := mul_le_mul_of_nonneg_right idealInProof_69 (by positivity)
          _ = sc.T ^ 6 := by ring
      calc ((k : ℝ) + 1) ^ 2 * Real.log (6 * Hn) ≤ (2 * sc.T) ^ 2 * sc.T := by gcongr
        _ = 4 * sc.T ^ 3 := by ring
        _ ≤ sc.ω.Λ / 100 := coefficientNormMvPolynomial.trans hMulLeMulOfNonnegRightIdentity_37
    have h4 : ((k : ℝ) + 1) ^ 2 * Real.log (6 * Hn) / sc.ω.Λ ≤ 1 / 100 := by
      rw [div_le_iff₀ hValueNonneg_23]; linarith only [h3]
    have h5 : 3 / sc.T ≤ 3 / 100 := by rw [div_le_div_iff₀ hT0Impl (by norm_num)]; linarith only [hT]
    calc _ ≤ (1 / 100 + 1 / 8 + 3 / 100 + 3 / 100 + 1 / 100 : ℝ) := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have hMatrixZModEqZMod : R₁ + o + 10 + 2 * (1 / sc.T) ≤ 3 * sc.G := by
    have : 1 / sc.T ≤ 1 / 100 := by rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hT
    have h1 : 1 / S₁ ≤ 1 := by linarith only [hPowEqBy_565, hPowEqBy_316]
    have h2 : sc.e ≤ 1 := sc.addLeLog.trans (by linarith only [this])
    rw [hR₁, ho]; linarith only [this, h1, h2, hT, hIndepGt]
  have hSt : R₁ + 2 * (1 / sc.T) ≤ 3 * sc.G := by linarith only [hMatrixZModEqZMod, hONonneg_2]
  have hfin := ZeroFreeHalfPlane.PairMemDomUpperData.distLeSqrt (w := w) (x := r) (x' := tgt) (e := 0) ⟨r, hBox_40, (dist_self r).le⟩ hTgtIdentity
    (one_div_pos.2 hT0Impl) hMatrixZModEqZMod hSt
    (inv_pos.2 (mul_pos (mul_pos (by norm_num) (by linarith only [hT, hIndepGt])) (pow_pos hT0Impl 2)))
    sc.ω parInProof_21 ((add_le_add hSmoothHypersurfacesEqIdx (sqrtBound hT hIndepGt ht1Impl hΛ).2.2.1).trans_lt (by norm_num))
  have hDetIdentityDistinct : sc.G ≠ 0 := by linarith only [hT, hIndepGt]
  have hTne : sc.T ≠ 0 := hT0Impl.ne'
  have hsq : Real.sqrt (8 * (3 * sc.G) * (8 * (3 * sc.G) * sc.T ^ 2)⁻¹) = 1 / sc.T := by
    rw [show 8 * (3 * sc.G) * (8 * (3 * sc.G) * sc.T ^ 2)⁻¹ = (1 / sc.T) ^ 2 by field_simp]
    exact Real.sqrt_sq (one_div_pos.2 hT0Impl).le
  rw [hsq] at hfin
  have finsuppSingle_53 := sqrtBound_6 hT
  have hMonoIdentity_22 : 8 * o ≤ 6 / sc.T := by
    have h4 : (sc.T ^ 2)⁻¹ ≤ (4 * sc.T)⁻¹ :=
      inv_anti₀ (by positivity) (by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith only [hT]) hT0Impl.le)
    have h6Impl : (24 : ℝ) * (4 * sc.T)⁻¹ = 6 / sc.T := by field_simp; ring
    linarith only [hPowIdentity_59, h4, h6Impl]
  have hDivLeDivOfNonnegRightIdentity_3 : 24 / (t : ℝ) ≤ 30 / t := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  show dist ((aevalEqAlgebraMap hν pt t R z).Y submoduleZMod_4) tgt ≤ _
  calc dist ((aevalEqAlgebraMap hν pt t R z).Y submoduleZMod_4) tgt
      ≤ dist ((aevalEqAlgebraMap hν pt t R z).Y submoduleZMod_4) ((aevalEqAlgebraMap hν pt t R₀ z).Y submoduleZMod_4) + dist ((aevalEqAlgebraMap hν pt t R₀ z).Y submoduleZMod_4) r +
          dist r tgt := dist_triangle4 _ _ _ _
    _ ≤ (4 * o + 4 / t) + (o + 10 / t) + (15 / sc.T + o + 10 / t + δ₀ + 2 * (0 + o + 4 * (1 / sc.T)) + 1 / sc.T) := by
        rw [dist_comm, dist_comm _ r]
        gcongr
    _ ≤ δ₀ + sc.T ^ (-((1 / 3 : ℝ) ^ 5)) + 30 / t := by
        have : 24 / (t : ℝ) = 4 / t + 10 / t + 10 / t := by ring
        have h2 : 24 / sc.T + 8 * o ≤ 30 / sc.T := by
          have h7 : (24 : ℝ) / sc.T + 6 / sc.T = 30 / sc.T := by ring
          linarith only [hMonoIdentity_22, h7]
        have h3 : 15 / sc.T + 8 * (1 / sc.T) + 1 / sc.T = 24 / sc.T := by ring
        linarith only [this, h2, h3, finsuppSingle_53, hDivLeDivOfNonnegRightIdentity_3]

end ArtinLSeries.BoxShearEstimates.InjectiveElimCondition
