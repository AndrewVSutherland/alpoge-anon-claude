module
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.ModulusChanges.ModModOfDvd
public import P.GaloisPrimeEstimates.ScaleParameters.CardBoundLeRfl
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SumLeSumOfSubsetOfNonnegDist
public import P.GaloisPrimeEstimates.ModulusChanges.AttachHS
public import P.GaloisPrimeEstimates.ModulusChanges.TotalDegree
public import P.GaloisPrimeEstimates.ModulusChanges.CardStrictBound2
public import P.GaloisPrimeEstimates.ModulusChanges.SpanEqDerivation
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.ScHYTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

open Classical in
theorem quantitativeInProof_22 {ν : Type} [Fintype ν] {P : Nat.Primes} {n : ℕ} {ε : ℝ}
    {E : ν × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} {V : ν → MixedSampleSpace → 𝓞 L} (h : w.ScCondition P n ε E V)
    (i : ν × (L ≃ₐ[ℚ] L)) : IsUniformLocal (E i) :=
  ZeroFreeHalfPlane.evalAddMonoidHomZMod h.1 i

theorem submoduleGt_100 (sc : UltrafilterTendstoAtTopRepData) (σ : L ≃ₐ[ℚ] L) {q : ℕ} [NeZero q] {a₁ a₂ : ℕ → ℝ → ℝ≥0}
    (a : Unit × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) {G₀ e₀ : ℝ}
    (J₁ : w.NeZeroSubmoduleZModDigitsData sc.ω 1 q sc.n a₁ G₀ G₀ e₀ sc.τ e₀) (J₂ : w.NeZeroSubmoduleZModDigitsData sc.ω σ q sc.n a₂ G₀ G₀ e₀ sc.τ e₀)
    (hcone : ∀ (P : Nat.Primes) (E : Unit × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n)), (∀ i, IsUniformLocal (E i)) →
      (boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sc.n (a i) (E i)) =
        w.derivationInProof.coneImpl P sc.n a₁ (E ((), 1)) ⊞₂ w.derivationInProof.coneImpl P sc.n a₂ (E ((), σ)))
    (hω : w.subalgebraInProof sc.ω) (he₀ : 0 < e₀) (he : 60 * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀)
    (logInProof_163 : Real.log (G₀ / e₀) ≤ sc.T) (hG : 200 * w.algebraMapInProof * sc.T * G₀ ≤ sc.G)
    (Y : MixedSampleSpace → expIdentity w.D q) (hY : IsUniformLocal Y) :
    w.SubmoduleZModCondition sc a (fun _ => w.submoduleInProof_5 1 Y) (J₁.Y Y ⊞₂ J₂.Y Y) := by
  have hT := sc.tEqLeSelfPowLe
  have hIndepGt := sc.maxBound
  have hep := sc.valuePos
  have he1 : sc.e ≤ 1 / 100 := sc.addLeLog.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hdc : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := w.cardLeAlgebraMap
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have hc1 : (1 : ℝ) ≤ w.algebraMapInProof := hd1Impl.trans hdc
  have hOneBound_35 : e₀ ≤ 1 := by linarith
  have hScInProof_2 : (0 : ℝ) < G₀ := by linarith
  have hcTImpl : (100 : ℝ) ≤ w.algebraMapInProof * sc.T := by nlinarith
  obtain ⟨X, hAlgebraMapEqEval⟩ : ∃ X : ℝ, X = w.algebraMapInProof * sc.T * G₀ := ⟨_, rfl⟩
  have hMvPolynomialEqDegree : 100 * G₀ ≤ X := by rw [hAlgebraMapEqEval]; nlinarith
  have hGX : 200 * X ≤ sc.G := by rw [hAlgebraMapEqEval]; linarith [hG]
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = ((2 : ℕ) : ℝ) * (G₀ + 2) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hSdef]; positivity
  have hPowBound_77 : S ≤ 6 * G₀ := by rw [hSdef]; push_cast; linarith
  have hpos : 0 < 2 * S / e₀ := by rw [hSdef]; positivity
  have hL0Impl : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg (by
    rw [le_div_iff₀ he₀, hSdef]; push_cast; nlinarith)
  have hL : Real.log (2 * S / e₀) ≤ 3 * sc.T := by
    have hPowEqLeRfl : 2 * S / e₀ ≤ 12 * (G₀ / e₀) := by
      rw [show 12 * (G₀ / e₀) = 12 * G₀ / e₀ by ring]
      exact div_le_div_of_nonneg_right (by linarith) he₀.le
    have h12 : Real.log 12 ≤ 11 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12); linarith
    calc Real.log (2 * S / e₀) ≤ Real.log (12 * (G₀ / e₀)) := Real.log_le_log hpos hPowEqLeRfl
      _ = Real.log 12 + Real.log (G₀ / e₀) := Real.log_mul (by norm_num) (div_pos hScInProof_2 he₀).ne'
      _ ≤ 3 * sc.T := by linarith
  obtain ⟨submoduleInProof_23, hLdef⟩ : ∃ submoduleInProof_23 : ℝ, submoduleInProof_23 = Real.log (2 * S / e₀) := ⟨_, rfl⟩
  rw [← hLdef] at hL0Impl hL
  obtain ⟨matrixInProof_38, hMatrixAlgebraMap⟩ : ∃ matrixInProof_38 : ℝ, matrixInProof_38 = ((2 : ℕ) : ℝ) * G₀ + w.algebraMapInProof * ((2 : ℕ) : ℝ) * S * submoduleInProof_23 := ⟨_, rfl⟩
  have hSLImpl : S * submoduleInProof_23 ≤ (6 * G₀) * (3 * sc.T) := mul_le_mul hPowBound_77 hL hL0Impl (by positivity)
  have hLogIdentity_86 : w.algebraMapInProof * (S * submoduleInProof_23) ≤ 18 * X := by
    have h := mul_le_mul_of_nonneg_left hSLImpl (by linarith : (0 : ℝ) ≤ w.algebraMapInProof)
    have e : w.algebraMapInProof * ((6 * G₀) * (3 * sc.T)) = 18 * X := by rw [hAlgebraMapEqEval]; ring
    linarith
  have hAlgebraMapEqMulNonneg_3 : 0 ≤ w.algebraMapInProof * (S * submoduleInProof_23) := mul_nonneg (by linarith) (mul_nonneg hS0 hL0Impl)
  have hHspecIdentity : matrixInProof_38 = 2 * G₀ + 2 * (w.algebraMapInProof * (S * submoduleInProof_23)) := by rw [hMatrixAlgebraMap]; push_cast; ring
  have hMatrixIdentity_11 : 0 ≤ matrixInProof_38 := by rw [hHspecIdentity]; linarith
  have hHt : matrixInProof_38 ≤ sc.G := by rw [hHspecIdentity]; linarith
  have hSLeSubmoduleCompletion : 2 * S ≤ sc.G := by linarith
  have hZeroLocusDistinct : S ≤ sc.G := by linarith
  have hDLeCard : (Fintype.card w.D : ℝ) ≤ sc.G := by nlinarith
  have hScEqLeTrans : (100 : ℝ) ≤ sc.G := hT.trans hIndepGt
  have hΛ : (Fintype.card w.D : ℝ) * (8 * S * ((2 : ℕ) : ℝ) ^ 3 * matrixInProof_38) / (sc.e / 4) ^ 3 ≤ sc.ω.Λ := by
    refine le_trans ?_ sc.hPowBound
    rw [div_le_iff₀ (by positivity), div_pow, div_pow]
    have hR : sc.G ^ 20 / sc.e ^ 20 * (sc.e ^ 3 / 4 ^ 3) = sc.G ^ 20 / (64 * sc.e ^ 17) := by
      field_simp
      ring
    rw [hR, le_div_iff₀ (by positivity)]
    have hPowEqPowLeOne_2 : sc.e ^ 17 ≤ 1 := pow_le_one₀ hep.le (by linarith)
    have hPowEqMulLeMulOfNonnegRight_2 : (4096 : ℝ) ≤ sc.G ^ 17 :=
      calc (4096 : ℝ) ≤ 100 ^ 17 := by norm_num
        _ ≤ sc.G ^ 17 := pow_le_pow_left₀ (by norm_num) hScEqLeTrans 17
    have hCoeffInProof_8 : S * matrixInProof_38 ≤ sc.G * sc.G := mul_le_mul hZeroLocusDistinct hHt hMatrixIdentity_11 (by linarith)
    have hCardIdentity_94 : (Fintype.card w.D : ℝ) * (S * matrixInProof_38) ≤ sc.G * (sc.G * sc.G) :=
      mul_le_mul hDLeCard hCoeffInProof_8 (mul_nonneg hS0 hMatrixIdentity_11) (by linarith)
    have h8Impl : (Fintype.card w.D : ℝ) * (S * matrixInProof_38) * sc.e ^ 17 ≤ sc.G * (sc.G * sc.G) * 1 :=
      mul_le_mul hCardIdentity_94 hPowEqPowLeOne_2 (by positivity) (by positivity)
    have hMDivisibility := mul_le_mul_of_nonneg_right hPowEqMulLeMulOfNonnegRight_2 (by positivity : (0 : ℝ) ≤ sc.G ^ 3)
    have e1 : (Fintype.card w.D : ℝ) * (8 * S * ((2 : ℕ) : ℝ) ^ 3 * matrixInProof_38) * (64 * sc.e ^ 17) =
        4096 * ((Fintype.card w.D : ℝ) * (S * matrixInProof_38) * sc.e ^ 17) := by push_cast; ring
    have e2 : sc.G * (sc.G * sc.G) * 1 = sc.G ^ 3 := by ring
    have e3Impl : sc.G ^ 17 * sc.G ^ 3 = sc.G ^ 20 := by ring
    rw [e1]
    rw [e2] at h8Impl
    rw [e3Impl] at hMDivisibility
    linarith
  have hValueNonneg_27 : (Fintype.card w.D : ℝ) * (8 * S * ((2 : ℕ) : ℝ) ^ 3 * (((2 : ℕ) : ℝ) * G₀ +
      w.algebraMapInProof * ((2 : ℕ) : ℝ) * S * Real.log (2 * S / e₀))) / (sc.e / 4) ^ 3 ≤ sc.ω.Λ := by
    rw [← hLdef, ← hMatrixAlgebraMap]; exact hΛ
  set u : Fin 2 → w.W.M.F := ![J₁.Y Y, J₂.Y Y] with hu
  have hu0 : ∀ i, (u i).firstMoment = 0 ∧ w.IsHomogeneousSubalgebraCondition (u i) G₀ G₀ e₀ := by
    intro i
    fin_cases i
    exacts [⟨PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.eNNRealLeBall w J₁ hY, J₁.approx Y hY⟩, ⟨PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.eNNRealLeBall w J₂ hY, J₂.approx Y hY⟩]
  obtain ⟨hLamMembership, hOrderOfEqP⟩ := w.spanGtDist (Finset.univ : Finset (Fin 2)) (N := 2) (by simp) (by norm_num) u
    (fun _ => 1) sc.ω hω (fun i _ => (hu0 i).1) (fun i _ => (hu0 i).2) (fun _ _ => le_rfl) hG₀
    (by linarith) he₀ hOneBound_35 (by positivity) hSdef hValueNonneg_27
  simp only [one_smul] at hLamMembership hOrderOfEqP
  rw [← hLdef, ← hMatrixAlgebraMap] at hLamMembership
  have hx : (boxSum Finset.univ u) = J₁.Y Y ⊞₂ J₂.Y Y := LevelLift.spanIdentity_6 u
  rw [hx] at hLamMembership hOrderOfEqP
  refine ⟨hx ▸ w.spanEqZero_5 Finset.univ u (fun i _ => (hu0 i).1),
    PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w hLamMembership hSLeSubmoduleCompletion hHt (by push_cast; linarith), ?_⟩
  have hn₁ := J₁.names Y hY
  have hn₂ := J₂.names Y hY
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono (ω := sc.ω) (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt (ω := sc.ω) (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt (ω := sc.ω) hn₁ hn₂) hOrderOfEqP)
    (by linarith) ?_
  rintro P _ ⟨⟨h₁, h₂⟩, hm⟩ E hE
  have hHyx : ∀ i, IsUniformLocal (E i) := quantitativeInProof_22 w hE
  convert_to dist (w.polynomialIdentity P (J₁.Y Y ⊞₂ J₂.Y Y))
      (w.derivationInProof.coneImpl P sc.n a₁ (E ((), 1)) ⊞₂ w.derivationInProof.coneImpl P sc.n a₂ (E ((), σ))) ≤ sc.e using 2
  · exact hcone P E hHyx
  have hh₁ : w.DigitsCondition P sc.n sc.τ (E ((), 1)) (fun o => lieLeNorm (w.linearIndependentMemSubmodule 1) (Y o)) :=
    ⟨hHyx _, by simpa only [one_smul] using hE.2 () 1⟩
  have hh₂ : w.DigitsCondition P sc.n sc.τ (E ((), σ)) (fun o => lieLeNorm (w.linearIndependentMemSubmodule σ) (Y o)) := by
    refine ⟨hHyx _, ?_⟩
    have h := hE.2 () σ
    convert h using 4 with o
    exact congrArg (w.fractionRingAlgebraMap P sc.n) (w.toExtOneSmulEq σ Y o)
  have hvImpl : (boxSum Finset.univ fun i => w.polynomialIdentity P (u i)) = w.polynomialIdentity P (J₁.Y Y) ⊞₂ w.polynomialIdentity P (J₂.Y Y) :=
    LevelLift.spanIdentity_6 _
  have hlip := distBound_7 (Finset.univ : Finset (Fin 2)) (fun i => w.polynomialIdentity P (u i))
    ![w.derivationInProof.coneImpl P sc.n a₁ (E ((), 1)), w.derivationInProof.coneImpl P sc.n a₂ (E ((), σ))]
  rw [hvImpl, LevelLift.spanIdentity_6, Fin.sum_univ_two] at hlip
  have hd₁ : dist (w.polynomialIdentity P (J₁.Y Y)) (w.derivationInProof.coneImpl P sc.n a₁ (E ((), 1))) ≤ e₀ := h₁ _ hh₁
  have hd₂ : dist (w.polynomialIdentity P (J₂.Y Y)) (w.derivationInProof.coneImpl P sc.n a₂ (E ((), σ))) ≤ e₀ := h₂ _ hh₂
  rw [hvImpl] at hm
  calc dist (w.polynomialIdentity P (J₁.Y Y ⊞₂ J₂.Y Y))
        (w.derivationInProof.coneImpl P sc.n a₁ (E ((), 1)) ⊞₂ w.derivationInProof.coneImpl P sc.n a₂ (E ((), σ)))
      ≤ dist (w.polynomialIdentity P (J₁.Y Y ⊞₂ J₂.Y Y)) (w.polynomialIdentity P (J₁.Y Y) ⊞₂ w.polynomialIdentity P (J₂.Y Y)) +
          dist (w.polynomialIdentity P (J₁.Y Y) ⊞₂ w.polynomialIdentity P (J₂.Y Y))
            (w.derivationInProof.coneImpl P sc.n a₁ (E ((), 1)) ⊞₂ w.derivationInProof.coneImpl P sc.n a₂ (E ((), σ))) := dist_triangle _ _ _
    _ ≤ (20 * ((2 : ℕ) : ℝ) * e₀ + sc.e / 4) + (e₀ + e₀) := by
        refine add_le_add hm (hlip.trans ?_)
        exact add_le_add (by simpa [hu] using hd₁) (by simpa [hu] using hd₂)
    _ ≤ sc.e := by push_cast; linarith

theorem scGtLeRfl (sc sc₁ sc' : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (h1 : sc₁.n = 1) (hω : sc₁.ω = sc.ω) (hT : sc₁.T = sc.T)
    (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hG : sc₁.G = sc.G) (hlo : sc₁.lo = sc.lo) (hY : sc₁.Y = sc.Y)
    (hc : w.algebraMapInProof ≤ sc.T) (hTT : sc.T ≤ sc'.T) (hScIdentity_4 : sc'.ω = sc.ω) (hn' : sc'.n = sc.n) (hScIdentity_5 : sc'.lo = sc.lo) (hY' : sc'.Y = sc.Y)
    (hτ' : sc'.τ ≤ sc.τ) (heImpl : 60 * (Fintype.card w.D : ℝ) * sc.e ≤ sc'.e)
    (cardInProof_134 : (Fintype.card w.D : ℝ) * sc.e + sc'.e / 2 ≤ 1 / 10)
    (hG' : 50 * w.algebraMapInProof * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G ≤ sc'.G) (differentiableOnEqExp : Real.log (sc.G / sc.e) ≤ sc'.T)
    (σ : L ≃ₐ[ℚ] L) {Lp : ℕ} (finiteTypeEqSpec : TowerConstantsImpl g Lp) (iA tA : ℕ) (hIABound : iA ≤ tA) (htA : tA ≤ g.K) {adjoinMembership : ℕ} [NeZero adjoinMembership]
    (prodMulDistribHprod : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc'.τ * adjoinMembership)
    (adjoinMembership_3 : w.AtTopMeasureCondition sc₁ 1 adjoinMembership (g.icoIndicator iA tA)) (adjoinMembership_35 : w.AtTopMeasureCondition sc σ adjoinMembership (finiteTypeEqSpec.rangeCardBound iA))
    (Y : MixedSampleSpace → expIdentity w.D adjoinMembership) (hYLePow : IsUniformLocal Y) :
    w.SubmoduleZModCondition sc' (fun i : Unit × (L ≃ₐ[ℚ] L) => (leRfl_2 σ (g.leRfl iA tA) (finiteTypeEqSpec.cardBoundLeRfl iA) i.2).of_applyInProof)
      (fun _ => w.submoduleInProof_5 1 Y) (adjoinMembership_3.Y Y ⊞₂ adjoinMembership_35.Y Y) := by
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have hc1 : (1 : ℝ) ≤ w.algebraMapInProof := hd1Impl.trans w.cardLeAlgebraMap
  have hMatrixIdentity_2 : (0 : ℝ) < sc.G := by linarith [sc.tEqLeSelfPowLe, sc.maxBound]
  have hA1 : MeasurableCondition 1 (g.icoIndicator iA tA) := h1 ▸ adjoinMembership_3.of_applyInProof
  have hAn : MeasurableCondition sc'.n (g.icoIndicator iA tA) :=
    ⟨hA1.1, hA1.2.1, hA1.2.2.1, fun m hm => hA1.2.2.2 m (le_trans sc'.nBound hm)⟩
  have hNatDegreeLeN_3 : MeasurableCondition sc'.n (finiteTypeEqSpec.rangeCardBound iA) := hn' ▸ adjoinMembership_35.of_applyInProof
  have key : ∀ {ω₁ : TotalDegreeRegularCondition} {n₁ : ℕ} {G₁ e₁ τ₁ : ℝ}
      (J : w.NeZeroSubmoduleZModDigitsData ω₁ 1 adjoinMembership n₁ (g.icoIndicator iA tA) G₁ G₁ e₁ τ₁ e₁), ω₁ = sc.ω → n₁ = 1 → G₁ = sc.G →
      e₁ = sc.e → τ₁ = sc.τ →
      ∃ J' : w.NeZeroSubmoduleZModDigitsData sc.ω 1 adjoinMembership 1 (g.icoIndicator iA tA) sc.G sc.G sc.e sc.τ sc.e, J'.Y = J.Y := by
    intro ω₁ n₁ G₁ e₁ τ₁ J h₁ h₂ h₃ h₄ h₅
    subst h₁ h₂ h₃ h₄ h₅
    exact ⟨J, rfl⟩
  obtain ⟨J₀, hJ₀⟩ := key adjoinMembership_3.toNeZeroSubmoduleZModDigitsData hω h1 hG he hτ
  obtain ⟨J₁', hMapNeZeroDistinct_4⟩ := PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.totalDegreeInProof w hA1 J₀ sc.nBound
  obtain ⟨hMonoLeRfl, hMonoLeRfl_2⟩ := PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.mono w J₁' le_rfl le_rfl le_rfl hτ' le_rfl
  obtain ⟨hBox_24, hBox_26⟩ := PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.mono w adjoinMembership_35.toNeZeroSubmoduleZModDigitsData le_rfl le_rfl le_rfl hτ' le_rfl
  have hJ₁ : ∃ J : w.NeZeroSubmoduleZModDigitsData sc'.ω 1 adjoinMembership sc'.n (g.icoIndicator iA tA) sc.G sc.G sc.e sc'.τ sc.e, J.Y = adjoinMembership_3.Y := by
    rw [hScIdentity_4, hn']
    exact ⟨hMonoLeRfl, by rw [hMonoLeRfl_2, hMapNeZeroDistinct_4, hJ₀]⟩
  have hEqInProof_41 : ∃ J : w.NeZeroSubmoduleZModDigitsData sc'.ω σ adjoinMembership sc'.n (finiteTypeEqSpec.rangeCardBound iA) sc.G sc.G sc.e sc'.τ sc.e, J.Y = adjoinMembership_35.Y := by
    rw [hScIdentity_4, hn']
    exact ⟨hBox_24, hBox_26⟩
  obtain ⟨K₁, hK₁⟩ := hJ₁
  obtain ⟨K₂, hK₂⟩ := hEqInProof_41
  have hSubalgebraIdentity_6 : w.subalgebraInProof sc'.ω := hScIdentity_4 ▸ hω ▸ adjoinMembership_3.subalgebraInProof_10
  have hLeRflIdentity_3 : 60 * sc.e ≤ sc'.e := by nlinarith [sc.valuePos]
  have hd2Impl : (4 : ℝ) ≤ ((Fintype.card w.D : ℝ) + 2) ^ 2 := by nlinarith
  have hAlgebraMapEqBy_27 : 200 * w.algebraMapInProof * sc'.T * sc.G ≤ sc'.G := by
    have h0 : 0 ≤ 50 * w.algebraMapInProof * sc'.T * sc.G := by
      have := sc'.tEqLeSelfPowLe
      positivity
    nlinarith
  have hres := submoduleGt_100 w sc' σ
    (fun i : Unit × (L ≃ₐ[ℚ] L) => (leRfl_2 σ (g.leRfl iA tA) (finiteTypeEqSpec.cardBoundLeRfl iA) i.2).of_applyInProof) K₁ K₂
    (fun P E hE => OrTrueTrueOrTheory.spanEqDerivation w P sc'.n g σ finiteTypeEqSpec iA tA hIABound htA hAn hNatDegreeLeN_3 E hE) hSubalgebraIdentity_6 sc.valuePos hLeRflIdentity_3
    (by linarith [sc.tEqLeSelfPowLe, sc.maxBound]) differentiableOnEqExp hAlgebraMapEqBy_27 Y hYLePow
  rw [hK₁, hK₂] at hres
  exact hres

end ZeroFreeHalfPlane.Field.QuantitativeImpl.ScHYTheory
