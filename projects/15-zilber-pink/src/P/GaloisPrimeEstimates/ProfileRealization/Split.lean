module
public import P.GaloisPrimeEstimates.ProfileRealization.SrcCompatAevalIffTgtData
public import P.ResidueConePoints.PrimewiseSpans.MeasurableConditionCardCondition
public import P.ResidueConePoints.PrimewiseSpans.InstNeZeroElim
public import P.GaloisPrimeEstimates.ProfileRealization.LamMatrix
public import P.GaloisPrimeEstimates.ProfileRealization.OneDivLeOneDivOfLeSqrtLog
public import P.ResidueConePoints.PrimewiseSpans.DistLeLog
public import P.GaloisPrimeEstimates.ProfileRealization.Reindex3
public import P.ResidueConePoints.PrimewiseSpans.InlIdentity
public import P.ResidueConePoints.PrimewiseSpans.DistEqCone
public import P.ResidueConePoints.PrimewiseSpans.TsubLeSelfInvPos
public import P.GaloisPrimeEstimates.ResidueCoordinates.SubmoduleExpIdentity
public import P.ResidueConePoints.PrimewiseSpans.DistLeCard
public import P.GaloisPrimeEstimates.ProfileRealization.IsRatGtDist2
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.CardNeZero
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.ResidueConePoints.PrimewiseSpans.MulLePow

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem distBound_123 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (u v a b c d : X) :
    dist ((((u ⊞₂ a) ⊞₂ b) ⊞₂ c) ⊞₂ d) ((((v ⊞₂ a) ⊞₂ b) ⊞₂ c) ⊞₂ d) ≤ dist u v := by
  have h1 := distBound (((u ⊞₂ a) ⊞₂ b) ⊞₂ c) d (((v ⊞₂ a) ⊞₂ b) ⊞₂ c) d
  have h2 := distBound ((u ⊞₂ a) ⊞₂ b) c ((v ⊞₂ a) ⊞₂ b) c
  have h3 := distBound (u ⊞₂ a) b (v ⊞₂ a) b
  have h4 := distBound u a v a
  simp only [dist_self, add_zero] at h1 h2 h3 h4
  linarith

theorem PairMemDomUpperData.SrcCompatAevalIffTgtData.split {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : MeasurableConditionCardCondition ω S n a) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (hq : w.MatrixPosCardBitsData ω S n q) (hq' : w.MatrixPosCardBitsData ω S n q')
    (hqqImpl : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α) {θ : ℝ≥0} (hθ : (θ : ℝ) ≤ S) {B e : ℝ} (hB : B ≤ 3 * G) (he : e ≤ 5 / 2)
    {β : L ≃ₐ[ℚ] L} (h : w.SrcCompatAevalIffTgtData ω S n a β q B e) :
    w.SrcCompatAevalIffTgtData ω S n (fun P => Sum.elim (fun α i μ => min (a P α i μ) θ) (fun α i μ => a P α i μ - θ)) β
      (Sum.elim q q') (B + S ^ 30) (e + 1 / S) := by
  classical
  have hSBound_3 : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hω : w.subalgebraInProof ω := hreg.2.1
  have hD : (Fintype.card w.D : ℝ) ≤ S := hreg.finrankLeNcard
  have hcard : (Fintype.card σ : ℝ) ≤ S := by
    have := (Nat.cast_nonneg (Fintype.card σ) : (0 : ℝ) ≤ _); linarith
  have hUnfoldIdentity : 0 ≤ rankLeMinpoly S := by unfold rankLeMinpoly; positivity
  have hByIdentity_27 : rankLeMinpoly S ≤ 1 / 10 := by
    have hinv : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
    unfold rankLeMinpoly
    calc S⁻¹ ^ 20 ≤ S⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 10 := by rw [pow_one]; linarith
  have hMulEqBy_48 : S * rankLeMinpoly S ≤ 1 / 100 := by
    have hinv : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
    have : S * rankLeMinpoly S = S⁻¹ ^ 19 := by unfold rankLeMinpoly; field_simp
    rw [this]
    calc S⁻¹ ^ 19 ≤ S⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 100 := by rw [pow_one]; linarith
  have hMulEqLeMulOfOneLeLeft_10 : rankLeMinpoly S ≤ S * rankLeMinpoly S := le_mul_of_one_le_left hUnfoldIdentity (by linarith)
  obtain ⟨T, hTS⟩ : ∃ T : ℝ≥0, (T : ℝ) = S := ⟨S.toNNReal, Real.coe_toNNReal _ hS0.le⟩
  obtain ⟨Z, X', I, I', hd, setoidInProof_19, submoduleSize_26, hIZ, hXI, hIX⟩ := ArithmeticCondition.existsSubmoduleExpIdentity_2 (D := w.D) q q'
  have hZu : IsUniformLocal Z := (indepIff.1 setoidInProof_19).1
  have hXLeExp : IsUniformLocal X' := (indepIff.1 setoidInProof_19).2.1
  have hst' := ZeroFreeHalfPlane.ArithmeticCondition.elimGt_12 ha hσ θ
  have hScEqHn : w.MatrixPosCardBitsData ω S n (Sum.elim q q') := fun x => by
    cases x with
    | inl α => exact hq α
    | inr α => exact hq' α
  refine PairMemDomUpperData.hXConj hst' hω (X := fun γ o => ArithmeticCondition.submoduleExpIdentity_12 Z X' γ o) (ArithmeticCondition.submoduleIndepEquivGt_3 setoidInProof_19) ?_
  obtain ⟨y₀, f₀, hy₀, hf₀, hInfinitePlaceEqLog, rationalInProof_6⟩ :=
    h (fun α o => expIdentity_3 (w.linearIndependentMemSubmodule β) (Z o α) (lieLeNorm (w.linearIndependentMemSubmodule β) (X' o α))) (ArithmeticCondition.expIdentityGt_2 (w.linearIndependentMemSubmodule β) setoidInProof_19)
  have hHZ := ArithmeticCondition.expIdentityLePow_2 hZu hS0.le (fun α => (hq α).1) hcard
  have hHLeAdd := ArithmeticCondition.expIdentityLePow_2 hXLeExp hS0.le (fun α => (hq' α).1) hcard
  have hHIPos : H (submoduleSize I) ≤ S ^ 2 := (logIdentityCardBoundLe hZu.1 hIZ).trans hHZ.1
  have hSubmoduleSizeIdentity_2 : H (submoduleSize I') ≤ S ^ 2 := (logIdentityCardBoundLe hXLeExp.1 hIX).trans hHLeAdd.1
  obtain ⟨y, hy, hDepGtIdentity⟩ := w.isRatGtDist hreg hy₀ hB hZu.1 hXLeExp.1 hHZ.1 hHLeAdd.1 hHIPos hSubmoduleSizeIdentity_2 hθ hTS.le
  have key : ∀ P ∈ ω.S, ∃ E : σ ⊕ σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n),
      w.SubmoduleCondition_2 P n (4 * rankLeMinpoly S) E (fun γ => w.submoduleInProof_5 β (ArithmeticCondition.submoduleExpIdentity_12 Z X' γ)) ∧
      (dist (w.polynomialIdentity P y) ((((w.polynomialIdentity P y₀ ⊞₂ θ • entropyFiltration (w.A.res P) X') ⊞₂ T • entropyFiltration (w.A.res P) Z) ⊞₂
          T • negCoordinateFiltration (w.A.res P) I) ⊞₂ θ • negCoordinateFiltration (w.A.res P) I') ≤ S⁻¹ ^ 8 →
        dist (w.polynomialIdentity P y) (w.derivationInProof.lNeCard P n (Sum.elim (fun α i μ => min (a P α i μ) θ)
          (fun α i μ => a P α i μ - θ)) E) ≤ f₀ P + S⁻¹ ^ 2) := by
    intro P hP
    have hSp : P ∈ w.submoduleAddSubmonoid := hω hP
    have naturalInProof_35 : 7 ≤ (P : ℕ) := ω.naturalInProof P hP
    have hrd : ∀ x : 𝓞 L, w.fractionRingAlgebraMap P n x = w.primesZMod P hSp n x := fun x => w.spanIdentity_12 hSp n x
    have hρ : ∃ j, IsUnit (w.primesZMod P hSp n (w.linearIndependentMemSubmodule β j)) := by
      obtain ⟨j, hj⟩ := w.existsIsUnit hSp β n
      exact ⟨j, by rwa [hrd] at hj⟩
    have hPowIdentity_56 : ∀ α, 4 * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q α := fun α => by
      rw [Nat.cast_pow]; exact (hq α).2 P hP
    have hPowIdentity_71 : ∀ α, 4 * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q' α := fun α => by
      rw [Nat.cast_pow]; exact (hq' α).2 P hP
    have hSmoothHypersurfacesEqIdx : ∀ α, (((P : ℕ) ^ n : ℕ) : ℝ) / q α ≤ rankLeMinpoly S / 4 := fun α =>
      ZeroFreeHalfPlane.ArithmeticCondition.unfoldEqOrLtLe hS0 (Nat.cast_nonneg _) (hPowIdentity_56 α)
    have hUnivGtCard : ∀ α, (((P : ℕ) ^ n : ℕ) : ℝ) / q' α ≤ rankLeMinpoly S / 4 := fun α =>
      ZeroFreeHalfPlane.ArithmeticCondition.unfoldEqOrLtLe hS0 (Nat.cast_nonneg _) (hPowIdentity_71 α)
    have hMulEqLinearCombination : ∀ α, (q' α : ℝ) / q α ≤ rankLeMinpoly S := fun α =>
      ZeroFreeHalfPlane.ArithmeticCondition.ltOfLtOfLeDivLeIffLe hS0 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q' α))) (hqqImpl α)
    have hInrGt_2 : ∀ α, (Fintype.card w.D : ℝ) * q' α / q α ≤ S * rankLeMinpoly S := fun α => by
      rw [mul_div_assoc]
      exact mul_le_mul hD (hMulEqLinearCombination α) (by positivity) hS0.le
    obtain ⟨Θ, carrierInProof, _, _, _, _, _, _, dec, bIdentity, F, F', Q, Q', hinj, hinjImpl, hdec, bIdentity_56, hU, hZF, indepInProof_44⟩ :=
      ArithmeticCondition.injectiveEqBIdentity (w.linearIndependentMemSubmodule β) (w.primesZMod P hSp n) hρ setoidInProof_19
        (fun α => ZeroFreeHalfPlane.ArithmeticCondition.mLeQ hSBound_3 (hPowIdentity_56 α)) (fun α => ZeroFreeHalfPlane.ArithmeticCondition.mLeQ hSBound_3 (hPowIdentity_71 α))
    have hE0 := ArithmeticCondition.elimGt_16 (w.linearIndependentMemSubmodule β) (w.primesZMod P hSp n) hdec bIdentity_56 hU hZF indepInProof_44 (t := 4 * rankLeMinpoly S)
      (fun α => (hSmoothHypersurfacesEqIdx α).trans (by linarith)) (fun α => (hUnivGtCard α).trans (by linarith))
    have hAlgebraMapNeRatFunc : w.SubmoduleCondition_2 P n (4 * rankLeMinpoly S) (fun γ => Sum.elim (fun α o => F o α) (fun α o => F' o α) γ)
        (fun γ => w.submoduleInProof_5 β (ArithmeticCondition.submoduleExpIdentity_12 Z X' γ)) :=
      ⟨hE0.1, fun γ => by simpa only [hrd] using hE0.2 γ⟩
    refine ⟨_, hAlgebraMapNeRatFunc, fun hgood => ?_⟩
    obtain ⟨-, -, htP⟩ := lamMatrix w (β := β) (by linarith) hω ha hq
      (X := fun α o => expIdentity_3 (w.linearIndependentMemSubmodule β) (Z o α) (lieLeNorm (w.linearIndependentMemSubmodule β) (X' o α))) (ArithmeticCondition.expIdentityGt_2 (w.linearIndependentMemSubmodule β) setoidInProof_19)
    obtain ⟨hPrimesGt_2, hbdP, naturalInProof_40, E'', hE''⟩ := htP P hP
    obtain ⟨hsuImpl, derivationInProof_135⟩ := ArithmeticCondition.expIdentityLeCard_4 (w.linearIndependentMemSubmodule β) (w.primesZMod P hSp n) hdec bIdentity_56 setoidInProof_19 hU hZF indepInProof_44
    have hAddDistinct_7 : ∀ α, eventProbability (fun o => F o α + F' o α ≠
        w.fractionRingAlgebraMap P n (lieLeNorm (w.linearIndependentMemSubmodule β) (expIdentity_3 (w.linearIndependentMemSubmodule β) (Z o α) (lieLeNorm (w.linearIndependentMemSubmodule β) (X' o α))))) ≤
        (((P : ℕ) ^ n : ℕ) : ℝ) / q α + (((P : ℕ) ^ n : ℕ) : ℝ) / q' α +
          (Fintype.card w.D : ℝ) * q' α / q α := fun α => by
      simpa only [hrd] using derivationInProof_135 α
    have hLogLeS : 0 ≤ (n : ℝ) * Real.log P :=
      mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast (Nat.Prime.one_lt P.2).le))
    have realInProof_51 : ∀ t h : ℝ, 0 ≤ toFunToLex t h := fun t h => Real.sqrt_nonneg _
    have h1 : dist (w.polynomialIdentity P y₀) (w.derivationInProof.lNeCard P n (a P) (fun α o => F o α + F' o α)) ≤ f₀ P + S⁻¹ ^ 4 := by
      have isSymmInProof_33 : ∀ α, eventProbability (fun o => E'' α o ≠ F o α + F' o α) ≤
          rankLeMinpoly S + (rankLeMinpoly S / 4 + rankLeMinpoly S / 4 + S * rankLeMinpoly S) :=
        fun α => (ZeroFreeHalfPlane.ArithmeticCondition.addBound_66 (E'' α)
          (fun o => w.fractionRingAlgebraMap P n (lieLeNorm (w.linearIndependentMemSubmodule β) (expIdentity_3 (w.linearIndependentMemSubmodule β) (Z o α) (lieLeNorm (w.linearIndependentMemSubmodule β) (X' o α)))))
          (fun o => F o α + F' o α)).trans
            (add_le_add (hE''.2 α) ((hAddDistinct_7 α).trans (by linarith [hSmoothHypersurfacesEqIdx α, hUnivGtCard α, hInrGt_2 α])))
      have hfarImpl := w.derivationInProof.distLeCard P hPrimesGt_2 hbdP hE''.1 hsuImpl (by positivity)
        (by linarith) isSymmInProof_33
      have hAlgebraMapIdentity_15 : dist (w.derivationInProof.lNeCard P n (a P) E'') (w.derivationInProof.lNeCard P n (a P) (fun α o => F o α + F' o α)) ≤
          S⁻¹ ^ 4 := by
        refine hfarImpl.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by linarith))
          (realInProof_51 _ _)).trans ?_)
        exact RpowLeRpowOfExponentGeInvLeOfInvLeTheory.mulLePow_28 hSBound_3 (by positivity) (by linarith) hLogLeS naturalInProof_40
      calc dist (w.polynomialIdentity P y₀) (w.derivationInProof.lNeCard P n (a P) (fun α o => F o α + F' o α))
          ≤ dist (w.polynomialIdentity P y₀) (w.derivationInProof.lNeCard P n (a P) E'') +
              dist (w.derivationInProof.lNeCard P n (a P) E'') (w.derivationInProof.lNeCard P n (a P) (fun α o => F o α + F' o α)) :=
            dist_triangle _ _ _
        _ ≤ f₀ P + S⁻¹ ^ 4 := add_le_add (rationalInProof_6 P hP E'' hE'') hAlgebraMapIdentity_15
    have hAevalEqDerivation : IsUniformLocal (pairVariables F Q) := (indepIff.1 hU).1
    have hIndepIffIdentity_2 : IsUniformLocal (pairVariables F' Q') := (indepIff.1 hU).2.1
    have hRangeEqBy_6 : ∑ α, (((P : ℕ) ^ n : ℕ) : ℝ) / q α ≤ S⁻¹ ^ 19 :=
      (Finset.sum_le_sum fun α _ => hSmoothHypersurfacesEqIdx α).trans (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact ZeroFreeHalfPlane.ArithmeticCondition.submoduleLePow_2 hSBound_3 (Nat.cast_nonneg _) hcard)
    have hCardIdentity_29 : ∑ α, (((P : ℕ) ^ n : ℕ) : ℝ) / q' α ≤ S⁻¹ ^ 19 :=
      (Finset.sum_le_sum fun α _ => hUnivGtCard α).trans (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact ZeroFreeHalfPlane.ArithmeticCondition.submoduleLePow_2 hSBound_3 (Nat.cast_nonneg _) hcard)
    have hToSubringIdentity : S⁻¹ ^ 19 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    have hLogCard : 0 ≤ Real.log (Fintype.card ((α : σ) → expIdentity w.D (q α))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hZModIdentity_22 : 0 ≤ Real.log (Fintype.card ((α : σ) → expIdentity w.D (q' α))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hη : dist (entropyFiltration (w.core P).W' Z) (entropyFiltration (w.core P).W' (pairVariables F Q)) ≤ S⁻¹ ^ 6 :=
      (ArithmeticCondition.distLog_2 _ hZu hinj hAevalEqDerivation hZF (hRangeEqBy_6.trans hToSubringIdentity)).trans
        (ZeroFreeHalfPlane.ArithmeticCondition.mulLePow_20 hSBound_3 (Finset.sum_nonneg fun α _ => by positivity) hRangeEqBy_6 hLogCard hHZ.2)
    have existsCongr : dist (entropyFiltration (w.core P).W' X') (entropyFiltration (w.core P).W' (pairVariables F' Q')) ≤ S⁻¹ ^ 6 :=
      (ArithmeticCondition.distLog_2 _ hXLeExp hinjImpl hIndepIffIdentity_2 indepInProof_44 (hCardIdentity_29.trans hToSubringIdentity)).trans
        (ZeroFreeHalfPlane.ArithmeticCondition.mulLePow_20 hSBound_3 (Finset.sum_nonneg fun α _ => by positivity) hCardIdentity_29 hZModIdentity_22 hHLeAdd.2)
    have hTleImpl : ∀ α i μ, a P α i μ ≤ T := fun α i μ => by
      rw [← NNReal.coe_le_coe, hTS]; exact hbdP α i μ
    have h3 := w.derivationInProof.distLeCard_7 P naturalInProof_35 (θ := θ) hPrimesGt_2 (fun α μ => hTleImpl α 0 μ) hTleImpl hd hZu.1 hXLeExp.1 submoduleSize_26 hIZ hXI hIX
      hU hη existsCongr
      (f := fun α z => w.primesZMod P hSp n (lieLeNorm (w.linearIndependentMemSubmodule β) (z α)))
      (f' := fun α z => w.primesZMod P hSp n (lieLeNorm (w.linearIndependentMemSubmodule β) (z α))) (τ' := rankLeMinpoly S / 4) (by positivity)
      (by linarith)
      (fun α => (ArithmeticCondition.arithmeticConditionLe (w.linearIndependentMemSubmodule β) (w.primesZMod P hSp n) hdec hZF α).trans (hSmoothHypersurfacesEqIdx α))
      (fun α => (ArithmeticCondition.arithmeticConditionLe (w.linearIndependentMemSubmodule β) (w.primesZMod P hSp n) bIdentity_56 indepInProof_44 α).trans (hUnivGtCard α))
    have h4 : 4 * S * Fintype.card σ * toFunToLex (2 * (rankLeMinpoly S / 4)) (n * Real.log P) ≤ S⁻¹ ^ 4 := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by linarith)) (realInProof_51 _ _)).trans ?_
      exact mulLePow_5 hSBound_3 (by positivity) (by linarith) hLogLeS naturalInProof_40
    have hsplit : w.derivationInProof.lNeCard P n (Sum.elim (fun α i μ => min (a P α i μ) θ) (fun α i μ => a P α i μ - θ))
        (fun γ => Sum.elim (fun α o => F o α) (fun α o => F' o α) γ) =
        w.derivationInProof.lNeCard P n (fun α i μ => min (a P α i μ) θ) (fun α o => F o α) ⊞₂
          w.derivationInProof.lNeCard P n (fun α i μ => a P α i μ - θ) (fun α o => F' o α) :=
      ZeroFreeHalfPlane.PairMemDomUpperData.inlIdentity_7 w.derivationInProof P naturalInProof_35 (hst'.1 P hP).1 hE0.1
    rw [hsplit]
    have h2 := distBound_123 (w.polynomialIdentity P y₀) (w.derivationInProof.lNeCard P n (a P) (fun α o => F o α + F' o α))
      (θ • entropyFiltration (w.A.res P) X') (T • entropyFiltration (w.A.res P) Z) (T • negCoordinateFiltration (w.A.res P) I) (θ • negCoordinateFiltration (w.A.res P) I')
    have hfin := ZeroFreeHalfPlane.ArithmeticCondition.logLeMax (f := f₀ P) hSBound_3 θ.2 hθ
    have hCombIdentity := dist_triangle4 (w.polynomialIdentity P y)
      ((((w.polynomialIdentity P y₀ ⊞₂ θ • entropyFiltration (w.A.res P) X') ⊞₂ T • entropyFiltration (w.A.res P) Z) ⊞₂ T • negCoordinateFiltration (w.A.res P) I) ⊞₂
        θ • negCoordinateFiltration (w.A.res P) I')
      ((((w.derivationInProof.lNeCard P n (a P) (fun α o => F o α + F' o α) ⊞₂ θ • entropyFiltration (w.A.res P) X') ⊞₂
        T • entropyFiltration (w.A.res P) Z) ⊞₂ T • negCoordinateFiltration (w.A.res P) I) ⊞₂ θ • negCoordinateFiltration (w.A.res P) I')
      (w.derivationInProof.lNeCard P n (fun α i μ => min (a P α i μ) θ) (fun α o => F o α) ⊞₂
          w.derivationInProof.lNeCard P n (fun α i μ => a P α i μ - θ) (fun α o => F' o α))
    rw [hTS] at h3
    have h5 := hCombIdentity.trans (add_le_add (add_le_add hgood h2) h3)
    have h6Impl := h5.trans (add_le_add (add_le_add le_rfl h1)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 (by norm_num))))
    exact h6Impl.trans hfin
  choose! E hE hclImpl using key
  refine w.oneDivLeOneDivOfLeSqrtLog hreg (lamMatrix w (by linarith) hω hst' hScEqHn (ArithmeticCondition.submoduleIndepEquivGt_3 setoidInProof_19)) hy le_rfl E hE
    hf₀ (by linarith) hInfinitePlaceEqLog ?_
  exact TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hDepGtIdentity le_rfl fun P hP hg => hclImpl P hP hg

end ZeroFreeHalfPlane.Field.QuantitativeImpl
