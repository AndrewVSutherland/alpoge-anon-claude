module
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.GaloisPrimeEstimates.TruncatedTowers.MatrixBound
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.DistLeAdd4
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.QBound
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace CardEqNatCardCardAutEqFinrankTheory

theorem sqrtBound_7 (w : PairMemDomUpperData L) {q : ℕ} [NeZero q] {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) {Γ : Type} [Fintype Γ]
    (f : expIdentity w.D q → Γ) {T : ℝ} (hq : (Fintype.card w.D : ℝ) * Real.log q ≤ T) :
    radius (entropyFiltration w.W (f ∘ X)) ≤ √T := by
  have h1 : H (f ∘ X) ≤ H X := logIdentityCardBoundLe hX.1 (fun ω ω' h => by simp [Function.comp, h])
  rw [hX.H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow] at h1
  rw [← Real.sqrt_sq (valueNonneg _), radius_sq_entropyFiltration_eq_entropy (hX.1.comp f)]
  exact Real.sqrt_le_sqrt (h1.trans hq)

theorem cardIdentity_22 (w : PairMemDomUpperData L) : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
  rw [Fintype.card_eq_nat_card (α := L ≃ₐ[ℚ] L), IsGalois.card_aut_eq_finrank, Module.finrank_eq_card_basis w.b]

theorem oneBound_60 (sc : UltrafilterTendstoAtTopRepData) : sc.τ ≤ 1 := by
  have hT := sc.tEqLeSelfPowLe
  have he := sc.valuePos
  have hTi : 1 / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith [sc.addLeLog]
  exact sc.hPowBound_2.trans (pow_le_one₀ (div_nonneg he.le (by linarith)) h1)

end CardEqNatCardCardAutEqFinrankTheory

open CardEqNatCardCardAutEqFinrankTheory

theorem matrixBound_84 (w : PairMemDomUpperData L) {sc : UltrafilterTendstoAtTopRepData} {M M₀ : ℕ} [NeZero M] [NeZero M₀]
    {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : w.MulSemiringActionCarrier sc M a) (J' : w.MulSemiringActionCarrier sc M₀ a) (hc : w.algebraMapInProof ≤ sc.T) (hM : M₀ ≤ M)
    {X : MixedSampleSpace → expIdentity w.D M} {X' : MixedSampleSpace → expIdentity w.D M₀} (hX : IsUniformLocal X) (hX' : IsUniformLocal X') {ρ : ℝ}
    (hρ : eventProbability (fun o => w.submoduleInProof_5 1 X o ≠ w.submoduleInProof_5 1 X' o) ≤ ρ) (hLe_113 : ρ ≤ sc.τ / 4) {Γ : Type} [Fintype Γ]
    (f : 𝓞 L → Γ) (hf : Real.log (Fintype.card Γ) ≤ sc.T) :
    conePairing (w.pderivIdentity J X) (entropyFiltration w.W (f ∘ w.submoduleInProof_5 1 X)) ≤
      conePairing (w.pderivIdentity J' X') (entropyFiltration w.W (f ∘ w.submoduleInProof_5 1 X')) + 40 * (Fintype.card w.D : ℝ) * sc.e * √sc.T +
        2 * binEntropyBound ρ sc.T * (radius (w.pderivIdentity J X) + radius (w.pderivIdentity J' X')) := by
  have hτ1 := oneBound_60 sc
  have hlab : ∀ τ : L ≃ₐ[ℚ] L, eventProbability (fun o => w.submoduleInProof_5 τ X o ≠ w.submoduleInProof_5 τ X' o) ≤ sc.τ / 2 := fun τ => by
    refine le_trans (AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun o h => ?_) (hρ.trans (by linarith [sc.valuePos_2]))
    intro h'
    exact h (by rw [PairMemDomUpperData.toExtOneSmulEq w τ X o, PairMemDomUpperData.toExtOneSmulEq w τ X' o, h'])
  have hdist : dist (w.pderivIdentity J X) (w.pderivIdentity J' X') ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (20 * sc.e) := by
    refine (distBound_7 _ _ _).trans ?_
    calc ∑ τ ∈ Finset.univ, dist ((J τ).Y X) ((J' τ).Y X') ≤ ∑ sumLeSum ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), 20 * sc.e :=
          Finset.sum_le_sum fun τ _ => ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.AtTopMeasureCondition.distLeMul_12 w (J τ) hc (J' τ) hX hX' (hlab τ)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hL : Loc (f ∘ w.submoduleInProof_5 1 X) := (w.locInProof_17 1 hX.1).comp f
  have hL' : Loc (f ∘ w.submoduleInProof_5 1 X') := (w.locInProof_17 1 hX'.1).comp f
  have hF : dist (entropyFiltration w.W (f ∘ w.submoduleInProof_5 1 X)) (entropyFiltration w.W (f ∘ w.submoduleInProof_5 1 X')) ≤ 2 * binEntropyBound ρ sc.T :=
    ZeroFreeHalfPlane.distLeMul_3 w.W hL hL'
      (le_trans (AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun o h => by intro h'; apply h; simp only [Function.comp_apply, h']) hρ) (by linarith) hf
  have hLamEqAbsLeOfSqLeSq : radius (entropyFiltration w.W (f ∘ w.submoduleInProof_5 1 X')) ≤ √sc.T := by
    rw [← Real.sqrt_sq (valueNonneg _), radius_sq_entropyFiltration_eq_entropy hL']
    exact Real.sqrt_le_sqrt ((ZeroFreeHalfPlane.logBound_3 hL').trans hf)
  have hA := matrixLeDist_2 (w.pderivIdentity J X) (entropyFiltration w.W (f ∘ w.submoduleInProof_5 1 X)) (entropyFiltration w.W (f ∘ w.submoduleInProof_5 1 X'))
  have hB := matrixLeDist_2 (entropyFiltration w.W (f ∘ w.submoduleInProof_5 1 X')) (w.pderivIdentity J X) (w.pderivIdentity J' X')
  rw [matrixIdentity (entropyFiltration _ _) (w.pderivIdentity J X), matrixIdentity (entropyFiltration _ _) (w.pderivIdentity J' X')] at hB
  have he : 0 ≤ sc.e := sc.valuePos.le
  have hs : 0 ≤ √sc.T := Real.sqrt_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
  have hfaImpl : 0 ≤ binEntropyBound ρ sc.T := Real.sqrt_nonneg _
  have hCoeffMemComap : radius (w.pderivIdentity J X) * dist (entropyFiltration w.W (f ∘ w.submoduleInProof_5 1 X)) (entropyFiltration w.W (f ∘ w.submoduleInProof_5 1 X')) ≤
      radius (w.pderivIdentity J X) * (2 * binEntropyBound ρ sc.T) := mul_le_mul_of_nonneg_left hF (valueNonneg _)
  have hpB : radius (entropyFiltration w.W (f ∘ w.submoduleInProof_5 1 X')) * dist (w.pderivIdentity J X) (w.pderivIdentity J' X') ≤
      √sc.T * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (20 * sc.e)) :=
    mul_le_mul hLamEqAbsLeOfSqLeSq hdist dist_nonneg hs
  have hA' := (le_abs_self _).trans hA
  have hB' := (le_abs_self _).trans hB
  have h3 : 0 ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * √sc.T := mul_nonneg (mul_nonneg hd he) hs
  have h4 : √sc.T * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (20 * sc.e)) =
      20 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * √sc.T) := by ring
  have h5 : 0 ≤ binEntropyBound ρ sc.T * radius (w.pderivIdentity J' X') := mul_nonneg hfaImpl (valueNonneg _)
  rw [← cardIdentity_22 w]
  nlinarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl
