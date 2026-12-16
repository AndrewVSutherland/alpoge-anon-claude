module

public import P.GaloisPrimeEstimates.GaloisConjugateShifts.ArtinLSeries
public import P.ResidueConePoints.ProfileSpans.LabSpanRange
public import P.GaloisResidueFamilies.RationalApproximationBounds.ZModBound
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.ProfileRealization.IsRatLeDist
public import P.GaloisPrimeEstimates.ModulusChanges.DistEqCone
public import P.ResidueConePoints.PrimewiseSpans.InlIdentity
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem SubmoduleExpIdentityCondition.exit {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData sc.ω S G) (hc : w.algebraMapInProof ≤ sc.T)
    (hST : S ≤ sc.T) (hPowBound_106 : sc.e ≤ S⁻¹ ^ 14) (hLe_101 : sc.τ ≤ rankLeMinpoly S) {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    (hq : w.MatrixPosCardBitsData sc.ω S sc.n q) {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.MulSemiringActionCarrier sc (q α) (a α))
    {c₀ : ℝ≥0} (hc₀ : 0 < c₀) (hOneBound_55 : c₀ ≤ 1) (realInProof_145 : (c₀ : ℝ)⁻¹ ≤ S)
    (ballInProof_13 : (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) {s : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hs : MeasurableConditionCardCondition sc.ω S sc.n s) {B e ρ : ℝ} (hB : B ≤ G) (he : 0 ≤ e) (hρ : 0 ≤ ρ)
    (hd : ∀ P ∈ sc.ω.S, ∑ i : σ × (L ≃ₐ[ℚ] L), ZeroFreeHalfPlane.Cone.finrankZMod (P : ℕ) sc.n (s P i) (a i.1 i.2) ≤ ρ ^ 2)
    (h : SubmoduleExpIdentityCondition w sc.ω S sc.n (fun P i => c₀ • s P i) q B e) :
    ∀ X : ∀ α, MixedSampleSpace → expIdentity w.D (q α), IsUniformLocal (fun o α => X α o) →
      w.IsHomogeneousSubalgebraCondition (w.spanUniv_8 J X) (S ^ 3 / c₀) (B / c₀) (3 * e / c₀ + ρ + 1) := by
  classical
  intro X hX
  have hSBound_3 : (100 : ℝ) ≤ S := hreg.1.1
  have hSLeSubmoduleCompletion : S ^ 50 ≤ G := hreg.1.2.1
  have hPowEqPowLePowRight : G ^ 1000 ≤ sc.ω.Λ := hreg.1.2.2.2
  have hIn : w.subalgebraInProof sc.ω := hreg.2.1
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hPowEqLeSelfPow_46 : S ≤ S ^ 50 := le_self_pow₀ hS1 (by norm_num)
  have hG1Impl : 1 ≤ G := by linarith
  have liftInProof_38 : G ≤ G ^ 2 := le_self_pow₀ hG1Impl (by norm_num)
  have hToSubringIdentity : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hSBound_3
  have hInvNonnegIdentity_9 : 0 ≤ S⁻¹ := inv_nonneg.2 hS0.le
  have hHtt : (0 : ℝ) < c₀ := by exact_mod_cast hc₀
  have he0 : 0 < sc.e := sc.valuePos
  have inlInProof_57 : 0 < sc.τ := sc.valuePos_2
  have hByIdentity_27 : rankLeMinpoly S ≤ 1 := by
    show S⁻¹ ^ 20 ≤ 1
    exact pow_le_one₀ hInvNonnegIdentity_9 (by linarith)
  have hτ1 : sc.τ ≤ 1 := hLe_101.trans hByIdentity_27
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  obtain ⟨y, f, hy, rEqZero, hfm, hfy⟩ := h X (by convert hX)
  have hy' : w.IsRat (c₀⁻¹ • y) (S ^ 3 / c₀) (B / c₀) := by
    have h1 := hy.smul c₀⁻¹
    rw [NNReal.coe_inv] at h1
    rwa [div_eq_inv_mul, div_eq_inv_mul]
  obtain ⟨x', hx', hSubEqValuation, hAevalEqZero⟩ := PowLePowOfLeOneAddLeAddThreeTheory.zModBound_29 hreg hc hST hPowBound_106 hLe_101 J ballInProof_13 X hX
  set CoeffConstantZeroCondition : ℝ := max (sc.G ^ 2 * S ^ 20) (G ^ 2) with hSb
  have hPowEqLeMaxRight : G ^ 2 ≤ CoeffConstantZeroCondition := le_max_right _ _
  have hmarkedImpl : (100 : ℝ) ≤ CoeffConstantZeroCondition := by linarith
  have hPowEqBy_463 : sc.G ≤ sc.G ^ 2 * S ^ 20 := by
    have h1 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
    have h2 : sc.G ≤ sc.G ^ 2 := le_self_pow₀ (by linarith [sc.tEqLeSelfPowLe, sc.maxBound]) (by norm_num)
    nlinarith [sc.tEqLeSelfPowLe, sc.maxBound]
  have hAlgebraMapEqBy_41 : w.algebraMapInProof ≤ CoeffConstantZeroCondition := by
    have := le_max_left (sc.G ^ 2 * S ^ 20) (G ^ 2)
    linarith [sc.maxBound]
  have hPowEqBy_356 : 1 / CoeffConstantZeroCondition ≤ S⁻¹ ^ 6 := by
    have h6Impl : S ^ 6 ≤ CoeffConstantZeroCondition := by
      have : S ^ 6 ≤ S ^ 50 := pow_le_pow_right₀ hS1 (by norm_num)
      linarith
    rw [inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) h6Impl
  have hPowEqLeSelfPow_2 : S⁻¹ ^ 6 ≤ S⁻¹ := pow_le_of_le_one hInvNonnegIdentity_9 (by linarith) (by norm_num)
  have hValueNonneg : 0 ≤ S⁻¹ ^ 6 := by positivity
  have natAddInProof_5 : S ^ 3 / c₀ ≤ CoeffConstantZeroCondition := by
    have h1 : S ^ 3 / c₀ ≤ S ^ 4 := by
      rw [div_eq_mul_inv]
      calc S ^ 3 * (c₀ : ℝ)⁻¹ ≤ S ^ 3 * S := mul_le_mul_of_nonneg_left realInProof_145 (by positivity)
        _ = S ^ 4 := by ring
    have h2 : S ^ 4 ≤ S ^ 50 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have hBy : B / c₀ ≤ CoeffConstantZeroCondition := by
    rcases le_total 0 B with hB0 | hB0
    · have h1 : B / c₀ ≤ G * S := by
        rw [div_eq_mul_inv]
        exact mul_le_mul hB realInProof_145 (by positivity) (by linarith)
      have h2 : G * S ≤ G ^ 2 := by nlinarith
      linarith
    · have : B / c₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hB0 hHtt.le
      linarith
  have castAddInProof_7 : sc.G ^ 2 * S ^ 20 ≤ CoeffConstantZeroCondition := le_max_left _ _
  have hΛ : CoeffConstantZeroCondition ^ 10 ≤ sc.ω.Λ := by
    have finrankInProof_24 : (G ^ 2) ^ 10 ≤ sc.ω.Λ := by
      rw [← pow_mul]
      exact le_trans (pow_le_pow_right₀ hG1Impl (by norm_num)) hPowEqPowLePowRight
    have hinv : S ^ 14 ≤ 1 / sc.e := by
      rw [le_div_iff₀ he0]
      calc S ^ 14 * sc.e ≤ S ^ 14 * S⁻¹ ^ 14 := mul_le_mul_of_nonneg_left hPowBound_106 (by positivity)
        _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hS0.ne', one_pow]
    have realInProof_47 : (sc.G ^ 2 * S ^ 20) ^ 10 ≤ sc.ω.Λ := by
      refine le_trans ?_ sc.hPowBound
      have hG0Impl : 0 ≤ sc.G := by linarith [sc.tEqLeSelfPowLe, sc.maxBound]
      rw [div_eq_mul_one_div, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      refine mul_le_mul (le_of_eq (by norm_num)) ?_ (by positivity) (by positivity)
      calc S ^ (20 * 10) ≤ S ^ 280 := pow_le_pow_right₀ hS1 (by norm_num)
        _ = (S ^ 14) ^ 20 := by rw [← pow_mul]
        _ ≤ (1 / sc.e) ^ 20 := pow_le_pow_left₀ (by positivity) hinv 20
    rcases max_choice (sc.G ^ 2 * S ^ 20) (G ^ 2) with hm | hm <;> rw [hSb, hm] <;> assumption
  obtain ⟨v, -, -, hMb⟩ := isRatLeDist w sc.ω hIn hmarkedImpl hAlgebraMapEqBy_41 hPowEqBy_356 (by linarith) natAddInProof_5 castAddInProof_7 hBy castAddInProof_7 hΛ hy' hx'
  have hK : 0 < 3 * e + c₀ / 8 := by linarith
  have hMf := TotalDegreeRegularCondition.unfoldLeDivIffLe sc.ω rEqZero (K := 3 * e + c₀ / 8) hK hfm
  have mvPolynomialOptionEquivPolynomial : e / (3 * e + c₀ / 8) ≤ 1 / 3 := by rw [div_le_iff₀ hK]; linarith
  obtain ⟨P, hP, ⟨hfP, hBNotMemRoots⟩, hxP⟩ :=
    TotalDegreeRegularCondition.EvalGtNcardCondition.exists sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω hMf hMb) hAevalEqZero) (by linarith)
  have hSp : P ∈ w.submoduleAddSubmonoid := hIn (Finset.mem_coe.mpr hP)
  have h7 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P hP
  have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
  have hY0Impl : (0 : ℝ) ≤ sc.Y := le_trans (by positivity) hPY
  set Q : ℕ := (P : ℕ) ^ sc.n * ⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ with hQ
  have hMulBound_37 : 0 < (Fintype.card w.D : ℝ) / sc.τ := div_pos (by linarith) inlInProof_57
  have hPQ : (P : ℕ) ^ sc.n ≤ Q := by
    rw [hQ]; exact Nat.le_mul_of_pos_right _ (Nat.ceil_pos.2 hMulBound_37)
  have hValueEqZero_29 : ∀ α, Q ≤ q α := fun α => by
    have h1 := (J α 1).hat
    have hceil : (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ) ≤ (Fintype.card w.D : ℝ) / sc.τ + 1 :=
      (Nat.ceil_lt_add_one hMulBound_37.le).le
    have hSumMemRange : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) hPY _
    have h9Impl : 1 ≤ 9 * (Fintype.card w.D : ℝ) / sc.τ := by rw [le_div_iff₀ inlInProof_57]; linarith
    have h10Impl : (Fintype.card w.D : ℝ) / sc.τ + 1 ≤ 10 * (Fintype.card w.D : ℝ) / sc.τ := by
      have : 10 * (Fintype.card w.D : ℝ) / sc.τ = (Fintype.card w.D : ℝ) / sc.τ + 9 * (Fintype.card w.D : ℝ) / sc.τ := by
        ring
      linarith
    have h11Impl : sc.Y ^ sc.n * (10 * (Fintype.card w.D : ℝ) / sc.τ) ≤ q α := by
      rw [← mul_div_assoc, div_le_iff₀ inlInProof_57]
      have : sc.Y ^ sc.n * (10 * (Fintype.card w.D : ℝ)) = 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n := by ring
      linarith
    have key : ((P : ℕ) : ℝ) ^ sc.n * (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ) ≤ q α :=
      calc ((P : ℕ) : ℝ) ^ sc.n * (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ)
          ≤ sc.Y ^ sc.n * ((Fintype.card w.D : ℝ) / sc.τ + 1) :=
            mul_le_mul hSumMemRange hceil (by positivity) (pow_nonneg hY0Impl _)
        _ ≤ sc.Y ^ sc.n * (10 * (Fintype.card w.D : ℝ) / sc.τ) :=
            mul_le_mul_of_nonneg_left h10Impl (pow_nonneg hY0Impl _)
        _ ≤ q α := h11Impl
    rw [hQ]
    exact_mod_cast key
  obtain ⟨E, liminfInProof⟩ := w.zModGt_4 hSp sc.n Q hPQ hValueEqZero_29 X hX
  have hErrBound : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / (Q : ℝ) ≤ sc.τ := by
    rw [hQ]
    push_cast
    have hPowEqPowPos_4 : (0 : ℝ) < ((P : ℕ) : ℝ) ^ sc.n := pow_pos (by exact_mod_cast P.prop.pos) _
    have hc : (Fintype.card w.D : ℝ) / sc.τ ≤ (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ) := Nat.le_ceil _
    have hc0 : (0 : ℝ) < (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ) := lt_of_lt_of_le hMulBound_37 hc
    rw [div_le_iff₀ (by positivity)]
    have hdc : (Fintype.card w.D : ℝ) ≤ sc.τ * (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ) := by
      rw [div_le_iff₀ inlInProof_57] at hc; linarith
    nlinarith
  have hPeriodicIdentity : w.ScCondition P sc.n sc.τ E (fun α => w.submoduleInProof_5 1 (X α)) :=
    ⟨liminfInProof.1, fun α τ' => (liminfInProof.2 α τ').trans hErrBound⟩
  have hMonoIdentity_2 : w.SubmoduleCondition_2 P sc.n (rankLeMinpoly S) E (eqvInProof_8 w X) := ⟨by convert liminfInProof.1, fun i => (hPeriodicIdentity.2 i.1 i.2).trans hLe_101⟩
  have h1 : dist (w.polynomialIdentity P y) (w.derivationInProof.lNeCard P sc.n (fun i => c₀ • s P i) E) ≤ f P := hfy P hP E (by convert hMonoIdentity_2)
  have hsmImpl : w.derivationInProof.lNeCard P sc.n (fun i => c₀ • s P i) E = c₀ • w.derivationInProof.lNeCard P sc.n (s P) E :=
    ZeroFreeHalfPlane.PairMemDomUpperData.coreIdentityConeEq w.derivationInProof P h7 (hs.1 P hP).1 c₀ (by convert liminfInProof.1)
  have h5 : dist (w.polynomialIdentity P (c₀⁻¹ • y)) (w.derivationInProof.lNeCard P sc.n (s P) E) ≤ (3 * e + c₀ / 8) / c₀ := by
    have e1 : w.derivationInProof.lNeCard P sc.n (s P) E = c₀⁻¹ • (c₀ • w.derivationInProof.lNeCard P sc.n (s P) E) :=
      (inv_smul_smul₀ hc₀.ne' _).symm
    have e2 : @dist ((w.A.res P).M.F) _ (w.polynomialIdentity P (c₀⁻¹ • y)) (w.derivationInProof.lNeCard P sc.n (s P) E) =
        ((c₀⁻¹ : ℝ≥0) : ℝ) * dist (w.polynomialIdentity P y) (w.derivationInProof.lNeCard P sc.n (fun i => c₀ • s P i) E) := by
      rw [w.polynomialIdentityEqResidue, e1, ← hsmImpl]
      exact RadialMetricAction.distIdentity _ _ _
    rw [e2]
    calc ((c₀⁻¹ : ℝ≥0) : ℝ) * dist (w.polynomialIdentity P y) (w.derivationInProof.lNeCard P sc.n (fun i => c₀ • s P i) E)
        ≤ ((c₀⁻¹ : ℝ≥0) : ℝ) * (3 * e + c₀ / 8) :=
          mul_le_mul_of_nonneg_left (h1.trans hfP) (by positivity)
      _ = (3 * e + c₀ / 8) / c₀ := by rw [NNReal.coe_inv]; ring
  have h2 : dist (w.derivationInProof.lNeCard P sc.n (s P) E) (w.derivationInProof.lNeCard P sc.n (fun i => a i.1 i.2) E) ≤ ρ := by
    have hsq := w.distEqCone_2 h7 (hs.1 P hP).1 (fun i => (J i.1 i.2).of_applyInProof) (by convert liminfInProof.1)
    exact (pow_le_pow_iff_left₀ dist_nonneg hρ two_ne_zero).1 (by rw [hsq]; exact hd P hP)
  have h3 : @dist ((w.A.res P).M.F) _ (w.derivationInProof.lNeCard P sc.n (fun i => a i.1 i.2) E) (w.polynomialIdentity P (w.spanUniv_8 J X)) ≤
      S⁻¹ :=
    (dist_comm _ _).le.trans (hxP E hPeriodicIdentity)
  have h4 : dist (w.polynomialIdentity P (w.spanUniv_8 J X)) (w.polynomialIdentity P x') ≤ S⁻¹ :=
    (w.distBound_52 P _ _).trans (by rw [dist_comm]; exact hSubEqValuation)
  have h5' : @dist ((w.A.res P).M.F) _ (w.polynomialIdentity P (c₀⁻¹ • y)) (w.derivationInProof.lNeCard P sc.n (s P) E) ≤
      (3 * e + c₀ / 8) / c₀ := h5
  have h2' : @dist ((w.A.res P).M.F) _ (w.derivationInProof.lNeCard P sc.n (s P) E)
      (w.derivationInProof.lNeCard P sc.n (fun i => a i.1 i.2) E) ≤ ρ := h2
  have h3Impl : @dist ((w.A.res P).M.F) _ (w.derivationInProof.lNeCard P sc.n (fun i => a i.1 i.2) E) (w.polynomialIdentity P (w.spanUniv_8 J X)) ≤
      S⁻¹ := h3
  have ht := dist_triangle4 (w.polynomialIdentity P (c₀⁻¹ • y)) (w.derivationInProof.lNeCard P sc.n (s P) E)
    (w.derivationInProof.lNeCard P sc.n (fun i => a i.1 i.2) E) (w.polynomialIdentity P (w.spanUniv_8 J X))
  have ht2Impl := dist_triangle (w.polynomialIdentity P (c₀⁻¹ • y)) (w.polynomialIdentity P (w.spanUniv_8 J X)) (w.polynomialIdentity P x')
  have hred : dist (w.polynomialIdentity P (c₀⁻¹ • y)) (w.polynomialIdentity P x') ≤ (3 * e + c₀ / 8) / c₀ + ρ + 2 * S⁻¹ := by linarith
  have hKc : (3 * e + c₀ / 8) / c₀ = 3 * e / c₀ + 1 / 8 := by field_simp
  refine ⟨c₀⁻¹ • y, hy', ?_⟩
  have addBound_7 := dist_triangle (c₀⁻¹ • y) x' (w.spanUniv_8 J X)
  linarith [hBNotMemRoots.2]

end ArtinLSeries.GaloisConjugateShifts
