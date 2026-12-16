module
public import P.EllipticGaloisImages.FrickeFunctions.IsInertiaAt
public import P.EllipticGaloisImages.FrickeFunctions.PrimeZModCondition
public import P.EllipticGaloisImages.QExpansionPrinciple.IdealHasSumCondition
public import P.EllipticGaloisImages.QExpansionPrinciple.PrimeMatrixCondition
public import P.EllipticGaloisImages.QExpansionPrinciple.HeightOneSpectrumMembership
public import P.EllipticGaloisImages.QExpansionPrinciple.ZModPeriodPairCondition
public import P.EllipticGaloisImages.QExpansionPrinciple.MIdentity
public import P.EllipticGaloisImages.QExpansionPrinciple.ExistsOutPrime
public import P.EllipticGaloisImages.QExpansionPrinciple.ExistsZMod
public import P.EllipticGaloisImages.QExpansionPrinciple.TraceIdentity
public import P.EllipticGaloisImages.QExpansionPrinciple.CardEqNullCondition
public import P.EllipticGaloisImages.QExpansionPrinciple.CoeRpowRpowIntCast
public import P.EllipticGaloisImages.QExpansionPrinciple.ValuationMembership

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section Helpers

variable {p : ℕ} [Fact p.Prime]

private lemma valuationLeOne_23 {K : Type} [Field K] [NumberField K]
    {v : HeightOneSpectrum (𝓞 K)} {x : K} (h : 0 ≤ vAdd v x) : v.valuation K x ≤ 1 := by
  have h' : WithZero.log (v.valuation K x) ≤ 0 := by
    unfold vAdd at h
    linarith
  simpa using WithZero.le_exp_of_log_le h'

lemma zModEqTrace (g U : SL(2, ℤ)) :
    ((g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p)).trace = (U.1.trace : ZMod p) := by
  have h : (g * U * g⁻¹).1.trace = U.1.trace := by
    have hg : (g⁻¹).1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
    rw [show (g * U * g⁻¹).1 = g.1 * U.1 * (g⁻¹).1 from rfl, Matrix.trace_mul_cycle, hg,
      Matrix.one_mul]
  rw [← h, Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp

lemma subtypeMulInvCancelNe {g U : SL(2, ℤ)}
    (h : ∀ s : ZMod p, (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p) ≠ s • 1) : ∀ s : ℤ, U.1 ≠ s • 1 := by
  intro s hs
  apply h s
  have e : (g * U * g⁻¹).1 = s • 1 := by
    have hg : g.1 * (g⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
    rw [show (g * U * g⁻¹).1 = g.1 * U.1 * (g⁻¹).1 from rfl, hs, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hg]
  ext i j
  rw [Matrix.map_apply, e]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

lemma valuationLtOne_44
    (withTopInProof_6 : PrimeZModCondition_2) (withTopInProof_5 : PrimeZModCondition) (extInProof_6 : PrimeZModCondition_4) (hBallMembership_2 : PrimeZModCondition_3)
    (withTopInProof_4 : SubringMulActionCondition) (hgateInProof : PrimeMatrixCondition_2) (withTopInProof_7 : CorollariesCondition) (hJImpl : PeriodPairCondition)
    (hQ1Impl : IdealHasSumCondition_2) (hAddLeS : IdealEquivCondition)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 37 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : NumberFieldMvPolynomialCondition F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : AsIdealComapCondition w v) (hValuationEqOne_2 : vAdd v (6 * p : F) = 0)
    (hj : v.valuation F (jInv W) ≤ 1) {σ : L ≃ₐ[F] L} {M : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hσ : IsInertiaAtImpl w σ) (hM : WeierstrassCurveAffineCondition P.e σ M) (hns : ∀ s : ZMod p, M ≠ s • 1) :
    ∃ c : ℕ, (c = 0 ∨ c = 1728) ∧ v.valuation F (jInv W - c) < 1 := by
  by_contra hNeInProof
  push Not at hNeInProof
  have h0 := hNeInProof 0 (Or.inl rfl)
  have h1728 := hNeInProof 1728 (Or.inr rfl)
  simp only [Nat.cast_zero, sub_zero, Nat.cast_ofNat] at h0 h1728
  obtain ⟨s, hs⟩ := mIdentity_2 withTopInProof_6 withTopInProof_5 extInProof_6 hBallMembership_2 withTopInProof_4 hgateInProof withTopInProof_7 hJImpl hQ1Impl hAddLeS hΔ hp hζ
    P hwv hValuationEqOne_2 hj (not_lt.2 h0) (not_lt.2 h1728) hσ hM
  exact hns s hs

lemma existsSubfieldValuation (withTopInProof_6 : PrimeZModCondition_2) (withTopInProof_5 : PrimeZModCondition)
    (hBallMembership_2 : PrimeZModCondition_3) (withTopInProof_4 : SubringMulActionCondition) (hAddLeS : IdealEquivCondition) (hJImpl : PeriodPairCondition)
    (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) [Fact p.Prime] :
    ∃ (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0), VAddCondition ι w K hK v' ∧
      ∀ c : ℕ, (c = 0 ∨ c = 1728) → ZModPeriodPairCondition K p c := by
  obtain ⟨S₀, hCardIdentity_4, hInteger_2, hInteger_4⟩ :=
    zModMembership_2 withTopInProof_6 withTopInProof_5 hBallMembership_2 withTopInProof_4 hAddLeS hJImpl p (c := 0) (Or.inl rfl)
  obtain ⟨S₁, hS₁, hInteger_3, hMeasurableSetIdentity_2⟩ :=
    zModMembership_2 withTopInProof_6 withTopInProof_5 hBallMembership_2 withTopInProof_4 hAddLeS hJImpl p (c := 1728) (Or.inr rfl)
  have hIsRatBound : ∀ s ∈ S₀ ∪ S₁, IsAlgebraic ℚ s := by
    rintro s (hs | hs)
    exacts [hInteger_2 s hs, hInteger_3 s hs]
  obtain ⟨K, hK, v', hSK, fIdentity⟩ := valuationMembership_2 ι w (S₀ ∪ S₁) (hCardIdentity_4.union hS₁) hIsRatBound
  refine ⟨K, hK, v', fIdentity, fun c hc γ k a b => ?_⟩
  rcases hc with rfl | rfl
  · exact ⟨hSK (Set.mem_union_left _ (hInteger_4 γ k a b).1), hSK (Set.mem_union_left _ (hInteger_4 γ k a b).2)⟩
  · exact ⟨hSK (Set.mem_union_right _ (hMeasurableSetIdentity_2 γ k a b).1),
      hSK (Set.mem_union_right _ (hMeasurableSetIdentity_2 γ k a b).2)⟩

theorem algebraMapJInv
    (withTopInProof_6 : PrimeZModCondition_2) (withTopInProof_5 : PrimeZModCondition) (evalInProof_32 : PrimeZModCondition_5) (extInProof_6 : PrimeZModCondition_4)
    (hBallMembership_2 : PrimeZModCondition_3) (withTopInProof_4 : SubringMulActionCondition) (hgateInProof : PrimeMatrixCondition_2) (withTopInProof_7 : CorollariesCondition)
    (hXMemO : AnalyticOrderAtOfComplexCondition) (hJImpl : PeriodPairCondition) (hVarsSubsetV : ValuationPolynomialCondition) (hQ1Impl : IdealHasSumCondition_2)
    (hAddLeS : IdealEquivCondition) (hQ2Impl : IdealHasSumCondition)
    (unitSpec_2 : PrimeMatrixCondition_4) (unitSpec : PrimeMatrixCondition_5)
    {W₁ W₂ : WeierstrassCurve F} (hΔ₁ : W₁.Δ ≠ 0) (hValueNeZero_20 : W₂.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (hPBound_9 : 100 ≤ p) {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P₁ : NumberFieldMvPolynomialCondition F L W₁ p ι ζ)
    (P₂ : NumberFieldMvPolynomialCondition F L W₂ p ι ζ) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → subringInProof_6 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → subringInProof_6 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : RedAlgebraMapMapAlgebraMapOnFunData t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ht : t ≠ 0) (ρ : L) (hρ : ι ρ = R ψ P₁.τ P₂.τ) (kInProof : ρ ≠ 0)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : AsIdealComapCondition w v)
    (hValuationEqOne_2 : vAdd v (6 * p : F) = 0)
    (h₁ : 0 ≤ vAdd v (jInv W₁)) (h₂ : 0 ≤ vAdd v (jInv W₂))
    (jInvInProof_2 : VAddCondition_2 v (jInv W₁) ∨ VAddCondition_2 v (jInv W₂))
    (hcompat : ∃ (σ : L ≃ₐ[F] L) (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)), IsInertiaAtImpl w σ ∧
      WeierstrassCurveAffineCondition P₁.e σ M₁ ∧ WeierstrassCurveAffineCondition P₂.e σ M₂ ∧ (∀ s : ZMod p, M₁ ≠ s • 1) ∧
      ZModTraceCondition ψ M₁ M₂)
    (hτ : P₁.τ = P₂.τ ∨ ∀ (σ : L ≃ₐ[F] L) (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)),
      WeierstrassCurveAffineCondition P₁.e σ M₁ → WeierstrassCurveAffineCondition P₂.e σ M₂ → ψ * M₁ = M₂ * ψ) :
    NumberFieldMatrixCondition_2 p A N ρ (algebraMap F L (jInv W₁)) (algebraMap F L (jInv W₂)) w
      (asIdealRamificationIdx (F := F) w * corollariesInProof_25 p) := by
  obtain ⟨σ, M₁, M₂, hσ, hM₁, hM₂, hns, hcomp⟩ := hcompat
  have hv₁ := valuationLeOne_23 h₁
  have hv₂ := valuationLeOne_23 h₂
  have finsuppSingle_54 : ψ.det ≠ 0 := hψ ▸ ht
  have hdetImpl : IsUnit ψ.det := isUnit_iff_ne_zero.2 finsuppSingle_54
  have hIsUnitEqMatrix : IsUnit ψ := (Matrix.isUnit_iff_isUnit_det ψ).2 hdetImpl
  have hZMod : ∀ s : ZMod p, M₂ ≠ s • 1 := by
    intro s hs
    rcases hcomp with h | ⟨h, -⟩
    · apply hns s
      refine hIsUnitEqMatrix.mul_left_cancel ?_
      rw [h, hs, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    · exact hns s (h.trans hs)
  have htrImpl : M₁.trace = M₂.trace := by
    rcases hcomp with h | ⟨h, -⟩
    · have e : M₂ = ψ * M₁ * ψ⁻¹ := by
        rw [h, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdetImpl, Matrix.mul_one]
      rw [e, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ hdetImpl, Matrix.one_mul]
    · rw [h]
  have hp : 37 ≤ p := by omega
  obtain ⟨c₁, hc₁, hTrace_4⟩ := valuationLtOne_44 withTopInProof_6 withTopInProof_5 extInProof_6 hBallMembership_2 withTopInProof_4 hgateInProof withTopInProof_7 hJImpl hQ1Impl hAddLeS hΔ₁ hp hζ
    P₁ hwv hValuationEqOne_2 hv₁ hσ hM₁ hns
  obtain ⟨c₂, hc₂, hTrace_3⟩ := valuationLtOne_44 withTopInProof_6 withTopInProof_5 extInProof_6 hBallMembership_2 withTopInProof_4 hgateInProof withTopInProof_7 hJImpl hQ1Impl hAddLeS hValueNeZero_20 hp hζ
    P₂ hwv hValuationEqOne_2 hv₂ hσ hM₂ hZMod
  obtain ⟨K, hK, v', fIdentity, fieldRangeInProof_5⟩ :=
    existsSubfieldValuation withTopInProof_6 withTopInProof_5 hBallMembership_2 withTopInProof_4 hAddLeS hJImpl ι w p
  obtain ⟨g₁, hm₁⟩ := existsOutPrime withTopInProof_6 withTopInProof_5 extInProof_6 hBallMembership_2 withTopInProof_4 withTopInProof_7 hJImpl hQ1Impl hAddLeS hΔ₁ hp hζ P₁ hwv hValuationEqOne_2
    hc₁ hTrace_4 K hK v' fIdentity (fieldRangeInProof_5 c₁ hc₁)
  obtain ⟨g₂', hProductMapApplyTmul_2⟩ := existsOutPrime withTopInProof_6 withTopInProof_5 extInProof_6 hBallMembership_2 withTopInProof_4 withTopInProof_7 hJImpl hQ1Impl hAddLeS hValueNeZero_20 hp hζ P₂ hwv hValuationEqOne_2
    hc₂ hTrace_3 K hK v' fIdentity (fieldRangeInProof_5 c₂ hc₂)
  obtain ⟨U₁, hU₁, hExistsZMod_3⟩ := existsZMod withTopInProof_6 withTopInProof_5 evalInProof_32 extInProof_6 hBallMembership_2 hgateInProof hJImpl hQ1Impl hAddLeS
    hΔ₁ hp hζ P₁ hwv hValuationEqOne_2 hv₁ hc₁ K hK v' fIdentity (fieldRangeInProof_5 c₁ hc₁) hm₁ hσ hM₁
  obtain ⟨hExistsZMod_4, hFactor, hExistsZMod_2⟩ := existsZMod withTopInProof_6 withTopInProof_5 evalInProof_32 extInProof_6 hBallMembership_2 hgateInProof hJImpl hQ1Impl hAddLeS
    hValueNeZero_20 hp hζ P₂ hwv hValuationEqOne_2 hv₂ hc₂ K hK v' fIdentity (fieldRangeInProof_5 c₂ hc₂) hProductMapApplyTmul_2 hσ hM₂
  have hc : c₁ = c₂ := by
    have e : ((U₁.1.trace : ℤ) : ZMod p) = ((hExistsZMod_4.1.trace : ℤ) : ZMod p) := by
      rw [← zModEqTrace g₁ U₁, ← zModEqTrace g₂' hExistsZMod_4, ← hExistsZMod_3, ← hExistsZMod_2, htrImpl]
    have t₁ := traceIdentity_22 c₁ U₁ hU₁ (subtypeMulInvCancelNe (hExistsZMod_3 ▸ hns))
    have t₂ := traceIdentity_22 c₂ hExistsZMod_4 hFactor (subtypeMulInvCancelNe (hExistsZMod_2 ▸ hZMod))
    rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
    · rfl
    · rcases t₁.1 rfl with h | h <;> rw [h, t₂.2 (by norm_num)] at e <;> simp at e
    · rcases t₂.1 rfl with h | h <;> rw [h, t₁.2 (by norm_num)] at e <;> simp at e
    · rfl
  subst hc
  obtain ⟨g₂, hm₂, hg⟩ : ∃ g₂ : SL(2, ℤ),
      ZModPeriodPairCondition_2 ι w p (corollariesInProof_7 c₁) P₂.τ (upperHalfPlane c₁) g₂ K v' ∧
        (ψ * M₁ = M₂ * ψ ∨ g₁ = g₂) := by
    rcases hτ with h | h
    · exact ⟨g₁, h ▸ hm₁, Or.inr rfl⟩
    · exact ⟨g₂', hProductMapApplyTmul_2, Or.inl (h σ M₁ M₂ hM₁ hM₂)⟩
  obtain ⟨U₂, hU₂, hExistsZMod⟩ := existsZMod withTopInProof_6 withTopInProof_5 evalInProof_32 extInProof_6 hBallMembership_2 hgateInProof hJImpl hQ1Impl hAddLeS
    hValueNeZero_20 hp hζ P₂ hwv hValuationEqOne_2 hv₂ hc₁ K hK v' fIdentity (fieldRangeInProof_5 c₁ hc₁) hm₂ hσ hM₂
  obtain ⟨s, hcard, hs⟩ := cardEqNullCondition unitSpec_2 unitSpec hPBound_9 c₁ hU₁ hU₂ finsuppSingle_54
    (by rw [← hExistsZMod_3]; exact hns) (by rw [← hExistsZMod_3, ← hExistsZMod]; exact hcomp)
    (by rw [← hExistsZMod_3, ← hExistsZMod]; exact hg)
  have hSphereMembership := cardInProof_45 withTopInProof_6 withTopInProof_5 evalInProof_32 extInProof_6 hBallMembership_2 withTopInProof_4 hgateInProof withTopInProof_7 hXMemO hJImpl hVarsSubsetV hQ1Impl hAddLeS hQ2Impl
    hΔ₁ hValueNeZero_20 hp hζ P₁ P₂ hR ψ hψ ρ hρ kInProof hwv hValuationEqOne_2 hc₁ hTrace_4 hTrace_3 K hK v' fIdentity (fieldRangeInProof_5 c₁ hc₁) hm₁ hm₂
    (hR.order ψ _ _ s hψ hs)
  replace hSphereMembership := (div_le_div_of_nonneg_left (b := 3) (by positivity) (by split_ifs <;> norm_num)
    (by split_ifs <;> norm_num)).trans hSphereMembership
  push_cast at hSphereMembership
  have hb : ∀ j : F, 0 ≤ vAdd v j → min 0 (vAdd w (algebraMap F L j) : ℝ) = 0 := by
    intro j hj
    rw [vAddIdentity hwv]
    have : (0 : ℤ) ≤ asIdealRamificationIdx (F := F) w * vAdd v j := mul_nonneg (by positivity) hj
    exact min_eq_left (by exact_mod_cast this)
  unfold NumberFieldMatrixCondition_2 minVAdd corollariesInProof_25
  rw [hb _ h₁, hb _ h₂, ← hcard]
  have e : (N : ℝ) * (asIdealRamificationIdx (F := F) w * ((s.card : ℝ) / 3)) =
      (N * s.card * asIdealRamificationIdx (F := F) w : ℝ) / 3 := by ring
  linarith

end Corollaries
