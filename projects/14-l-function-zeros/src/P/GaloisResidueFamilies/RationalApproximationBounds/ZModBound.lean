module

public import P.GaloisPrimeEstimates.GaloisConjugateShifts.ArtinLSeries
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.GaloisPrimeEstimates.ModulusChanges.TotalDegree
public import P.GaloisReductionEstimates.UniformModularVariables.SpanUnivIdentity
public import P.GaloisPrimeEstimates.ModulusChanges.AttachHS
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.ModulusChanges.CardStrictBound
public import P.ResidueConePoints.ProfileSpans.ValuePos
public import P.GaloisResidueFamilies.RationalApproximationBounds.SqrtBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.PowLePowOfLeOneAddLeAddThreeTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

namespace ClsPrimesCondition

theorem distIdentity_52 (v : ZeroFreeHalfPlane.PairMemDomUpperData) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {σ τ : Type} [Fintype σ]
    [DecidableEq σ] [Fintype τ] [DecidableEq τ] (a : σ × τ → ℕ → ℝ → ℝ≥0) (ha : ∀ i, MeasurableCondition n (a i))
    (E : σ × τ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : IsUniformLocal fun o i => E i o) :
    v.lNeCard P n a E =
      boxSum Finset.univ fun α => boxSum Finset.univ fun β => v.coneImpl P n (a (α, β)) (E (α, β)) := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.prop.ne_zero⟩
  have hHyx := evalAddMonoidHomZMod hE
  obtain ⟨K, hK, hmem, -⟩ := matrixConditionMembership (cardZModGt hE) (x := fun i => spanRange (v.sys P h7) n (a i) (E i))
    fun i => ⟨(ZeroFreeHalfPlane.Cone.spanRange_4 (v.sys P h7) (ha i)).isCentered _ (hHyx i),
      (ZeroFreeHalfPlane.Cone.spanRange_4 (v.sys P h7) (ha i)).eqv.aevalEqU (hHyx i)⟩
  have hc : ∀ (b : ℕ → ℝ → ℝ≥0) (F : MixedSampleSpace → ZMod ((P : ℕ) ^ n)),
      v.coneImpl P n b F = (v.core P).evalEqZero_2 (spanRange (v.sys P h7) n b F) := fun b F => by
    rw [ZeroFreeHalfPlane.PairMemDomUpperData.coneImpl, dif_pos h7]
  have e1 := ZeroFreeHalfPlane.Core.spanIdentity_10 (v.core P) Finset.univ (fun i => spanRange (v.sys P h7) n (a i) (E i))
  have e3Impl := ZeroFreeHalfPlane.Core.spanIdentity_10 (v.core P) Finset.univ
    (fun α => boxSum Finset.univ fun β => spanRange (v.sys P h7) n (a (α, β)) (E (α, β)))
  have e2 : ∀ α, (v.core P).evalEqZero_2 (boxSum Finset.univ fun β => spanRange (v.sys P h7) n (a (α, β)) (E (α, β))) =
      boxSum Finset.univ fun β => v.coneImpl P n (a (α, β)) (E (α, β)) := fun α => by
    rw [ZeroFreeHalfPlane.Core.spanIdentity_10]; simp only [hc]
  calc v.lNeCard P n a E = (v.core P).evalEqZero_2 (boxSum Finset.univ fun i => spanRange (v.sys P h7) n (a i) (E i)) := by
        rw [e1]; simp only [ZeroFreeHalfPlane.PairMemDomUpperData.lNeCard, hc]
    _ = (v.core P).evalEqZero_2 (boxSum Finset.univ fun α => boxSum Finset.univ fun β =>
          spanRange (v.sys P h7) n (a (α, β)) (E (α, β))) := by
        rw [SmulBoxMatrixInfixlData.spanIdentity_15 hK (w := fun i => spanRange (v.sys P h7) n (a i) (E i)) hmem]
    _ = _ := by rw [e3Impl]; simp only [e2]

end ClsPrimesCondition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zModBound_29 {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData sc.ω S G) (hc : w.algebraMapInProof ≤ sc.T)
    (hST : S ≤ sc.T) (hPowBound_106 : sc.e ≤ S⁻¹ ^ 14) (hLe_101 : sc.τ ≤ rankLeMinpoly S) {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.MulSemiringActionCarrier sc (q α) (a α))
    (ballInProof_13 : (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α))
    (hX : IsUniformLocal (fun o α => X α o)) :
    ∃ x' : w.W.M.F, w.IsRat x' (sc.G ^ 2 * S ^ 20) (sc.G ^ 2 * S ^ 20) ∧ dist x' (w.spanUniv_8 J X) ≤ S⁻¹ ∧
      sc.ω.EvalGtNcardCondition S⁻¹ fun P => ∀ E : σ × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n),
        w.ScCondition P sc.n sc.τ E (fun α => w.submoduleInProof_5 1 (X α)) →
          dist (w.polynomialIdentity P (w.spanUniv_8 J X)) (w.derivationInProof.lNeCard P sc.n (fun i => a i.1 i.2) E) ≤ S⁻¹ := by
  classical
  have hIn : w.subalgebraInProof sc.ω := hreg.2.1
  have hT : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have hS : 100 ≤ S := hreg.1.1
  have hS0 : 0 < S := by linarith
  have hG : 100 ≤ sc.G := hT.trans sc.maxBound
  have he0 : 0 < sc.e := sc.valuePos
  obtain ⟨hXLeExp, -⟩ := (iffCardSubmoduleIndep (E := X)).mp hX
  obtain ⟨N₁, hRpowNonneg_4⟩ : ∃ k : ℕ, k = Fintype.card (L ≃ₐ[ℚ] L) := ⟨_, rfl⟩
  obtain ⟨N₂, hMaxCard_2⟩ : ∃ k : ℕ, k = max (Fintype.card σ) 1 := ⟨_, rfl⟩
  have hN₁ : 1 ≤ N₁ := by rw [hRpowNonneg_4]; exact Fintype.card_pos
  have hN₂ : 1 ≤ N₂ := by rw [hMaxCard_2]; exact le_max_right _ _
  have hSpectralNormIdentity : Fintype.card σ ≤ N₂ := by rw [hMaxCard_2]; exact le_max_left _ _
  have hDLeN : Fintype.card w.D = N₁ := by
    rw [hRpowNonneg_4, w.cardEqFinrank, ← IsGalois.card_aut_eq_finrank ℚ L, Nat.card_eq_fintype_card]
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have hdc : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := w.cardLeAlgebraMap
  have hcSImpl : w.algebraMapInProof ≤ S := (le_self_pow₀ (hd1Impl.trans hdc) (by norm_num)).trans hreg.2.2
  have hSys_2 : (N₁ : ℝ) ≤ S := by rw [← hDLeN]; linarith
  have hM : (N₁ : ℝ) * N₂ ≤ S := by
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | h0
    · have : N₂ = 1 := by simp [hMaxCard_2, h0]
      rw [this, Nat.cast_one, mul_one]; exact hSys_2
    · have : N₂ = Fintype.card σ := by rw [hMaxCard_2]; exact max_eq_left h0
      rw [Fintype.card_prod, Nat.cast_mul] at ballInProof_13
      rw [this, hRpowNonneg_4, mul_comm]; exact ballInProof_13
  have hu1 : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have he₀ : sc.e ≤ S⁻¹ ^ 4 := hPowBound_106.trans (pow_le_pow_of_le_one (by positivity) hu1 (by norm_num))
  set S₁ : ℝ := (N₁ : ℝ) * (sc.G + 2) with hS₁
  set B₁ : ℝ := (N₁ : ℝ) * sc.G + w.algebraMapInProof * N₁ * S₁ * Real.log (2 * S₁ / S⁻¹ ^ 4) with hB₁
  set S₂ : ℝ := (N₂ : ℝ) * (2 * S₁ + 2) with hS₂
  set e₂ : ℝ := 20 * (N₁ : ℝ) * S⁻¹ ^ 4 with he₂
  set B₂ : ℝ := (N₂ : ℝ) * B₁ + w.algebraMapInProof * N₂ * S₂ * Real.log (2 * S₂ / e₂) with hB₂
  obtain ⟨cardInProof_133, cardInProof_135, hValueNonneg_78, hPowEqOneLePow_9, hMulPosIdentity, hInvLeOneOfOneLeIdentity, hR, hB⟩ := DivInvEqMulPowLePowOfLeOneTheory.valueEqZero_23 (d := (Fintype.card w.D : ℝ))
    (Λ := sc.ω.Λ) (e := sc.e) hS hG (by exact_mod_cast hN₁) (by exact_mod_cast hN₂) hM hcSImpl hd1Impl hdc he0
    hPowBound_106 sc.hPowBound hS₁ hB₁ hS₂ he₂ hB₂
  have step1Impl : ∀ α, w.IsHomogeneousSubalgebraCondition (w.pderivIdentity (J α) (X α)) (2 * S₁) B₁ e₂ ∧
      sc.ω.EvalGtNcardCondition (S⁻¹ ^ 3) fun P => dist (w.polynomialIdentity P (w.pderivIdentity (J α) (X α)))
        (boxSum Finset.univ fun τ' => w.polynomialIdentity P ((J α τ').Y (X α))) ≤ e₂ + S⁻¹ ^ 3 := by
    intro α
    obtain ⟨h1, h2⟩ := w.spanGtDist Finset.univ (N := N₁) (by rw [hRpowNonneg_4]; exact Finset.card_univ.le) hN₁
      (fun τ' => (J α τ').Y (X α)) (fun _ => 1) sc.ω hIn (R₀ := sc.G) (B₀ := sc.G) (e₀ := S⁻¹ ^ 4)
      (e₁ := S⁻¹ ^ 3) (S := S₁) (fun τ' _ => ((J α τ').topInProof_2 _ (hXLeExp α)).eNNRealLeBall)
      (fun τ' _ => ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w ((J α τ').approx _ (hXLeExp α)) le_rfl le_rfl he₀)
      (fun _ _ => le_rfl) (by linarith) (by linarith) (by positivity)
      (pow_le_one₀ (by positivity) hu1) (by positivity) hS₁ cardInProof_133
    simp only [one_smul] at h1 h2
    exact ⟨h1, h2⟩
  have hcen := ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.submoduleMatrixGtSpanUniv_2 w J X hXLeExp
  obtain ⟨hA, hC⟩ := w.spanGtDist Finset.univ (N := N₂) (Finset.card_univ.le.trans hSpectralNormIdentity) hN₂
    (fun α => w.pderivIdentity (J α) (X α)) (fun _ => 1) sc.ω hIn (R₀ := 2 * S₁) (B₀ := B₁) (e₀ := e₂)
    (e₁ := S⁻¹ ^ 3) (S := S₂) (fun α _ => (hcen.1 α).2.eNNRealLeBall) (fun α _ => (step1Impl α).1)
    (fun _ _ => le_rfl) hPowEqOneLePow_9 hValueNonneg_78 hMulPosIdentity hInvLeOneOfOneLeIdentity (by positivity) hS₂ cardInProof_135
  simp only [one_smul] at hA hC
  obtain ⟨hdist, hSmoothHypersurfacesEqIdx, finsuppSingle_53⟩ := DivInvEqMulPowLePowOfLeOneTheory.sqrtBound_3 (m := (Fintype.card σ : ℝ)) (e := sc.e) hS
    (by exact_mod_cast hN₁) (by exact_mod_cast hN₂) (by positivity) (by exact_mod_cast hSpectralNormIdentity) hM he0.le hPowBound_106
  obtain ⟨y, hy, distInProof_13⟩ := ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w hA hR hB finsuppSingle_53
  refine ⟨y, hy, distInProof_13, ?_⟩
  have hCardEqStep := TotalDegreeRegularCondition.inductionOnEmptyMem sc.ω (Finset.univ : Finset (σ × (L ≃ₐ[ℚ] L))) (fun _ => sc.e) _
    (fun i _ => (J i.1 i.2).names (X i.1) (hXLeExp i.1))
  have existsSmall := TotalDegreeRegularCondition.inductionOnEmptyMem sc.ω (Finset.univ : Finset σ) (fun _ => S⁻¹ ^ 3) _
    (fun α _ => (step1Impl α).2)
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω hCardEqStep existsSmall) hC) ?_ ?_
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul,
      ← hRpowNonneg_4]
    linarith
  rintro P hP ⟨⟨hSumMemRange, hPs⟩, hPc⟩ E hE
  have h7 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P hP
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  have hE1 : IsUniformLocal (fun o i => E i o) := by convert hE.1
  have hIs : ∀ α τ', w.DigitsCondition P sc.n sc.τ (E (α, τ')) (fun o => lieLeNorm (w.linearIndependentMemSubmodule τ') (X α o)) := by
    intro α τ'
    refine ⟨(iffCardSubmoduleIndep.mp hE1).1 (α, τ'), ?_⟩
    have h := hE.2 α τ'
    have hfunImpl : (fun o => E (α, τ') o ≠ w.fractionRingAlgebraMap P sc.n (lieLeNorm (w.linearIndependentMemSubmodule τ') (X α o))) =
        fun o => E (α, τ') o ≠ w.fractionRingAlgebraMap P sc.n (τ' • w.submoduleInProof_5 1 (X α) o) := by
      funext o; rw [← w.toExtOneSmulEq τ' (X α) o]
    rw [hfunImpl]; exact h
  have hflatImpl := ClsPrimesCondition.distIdentity_52 w.derivationInProof h7 sc.n (fun i => a i.1 i.2) (fun i => (J i.1 i.2).of_applyInProof) E hE1
  have hd2Impl : dist (boxSum Finset.univ fun α => w.polynomialIdentity P (w.pderivIdentity (J α) (X α)))
      (boxSum Finset.univ fun α => boxSum Finset.univ fun τ' => w.polynomialIdentity P ((J α τ').Y (X α))) ≤
      Fintype.card σ * (e₂ + S⁻¹ ^ 3) := by
    refine (distBound_7 _ _ _).trans ((Finset.sum_le_sum fun α _ => hPs α (Finset.mem_univ α)).trans
      (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hinImpl : ∀ α, dist (boxSum Finset.univ fun τ' => w.polynomialIdentity P ((J α τ').Y (X α)))
      (boxSum Finset.univ fun τ' => w.derivationInProof.coneImpl P sc.n (a α τ') (E (α, τ'))) ≤ N₁ * sc.e := fun α => by
    refine (distBound_7 _ _ _).trans ((Finset.sum_le_sum fun τ' _ =>
      hSumMemRange (α, τ') (Finset.mem_univ _) (E (α, τ')) (hIs α τ')).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hRpowNonneg_4]
  have hD3EqAdd : dist (boxSum Finset.univ fun α => boxSum Finset.univ fun τ' => w.polynomialIdentity P ((J α τ').Y (X α)))
      (boxSum Finset.univ fun α => boxSum Finset.univ fun τ' => w.derivationInProof.coneImpl P sc.n (a α τ') (E (α, τ'))) ≤
      Fintype.card σ * (N₁ * sc.e) := by
    refine (distBound_7 _ _ _).trans ((Finset.sum_le_sum fun α _ => hinImpl α).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hflatImpl]
  calc dist (w.polynomialIdentity P (w.spanUniv_8 J X))
        (boxSum Finset.univ fun α => boxSum Finset.univ fun τ' => w.derivationInProof.coneImpl P sc.n (a α τ') (E (α, τ')))
      ≤ dist (w.polynomialIdentity P (w.spanUniv_8 J X)) (boxSum Finset.univ fun α => w.polynomialIdentity P (w.pderivIdentity (J α) (X α))) +
          dist (boxSum Finset.univ fun α => w.polynomialIdentity P (w.pderivIdentity (J α) (X α)))
            (boxSum Finset.univ fun α => boxSum Finset.univ fun τ' => w.polynomialIdentity P ((J α τ').Y (X α))) +
          dist (boxSum Finset.univ fun α => boxSum Finset.univ fun τ' => w.polynomialIdentity P ((J α τ').Y (X α)))
            (boxSum Finset.univ fun α => boxSum Finset.univ fun τ' => w.derivationInProof.coneImpl P sc.n (a α τ') (E (α, τ'))) :=
        dist_triangle4 _ _ _ _
    _ ≤ (20 * N₂ * e₂ + S⁻¹ ^ 3) + Fintype.card σ * (e₂ + S⁻¹ ^ 3) + Fintype.card σ * (N₁ * sc.e) :=
        add_le_add_three hPc hd2Impl hD3EqAdd
    _ ≤ S⁻¹ := hdist

end ArtinLSeries.GaloisConjugateShifts.PowLePowOfLeOneAddLeAddThreeTheory
