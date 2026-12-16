module
public import P.EllipticGaloisImages.FrobeniusAtPrimes.MulVecHshape
public import P.EllipticGaloisImages.FrobeniusAtPrimes.PowLeFinrank2
public import P.EllipticGaloisImages.FrobeniusAtPrimes.SubLeLog
public import P.EllipticGaloisImages.FrobeniusAtPrimes.LogLeFinrank
public import P.EllipticGaloisImages.FrobeniusAtPrimes.FinrankLeHeightOneSpectrum
public import P.EllipticGaloisImages.FrobeniusAtPrimes.MatrixZMod2
public import P.EllipticGaloisImages.FrobeniusAtPrimes.NotNullCondition
public import P.EllipticGaloisImages.TateParameters.JInvIdentity
public import P.EllipticGaloisImages.FrobeniusAtPrimes.WeierstrassCurveEquiv
public import P.DiophantineApplications.SuperellipticHeights.LogBound

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



private lemma asIdealIdentity_3 {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (q : HeightOneSpectrum (𝓞 K)) :
    ∃ w : HeightOneSpectrum (𝓞 L), w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal := by
  have := q.isMaximal
  obtain ⟨Q, hQ, hQq⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) q.asIdeal
  exact ⟨⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot q.ne_bot Q⟩, hQq.over.symm⟩

private lemma vAddIdentity_28 {K : Type} [Field K] [NumberField K] (j : K) :
    ∃ u u' : K, u ≠ 0 ∧ u' ≠ 0 ∧ ht u + ht u' ≤ 2 * ht j + Real.log 3456 ∧
      ∀ q : HeightOneSpectrum (𝓞 K), vAdd q u = 0 → vAdd q u' = 0 →
        j = 0 ∨ j = 1728 ∨ (vAdd q j = 0 ∧ vAdd q (j - 1728) = 0) := by
  by_cases hj : j = 0 ∨ j = 1728
  · refine ⟨1, 1, one_ne_zero, one_ne_zero, ?_, fun _ _ _ => hj.elim Or.inl (fun h => Or.inr (Or.inl h))⟩
    have h₁ := valueNonneg_2 j
    have h₂ : 0 ≤ Real.log 3456 := Real.log_nonneg (by norm_num)
    rw [singleIdentity_7, add_zero]
    linarith
  · push Not at hj
    refine ⟨j, j - 1728, hj.1, sub_ne_zero.mpr hj.2, ?_, fun q h₁ h₂ => Or.inr (Or.inr ⟨h₁, h₂⟩)⟩
    linarith [subLeLog_2 j]

theorem primeFinrank (hT : KroneckerSymmetricSeparationData) (hEvalGtElim : NumberFieldMatrixInfinitePlaceData) (overInProof_24 : NumberFieldHeightOneSpectrum_4)
    (errInProof_16 : NumberFieldPrimeCondition_2) (hL : RealCondition) : NumberFieldWeierstrassCurveCondition_8 := by
  classical
  intro F _ _ W₁ W₂ p h hΔ₁ hValueNeZero_20 hNo hp hc hh
  have : Fact p.Prime := ⟨hp⟩
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hD : 1 ≤ (discr F).natAbs := Int.natAbs_pos.mpr (discr_ne_zero F)
  have hDiscrIdentity : |(discr F : ℝ)| = ((discr F).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  have listHeightLog : 0 ≤ h := hh ▸ add_nonneg (valueNonneg_2 _) (valueNonneg_2 _)
  have differentiableOnEqExp : 0 ≤ Real.log 3456 := Real.log_nonneg (by norm_num)
  obtain ⟨u₁, u₁', hu₁, hRingHomNotMem, hAlgebraicGeometrySurjective_2, hJInv⟩ := vAddIdentity_28 (jInv W₁)
  obtain ⟨lamSubmodule, u₂', hu₂, hLamSubmoduleNotMemIdeal, hAlgebraicGeometrySurjective, hLamSubmoduleJInv⟩ := vAddIdentity_28 (jInv W₂)
  have hx : ∀ k, (![u₁, u₁', lamSubmodule, u₂'] : Fin 4 → F) k ≠ 0 := by
    intro k; fin_cases k <;> assumption
  have hsum : ∑ k, ht ((![u₁, u₁', lamSubmodule, u₂'] : Fin 4 → F) k) ≤ 4 * h + 4 * Real.log 3456 := by
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    linarith
  rcases powLeFinrank_2 errInProof_16 _ hx h listHeightLog hsum p hp with hAsIdeal |
    ⟨hLeTransIdentity_45, l, q, hl, hLBound, hlpImpl, hLogEqLogLeSelf, hlB, realInProof_36, hq, hordImpl⟩
  · exact hAsIdeal
  obtain ⟨σ₀⟩ : Nonempty (F →+* ℂ) := inferInstance
  obtain ⟨L, _, _, _, _, _, ι, ζ, W, e, τ, hPolynomialGtAlgebraMap, hW1Impl, -, -, -, he, hτ, -, hlift⟩ :=
    hEvalGtElim F W₁ W₂ σ₀ p hΔ₁ hValueNeZero_20 hLeTransIdentity_45
  subst hPolynomialGtAlgebraMap hW1Impl
  have hΔ : ∀ i, (W i).Δ ≠ 0 := by
    intro i; fin_cases i; exacts [hΔ₁, hValueNeZero_20]
  have hLamDistinct : l % 3 = 1 := by omega
  have hltInProof : l % 4 = 1 := by omega
  have hj : ∀ i, (jInv (W i) = 0 ∧ l % 3 = 1) ∨ (jInv (W i) = 1728 ∧ l % 4 = 1) ∨
      (jInv (W i) ≠ 0 ∧ jInv (W i) ≠ 1728 ∧ vAdd q (jInv (W i)) = 0 ∧
        vAdd q (jInv (W i) - 1728) = 0) := by
    intro i
    have key : jInv (W i) = 0 ∨ jInv (W i) = 1728 ∨
        (vAdd q (jInv (W i)) = 0 ∧ vAdd q (jInv (W i) - 1728) = 0) := by
      fin_cases i
      exacts [hJInv q (hordImpl 0) (hordImpl 1), hLamSubmoduleJInv q (hordImpl 2) (hordImpl 3)]
    by_cases h0 : jInv (W i) = 0
    · exact Or.inl ⟨h0, hLamDistinct⟩
    by_cases h1 : jInv (W i) = 1728
    · exact Or.inr (Or.inl ⟨h1, hltInProof⟩)
    rcases key with h0Impl | h1Impl | hu
    exacts [absurd h0Impl h0, absurd h1Impl h1, Or.inr (Or.inr ⟨h0, h1, hu⟩)]
  obtain ⟨ρ₀, hOneBound_25⟩ := weierstrassCurveEquiv (L := L) (W 0) p (e 0) (he 0)
  obtain ⟨ρ₁, hSizeLePow⟩ := weierstrassCurveEquiv (L := L) (W 1) p (e 1) (he 1)
  obtain ⟨ψ, hMatrixZMod_2, hψ⟩ := matrixZMod_26 (W 0) (W 1) hΔ₁ hValueNeZero_20 p (e 0) (e 1)
    (he 0) (he 1) ρ₀ ρ₁ hOneBound_25 hSizeLePow hc
  obtain ⟨N, A, r, b, β, n, m, R, hR⟩ := hL p ψ.det hLeTransIdentity_45 hMatrixZMod_2
  obtain ⟨ρ, hPadicAlgCl_2, hbase, hconj⟩ := hlift ψ.det N A r b β n m R hR ψ rfl
  obtain ⟨Λ₀, hRestrictScalarsEqBy, isSymmInProof_32, -⟩ := hτ 0
  obtain ⟨Λ₁, cardInProof_133, hτ₁, -⟩ := hτ 1
  have hR0Impl : R ψ (τ 0) (τ 1) ≠ 0 := hR.ne_zero ψ (τ 0) (τ 1) rfl fun X hX _ =>
    absurd hX (notNullCondition_2 (hNo (ι.comp (algebraMap F L))) Λ₀ Λ₁ hRestrictScalarsEqBy cardInProof_133 (τ 0) (τ 1) isSymmInProof_32 hτ₁ X)
  have kInProof : ρ ≠ 0 := by
    rintro rfl
    exact hR0Impl (by rw [← hPadicAlgCl_2, map_zero])
  obtain ⟨w₀, hw₀⟩ := asIdealIdentity_3 (L := L) q
  obtain ⟨hAlgebraicEquiv, hIntermediateFieldIdentity_2⟩ := existsIsFrobeniusAt q l hl hq w₀ hw₀
  have finrankInProof_23 := finrankLeHeightOneSpectrum q l hl hq w₀ hw₀ hAlgebraicEquiv hIntermediateFieldIdentity_2 ⊤ 1
    (by rw [Subgroup.index_top]) (fun _ => True) (fun _ _ => trivial)
  have hSphereMembership : ∀ w ∈ {w : HeightOneSpectrum (𝓞 L) |
      w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = q.asIdeal ∧ ∃ σ : L ≃ₐ[F] L, IsFrobeniusAtImpl l w σ ∧ True},
      NumberFieldMatrixCondition_2 p A N ρ (algebraMap F L (jInv (W 0))) (algebraMap F L (jInv (W 1))) w
        ((⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ / 6 : ℝ) * w.asIdeal.ramificationIdx (𝓞 F)) := by
    rintro w ⟨hw, σ, hσ, -⟩
    have hM : ∀ i (v : Fin 2 → ZMod p), WeierstrassCurve.Affine.Point.map (W' := W i) (σ : L →ₐ[F] L)
        (e i v) = e i (((![(ρ₀ σ : Matrix (Fin 2) (Fin 2) (ZMod p)), (ρ₁ σ : Matrix (Fin 2) (Fin 2) (ZMod p))] :
          Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod p)) i).mulVec v) := by
      intro i v; fin_cases i; exacts [hOneBound_25 σ v, hSizeLePow σ v]
    convert mulVecHshape hT ι p hLeTransIdentity_45 W hΔ e he τ hτ hR ψ rfl hMatrixZMod_2 ρ hPadicAlgCl_2 kInProof l hl hLBound hlpImpl
      realInProof_36 q hq hj w hw σ hσ _ hM (Or.inl (hψ σ)) using 1
    ring
  have hmainImpl := logLeFinrank_6 overInProof_24 ρ (algebraMap F L (jInv (W 0))) (algebraMap F L (jInv (W 1))) p N A hp
    hR.pos.1 hR.pole kInProof hbase ?_ q _ (fun w hw => hw.1) _
    (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hSphereMembership 1 finrankInProof_23
  · rw [algebraMapIdentity_10, algebraMapIdentity_10, ← hh, hq] at hmainImpl
    rw [hDiscrIdentity] at hlB ⊢
    refine powLeMax_7 _ _ h p l hd hD listHeightLog hp.two_le hLBound hlB ?_
    have hX : 0 ≤ h + Real.log p ^ 3 := add_nonneg listHeightLog (pow_nonneg (Real.log_natCast_nonneg p) 3)
    have cardInProof_132 : 0 ≤ (finrank ℚ F : ℝ) * (h + Real.log p ^ 3) := mul_nonneg (Nat.cast_nonneg _) hX
    push_cast at hmainImpl
    nlinarith
  · intro σ
    obtain ⟨ψ', τ₁, τ₂, hψ', hj₁, hj₂, hNormBound_2⟩ := hconj σ
    rw [hNormBound_2, ← hj₁, ← hj₂]
    exact hR.size ψ' τ₁ τ₂ hψ'

end Corollaries
