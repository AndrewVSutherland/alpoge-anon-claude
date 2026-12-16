module
public import P.EllipticGaloisImages.InertiaSubgroupsOfGL2.AlgebraMapIdentity
public import P.EllipticGaloisImages.QExpansionPrinciple.HeightOneSpectrumMembership
public import P.EllipticGaloisImages.InertiaSubgroupsOfGL2.LogIdentity
public import P.EllipticGaloisImages.InertiaSubgroupsOfGL2.LogIdeal
public import P.EllipticGaloisImages.InertiaSubgroupsOfGL2.WithZeroMulIntToNNReal
public import P.EllipticGaloisImages.InertiaSubgroupsOfGL2.VAddIsInertiaAt
public import P.EllipticGaloisImages.InertiaSubgroupsOfGL2.IsInertiaAtDistinct
public import P.EllipticGaloisImages.InertiaSubgroupsOfGL2.IsInertiaAtEqP
public import P.EllipticGaloisImages.InertiaSubgroupsOfGL2.OrderOfNeP
public import P.EllipticGaloisImages.QExpansionPrinciple.AlgebraMapJInv
public import P.EllipticGaloisImages.FrickeFunctions.AlgebraMapJInv
public import P.EllipticGaloisImages.InertiaSubgroupsOfGL2.ValueNeZero2
public import P.EllipticGaloisImages.InertiaSubgroupsOfGL2.MulIdentity

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section htsInProof_4

variable {p : ℕ} [Fact p.Prime]

lemma existsMatrixZMod {F L : Type} [Field F] [Field L] [Algebra F L]
    {W : WeierstrassCurve F} (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e) (heImpl : ∀ T, p • T = 0 → T ∈ e.range) (σ : L ≃ₐ[F] L) :
    ∃ X : Matrix (Fin 2) (Fin 2) (ZMod p), WeierstrassCurveAffineCondition e σ X := by
  have hmem : ∀ v, ∃ u, e u =
      WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) (e v) := fun v => by
    refine AddMonoidHom.mem_range.mp (heImpl _ ?_)
    have hvImpl : p • v = 0 := by
      ext i
      simp [nsmul_eq_mul]
    rw [← map_nsmul, ← map_nsmul, hvImpl, map_zero, map_zero]
  choose f hf using hmem
  have haddImpl : ∀ a b, f (a + b) = f a + f b := fun a b => he (by simp only [hf, map_add])
  let g : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) := AddMonoidHom.mk' f haddImpl
  refine ⟨LinearMap.toMatrix' (g.toZModLinearMap p), fun v => ?_⟩
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  exact (hf v).symm

lemma xDistinct_3 {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : orderOf X = p) :
    ∀ s : ZMod p, X ≠ s • 1 := by
  rintro s rfl
  have h1 := pow_orderOf_eq_one (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)))
  rw [h, smul_pow, one_pow, ZMod.pow_card] at h1
  rw [h1, orderOf_one] at h
  exact (Fact.out : p.Prime).one_lt.ne h

lemma powIff_17 {ψ X₁ X₂ : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hψ : ψ.det ≠ 0) (h : ψ * X₁ = X₂ * ψ) (k : ℕ) : X₁ ^ k = 1 ↔ X₂ ^ k = 1 := by
  have hu : IsUnit ψ := (Matrix.isUnit_iff_isUnit_det ψ).mpr (isUnit_iff_ne_zero.mpr hψ)
  have hk : ψ * X₁ ^ k = X₂ ^ k * ψ := (show SemiconjBy ψ X₁ X₂ from h).pow_right k
  constructor
  · intro h1
    apply hu.mul_right_cancel
    rw [← hk, h1, mul_one, one_mul]
  · intro h2
    apply hu.mul_left_cancel
    rw [hk, h2, one_mul, mul_one]

lemma zMod_135 {ψ X₁ X₂ : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hψ : ψ.det ≠ 0) (h : ψ * X₁ = X₂ * ψ) (h₂ : ∀ s : ZMod p, X₂ ≠ s • 1) :
    ∀ s : ZMod p, X₁ ≠ s • 1 := by
  have hu : IsUnit ψ := (Matrix.isUnit_iff_isUnit_det ψ).mpr (isUnit_iff_ne_zero.mpr hψ)
  rintro s rfl
  apply h₂ s
  apply hu.mul_right_cancel
  rw [← h, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]

end htsInProof_4

section LeastShiftRelSymbolData

lemma unfoldMulLeMulOfNonnegLeft {L : Type} [Field L] [NumberField L] {p A N : ℕ} {ρ j₁ j₂ : L}
    {w : HeightOneSpectrum (𝓞 L)} {g g' : ℝ} (h : NumberFieldMatrixCondition_2 p A N ρ j₁ j₂ w g) (hg : g' ≤ g) :
    NumberFieldMatrixCondition_2 p A N ρ j₁ j₂ w g' := by
  unfold NumberFieldMatrixCondition_2 at *
  have : (N : ℝ) * g' ≤ N * g := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg N)
  linarith

private lemma powBoundInProof_186 {p : ℕ} (hp : 100 ≤ p) : 3 ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by
  have hy : 0 ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have h4 : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = p := by
    rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
  by_contra h
  rw [not_le] at h
  have hlt : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ 4 < 3 ^ 4 := pow_lt_pow_left₀ h hy (by norm_num)
  have hp' : (100 : ℝ) ≤ p := by exact_mod_cast hp
  rw [h4] at hlt
  norm_num at hlt
  linarith

private lemma powBoundInProof_194 {p : ℕ} (hp : 100 ≤ p) :
    (p : ℝ) ^ (1 / 4 : ℝ) / 18 ≤ corollariesInProof_25 p := by
  unfold corollariesInProof_25
  have h3 := powBoundInProof_186 hp
  have hl := Nat.lt_floor_add_one ((p : ℝ) ^ (1 / 4 : ℝ) / 3)
  have hf : 1 ≤ ⌊(p : ℝ) ^ (1 / 4 : ℝ) / 3⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hf' : (1 : ℝ) ≤ ⌊(p : ℝ) ^ (1 / 4 : ℝ) / 3⌋₊ := by exact_mod_cast hf
  linarith

private lemma powBoundInProof_165 {p : ℕ} (hp : 37 ≤ p) :
    (p : ℝ) ^ (1 / 4 : ℝ) / 18 ≤ corollariesInProof_26 p := by
  unfold corollariesInProof_26
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hle : (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hy : 0 ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by positivity
  linarith

end LeastShiftRelSymbolData

theorem primeHbasis (typCondition_2 : NumberFieldMatrixInfinitePlaceData) (clsInProof_10 : NumberFieldHeightOneSpectrum_4)
    (withTopInProof_6 : PrimeZModCondition_2) (withTopInProof_5 : PrimeZModCondition) (evalInProof_32 : PrimeZModCondition_5) (extInProof_6 : PrimeZModCondition_4)
    (hBallMembership_2 : PrimeZModCondition_3) (withTopInProof_4 : SubringMulActionCondition) (hgateInProof : PrimeMatrixCondition_2) (withTopInProof_7 : CorollariesCondition)
    (hXMemO : AnalyticOrderAtOfComplexCondition) (hJImpl : PeriodPairCondition) (withTopInProof_8 : PrimeZModCondition_7) (hVarsSubsetV : ValuationPolynomialCondition)
    (hQ1Impl : IdealHasSumCondition_2) (hAddLeS : IdealEquivCondition) (hQ2Impl : IdealHasSumCondition)
    (unitSpec_2 : PrimeMatrixCondition_4) (unitSpec : PrimeMatrixCondition_5) : RealConditionCondition_3 := by
  intro liftInProof_39 F _ _ W₁ W₂ p M hΔ₁ hValueNeZero_20 hNlt hpp hPBound_9 hM1 hMp symplecticGroupInProof_21
  have hp : 37 ≤ p := by omega
  have : Fact p.Prime := ⟨hpp⟩
  obtain ⟨σ₀⟩ := (inferInstance : Nonempty (F →+* ℂ))
  obtain ⟨L, _, _, _, _, _, ι, ζ, W, e, τ, hPolynomialGtAlgebraMap, hW1Impl, hζ, hι, -, hbasis, submoduleSpanInProof_52, hcyc, hlift⟩ :=
    typCondition_2 F W₁ W₂ σ₀ p hΔ₁ hValueNeZero_20 hp
  subst hPolynomialGtAlgebraMap hW1Impl
  let P : ∀ i, NumberFieldMvPolynomialCondition F L (W i) p ι ζ := fun i =>
    { e := e i, injectiveInProof_7 := (hbasis i).1, hTMemRange := (hbasis i).2, τ := τ i,
      lattice := submoduleSpanInProof_52 i, cyclotomic := fun σ X hX => hcyc σ i X hX }
  obtain ⟨ψ, finsuppSingle_54, hψ⟩ := mulIdentity_243 (L := L) symplecticGroupInProof_21 (e 0) (e 1)
    (hbasis 0).1 (hbasis 1).1 (hbasis 0).2 (hbasis 1).2
  obtain ⟨N, A, r, b, β, n, m, R, hR⟩ := liftInProof_39 p ψ.det hp finsuppSingle_54
  obtain ⟨ρ, hρ, hbase, hconj⟩ := hlift ψ.det N A r b β n m R hR ψ rfl
  obtain ⟨Λ₀, hRestrictScalarsEqBy, isSymmInProof_32, -⟩ := submoduleSpanInProof_52 0
  obtain ⟨Λ₁, cardInProof_133, hτ₁, -⟩ := submoduleSpanInProof_52 1
  rw [hι] at hRestrictScalarsEqBy cardInProof_133
  have hR0Impl : R ψ (τ 0) (τ 1) ≠ 0 := valueNeZero_131 hR ψ rfl (τ 0) (τ 1)
    (notNullCondition (W 0) (W 1) σ₀ hNlt Λ₀ Λ₁ hRestrictScalarsEqBy cardInProof_133 (τ 0) (τ 1) isSymmInProof_32 hτ₁)
  have kInProof : ρ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hρ
    exact hR0Impl hρ.symm
  have hmat : ∀ i (σ : L ≃ₐ[F] L), ∃ X, WeierstrassCurveAffineCondition (P i).e σ X := fun i σ =>
    existsMatrixZMod (e i) (hbasis i).1 (hbasis i).2 σ
  have hLeTransIdentity_74 : (M : ℤ) ≤ p := by exact_mod_cast le_trans (Nat.le_self_pow two_ne_zero M) hMp
  have hSphereMembership : ∀ (w : HeightOneSpectrum (𝓞 L)), ∀ v ∈ heightOneSpectrum_17 M p (jInv (W 0)) (jInv (W 1)),
      AsIdealComapCondition w v → NumberFieldMatrixCondition_2 p A N ρ (algebraMap F L (jInv (W 0)))
        (algebraMap F L (jInv (W 1))) w ((p : ℝ) ^ (1 / 4 : ℝ) / 18 * asIdealRamificationIdx (F := F) w) := by
    intro w v hvImpl hwv
    obtain ⟨hValuationEqOne_2, depthInProof_18, depthInProof_19, hspec⟩ := hvImpl
    rcases lt_or_ge (vAdd v (jInv (W 0))) 0 with h₁ | h₁ <;>
      rcases lt_or_ge (vAdd v (jInv (W 1))) 0 with h₂ | h₂
    · obtain ⟨σ, X₁, hσ, hX₁, hordImpl⟩ := isInertiaAtEqP withTopInProof_6 withTopInProof_5 evalInProof_32 extInProof_6 hBallMembership_2 withTopInProof_4
        hgateInProof withTopInProof_7 hXMemO hJImpl withTopInProof_8 hVarsSubsetV hQ1Impl hAddLeS hQ2Impl hΔ₁ hp hζ (P 0) hwv hValuationEqOne_2 ⟨by omega, by omega⟩
      obtain ⟨X₂, hX₂⟩ := hmat 1 σ
      refine unfoldMulLeMulOfNonnegLeft (algebraMapJInv_2 withTopInProof_6 withTopInProof_5 evalInProof_32 extInProof_6 hBallMembership_2 withTopInProof_4 hgateInProof withTopInProof_7 hXMemO hJImpl hVarsSubsetV
        hQ1Impl hAddLeS hQ2Impl hΔ₁ hValueNeZero_20 hp hζ (P 0) (P 1) hR ψ rfl finsuppSingle_54 ρ hρ kInProof hwv hValuationEqOne_2 M hMp
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨σ, X₁, X₂, hσ, hX₁, hX₂, xDistinct_3 hordImpl,
          Or.inl (hψ σ X₁ X₂ hX₁ hX₂)⟩) ?_
      rw [mul_comm ((p : ℝ) ^ (1 / 4 : ℝ) / 18)]
      exact mul_le_mul_of_nonneg_left (powBoundInProof_165 hp) (Nat.cast_nonneg _)
    · obtain ⟨σ, X₁, hσ, hX₁, hordImpl⟩ := isInertiaAtEqP withTopInProof_6 withTopInProof_5 evalInProof_32 extInProof_6 hBallMembership_2 withTopInProof_4
        hgateInProof withTopInProof_7 hXMemO hJImpl withTopInProof_8 hVarsSubsetV hQ1Impl hAddLeS hQ2Impl hΔ₁ hp hζ (P 0) hwv hValuationEqOne_2 ⟨by omega, by omega⟩
      obtain ⟨X₂, hX₂⟩ := hmat 1 σ
      exact absurd ((orderOf_eq_orderOf_iff.2 (powIff_17 finsuppSingle_54
        (hψ σ X₁ X₂ hX₁ hX₂))).symm.trans hordImpl) (orderOfNeP withTopInProof_6 withTopInProof_5 extInProof_6 hBallMembership_2 withTopInProof_4 hgateInProof
        withTopInProof_7 hJImpl hValueNeZero_20 hp hζ (P 1) hwv hValuationEqOne_2 h₂ σ X₂ hσ hX₂)
    · obtain ⟨σ, X₂, hσ, hX₂, hordImpl⟩ := isInertiaAtEqP withTopInProof_6 withTopInProof_5 evalInProof_32 extInProof_6 hBallMembership_2 withTopInProof_4
        hgateInProof withTopInProof_7 hXMemO hJImpl withTopInProof_8 hVarsSubsetV hQ1Impl hAddLeS hQ2Impl hValueNeZero_20 hp hζ (P 1) hwv hValuationEqOne_2 ⟨by omega, by omega⟩
      obtain ⟨X₁, hX₁⟩ := hmat 0 σ
      exact absurd ((orderOf_eq_orderOf_iff.2 (powIff_17 finsuppSingle_54
        (hψ σ X₁ X₂ hX₁ hX₂))).trans hordImpl) (orderOfNeP withTopInProof_6 withTopInProof_5 extInProof_6 hBallMembership_2 withTopInProof_4 hgateInProof
        withTopInProof_7 hJImpl hΔ₁ hp hζ (P 0) hwv hValuationEqOne_2 h₁ σ X₁ hσ hX₁)
    · have hcompat : ∃ (σ : L ≃ₐ[F] L) (X₁ X₂ : Matrix (Fin 2) (Fin 2) (ZMod p)), IsInertiaAtImpl w σ ∧
          WeierstrassCurveAffineCondition (P 0).e σ X₁ ∧ WeierstrassCurveAffineCondition (P 1).e σ X₂ ∧
          (∀ s : ZMod p, X₁ ≠ s • 1) ∧ ZModTraceCondition ψ X₁ X₂ := by
        rcases hspec with (hneg | hell) | (hneg | hell)
        · omega
        · obtain ⟨σ, X₁, hσ, hX₁, hns⟩ := isInertiaAtDistinct withTopInProof_6 withTopInProof_5 extInProof_6 hBallMembership_2 withTopInProof_4
            hgateInProof withTopInProof_7 hJImpl hΔ₁ hp hζ (P 0) hwv hValuationEqOne_2 hell
          obtain ⟨X₂, hX₂⟩ := hmat 1 σ
          exact ⟨σ, X₁, X₂, hσ, hX₁, hX₂, hns, Or.inl (hψ σ X₁ X₂ hX₁ hX₂)⟩
        · omega
        · obtain ⟨σ, X₂, hσ, hX₂, hns⟩ := isInertiaAtDistinct withTopInProof_6 withTopInProof_5 extInProof_6 hBallMembership_2 withTopInProof_4
            hgateInProof withTopInProof_7 hJImpl hValueNeZero_20 hp hζ (P 1) hwv hValuationEqOne_2 hell
          obtain ⟨X₁, hX₁⟩ := hmat 0 σ
          exact ⟨σ, X₁, X₂, hσ, hX₁, hX₂,
            zMod_135 finsuppSingle_54 (hψ σ X₁ X₂ hX₁ hX₂) hns, Or.inl (hψ σ X₁ X₂ hX₁ hX₂)⟩
      refine unfoldMulLeMulOfNonnegLeft (algebraMapJInv withTopInProof_6 withTopInProof_5 evalInProof_32 extInProof_6 hBallMembership_2 withTopInProof_4 hgateInProof withTopInProof_7 hXMemO hJImpl hVarsSubsetV
        hQ1Impl hAddLeS hQ2Impl unitSpec_2 unitSpec hΔ₁ hValueNeZero_20 hPBound_9 hζ (P 0) (P 1) hR ψ rfl finsuppSingle_54 ρ hρ kInProof hwv hValuationEqOne_2 h₁ h₂ hspec
        hcompat (Or.inr fun σ X₁ X₂ hX₁ hX₂ => hψ σ X₁ X₂ hX₁ hX₂)) ?_
      rw [mul_comm ((p : ℝ) ^ (1 / 4 : ℝ) / 18)]
      exact mul_le_mul_of_nonneg_left (powBoundInProof_194 hPBound_9) (Nat.cast_nonneg _)
  have hγ : 0 ≤ (p : ℝ) ^ (1 / 4 : ℝ) / 18 := by positivity
  have overInProof_24 := clsInProof_10 L ρ (algebraMap F L (jInv (W 0))) (algebraMap F L (jInv (W 1))) p N A
    (fun w => if (True ∧ ∃ v ∈ heightOneSpectrum_17 M p (jInv (W 0)) (jInv (W 1)), AsIdealComapCondition w v)
      then (p : ℝ) ^ (1 / 4 : ℝ) / 18 * asIdealRamificationIdx (F := F) w else 0)
    hpp hR.pos.1 hR.pole kInProof
    (fun w => by split_ifs <;> positivity)
    (fun w => by
      split_ifs with hw
      · obtain ⟨-, v, hvImpl, hwv⟩ := hw
        exact hSphereMembership w v hvImpl hwv
      · unfold NumberFieldMatrixCondition_2
        rw [mul_zero, add_zero]
        exact hbase w)
    (fun σ => by
      obtain ⟨ψ', τ₁, τ₂, hψ', hj₁, hj₂, hNormBound_2⟩ := hconj σ
      rw [hNormBound_2, ← hj₁, ← hj₂]
      exact hR.size ψ' τ₁ τ₂ hψ')
  rw [algebraMapIdentity_39, algebraMapIdentity_39] at overInProof_24
  have hcov := logIdeal_9 (L := L) (heightOneSpectrum_17 M p (jInv (W 0)) (jInv (W 1)))
    (unionSubset M p _ _) 1 ((p : ℝ) ^ (1 / 4 : ℝ) / 18)
    (2 * 10 ^ 30 * (ht (jInv (W 0)) + ht (jInv (W 1)) + log p ^ 3)) hγ (fun _ _ => True)
    (fun _ _ _ _ => ⟨0, trivial⟩) (fun _ => by convert overInProof_24)
  rw [← logIdentity_47, Nat.cast_one, one_mul] at hcov
  have differentiableOnEqExp : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hX : 0 ≤ ht (jInv (W 0)) + ht (jInv (W 1)) + log p ^ 3 := by
    have h₁ : 0 ≤ ht (jInv (W 0)) := by unfold ht; positivity
    have h₂ : 0 ≤ ht (jInv (W 1)) := by unfold ht; positivity
    have h₃ : 0 ≤ log (p : ℝ) ^ 3 := pow_nonneg differentiableOnEqExp 3
    linarith
  have pointsInProof_13 : (10 : ℝ) ^ 36 = 10 ^ 30 * 10 ^ 6 := by norm_num
  have hK : 0 < (10 : ℝ) ^ 30 := by positivity
  rw [pointsInProof_13]
  generalize heightOneSpectrumVAdd M p (jInv (W 0)) (jInv (W 1)) = Q at hcov ⊢
  generalize ht (jInv (W 0)) + ht (jInv (W 1)) + log p ^ 3 = X at hcov hX ⊢
  generalize (p : ℝ) ^ (1 / 4 : ℝ) = y at hcov ⊢
  generalize (10 : ℝ) ^ 30 = K at hcov hK ⊢
  have hKX : 0 ≤ K * X := mul_nonneg hK.le hX
  nlinarith

end Corollaries
