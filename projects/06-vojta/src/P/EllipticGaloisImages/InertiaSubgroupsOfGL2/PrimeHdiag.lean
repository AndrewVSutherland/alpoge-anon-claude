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
public import P.EllipticGaloisImages.InertiaSubgroupsOfGL2.ValueNeZero
public import P.EllipticGaloisImages.InertiaSubgroupsOfGL2.ZModMembership
public import P.EllipticGaloisImages.InertiaSubgroupsOfGL2.PrimeSubgroupCondition
public import P.EllipticGaloisImages.InertiaSubgroupsOfGL2.MatrixEqMul

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section htsInProof_4

variable {p : ℕ} [Fact p.Prime]

private lemma existsMatrixZMod {F L : Type} [Field F] [Field L] [Algebra F L]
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

private lemma isUnitInProof_39 {F L : Type} [Field F] [Field L] [Algebra F L]
    {W : WeierstrassCurve F} (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e) {σ : L ≃ₐ[F] L} {X : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hX : WeierstrassCurveAffineCondition e σ X) : IsUnit X := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  apply he
  apply WeierstrassCurve.Affine.Point.map_injective (W' := W) (σ : L →ₐ[F] L)
  rw [hX, hX, huv]

private lemma xDistinct_3 {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : orderOf X = p) :
    ∀ s : ZMod p, X ≠ s • 1 := by
  rintro s rfl
  have h1 := pow_orderOf_eq_one (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)))
  rw [h, smul_pow, one_pow, ZMod.pow_card] at h1
  rw [h1, orderOf_one] at h
  exact (Fact.out : p.Prime).one_lt.ne h

private lemma aNeZero_4 (hp : 37 ≤ p) {a : ZMod p} (ha : a = 1 ∨ a = 2) : a ≠ 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (CharP.cast_eq_zero_iff (ZMod p) p 2).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  rcases ha with rfl | rfl
  · exact one_ne_zero
  · exact h2

end htsInProof_4

section LeastShiftRelSymbolData

private lemma unfoldMulLeMulOfNonnegLeft {L : Type} [Field L] [NumberField L] {p A N : ℕ} {ρ j₁ j₂ : L}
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

private lemma valuationIffVAdd {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : F) : 1 < v.valuation F x ↔ vAdd v x < 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [vAdd]
  · rw [vAdd, neg_lt_zero, ← WithZero.log_one,
      WithZero.log_lt_log one_ne_zero ((Valuation.ne_zero_iff _).2 hx)]

private lemma vAddNonneg_6 {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {j : F} (h : 0 < vAdd v (j - 1728)) : 0 ≤ vAdd v j := by
  by_contra hneg
  rw [not_le, ← valuationIffVAdd] at hneg
  have h1728 : v.valuation F (1728 : F) ≤ 1 := by
    simpa only [map_ofNat] using v.valuation_le_one (K := F) (1728 : 𝓞 F)
  have heq : v.valuation F (j - 1728) = v.valuation F j :=
    Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt h1728 hneg)
  have hlt : vAdd v (j - 1728) < 0 := by
    rw [← valuationIffVAdd, heq]
    exact hneg
  omega

end LeastShiftRelSymbolData

theorem primeHdiag (typCondition_2 : NumberFieldMatrixInfinitePlaceData) (clsInProof_10 : NumberFieldHeightOneSpectrum_4) (unitSpec_3 : PrimeSubgroupCondition_2)
    (hTB : FInProof_2)
    (withTopInProof_6 : PrimeZModCondition_2) (withTopInProof_5 : PrimeZModCondition) (evalInProof_32 : PrimeZModCondition_5) (extInProof_6 : PrimeZModCondition_4)
    (hBallMembership_2 : PrimeZModCondition_3) (withTopInProof_4 : SubringMulActionCondition) (hgateInProof : PrimeMatrixCondition_2) (withTopInProof_7 : CorollariesCondition)
    (hXMemO : AnalyticOrderAtOfComplexCondition) (hJImpl : PeriodPairCondition) (withTopInProof_8 : PrimeZModCondition_7) (hVarsSubsetV : ValuationPolynomialCondition)
    (hQ1Impl : IdealHasSumCondition_2) (hAddLeS : IdealEquivCondition) (hQ2Impl : IdealHasSumCondition)
    (unitSpec_2 : PrimeMatrixCondition_4) (unitSpec : PrimeMatrixCondition_5) : RealConditionCondition_2 := by
  intro liftInProof_39 F _ _ W σ p M hΔ unitSpec_4 hpp hPBound_9 hM1 hMp argumentInProof_2
  have hp : 37 ≤ p := by omega
  have : Fact p.Prime := ⟨hpp⟩
  obtain ⟨L, _, _, _, _, _, ι, ζ, Wf, e, τ, hPolynomialGtAlgebraMap, -, hζ, hι, hdiag, hbasis, submoduleSpanInProof_52, hcyc, hlift⟩ :=
    typCondition_2 F W W σ p hΔ hΔ hp
  obtain ⟨hdiagInProof, -⟩ := hdiag rfl
  subst hPolynomialGtAlgebraMap
  let P : NumberFieldMvPolynomialCondition F L (Wf 0) p ι ζ :=
    { e := e 0, injectiveInProof_7 := (hbasis 0).1, hTMemRange := (hbasis 0).2, τ := τ 0,
      lattice := submoduleSpanInProof_52 0, cyclotomic := fun g X hX => hcyc g 0 X hX }
  have hG := zModMembership_4 hTB hΔ (by omega : 3 ≤ p) P.e P.injectiveInProof_7 P.hTMemRange argumentInProof_2
  obtain ⟨m, a, J, hMulEqDivLeIff, hJLeLog, hshapeImpl⟩ := matrixEqMul_34 unitSpec_3 (by omega) (subgroupZMod_28 P.e) hG
  have hcar : ∀ X : Matrix (Fin 2) (Fin 2) ℤ, NullCondition X (τ 0) (τ 0) → ∃ k : ℤ, X = k • 1 := by
    obtain ⟨Λ, hΛ, complexInProof_17, -⟩ := submoduleSpanInProof_52 0
    rw [hι] at hΛ
    exact xIdentity_49 (Wf 0) σ unitSpec_4 Λ hΛ (τ 0) complexInProof_17
  set S := heightOneSpectrum_19 M p (jInv (Wf 0)) with hS
  have hLeTransIdentity_76 : (M : ℤ) ≤ p := by exact_mod_cast le_trans (Nat.le_self_pow two_ne_zero M) hMp
  have hInertiaEqBot : ∀ w v, v ∈ S → AsIdealComapCondition w v →
      ∃ (g : L ≃ₐ[F] L) (X : Matrix (Fin 2) (Fin 2) (ZMod p)), IsInertiaAtImpl w g ∧
        WeierstrassCurveAffineCondition P.e g X ∧ ∀ s : ZMod p, X ≠ s • 1 := by
    rintro w v ⟨hValuationEqOne_2, valuationWithZero_4 | hell⟩ hwv
    · obtain ⟨g, X, hg, hX, hordImpl⟩ := isInertiaAtEqP withTopInProof_6 withTopInProof_5 evalInProof_32 extInProof_6 hBallMembership_2 withTopInProof_4
        hgateInProof withTopInProof_7 hXMemO hJImpl withTopInProof_8 hVarsSubsetV hQ1Impl hAddLeS hQ2Impl hΔ hp hζ P hwv hValuationEqOne_2 ⟨valuationWithZero_4.1, by omega⟩
      exact ⟨g, X, hg, hX, xDistinct_3 hordImpl⟩
    · exact isInertiaAtDistinct withTopInProof_6 withTopInProof_5 extInProof_6 hBallMembership_2 withTopInProof_4 hgateInProof withTopInProof_7 hJImpl hΔ hp hζ P hwv
        hValuationEqOne_2 hell
  let good : Fin m → HeightOneSpectrum (𝓞 L) → Prop := fun k w =>
    ∃ (g : L ≃ₐ[F] L) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (c : ZMod p), IsInertiaAtImpl w g ∧
      WeierstrassCurveAffineCondition P.e g X ∧ (∀ s : ZMod p, X ≠ s • 1) ∧ X * J k = c • (J k * X)
  have hcover : ∀ w v, v ∈ S → AsIdealComapCondition w v → ∃ k, good k w := by
    intro w v hvImpl hwv
    obtain ⟨g, X, hg, hX, hns⟩ := hInertiaEqBot w v hvImpl hwv
    have hu := isUnitInProof_39 P.e P.injectiveInProof_7 hX
    have hmem : hu.unit ∈ subgroupZMod_28 P.e :=
      Subgroup.subset_closure ⟨g, by rw [hu.unit_spec]; exact hX⟩
    obtain ⟨k, c, hc⟩ := hshapeImpl hu.unit hmem (by rw [hu.unit_spec]; exact hns)
    rw [hu.unit_spec] at hc
    exact ⟨k, g, X, c, hg, hX, hns, hc⟩
  set γ : ℝ := (p : ℝ) ^ (1 / 4 : ℝ) / 18 with gcdInProof_6
  have hγ : 0 ≤ γ := by positivity
  have hrunImpl : ∀ k, (∑ᶠ w : HeightOneSpectrum (𝓞 L), (if good k w ∧ ∃ v ∈ S, AsIdealComapCondition w v
      then γ * asIdealRamificationIdx (F := F) w else 0) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤
      2 * 10 ^ 30 * (ht (jInv (Wf 0)) + ht (jInv (Wf 0)) + log p ^ 3) := by
    intro k
    obtain ⟨hJ0Impl, hHW_3, ha, hdet'⟩ := hJLeLog k
    obtain ⟨ψ, hDerivativeEqPow⟩ : ∃ ψ : Matrix (Fin 2) (Fin 2) (ZMod p), ψ = a k • 1 + J k := ⟨_, rfl⟩
    have hdetImpl : ψ.det ≠ 0 := hDerivativeEqPow ▸ hdet'
    have ha0 := aNeZero_4 hp ha
    have h2 := aNeZero_4 (p := p) hp (Or.inr rfl)
    have hTraceEqMul : ψ.trace = a k * 2 := by
      rw [hDerivativeEqPow, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, hHW_3]
      simp
    have hZMod_4 : ∀ s : ZMod p, ψ ≠ s • 1 := by
      intro s hs
      rw [hDerivativeEqPow] at hs
      have hJs : J k = (s - a k) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
        rw [sub_smul, ← hs]
        abel
      have hMulIdentity_101 : (s - a k) * 2 = 0 := by
        have := congrArg Matrix.trace hJs
        rw [hHW_3, Matrix.trace_smul, Matrix.trace_one] at this
        simpa using this.symm
      rcases mul_eq_zero.1 hMulIdentity_101 with h | h
      · exact hJ0Impl (by rw [hJs, h, zero_smul])
      · exact h2 h
    have hcomp : ∀ (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (c : ZMod p), X * J k = c • (J k * X) →
        ZModTraceCondition ψ X X := by
      intro X c hc
      refine Or.inr ⟨rfl, c, ?_⟩
      have hZModIdentity_9 : (2 : ZMod p) • ψ - ψ.trace • 1 = (2 : ZMod p) • J k := by
        rw [hTraceEqMul, hDerivativeEqPow]
        module
      rw [hZModIdentity_9, Matrix.mul_smul, hc, Matrix.smul_mul, smul_comm]
    obtain ⟨N, A, r, b, β, n, mm, R, hR⟩ := liftInProof_39 p ψ.det hp hdetImpl
    obtain ⟨ρ, hρ, hbase, hconj⟩ := hlift ψ.det N A r b β n mm R hR ψ rfl
    rw [← hdiagInProof] at hρ
    have hR0Impl : R ψ (τ 0) (τ 0) ≠ 0 :=
      valueNeZero_126 hR ψ rfl (by rw [hTraceEqMul]; exact mul_ne_zero ha0 h2) hZMod_4 (τ 0) hcar
    have kInProof : ρ ≠ 0 := by
      rintro rfl
      rw [map_zero] at hρ
      exact hR0Impl hρ.symm
    have hSphereMembership : ∀ w, good k w → ∀ v ∈ S, AsIdealComapCondition w v →
        NumberFieldMatrixCondition_2 p A N ρ (algebraMap F L (jInv (Wf 0))) (algebraMap F L (jInv (Wf 0))) w
          (γ * asIdealRamificationIdx (F := F) w) := by
      intro w hgood v hvImpl hwv
      obtain ⟨g, X, c, hg, hX, hns, hc⟩ := hgood
      have hcompat : ∃ (g' : L ≃ₐ[F] L) (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)),
          IsInertiaAtImpl w g' ∧ WeierstrassCurveAffineCondition P.e g' M₁ ∧ WeierstrassCurveAffineCondition P.e g' M₂ ∧
          (∀ s : ZMod p, M₁ ≠ s • 1) ∧ ZModTraceCondition ψ M₁ M₂ :=
        ⟨g, X, X, hg, hX, hX, hns, hcomp X c hc⟩
      obtain ⟨hValuationEqOne_2, valuationWithZero_4 | hell⟩ := hvImpl
      · refine unfoldMulLeMulOfNonnegLeft (algebraMapJInv_2 withTopInProof_6 withTopInProof_5 evalInProof_32 extInProof_6 hBallMembership_2 withTopInProof_4 hgateInProof withTopInProof_7 hXMemO hJImpl hVarsSubsetV
          hQ1Impl hAddLeS hQ2Impl hΔ hΔ hp hζ P P hR ψ rfl hdetImpl ρ hρ kInProof hwv hValuationEqOne_2 M hMp valuationWithZero_4 valuationWithZero_4 hcompat) ?_
        rw [mul_comm γ]
        exact mul_le_mul_of_nonneg_left (powBoundInProof_165 hp) (Nat.cast_nonneg _)
      · have h₁ : 0 ≤ vAdd v (jInv (Wf 0)) := by
          rcases hell with h | h
          · exact h.1.le
          · exact vAddNonneg_6 h.1
        have hspec : VAddCondition_2 v (jInv (Wf 0)) := Or.inr hell
        refine unfoldMulLeMulOfNonnegLeft (algebraMapJInv withTopInProof_6 withTopInProof_5 evalInProof_32 extInProof_6 hBallMembership_2 withTopInProof_4 hgateInProof withTopInProof_7 hXMemO hJImpl hVarsSubsetV
          hQ1Impl hAddLeS hQ2Impl unitSpec_2 unitSpec hΔ hΔ hPBound_9 hζ P P hR ψ rfl hdetImpl ρ hρ kInProof hwv hValuationEqOne_2 h₁ h₁
          (Or.inl hspec) hcompat (Or.inl rfl)) ?_
        rw [mul_comm γ]
        exact mul_le_mul_of_nonneg_left (powBoundInProof_194 hPBound_9) (Nat.cast_nonneg _)
    have overInProof_24 := clsInProof_10 L ρ (algebraMap F L (jInv (Wf 0))) (algebraMap F L (jInv (Wf 0))) p N A
      (fun w => if good k w ∧ ∃ v ∈ S, AsIdealComapCondition w v
        then γ * asIdealRamificationIdx (F := F) w else 0)
      hpp hR.pos.1 hR.pole kInProof
      (fun w => by split_ifs <;> positivity)
      (fun w => by
        split_ifs with hw
        · obtain ⟨hgood, v, hvImpl, hwv⟩ := hw
          exact hSphereMembership w hgood v hvImpl hwv
        · unfold NumberFieldMatrixCondition_2
          rw [mul_zero, add_zero]
          exact hbase w)
      (fun σ' => by
        obtain ⟨ψ', τ₁, τ₂, hψ', hj₁, hj₂, hNormBound_2⟩ := hconj σ'
        have hsize := hR.size ψ' τ₁ τ₂ hψ'
        rw [hj₁, hj₂] at hsize
        rw [hNormBound_2]
        exact hsize)
    rw [algebraMapIdentity_39] at overInProof_24
    exact overInProof_24
  have hcov := logIdeal_9 (L := L) S (unionSubset_2 M p _) m γ
    (2 * 10 ^ 30 * (ht (jInv (Wf 0)) + ht (jInv (Wf 0)) + log p ^ 3)) hγ good hcover (fun k => by convert hrunImpl k)
  rw [← logIdentity_39] at hcov
  have differentiableOnEqExp : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hl : 0 ≤ log (p : ℝ) ^ 3 := pow_nonneg differentiableOnEqExp 3
  have hh : 0 ≤ ht (jInv (Wf 0)) := by unfold ht; positivity
  have hm : (m : ℝ) ≤ 60 := by exact_mod_cast hMulEqDivLeIff
  have pointsInProof_13 : (10 : ℝ) ^ 36 = 10 ^ 30 * 10 ^ 6 := by norm_num
  have hK : 0 < (10 : ℝ) ^ 30 := by positivity
  rw [pointsInProof_13]
  rw [gcdInProof_6] at hcov
  generalize heightOneSpectrumVAdd_2 M p (jInv (Wf 0)) = Q at hcov ⊢
  generalize ht (jInv (Wf 0)) = h at hcov hh ⊢
  generalize log (p : ℝ) ^ 3 = l at hcov hl ⊢
  generalize (p : ℝ) ^ (1 / 4 : ℝ) = y at hcov ⊢
  generalize (10 : ℝ) ^ 30 = K at hcov hK ⊢
  have hKX : 0 ≤ K * (h + h + l) := mul_nonneg hK.le (by linarith)
  have hMinpolyIdentity : (m : ℝ) * (2 * K * (h + h + l)) ≤ 60 * (2 * K * (h + h + l)) :=
    mul_le_mul_of_nonneg_right hm (by linarith)
  have hKLeL : 0 ≤ K * l := mul_nonneg hK.le hl
  have hLe_64 : 0 ≤ K * h := mul_nonneg hK.le hh
  nlinarith

end Corollaries
