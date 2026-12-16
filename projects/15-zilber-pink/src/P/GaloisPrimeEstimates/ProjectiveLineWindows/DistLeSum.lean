module
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.DistLeSum2
public import P.GaloisPrimeEstimates.TowerConstants.NeZeroAlgebraMapCondition
public import P.GaloisPrimeEstimates.ProfileRealization.SrcCompatAevalIffTgtData
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.RationalPointApproximation.RationalPointSteps.CastFin

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane


variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ToNNRealInvRingEquivCongrTheory

open Classical in
theorem distLeSum_2 (w : PairMemDomUpperData L) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) (naturalInProof_35 : 7 ≤ (P : ℕ)) {l : ℝ} (hl2Impl : 2 ≤ l)
    {U : ℝ → ℝ≥0} (measurableSetInProof_34 : Measurable U) (extInProof : ∀ μ, U μ ≤ 1) {f g : ℝ → ℝ≥0} (hfm : Measurable f)
    (hgm : Measurable g) (hf3Impl : ∀ μ, (f μ : ℝ) ≤ 3) (hg3 : ∀ μ, (g μ : ℝ) ≤ 3)
    (hPolynomialMembership : ∀ e₁ e₂ : MixedSampleSpace → ZMod (P : ℕ), IsUniformLocal (pairVariables e₁ e₂) →
      hZImpl (P : ℕ) (fun i => ((toNNRealSubmodule i : ℕ) : ℤ))
               (fun v => l.toNNReal • w.derivationInProof.indicatorIdentity P U fun ω => e₁ ω + ((toNNRealSubmodule v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
        l.toNNReal • (w.derivationInProof.indicatorIdentity P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.derivationInProof.indicatorIdentity P g (fun ω => e₁ ω + 2 * e₂ ω)))
    {E₆ E' : MixedSampleSpace → ZMod ((P : ℕ) ^ 1)} (hE : IsUniformLocal (pairVariables E₆ E')) {y : Fin 3 → w.W.M.F} {d : Fin 3 → ℝ}
    (hy : ∀ v, dist (w.polynomialIdentity P (y v)) (w.derivationInProof.lNeCard P 1 (fun (_ : Unit) => digitsInProof U)
      (fun (_ : Unit) ω => E₆ ω - ((6 - toNNRealSubmodule v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω)) ≤ d v)
    {arithmeticSearchHeights : w.W.M.F} {δ : ℝ}
    (hF : ∀ nd : Fin 3 → OnePoint (AlgebraicClosureZMod P), Function.Injective nd →
      (∀ v, quantitativeInProof_3 (w.ι P hP) ((PrimesRightInvTheory.matrixInProof_196 (toNNRealSubmodule v)).map (Int.cast : ℤ → 𝓞 L)) (BinaryForms.homogeneousCoords (nd v)) = 0) →
      ∀ s : OnePoint (AlgebraicClosureZMod P), s ∉ Set.range nd →
      (BinaryForms.homogeneousCoords s).1 * ((((6, 1) : ℤ × ℤ).2 : ℤ) : AlgebraicClosureZMod P) = (BinaryForms.homogeneousCoords s).2 * ((((6, 1) : ℤ × ℤ).1 : ℤ) : AlgebraicClosureZMod P) →
      ∀ z : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F,
        dist (w.polynomialIdentity P arithmeticSearchHeights) (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s) ≤
          ∑ v, dist (w.polynomialIdentity P (l.toNNReal • y v)) (z (nd v)) + 2 * ((3 : ℕ) : ℝ) + δ + |∑ v, (z (nd v)).firstMoment|) :
    dist (w.polynomialIdentity P (l⁻¹.toNNReal • arithmeticSearchHeights))
        (w.derivationInProof.lNeCard P 1 (Sum.elim (fun (_ : Unit) => digitsInProof f) (fun (_ : Unit) => digitsInProof g))
          (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω))) ≤
      ∑ v, d v + (6 + δ) / l := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hAlgebraMapNeZero : 0 < l := by linarith
  set χ : ZMod ((P : ℕ) ^ 1) ≃+* ZMod (P : ℕ) := ZMod.ringEquivCongr (pow_one (P : ℕ)) with hχ
  have hcongInProof_3 : ∀ x : ZMod ((P : ℕ) ^ 1), digitAt (P : ℕ) 0 x = χ x := by
    intro x
    rw [zModIdentity_12 (p := (P : ℕ)) (n := 0) x]
    exact RingHom.congr_fun (RingHom.ext_zmod (ZMod.castHom _ (ZMod (P : ℕ)))
      (χ : ZMod ((P : ℕ) ^ 1) →+* ZMod (P : ℕ))) x
  set e₁ : MixedSampleSpace → ZMod (P : ℕ) := fun ω => χ (E₆ ω - 6 * E' ω) with he₁
  set e₂ : MixedSampleSpace → ZMod (P : ℕ) := fun ω => χ (E' ω) with he₂
  have pairInProof_27 : IsUniformLocal (pairVariables e₁ e₂) := by
    let g : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ ZMod (P : ℕ) × ZMod (P : ℕ) :=
      { toFun := fun x => (χ (x.1 - 6 * x.2), χ x.2)
        invFun := fun x => (χ.symm x.1 + 6 * χ.symm x.2, χ.symm x.2)
        left_inv := fun x => by simp
        right_inv := fun x => by simp }
    exact hE.comp (uniqueApplySymmApply g)
  have hLogBound_36 : ∀ k : ℕ, k ≤ 6 → ∀ ω,
      digitAt (P : ℕ) 0 (E₆ ω - ((6 - k : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω) = e₁ ω + (k : ZMod (P : ℕ)) * e₂ ω := by
    intro k hk ω
    rw [hcongInProof_3]
    simp only [he₁, he₂, Nat.cast_sub hk, map_sub, map_mul, map_natCast, map_ofNat]
    ring
  have hPowMembership : ∀ ω, digitAt (P : ℕ) 0 (E₆ ω) = e₁ ω + 6 * e₂ ω := by
    intro ω
    rw [hcongInProof_3]
    simp only [he₁, he₂, map_sub, map_mul, map_ofNat]
    ring
  have htwo : ∀ ω, digitAt (P : ℕ) 0 (E₆ ω - 4 * E' ω) = e₁ ω + 2 * e₂ ω := by
    intro ω
    rw [hcongInProof_3]
    simp only [he₁, he₂, map_sub, map_mul, map_ofNat]
    ring
  have hMulEqBy_34 : ∀ c : ZMod ((P : ℕ) ^ 1), IsUniformLocal fun ω => E₆ ω - c * E' ω := by
    intro c
    have h := PrimesRightInvTheory.addGt_24 hE (-c)
    have e : (fun ω => E₆ ω - c * E' ω) = fun ω => E₆ ω + -c * E' ω := by
      funext ω; ring
    rw [e]; exact h
  have hn3 : ∀ v : Fin 3, toNNRealSubmodule v ≤ 6 := by
    intro v; fin_cases v <;> simp [toNNRealSubmodule]
  have algebraMapInProof_147 : ∀ v : Fin 3, w.derivationInProof.lNeCard P 1 (fun (_ : Unit) => digitsInProof U)
      (fun (_ : Unit) ω => E₆ ω - ((6 - toNNRealSubmodule v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω) =
        w.derivationInProof.indicatorIdentity P U (fun ω => e₁ ω + ((toNNRealSubmodule v : ℕ) : ZMod (P : ℕ)) * e₂ ω) := by
    intro v
    rw [ZeroFreeHalfPlane.PairMemDomUpperData.coneIdentity_9, ZeroFreeHalfPlane.PairMemDomUpperData.coneEqIndicatorIdentity w.derivationInProof naturalInProof_35 measurableSetInProof_34 ⟨1, extInProof⟩ (hMulEqBy_34 _)]
    congr 1
    funext ω
    simp only [Function.comp_apply]
    exact hLogBound_36 _ (hn3 v) ω
  have hToNNReal_5 : ∀ μ, f μ ≤ 3 := fun μ => by exact_mod_cast hf3Impl μ
  have hLeOfDvdIdentity : ∀ μ, g μ ≤ 3 := fun μ => by exact_mod_cast hg3 μ
  have hT : w.derivationInProof.lNeCard P 1 (Sum.elim (fun (_ : Unit) => digitsInProof f) (fun (_ : Unit) => digitsInProof g))
        (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω)) =
      w.derivationInProof.indicatorIdentity P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.derivationInProof.indicatorIdentity P g (fun ω => e₁ ω + 2 * e₂ ω) := by
    rw [ZeroFreeHalfPlane.PairMemDomUpperData.coneIdentity_10]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [ZeroFreeHalfPlane.PairMemDomUpperData.coneEqIndicatorIdentity w.derivationInProof naturalInProof_35 hfm ⟨3, hToNNReal_5⟩ (IsUniformLocal.computableGt hE),
      ZeroFreeHalfPlane.PairMemDomUpperData.coneEqIndicatorIdentity w.derivationInProof naturalInProof_35 hgm ⟨3, hLeOfDvdIdentity⟩ (hMulEqBy_34 4)]
    have hc6Impl : (digitAt (P : ℕ) 0 ∘ E₆) = fun ω => e₁ ω + 6 * e₂ ω := funext hPowMembership
    have hc2Impl : (digitAt (P : ℕ) 0 ∘ fun ω => E₆ ω - 4 * E' ω) = fun ω => e₁ ω + 2 * e₂ ω := funext htwo
    rw [hc6Impl, hc2Impl]
  set nd : Fin 3 → OnePoint (AlgebraicClosureZMod P) := fun v => ((((toNNRealSubmodule v : ℕ) : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) with hnd
  set lab : Fin 3 → (w.A.res P).M.F :=
    fun v => l.toNNReal • w.derivationInProof.indicatorIdentity P U fun ω => e₁ ω + ((toNNRealSubmodule v : ℕ) : ZMod (P : ℕ)) * e₂ ω with hlab
  have hinj : Function.Injective nd := OnePoint.coe_injective.comp (injectiveGtAlgebraicClosure naturalInProof_35)
  set z : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F := fun x => lab (Function.invFun nd x) with ratFunc_83
  have hzvImpl : ∀ v, z (nd v) = lab v := by
    intro v
    show lab (Function.invFun nd (nd v)) = lab v
    rw [Function.leftInverse_invFun hinj v]
  have mulLeAdd : ∀ v, quantitativeInProof_3 (w.ι P hP) ((PrimesRightInvTheory.matrixInProof_196 (toNNRealSubmodule v)).map (Int.cast : ℤ → 𝓞 L)) (BinaryForms.homogeneousCoords (nd v)) = 0 := by
    intro v
    simp [quantitativeInProof_3, PrimesRightInvTheory.matrixInProof_196, BinaryForms.homogeneousCoords, hnd, Matrix.map_apply]
  have hOnePointEqBy_2 : (((6 : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) ∉ Set.range nd := by
    rintro ⟨v, hvImpl⟩
    have h1 : (((toNNRealSubmodule v : ℕ) : ℤ) : AlgebraicClosureZMod P) = ((6 : ℤ) : AlgebraicClosureZMod P) := OnePoint.coe_injective hvImpl
    have h3 : (((6 - ((toNNRealSubmodule v : ℕ) : ℤ)) : ℤ) : AlgebraicClosureZMod P) = 0 := by
      rw [Int.cast_sub, ← h1, sub_self]
    rw [CharP.intCast_eq_zero_iff (AlgebraicClosureZMod P) (P : ℕ)] at h3
    have hOneIdentity_14 : toNNRealSubmodule v ≤ 3 := by fin_cases v <;> simp [toNNRealSubmodule]
    have hpos : (0 : ℤ) < 6 - ((toNNRealSubmodule v : ℕ) : ℤ) := by omega
    have hle := Int.le_of_dvd hpos h3
    have hP' : (7 : ℤ) ≤ ((P : ℕ) : ℤ) := by exact_mod_cast naturalInProof_35
    omega
  have hptImpl : (BinaryForms.homogeneousCoords (((6 : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))).1 * ((((6, 1) : ℤ × ℤ).2 : ℤ) : AlgebraicClosureZMod P) =
      (BinaryForms.homogeneousCoords (((6 : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))).2 * ((((6, 1) : ℤ × ℤ).1 : ℤ) : AlgebraicClosureZMod P) := by
    simp [BinaryForms.homogeneousCoords]
  have modelInProof_49 := hF nd hinj mulLeAdd _ hOnePointEqBy_2 hptImpl z
  have hinf : frobeniusLimit (P : ℕ) (Finset.univ.image nd) z (((6 : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) =
      l.toNNReal • (w.derivationInProof.indicatorIdentity P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.derivationInProof.indicatorIdentity P g (fun ω => e₁ ω + 2 * e₂ ω)) := by
    rw [hnd, PrimesRightInvTheory.univIdentity_10 P lab z hzvImpl]
    exact hPolynomialMembership e₁ e₂ pairInProof_27
  rw [hinf] at modelInProof_49
  have hsum : ∑ v, dist (w.polynomialIdentity P (l.toNNReal • y v)) (z (nd v)) ≤ l * ∑ v, d v := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [hzvImpl]
    simp only [hlab]
    rw [← algebraMapInProof_147 v, w.polynomialIdentityEqResidue]
    erw [RadialMetricAction.distIdentity]
    rw [Real.coe_toNNReal _ hAlgebraMapNeZero.le]
    exact mul_le_mul_of_nonneg_left (hy v) hAlgebraMapNeZero.le
  have spanUniv_33 : ∑ v, (z (nd v)).firstMoment = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [hzvImpl]
    simp only [hlab]
    rw [← algebraMapInProof_147 v]
    erw [L2Filtration.mulIdentity_2]
    erw [w.derivationInProof.valueEqZero_71 P naturalInProof_35 (fun _ => measurableCondition measurableSetInProof_34 ⟨1, extInProof⟩) (PrimesRightInvTheory.singleSumEqSingleGt (hMulEqBy_34 _)), mul_zero]
  rw [spanUniv_33, abs_zero, add_zero] at modelInProof_49
  have hinv : l⁻¹.toNNReal * l.toNNReal = 1 := by
    rw [← Real.toNNReal_mul (inv_nonneg.mpr hAlgebraMapNeZero.le), inv_mul_cancel₀ hAlgebraMapNeZero.ne', Real.toNNReal_one]
  have hback : w.derivationInProof.indicatorIdentity P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.derivationInProof.indicatorIdentity P g (fun ω => e₁ ω + 2 * e₂ ω) =
      l⁻¹.toNNReal • (l.toNNReal • (w.derivationInProof.indicatorIdentity P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂
        w.derivationInProof.indicatorIdentity P g (fun ω => e₁ ω + 2 * e₂ ω))) := by
    rw [smul_smul, hinv, one_smul]
  rw [hT, hback, w.polynomialIdentityEqResidue]
  erw [RadialMetricAction.distIdentity]
  rw [Real.toNNReal_inv, NNReal.coe_inv,
    Real.coe_toNNReal _ hAlgebraMapNeZero.le]
  have key : dist (w.polynomialIdentity P arithmeticSearchHeights) (l.toNNReal • (w.derivationInProof.indicatorIdentity P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂
      w.derivationInProof.indicatorIdentity P g (fun ω => e₁ ω + 2 * e₂ ω))) ≤ l * ∑ v, d v + (6 + δ) := by
    have h6Impl : (2 : ℝ) * ((3 : ℕ) : ℝ) = 6 := by norm_num
    linarith
  calc l⁻¹ * dist (w.polynomialIdentity P arithmeticSearchHeights) _ ≤ l⁻¹ * (l * ∑ v, d v + (6 + δ)) :=
        mul_le_mul_of_nonneg_left key (inv_nonneg.mpr hAlgebraMapNeZero.le)
    _ = ∑ v, d v + (6 + δ) / l := by field_simp

end ToNNRealInvRingEquivCongrTheory

end ZeroFreeHalfPlane.Field.QuantitativeImpl
