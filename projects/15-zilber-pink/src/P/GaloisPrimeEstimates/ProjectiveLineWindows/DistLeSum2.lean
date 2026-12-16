module
public import P.GaloisPrimeEstimates.BumpProfiles.NeZeroAlgebraMapCondition
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.TowerConstants
public import P.ResidueConePoints.DigitShiftInvariance.Matrix
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

namespace ToNNRealInvRingEquivCongrTheory

theorem addBound_172 {S p a b q₁ qYImpl : ℝ} (hS : 100 ≤ S) (hp : 0 ≤ p) (hValuePos_41 : 0 < qYImpl)
    (ha : a ≤ p / q₁) (hb : b ≤ p / qYImpl) (hq₁ : 100 * p * S ^ 60 ≤ q₁) (hPowBound_79 : 4 * p * S ^ 20 ≤ qYImpl)
    (hqqImpl : qYImpl * S ^ 40 ≤ q₁) : a + b + 12 * qYImpl / q₁ ≤ rankLeMinpoly S := by
  have hS1 : 1 ≤ S := by linarith
  set T : ℝ := S ^ 20 with hT
  have hByIdentity_260 : 48 ≤ T := by
    have : S ≤ S ^ 20 := le_self_pow₀ hS1 (by norm_num)
    linarith
  have hT0Impl : 0 < T := by linarith
  have hOrderBound : S ^ 40 = T * T := by rw [hT]; ring
  have relIndexInProof_2 : S ^ 60 = T * T * T := by rw [hT]; ring
  have hCastPosIdentity_4 : 0 < q₁ := by
    have : 0 < qYImpl * S ^ 40 := by rw [hOrderBound]; positivity
    linarith
  have e1 : p / q₁ ≤ 1 / (4 * T) := by
    rw [div_le_div_iff₀ hCastPosIdentity_4 (by positivity)]
    rw [relIndexInProof_2] at hq₁
    nlinarith [mul_nonneg hp hT0Impl.le, mul_nonneg (mul_nonneg hp hT0Impl.le) hT0Impl.le]
  have e2 : p / qYImpl ≤ 1 / (4 * T) := by
    rw [div_le_div_iff₀ hValuePos_41 (by positivity)]
    linarith
  have e3Impl : 12 * qYImpl / q₁ ≤ 1 / (4 * T) := by
    rw [div_le_div_iff₀ hCastPosIdentity_4 (by positivity)]
    rw [hOrderBound] at hqqImpl
    nlinarith [mul_nonneg hValuePos_41.le hT0Impl.le]
  have hUnfoldIdentity : rankLeMinpoly S = 1 / T := by
    unfold rankLeMinpoly
    rw [inv_pow, hT, one_div]
  rw [hUnfoldIdentity]
  have e4 : 1 / (4 * T) = 1 / 4 * (1 / T) := (one_div_mul_one_div 4 T).symm
  have e5 : 0 < 1 / T := by positivity
  linarith

theorem sqrtLePow {S L : ℝ} (hL : 2 ≤ L) (hS : 1 ≤ S) (hLogBound_40 : Real.log S ≤ L) :
    0 ≤ 20 * √L * √(1 + Real.log (√L * S)) + 2 ∧ 20 * √L * √(1 + Real.log (√L * S)) + 2 ≤ 41 * L := by
  have hL0Impl : 0 < L := by linarith
  have hsL : 0 < √L := Real.sqrt_pos.mpr hL0Impl
  have hOneLeSqrtIdentity_2 : 1 ≤ √L := Real.one_le_sqrt.mpr (by linarith)
  have hSqrtLeIffIdentity_2 : √L ≤ L := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have logInProof_152 : Real.log (√L * S) = Real.log √L + Real.log S := Real.log_mul hsL.ne' (by linarith)
  have hLogEqLogLeSubOneOfPos_6 : Real.log √L ≤ L := (Real.log_le_sub_one_of_pos hsL).trans (by linarith)
  have h0 : 0 ≤ Real.log (√L * S) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hOneLeSqrtIdentity_2 hS)
  have hinImpl : 1 + Real.log (√L * S) ≤ 3 * L := by linarith
  have key : √L * √(1 + Real.log (√L * S)) ≤ 2 * L := by
    rw [← Real.sqrt_mul hL0Impl.le]
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  refine ⟨by positivity, ?_⟩
  have e : 20 * √L * √(1 + Real.log (√L * S)) = 20 * (√L * √(1 + Real.log (√L * S))) := by ring
  rw [e]
  linarith

theorem topBound_4 {L l R : ℝ} {c₀ : ℕ} (hL : 2 ≤ L) (hl : 2 ≤ l) (hLogLeL_2 : Real.log l ≤ L)
    (hR0Impl : 0 ≤ R) (hR : R ≤ 41 * L) :
    (l⁻¹.toNNReal : ℝ) * (∑ _v : Fin 3, l * (l * L ^ c₀) +
      4000 * (((3 : ℕ) : ℝ) * (l * R + 3)) ^ 2 * Real.log (2 * ((6 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3)))) ≤
      l * L ^ (c₀ + 40) := by
  have hAlgebraMapNeZero : 0 < l := by linarith
  have hL0Impl : 0 < L := by linarith
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hAlgebraMapNeZero.le), inv_mul_le_iff₀ hAlgebraMapNeZero]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  set T : ℝ := l * R + 3 with hT
  have coefficientNormMvPolynomial : 3 ≤ T := by have : 0 ≤ l * R := mul_nonneg hAlgebraMapNeZero.le hR0Impl; linarith
  have hTleImpl : T ≤ 42 * (l * L) := by
    have h1 : l * R ≤ l * (41 * L) := mul_le_mul_of_nonneg_left hR hAlgebraMapNeZero.le
    have h2 : 4 ≤ l * L := by nlinarith
    linarith
  have frameInProof_16 : (1512 : ℝ) ≤ L ^ 11 := by
    have : (2 : ℝ) ^ 11 ≤ L ^ 11 := pow_le_pow_left₀ (by norm_num) hL 11
    norm_num at this ⊢; linarith
  have hLogIdentity_11 : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL0Impl).trans (by linarith)
  have hargImpl : 2 * 6 * (3 * T) ≤ L ^ 11 * l * L := by
    have h1 : 2 * 6 * (3 * T) ≤ 1512 * (l * L) := by linarith
    have h2 : 1512 * (l * L) ≤ L ^ 11 * (l * L) := mul_le_mul_of_nonneg_right frameInProof_16 (by positivity)
    linarith
  have differentiableOnEqExp : Real.log (2 * 6 * (3 * T)) ≤ 13 * L := by
    have h1 := Real.log_le_log (by positivity) hargImpl
    rw [Real.log_mul (by positivity) hL0Impl.ne', Real.log_mul (by positivity) hAlgebraMapNeZero.ne', Real.log_pow] at h1
    push_cast at h1
    linarith
  have hLogNonneg : 0 ≤ Real.log (2 * 6 * (3 * T)) := Real.log_nonneg (by linarith)
  have hsq : (3 * T) ^ 2 ≤ (126 * (l * L)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hX : 4000 * (3 * T) ^ 2 * Real.log (2 * 6 * (3 * T)) ≤ 4000 * (126 * (l * L)) ^ 2 * (13 * L) := by
    have := mul_le_mul hsq differentiableOnEqExp hLogNonneg (by positivity)
    nlinarith
  set M : ℝ := L ^ c₀ with hM
  have hM1 : 1 ≤ M := one_le_pow₀ (by linarith)
  have hK : (2 : ℝ) ^ 37 ≤ L ^ 37 := pow_le_pow_left₀ (by norm_num) hL 37
  have hC : 8 ≤ L ^ 3 := by
    have : (2 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
    norm_num at this; linarith
  have hsplit : L ^ (c₀ + 40) = M * L ^ 37 * L ^ 3 := by rw [hM, ← pow_add, ← pow_add]
  have hL3 : L * L * L = L ^ 3 := by ring
  have key : 3 * M + 825552000 * L ^ 3 ≤ M * L ^ 37 * L ^ 3 := by
    have h1 : M * L ^ 3 * 2 ^ 37 ≤ M * L ^ 3 * L ^ 37 :=
      mul_le_mul_of_nonneg_left hK (by positivity)
    have h2 : M ≤ M * L ^ 3 := by nlinarith
    have h3 : L ^ 3 ≤ M * L ^ 3 := by nlinarith
    nlinarith
  have hl2Impl : 0 ≤ l * l := by positivity
  calc (3 : ℝ) * (l * (l * M)) + 4000 * (3 * T) ^ 2 * Real.log (2 * 6 * (3 * T))
      ≤ 3 * (l * (l * M)) + 4000 * (126 * (l * L)) ^ 2 * (13 * L) := by linarith
    _ = (l * l) * (3 * M + 825552000 * L ^ 3) := by rw [← hL3]; ring
    _ ≤ (l * l) * (M * L ^ 37 * L ^ 3) := mul_le_mul_of_nonneg_left key hl2Impl
    _ = l * (l * L ^ (c₀ + 40)) := by rw [hsplit]; ring

theorem toNNRealLePow_4 {S L l R : ℝ} (hS : 100 ≤ S) (hBallMembership : L ≤ S) (hl : 1 ≤ l) (hR : R ≤ 41 * L) :
    (l⁻¹.toNNReal : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3) + 2 * ((3 : ℕ) : ℝ)) ≤ S ^ 7 := by
  have hAlgebraMapNeZero : 0 < l := by linarith
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hAlgebraMapNeZero.le), inv_mul_le_iff₀ hAlgebraMapNeZero]
  push_cast
  have hPowBound_77 : 138 ≤ S ^ 6 := by
    have : (100 : ℝ) ^ 6 ≤ S ^ 6 := pow_le_pow_left₀ (by norm_num) hS 6
    norm_num at this; linarith
  have hsnInProof : 138 * S ≤ S ^ 7 := by
    have : S ^ 7 = S ^ 6 * S := by ring
    rw [this]; nlinarith
  have h1 : l * R ≤ l * (41 * S) := mul_le_mul_of_nonneg_left (by linarith) hAlgebraMapNeZero.le
  have h2 : l * (138 * S) ≤ l * S ^ 7 := mul_le_mul_of_nonneg_left hsnInProof hAlgebraMapNeZero.le
  nlinarith

open Classical in
theorem distLeSum_2 (w : PairMemDomUpperData) {P : Nat.Primes} (naturalInProof_35 : 7 ≤ (P : ℕ)) {l : ℝ} (hl2Impl : 2 ≤ l)
    {U : ℝ → ℝ≥0} (measurableSetInProof_34 : Measurable U) (extInProof : ∀ μ, U μ ≤ 1) {f g : ℝ → ℝ≥0} (hfm : Measurable f)
    (hgm : Measurable g) (hf3Impl : ∀ μ, (f μ : ℝ) ≤ 3) (hg3 : ∀ μ, (g μ : ℝ) ≤ 3)
    (hPolynomialMembership : ∀ e₁ e₂ : MixedSampleSpace → ZMod (P : ℕ), IsUniformLocal (pairVariables e₁ e₂) →
      hZImpl (P : ℕ) (fun i => ((toNNRealSubmodule i : ℕ) : ℤ))
               (fun v => l.toNNReal • w.indicatorIdentity P U fun ω => e₁ ω + ((toNNRealSubmodule v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
        l.toNNReal • (w.indicatorIdentity P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.indicatorIdentity P g (fun ω => e₁ ω + 2 * e₂ ω)))
    {E₆ E' : MixedSampleSpace → ZMod ((P : ℕ) ^ 1)} (hE : IsUniformLocal (pairVariables E₆ E')) {y : Fin 3 → w.A.M.F} {d : Fin 3 → ℝ}
    (hy : ∀ v, dist (w.A.reduceFiltration P (y v)) (w.lNeCard P 1 (fun (_ : Unit) => digitsInProof U)
      (fun (_ : Unit) ω => E₆ ω - ((6 - toNNRealSubmodule v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω)) ≤ d v)
    {arithmeticSearchHeights : w.A.M.F} {δ : ℝ}
    (hF : ∀ nd : Fin 3 → OnePoint (AlgebraicClosureZMod P), Function.Injective nd →
      (∀ v, mvPolynomialInProof_32 (PrimesRightInvTheory.matrixInProof_196 (toNNRealSubmodule v)) (BinaryForms.homogeneousCoords (nd v)) = 0) → ∀ s : OnePoint (AlgebraicClosureZMod P), s ∉ Set.range nd →
      (BinaryForms.homogeneousCoords s).1 * ((((6, 1) : ℤ × ℤ).2 : ℤ) : AlgebraicClosureZMod P) = (BinaryForms.homogeneousCoords s).2 * ((((6, 1) : ℤ × ℤ).1 : ℤ) : AlgebraicClosureZMod P) →
      ∀ z : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F,
        dist (w.A.reduceFiltration P arithmeticSearchHeights) (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s) ≤
          ∑ v, dist (w.A.reduceFiltration P (l.toNNReal • y v)) (z (nd v)) + 2 * ((3 : ℕ) : ℝ) + δ + |∑ v, (z (nd v)).firstMoment|) :
    dist (w.A.reduceFiltration P (l⁻¹.toNNReal • arithmeticSearchHeights))
        (w.lNeCard P 1 (Sum.elim (fun (_ : Unit) => digitsInProof f) (fun (_ : Unit) => digitsInProof g))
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
  have algebraMapInProof_147 : ∀ v : Fin 3, w.lNeCard P 1 (fun (_ : Unit) => digitsInProof U)
      (fun (_ : Unit) ω => E₆ ω - ((6 - toNNRealSubmodule v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω) =
        w.indicatorIdentity P U (fun ω => e₁ ω + ((toNNRealSubmodule v : ℕ) : ZMod (P : ℕ)) * e₂ ω) := by
    intro v
    rw [PairMemDomUpperData.coneIdentity_9, PairMemDomUpperData.coneEqIndicatorIdentity w naturalInProof_35 measurableSetInProof_34 ⟨1, extInProof⟩ (hMulEqBy_34 _)]
    congr 1
    funext ω
    simp only [Function.comp_apply]
    exact hLogBound_36 _ (hn3 v) ω
  have hToNNReal_5 : ∀ μ, f μ ≤ 3 := fun μ => by exact_mod_cast hf3Impl μ
  have hLeOfDvdIdentity : ∀ μ, g μ ≤ 3 := fun μ => by exact_mod_cast hg3 μ
  have hT : w.lNeCard P 1 (Sum.elim (fun (_ : Unit) => digitsInProof f) (fun (_ : Unit) => digitsInProof g))
        (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω)) =
      w.indicatorIdentity P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.indicatorIdentity P g (fun ω => e₁ ω + 2 * e₂ ω) := by
    rw [PairMemDomUpperData.coneIdentity_10]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [PairMemDomUpperData.coneEqIndicatorIdentity w naturalInProof_35 hfm ⟨3, hToNNReal_5⟩ (IsUniformLocal.computableGt hE),
      PairMemDomUpperData.coneEqIndicatorIdentity w naturalInProof_35 hgm ⟨3, hLeOfDvdIdentity⟩ (hMulEqBy_34 4)]
    have hc6Impl : (digitAt (P : ℕ) 0 ∘ E₆) = fun ω => e₁ ω + 6 * e₂ ω := funext hPowMembership
    have hc2Impl : (digitAt (P : ℕ) 0 ∘ fun ω => E₆ ω - 4 * E' ω) = fun ω => e₁ ω + 2 * e₂ ω := funext htwo
    rw [hc6Impl, hc2Impl]
  set nd : Fin 3 → OnePoint (AlgebraicClosureZMod P) := fun v => ((((toNNRealSubmodule v : ℕ) : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) with hnd
  set lab : Fin 3 → (w.A.res P).M.F :=
    fun v => l.toNNReal • w.indicatorIdentity P U fun ω => e₁ ω + ((toNNRealSubmodule v : ℕ) : ZMod (P : ℕ)) * e₂ ω with hlab
  have hinj : Function.Injective nd := OnePoint.coe_injective.comp (injectiveGtAlgebraicClosure naturalInProof_35)
  set z : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F := fun x => lab (Function.invFun nd x) with ratFunc_83
  have hzvImpl : ∀ v, z (nd v) = lab v := by
    intro v
    show lab (Function.invFun nd (nd v)) = lab v
    rw [Function.leftInverse_invFun hinj v]
  have mulLeAdd : ∀ v, mvPolynomialInProof_32 (PrimesRightInvTheory.matrixInProof_196 (toNNRealSubmodule v)) (BinaryForms.homogeneousCoords (nd v)) = 0 := by
    intro v
    simp [mvPolynomialInProof_32, PrimesRightInvTheory.matrixInProof_196, BinaryForms.homogeneousCoords, hnd]
  have hOnePointEqBy_2 : (((6 : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) ∉ Set.range nd := by
    rintro ⟨v, hvImpl⟩
    have h1 : (((toNNRealSubmodule v : ℕ) : ℤ) : AlgebraicClosureZMod P) = ((6 : ℤ) : AlgebraicClosureZMod P) := OnePoint.coe_injective hvImpl
    have h3 : (((6 - ((toNNRealSubmodule v : ℕ) : ℤ)) : ℤ) : AlgebraicClosureZMod P) = 0 := by
      rw [Int.cast_sub, ← h1, sub_self]
    rw [CharP.intCast_eq_zero_iff (AlgebraicClosureZMod P) (P : ℕ)] at h3
    have hOneIdentity_14 : toNNRealSubmodule v ≤ 3 := by fin_cases v <;> simp [toNNRealSubmodule]
    have hpos : (0 : ℤ) < 6 - ((toNNRealSubmodule v : ℕ) : ℤ) := by omega
    have hle := Int.le_of_dvd hpos h3
    have hP : (7 : ℤ) ≤ ((P : ℕ) : ℤ) := by exact_mod_cast naturalInProof_35
    omega
  have hptImpl : (BinaryForms.homogeneousCoords (((6 : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))).1 * ((((6, 1) : ℤ × ℤ).2 : ℤ) : AlgebraicClosureZMod P) =
      (BinaryForms.homogeneousCoords (((6 : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))).2 * ((((6, 1) : ℤ × ℤ).1 : ℤ) : AlgebraicClosureZMod P) := by
    simp [BinaryForms.homogeneousCoords]
  have modelInProof_49 := hF nd hinj mulLeAdd _ hOnePointEqBy_2 hptImpl z
  have hinf : frobeniusLimit (P : ℕ) (Finset.univ.image nd) z (((6 : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) =
      l.toNNReal • (w.indicatorIdentity P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.indicatorIdentity P g (fun ω => e₁ ω + 2 * e₂ ω)) := by
    rw [hnd, PrimesRightInvTheory.univIdentity_10 P lab z hzvImpl]
    exact hPolynomialMembership e₁ e₂ pairInProof_27
  rw [hinf] at modelInProof_49
  have hsum : ∑ v, dist (w.A.reduceFiltration P (l.toNNReal • y v)) (z (nd v)) ≤ l * ∑ v, d v := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [hzvImpl]
    simp only [hlab]
    rw [← algebraMapInProof_147 v, ArithmeticGaussianGeometry.resIdentity, RadialMetricAction.distIdentity, Real.coe_toNNReal _ hAlgebraMapNeZero.le]
    exact mul_le_mul_of_nonneg_left (hy v) hAlgebraMapNeZero.le
  have spanUniv_33 : ∑ v, (z (nd v)).firstMoment = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [hzvImpl]
    simp only [hlab]
    rw [← algebraMapInProof_147 v, L2Filtration.mulIdentity_2,
      w.valueEqZero_71 P naturalInProof_35 (fun _ => measurableCondition measurableSetInProof_34 ⟨1, extInProof⟩) (PrimesRightInvTheory.singleSumEqSingleGt (hMulEqBy_34 _)), mul_zero]
  rw [spanUniv_33, abs_zero, add_zero] at modelInProof_49
  have hinv : l⁻¹.toNNReal * l.toNNReal = 1 := by
    rw [← Real.toNNReal_mul (inv_nonneg.mpr hAlgebraMapNeZero.le), inv_mul_cancel₀ hAlgebraMapNeZero.ne', Real.toNNReal_one]
  have hback : w.indicatorIdentity P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.indicatorIdentity P g (fun ω => e₁ ω + 2 * e₂ ω) =
      l⁻¹.toNNReal • (l.toNNReal • (w.indicatorIdentity P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂
        w.indicatorIdentity P g (fun ω => e₁ ω + 2 * e₂ ω))) := by
    rw [smul_smul, hinv, one_smul]
  rw [hT, hback, ArithmeticGaussianGeometry.resIdentity, RadialMetricAction.distIdentity, Real.toNNReal_inv, NNReal.coe_inv,
    Real.coe_toNNReal _ hAlgebraMapNeZero.le]
  have key : dist (w.A.reduceFiltration P arithmeticSearchHeights) (l.toNNReal • (w.indicatorIdentity P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂
      w.indicatorIdentity P g (fun ω => e₁ ω + 2 * e₂ ω))) ≤ l * ∑ v, d v + (6 + δ) := by
    have h6Impl : (2 : ℝ) * ((3 : ℕ) : ℝ) = 6 := by norm_num
    linarith
  calc l⁻¹ * dist (w.A.reduceFiltration P arithmeticSearchHeights) _ ≤ l⁻¹ * (l * ∑ v, d v + (6 + δ)) :=
        mul_le_mul_of_nonneg_left key (inv_nonneg.mpr hAlgebraMapNeZero.le)
    _ = ∑ v, d v + (6 + δ) / l := by field_simp

end ToNNRealInvRingEquivCongrTheory

end ZeroFreeHalfPlane
