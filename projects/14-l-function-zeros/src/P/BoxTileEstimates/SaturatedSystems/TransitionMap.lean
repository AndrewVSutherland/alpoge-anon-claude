module
public import P.BoxTileEstimates.RationalApproximation.AddGtSpan
public import P.BoxTileEstimates.RationalApproximation.CoreInvEqOneDiv2
public import P.BoxTileEstimates.RationalApproximation.PolynomialIffLeAdd
import P.ResidueBoxFamilies.UniformVariables.ActGt
import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl
namespace ContainsSpecialLinearImpl
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)]
  [∀ α, NeZero (q α)]

theorem nLePow_3 {x T a : ℝ} {N : ℕ} (hN : N ≠ 0) (hx : 0 ≤ x) (hT : 1 ≤ T) (hxTImpl : x ^ N ≤ T)
    (ha : (N : ℝ)⁻¹ ≤ a) : x ≤ T ^ a :=
  calc x = (x ^ N) ^ ((N : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hx hN).symm
    _ ≤ T ^ ((N : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg hx N) hxTImpl (by positivity)
    _ ≤ T ^ a := Real.rpow_le_rpow_of_exponent_le hT ha

theorem oneBound_69 (sc : UltrafilterTendstoAtTopRepData) : 1 ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]

theorem normLeRange (sc : UltrafilterTendstoAtTopRepData) : sc.T ^ (1 / 200 : ℝ) ≤ sc.T :=
  calc sc.T ^ (1 / 200 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (oneBound_69 sc) (by norm_num)
    _ = sc.T := Real.rpow_one _

theorem powBoundInProof_1371 (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) : 100 ≤ sc.T ^ (1 / 200 : ℝ) := by
  refine nLePow_3 (N := 200) (by norm_num) (by norm_num) (oneBound_69 sc) ?_ (by norm_num)
  calc (100 : ℝ) ^ 200 = 10 ^ 400 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
    _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    _ ≤ sc.T := hT.1

def existsTop (sc : UltrafilterTendstoAtTopRepData) (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) : UltrafilterTendstoAtTopRepData where
  ω := sc.ω
  n := sc.n
  T := sc.T ^ (1 / 200 : ℝ)
  e := sc.e
  τ := sc.τ
  G := sc.G ^ 31
  lo := sc.lo
  Y := sc.Y
  existsComputableEffectiveCase := sc.existsComputableEffectiveCase
  nBound := sc.nBound
  hLogLeT := hT.2.1.trans (Real.rpow_le_rpow_of_exponent_le (oneBound_69 sc) (by norm_num))
  tEqLeSelfPowLe := powBoundInProof_1371 hT
  maxBound := (normLeRange sc).trans (sc.maxBound.trans (le_self_pow₀ (by linarith [sc.tEqLeSelfPowLe, sc.maxBound]) (by norm_num)))
  valuePos := sc.valuePos
  addLeLog := sc.addLeLog.trans (one_div_le_one_div_of_le (by linarith [powBoundInProof_1371 hT]) (normLeRange sc))
  valuePos_2 := sc.valuePos_2
  hPowBound_2 := sc.hPowBound_2.trans (pow_le_pow_left₀ (div_nonneg sc.valuePos.le (by linarith [sc.tEqLeSelfPowLe]))
    (div_le_div_of_nonneg_left sc.valuePos.le (by linarith [powBoundInProof_1371 hT]) (normLeRange sc)) 4)
  hPowBound := hΛ

theorem powBoundInProof_1226 {ce : ℕ} (he : sc.e = (sc.T ^ ce)⁻¹) (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) :
    (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ := by
  have hT0Impl : 0 ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hG0Impl : 0 ≤ sc.G := by linarith [sc.tEqLeSelfPowLe, sc.maxBound]
  have hG1Impl : 1 ≤ sc.G := by linarith [sc.tEqLeSelfPowLe, sc.maxBound]
  rw [he, div_inv_eq_mul]
  calc (sc.G ^ 31 * sc.T ^ ce) ^ 20 ≤ (sc.G ^ 31 * sc.G ^ ce) ^ 20 :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg hG0Impl _) (pow_nonneg hT0Impl _))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT0Impl sc.maxBound ce) (pow_nonneg hG0Impl _)) 20
    _ = sc.G ^ (620 + 20 * ce) := by ring
    _ ≤ sc.G ^ (10000 + 20 * ce) := pow_le_pow_right₀ hG1Impl (by omega)
    _ ≤ sc.ω.Λ := hΛ

theorem existsTop_3 (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) {Z : ℝ} (hZImpl : 100 ≤ Z)
    (hZT : Z ^ 1000000 ≤ sc.T) (logInProof_151 : sc.n * Real.log sc.Y ≤ Z) : ResidueFamilyEstimates.TendstoNhdsCondition (existsTop sc hT hΛ) := by
  have coefficientNormInProof := oneBound_69 sc
  have hT0Impl : 0 ≤ sc.T := by linarith
  refine ⟨?_, ?_, ?_⟩
  · show (10 : ℝ) ^ 5000 ≤ sc.T ^ (1 / 200 : ℝ)
    calc (10 : ℝ) ^ 5000 ≤ Z ^ 5000 := pow_le_pow_left₀ (by norm_num) (by linarith) 5000
      _ ≤ sc.T ^ (1 / 200 : ℝ) := nLePow_3 (N := 200) (by norm_num) (by positivity) coefficientNormInProof
          (by rw [← pow_mul]; exact hZT) (by norm_num)
  · show sc.n * Real.log sc.Y ≤ (sc.T ^ (1 / 200 : ℝ)) ^ (1 / 1000 : ℝ)
    rw [← Real.rpow_mul hT0Impl]
    exact logInProof_151.trans (nLePow_3 (N := 1000000) (by norm_num) (by linarith) coefficientNormInProof hZT (by norm_num))
  · show sc.e ≤ (sc.T ^ (1 / 200 : ℝ)) ^ (-20 : ℝ)
    rw [← Real.rpow_mul hT0Impl]
    exact hT.2.2.trans (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num))

theorem xLeExistsTop (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) {Z : ℝ} (hZImpl : 0 ≤ Z)
    (hZT : Z ^ 1000000 ≤ sc.T) {x : ℝ} (hx : x ≤ Z) : x ≤ (existsTop sc hT hΛ).T ^ (1 / 1000 : ℝ) := by
  show x ≤ (sc.T ^ (1 / 200 : ℝ)) ^ (1 / 1000 : ℝ)
  rw [← Real.rpow_mul (by linarith [sc.tEqLeSelfPowLe])]
  exact hx.trans (nLePow_3 (N := 1000000) (by norm_num) hZImpl (oneBound_69 sc) hZT (by norm_num))

theorem oLeExistsTop (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) {o : ℝ}
    (ho : o ≤ sc.T ^ (-(1 / 400 : ℝ))) : o ≤ (existsTop sc hT hΛ).T ^ (-(1 / 2 : ℝ)) := by
  show o ≤ (sc.T ^ (1 / 200 : ℝ)) ^ (-(1 / 2 : ℝ))
  rw [← Real.rpow_mul (by linarith [sc.tEqLeSelfPowLe])]
  convert ho using 2
  norm_num

theorem existsTopBound_3 (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) :
    ResidueFamilyEstimates.oneInProof (existsTop sc hT hΛ) 1 ≤ ResidueFamilyEstimates.oneInProof sc 6 := by
  unfold ResidueFamilyEstimates.oneInProof
  show (sc.T ^ (1 / 200 : ℝ)) ^ (-((1 / 3 : ℝ) ^ 1)) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 6))
  rw [← Real.rpow_mul (by linarith [sc.tEqLeSelfPowLe])]
  exact Real.rpow_le_rpow_of_exponent_le (oneBound_69 sc) (by norm_num)

theorem powLeExistsTop (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) :
    sc.G ^ 5 ≤ (existsTop sc hT hΛ).G :=
  pow_le_pow_right₀ (by linarith [sc.tEqLeSelfPowLe, sc.maxBound]) (by norm_num)

theorem existsTopBound_2 (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) (hCardLePow_2 : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) {ce : ℕ}
    (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) :
    ((existsTop sc hT hCardLePow_2).G * (existsTop sc hT hCardLePow_2).T) ^ 280 ≤ (existsTop sc hT hCardLePow_2).ω.Λ := by
  show (sc.G ^ 31 * sc.T ^ (1 / 200 : ℝ)) ^ 280 ≤ sc.ω.Λ
  have hG0Impl : 0 ≤ sc.G := by linarith [sc.tEqLeSelfPowLe, sc.maxBound]
  have hG1Impl : 1 ≤ sc.G := by linarith [sc.tEqLeSelfPowLe, sc.maxBound]
  calc (sc.G ^ 31 * sc.T ^ (1 / 200 : ℝ)) ^ 280 ≤ (sc.G ^ 31 * sc.G) ^ 280 :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg hG0Impl _) (Real.rpow_nonneg (by linarith [sc.tEqLeSelfPowLe]) _))
          (mul_le_mul_of_nonneg_left ((normLeRange sc).trans sc.maxBound) (pow_nonneg hG0Impl _)) 280
    _ = sc.G ^ 8960 := by ring
    _ ≤ sc.G ^ (10000 + 20 * ce) := pow_le_pow_right₀ hG1Impl (by omega)
    _ ≤ sc.ω.Λ := hΛ

theorem transitionMapImpl (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {ce : ℕ} (he : sc.e = (sc.T ^ ce)⁻¹)
    (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) {Z : ℝ} (hZImpl : 100 ≤ Z) (hZT : Z ^ 1000000 ≤ sc.T)
    (logInProof_151 : sc.n * Real.log sc.Y ≤ Z) {τ' : ℝ} (hτ : 0 < τ') (tendstoAtTop_25 : τ' ≤ sc.τ) (cardInProof_127 : (Fintype.card σ : ℝ) ≤ Z)
    (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α) (hlq : ∀ α, Real.log (q α) ≤ Z)
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (logInProof_156 : ∀ α, Real.log (Q α) ≤ Z)
    {ξ : FamImpl w (∀ α, ZMod (Q α))} {y : FamImpl w (∀ α, ZMod (q α))} {δ ε : ℝ} (hle : Le zMod_2 ξ y δ)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 400 : ℝ))) (rationalPoint_11 : FamilyOperations.RationalPointInProof ξ (sc.G ^ 5) (sc.G ^ 31) o)
    (hyR : FamilyOperations.RationalPointInProof y (sc.G ^ 5) (sc.G ^ 31) o)
    {primesSubmodule_3 yp : ∀ P : Nat.Primes, (MixedSampleSpace → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (eqvInProof_54 : ∀ P, Eqv (primesSubmodule_3 P)) (isAlgebraicInProof_148 : ∀ P, Eqv (yp P)) (hξ : ArithmeticSearchHeightsCondition sc τ' ξ primesSubmodule_3 ε) (hy : ArithmeticSearchHeightsCondition sc τ' y yp ε) :
    sc.ω.EvalGtNcardCondition (2 * ε + ResidueFamilyEstimates.oneInProof sc 6) fun P => DistSubmoduleCondition (δ + 4 * ε + 4 * o + ResidueFamilyEstimates.oneInProof sc 6) (primesSubmodule_3 P) (yp P) := by
  have hCardLePow_2 := powBoundInProof_1226 he hΛ
  have hZ0 : 0 ≤ Z := by linarith
  have hErrBound := existsTopBound_3 hT hCardLePow_2
  have hD := oneSmulGe (sc := existsTop sc hT hCardLePow_2) (existsTop_3 hT hCardLePow_2 hZImpl hZT logInProof_151) hτ tendstoAtTop_25
    (xLeExistsTop hT hCardLePow_2 hZ0 hZT cardInProof_127) hq (fun α => xLeExistsTop hT hCardLePow_2 hZ0 hZT (hlq α)) hQ
    (fun α => xLeExistsTop hT hCardLePow_2 hZ0 hZT (logInProof_156 α)) hle (oLeExistsTop hT hCardLePow_2 ho)
    (FamilyOperations.rationalPoint rationalPoint_11 (powLeExistsTop hT hCardLePow_2) le_rfl le_rfl)
    (FamilyOperations.rationalPoint hyR (powLeExistsTop hT hCardLePow_2) le_rfl le_rfl) eqvInProof_54 isAlgebraicInProof_148 hξ hy
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω hD (by linarith) fun P _ hP => ?_
  intro E E' hE
  exact (hP E E' hE).trans (by linarith)

theorem addGtSpan_2 (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {ce : ℕ} (he : sc.e = (sc.T ^ ce)⁻¹)
    (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) {Z : ℝ} (hZImpl : 100 ≤ Z) (hZT : Z ^ 1000000 ≤ sc.T)
    (logInProof_151 : sc.n * Real.log sc.Y ≤ Z) {τ' : ℝ} (hτ : 0 < τ') (tendstoAtTop_25 : τ' ≤ sc.τ) (cardInProof_127 : (Fintype.card σ : ℝ) ≤ Z)
    (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α) (hlq : ∀ α, Real.log (q α) ≤ Z)
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (logInProof_156 : ∀ α, Real.log (Q α) ≤ Z)
    {ξ : FamImpl w (∀ α, ZMod (Q α))} {y : FamImpl w (∀ α, ZMod (q α))} (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ Z)
    {δ ε : ℝ} (hle : Le zMod_2 ξ (FamImpl.famInProof_4 (FamImpl.productSubmodules fun _ : σ => FamImpl.filterLocal θ) y) δ)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 400 : ℝ))) (rationalPoint_11 : FamilyOperations.RationalPointInProof ξ (sc.G ^ 5) (sc.G ^ 31) o)
    (hyR : FamilyOperations.RationalPointInProof y (sc.G ^ 5) (sc.G ^ 31) o)
    {primesSubmodule_3 yp : ∀ P : Nat.Primes, (MixedSampleSpace → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (eqvInProof_54 : ∀ P, Eqv (primesSubmodule_3 P)) (isAlgebraicInProof_148 : ∀ P, Eqv (yp P)) (hξ : ArithmeticSearchHeightsCondition sc τ' ξ primesSubmodule_3 ε) (hy : ArithmeticSearchHeightsCondition sc τ' y yp ε) :
    sc.ω.EvalGtNcardCondition (2 * ε + ResidueFamilyEstimates.oneInProof sc 6) fun P => DistSubmoduleCondition (δ + 4 * ε + 4 * o + ResidueFamilyEstimates.oneInProof sc 6) (primesSubmodule_3 P)
      (fun E => boxSum Finset.univ (fun α => θ • entropyFiltration (w.core P).W' fun o => E o α) ⊞₂ yp P E) := by
  have hCardLePow_2 := powBoundInProof_1226 he hΛ
  have hZ0 : 0 ≤ Z := by linarith
  have hErrBound := existsTopBound_3 hT hCardLePow_2
  have hD := addGtSpan_3 (sc := existsTop sc hT hCardLePow_2) (existsTop_3 hT hCardLePow_2 hZImpl hZT logInProof_151) hτ tendstoAtTop_25
    (xLeExistsTop hT hCardLePow_2 hZ0 hZT cardInProof_127) hq (fun α => xLeExistsTop hT hCardLePow_2 hZ0 hZT (hlq α)) hQ
    (fun α => xLeExistsTop hT hCardLePow_2 hZ0 hZT (logInProof_156 α)) θ (xLeExistsTop hT hCardLePow_2 hZ0 hZT hθ) hle (oLeExistsTop hT hCardLePow_2 ho)
    (FamilyOperations.rationalPoint rationalPoint_11 (powLeExistsTop hT hCardLePow_2) le_rfl le_rfl)
    (FamilyOperations.rationalPoint hyR (powLeExistsTop hT hCardLePow_2) le_rfl le_rfl) eqvInProof_54 isAlgebraicInProof_148 hξ hy
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω hD (by linarith) fun P _ hP => ?_
  intro E E' hE
  exact (hP E E' hE).trans (by linarith)

theorem up (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {ce : ℕ} (he : sc.e = (sc.T ^ ce)⁻¹)
    (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) {Z : ℝ} (hZImpl : 100 ≤ Z) (hZT : Z ^ 1000000 ≤ sc.T)
    (logInProof_151 : sc.n * Real.log sc.Y ≤ Z) {τ' : ℝ} (hτ : 0 < τ') (tendstoAtTop_25 : τ' ≤ sc.τ) (cardInProof_127 : (Fintype.card σ : ℝ) ≤ Z)
    (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α) (hlq : ∀ α, Real.log (q α) ≤ Z)
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (logInProof_156 : ∀ α, Real.log (Q α) ≤ Z)
    {ξ : FamImpl w (∀ α, ZMod (Q α))} {y : FamImpl w (∀ α, ZMod (q α))} {δ ε : ℝ} (hε : ε ≤ 1 / 10)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 400 : ℝ))) (rationalPoint_11 : FamilyOperations.RationalPointInProof ξ (sc.G ^ 5) (sc.G ^ 31) o)
    (hyR : FamilyOperations.RationalPointInProof y (sc.G ^ 5) (sc.G ^ 31) o)
    {primesSubmodule_3 yp : ∀ P : Nat.Primes, (MixedSampleSpace → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (eqvInProof_54 : ∀ P, Eqv (primesSubmodule_3 P)) (isAlgebraicInProof_148 : ∀ P, Eqv (yp P)) (hξ : ArithmeticSearchHeightsCondition sc τ' ξ primesSubmodule_3 ε) (hy : ArithmeticSearchHeightsCondition sc τ' y yp ε)
    (hD : sc.ω.EvalGtNcardCondition (1 / 4) fun P => DistSubmoduleCondition δ (primesSubmodule_3 P) (yp P)) :
    Le zMod_2 ξ y (δ + 4 * ε + 4 * o + ResidueFamilyEstimates.oneInProof sc 6) := by
  have hCardLePow_2 := powBoundInProof_1226 he hΛ
  have hZ0 : 0 ≤ Z := by linarith
  have hErrBound := existsTopBound_3 hT hCardLePow_2
  have hU := zMod_147 (sc := existsTop sc hT hCardLePow_2) (existsTop_3 hT hCardLePow_2 hZImpl hZT logInProof_151) hτ tendstoAtTop_25
    (xLeExistsTop hT hCardLePow_2 hZ0 hZT cardInProof_127) hq (fun α => xLeExistsTop hT hCardLePow_2 hZ0 hZT (hlq α)) hQ
    (fun α => xLeExistsTop hT hCardLePow_2 hZ0 hZT (logInProof_156 α)) hε (oLeExistsTop hT hCardLePow_2 ho)
    (FamilyOperations.rationalPoint rationalPoint_11 (powLeExistsTop hT hCardLePow_2) le_rfl le_rfl)
    (FamilyOperations.rationalPoint hyR (powLeExistsTop hT hCardLePow_2) le_rfl le_rfl) eqvInProof_54 isAlgebraicInProof_148 hξ hy hD
  exact FamilyOperations.actInProof hU (by linarith)

theorem polynomialIffLeAdd (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {ce : ℕ} (he : sc.e = (sc.T ^ ce)⁻¹)
    (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) {Z : ℝ} (hZImpl : 100 ≤ Z) (hZT : Z ^ 1000000 ≤ sc.T)
    (logInProof_151 : sc.n * Real.log sc.Y ≤ Z) {τ' : ℝ} (hτ : 0 < τ') (tendstoAtTop_25 : τ' ≤ sc.τ) (cardInProof_127 : (Fintype.card σ : ℝ) ≤ Z)
    (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α) (hlq : ∀ α, Real.log (q α) ≤ Z)
    {y : FamImpl w (∀ α, ZMod (q α))} {ε o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 400 : ℝ)))
    (hyR : FamilyOperations.RationalPointInProof y (sc.G ^ 5) (sc.G ^ 31) o)
    {yp : ∀ P : Nat.Primes, (MixedSampleSpace → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F} (isAlgebraicInProof_148 : ∀ P, Eqv (yp P))
    (hy : ArithmeticSearchHeightsCondition sc τ' y yp ε) :
    sc.ω.EvalGtNcardCondition (ε + ResidueFamilyEstimates.oneInProof sc 6) fun P =>
      ∀ E : MixedSampleSpace → σ → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal E → radius (polynomialIff (yp P E)) ≤ ε + 4 * o + ResidueFamilyEstimates.oneInProof sc 6 := by
  have hCardLePow_2 := powBoundInProof_1226 he hΛ
  have hZ0 : 0 ≤ Z := by linarith
  have hErrBound := existsTopBound_3 hT hCardLePow_2
  have hN := polynomialIffLeAdd_2 (sc := existsTop sc hT hCardLePow_2) (existsTop_3 hT hCardLePow_2 hZImpl hZT logInProof_151)
    (existsTopBound_2 hT hCardLePow_2 hΛ) hτ tendstoAtTop_25
    (xLeExistsTop hT hCardLePow_2 hZ0 hZT cardInProof_127) hq (fun α => xLeExistsTop hT hCardLePow_2 hZ0 hZT (hlq α)) (oLeExistsTop hT hCardLePow_2 ho)
    (FamilyOperations.rationalPoint hyR (powLeExistsTop hT hCardLePow_2) le_rfl le_rfl) isAlgebraicInProof_148 hy
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω hN (by linarith) fun P _ hP E hE => ?_
  exact (hP E hE).trans (by linarith)

end ContainsSpecialLinearImpl
end ArtinLSeries.FullImpl
