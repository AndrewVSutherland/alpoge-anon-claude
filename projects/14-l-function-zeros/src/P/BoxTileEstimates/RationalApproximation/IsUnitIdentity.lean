module
public import P.BoxTileEstimates.RationalApproximation.FilterIndicator
public import P.BoxTileEstimates.RationalApproximation.ZModLeAdd
public import P.RationalPointApproximation.BoxShearEstimates.SubmoduleBound
public import P.GaloisPrimeEstimates.ScaleParameters.ResDistSmul
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.GaloisPrimeEstimates.ScaleParameters.LtOfLtOfLePowPosLe
public import P.GaloisPrimeEstimates.ScaleParameters.SpanUniv
public import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.SetoidSizeCarrier
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FullImpl

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]

private theorem powBoundInProof_15 (sc : UltrafilterTendstoAtTopRepData) (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) : sc.G ^ 20 * sc.T ^ 400 ≤ sc.ω.Λ := by
  have hT0Impl : 0 < sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hG0Impl : 0 < sc.G := lt_of_lt_of_le hT0Impl sc.maxBound
  have he : sc.e ≤ (sc.T ^ 20)⁻¹ := by
    have := hT.2.2
    rwa [Real.rpow_neg hT0Impl.le, show ((20 : ℝ)) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  have h1 : sc.G * sc.T ^ 20 ≤ sc.G / sc.e := by
    rw [le_div_iff₀ sc.valuePos]
    have : sc.e * sc.T ^ 20 ≤ 1 := by
      rw [← le_div_iff₀ (by positivity), one_div]; exact he
    nlinarith
  have h2 := pow_le_pow_left₀ (by positivity) h1 20
  calc sc.G ^ 20 * sc.T ^ 400 = (sc.G * sc.T ^ 20) ^ 20 := by ring
    _ ≤ (sc.G / sc.e) ^ 20 := h2
    _ ≤ sc.ω.Λ := sc.hPowBound


private theorem expLePow {S B B' T Λ : ℝ} (hS : 1 ≤ S) (hT : 100 ≤ T) (htargetInProof : B + B' ≤ 10 ^ 6 * S ^ 2) (hΛ : 10 ^ 8 * S ^ 3 * T ^ 8 ≤ Λ) :
    (B + B' + 2000 * S * (2 * S / (1 / T ^ 2))) / (1 / (8 * S * T ^ 4) * Λ) ≤ 1 / T ^ 2 := by
  have hT0Impl : 0 < T := by linarith
  have hS0 : 0 < S := by linarith
  have hValueNonneg_23 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have e1 : 2000 * S * (2 * S / (1 / T ^ 2)) = 4000 * S ^ 2 * T ^ 2 := by field_simp; ring
  have e2 : 1 / (8 * S * T ^ 4) * Λ = Λ / (8 * S * T ^ 4) := by ring
  rw [e1, e2, div_div_eq_mul_div, div_le_div_iff₀ hValueNonneg_23 (by positivity)]
  have hT2Impl : (10 : ℝ) ^ 4 ≤ T ^ 2 := by nlinarith
  have subgroupInProof_18 : 0 < T ^ 6 := by positivity
  have k1Impl : (B + B' + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 4) * T ^ 2 ≤
      (10 ^ 6 * S ^ 2 + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 6) := by
    have : (B + B' + 4000 * S ^ 2 * T ^ 2) ≤ 10 ^ 6 * S ^ 2 + 4000 * S ^ 2 * T ^ 2 := by linarith
    have h8Impl : 0 ≤ 8 * S * T ^ 6 := by positivity
    calc (B + B' + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 4) * T ^ 2
        = (B + B' + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 6) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this h8Impl
  have k2Impl : (10 ^ 6 * S ^ 2 + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 6) ≤ 10 ^ 8 * S ^ 3 * T ^ 8 := by
    have frameInProof_2 : 0 ≤ S ^ 3 * T ^ 6 := by positivity
    have : (10 ^ 6 * S ^ 2 + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 6) =
        S ^ 3 * T ^ 6 * (8 * 10 ^ 6 + 32000 * T ^ 2) := by ring
    rw [this, show (10 : ℝ) ^ 8 * S ^ 3 * T ^ 8 = S ^ 3 * T ^ 6 * (10 ^ 8 * T ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left (by nlinarith) frameInProof_2
  nlinarith

private theorem powLeT_5 {T : ℝ} (hT : 1 ≤ T) : T ^ (1 / 1000 : ℝ) ≤ T := by
  calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    _ = T := Real.rpow_one T


private theorem powBoundInProof_1351 {G T S : ℝ} (hT : 100 ≤ T) (hIndepGt : T ≤ G) (h0 : 0 ≤ S) (hS : S ≤ 10 * G * T ^ 8) :
    S ^ 10 ≤ G ^ 20 * T ^ 400 ∧ 10 ^ 8 * S ^ 3 * T ^ 8 ≤ G ^ 20 * T ^ 400 := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hG1Impl : (1 : ℝ) ≤ G := by linarith
  have hc : (0 : ℝ) ≤ 10 * G * T ^ 8 := by positivity
  have hG : ∀ k : ℕ, k ≤ 20 → G ^ k ≤ G ^ 20 := fun k hk => pow_le_pow_right₀ hG1Impl hk
  have hPowEqPolynomial : ∀ a b : ℕ, a ≤ b → T ^ a ≤ T ^ b := fun a b h => pow_le_pow_right₀ coefficientNormInProof h
  have hmarkedImpl : ∀ k : ℕ, (100 : ℝ) ^ k ≤ T ^ k := fun k => pow_le_pow_left₀ (by norm_num) hT k
  constructor
  · calc S ^ 10 ≤ (10 * G * T ^ 8) ^ 10 := pow_le_pow_left₀ h0 hS 10
      _ = G ^ 10 * (10 ^ 10 * T ^ 80) := by ring
      _ ≤ G ^ 20 * (T ^ 320 * T ^ 80) := by
          refine mul_le_mul (hG 10 (by norm_num)) ?_ (by positivity) (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (10 : ℝ) ^ 10 ≤ 100 ^ 320 :=
                (show (10 : ℝ) ^ 10 = 100 ^ 5 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) (by norm_num)
            _ ≤ T ^ 320 := hmarkedImpl 320
      _ = G ^ 20 * T ^ 400 := by ring
  · calc 10 ^ 8 * S ^ 3 * T ^ 8 ≤ 10 ^ 8 * (10 * G * T ^ 8) ^ 3 * T ^ 8 := by
          gcongr
      _ = G ^ 3 * (10 ^ 11 * T ^ 32) := by ring
      _ ≤ G ^ 20 * (T ^ 368 * T ^ 32) := by
          refine mul_le_mul (hG 3 (by norm_num)) ?_ (by positivity) (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (10 : ℝ) ^ 11 ≤ 100 ^ 368 :=
                le_trans (by norm_num : (10 : ℝ) ^ 11 ≤ 100 ^ 6) (pow_le_pow_right₀ (by norm_num) (by norm_num))
            _ ≤ T ^ 368 := hmarkedImpl 368
      _ = G ^ 20 * T ^ 400 := by ring

private theorem powIdentity_1071 {S T : ℝ} (hS : 0 < S) (hT : 0 < T) : √(8 * S * (1 / (8 * S * T ^ 4))) = 1 / T ^ 2 := by
  have : 8 * S * (1 / (8 * S * T ^ 4)) = (1 / T ^ 2) ^ 2 := by field_simp
  rw [this, Real.sqrt_sq (by positivity)]

private theorem artinLSeriesEq_13 {K : Type} [Field K] (W : GaussianGeometry K) (g : mixedRenamingGroup) (a b : W.M.F) :
    g • a ⊞₂ g • b = g • (a ⊞₂ b) := by
  simp only [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.subgroupEquivNatAbsEq_2]

private theorem powBoundInProof_1330 {T G Λ : ℝ} (coefficientNormInProof : 100 ≤ T) (hIndepGt : T ≤ G) (hΛ : G ^ 20 * T ^ 400 ≤ Λ) :
    (T ^ 8 + G + 2000 * (T ^ 8 + G + 1) * (2 * (T ^ 8 + G + 1) / (1 / T ^ 2))) /
        (1 / (8 * (T ^ 8 + G + 1) * T ^ 4) * Λ) +
      (G + 10 ^ 5 * (T ^ 8 + G) ^ 2 + 2000 * (G + 2 * (T ^ 8 + G) + 1) *
          (2 * (G + 2 * (T ^ 8 + G) + 1) / (1 / T ^ 2))) /
        (1 / (8 * (G + 2 * (T ^ 8 + G) + 1) * T ^ 4) * Λ) +
      (G + 10 ^ 5 * (T ^ 8 + G) ^ 2 + 2000 * (G + 2 * (T ^ 8 + G) + 1) *
          (2 * (G + 2 * (T ^ 8 + G) + 1) / (1 / T ^ 2))) /
        (1 / (8 * (G + 2 * (T ^ 8 + G) + 1) * T ^ 4) * Λ) ≤ 2 / T := by
  have hT0Impl : 0 < T := by linarith
  have hG0Impl : 0 < G := by linarith
  have hG1Impl : (1 : ℝ) ≤ G := by linarith
  have hPowEqOneLePow_72 : (1 : ℝ) ≤ T ^ 8 := one_le_pow₀ (by linarith)
  have hPowEqLeMulOfOneLeLeft_11 : T ^ 8 ≤ G * T ^ 8 := le_mul_of_one_le_left (by positivity) hG1Impl
  have hPowEqLeMulOfOneLeRight_11 : G ≤ G * T ^ 8 := le_mul_of_one_le_right hG0Impl.le hPowEqOneLePow_72
  set S₁ := T ^ 8 + G + 1 with hS₁
  set S₂ := T ^ 8 + G with hS₂
  set S₃ := G + 2 * S₂ + 1 with hMvPolynomialIdentity_13
  have hEqv_2 : 1 ≤ S₁ := by rw [hS₁]; linarith
  have hEqv_6 : 1 ≤ S₂ := by rw [hS₂]; linarith
  have hEqv_5 : S₂ ≤ S₃ := by rw [hMvPolynomialIdentity_13]; linarith
  have hPowBoundIdentity_12 := powBoundInProof_1351 coefficientNormInProof hIndepGt (by linarith) (show S₁ ≤ 10 * G * T ^ 8 by rw [hS₁]; linarith)
  have hPowBoundIdentity_19 := powBoundInProof_1351 coefficientNormInProof hIndepGt (by linarith) (show S₃ ≤ 10 * G * T ^ 8 by rw [hMvPolynomialIdentity_13, hS₂]; linarith)
  have hB₁ : T ^ 8 + G ≤ 10 ^ 6 * S₁ ^ 2 := by
    have mvPolynomialInProof : T ^ 8 + G ≤ S₁ := by rw [hS₁]; linarith
    have k1Impl : S₁ ≤ S₁ ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) hEqv_2
    have k2Impl : 0 ≤ S₁ ^ 2 := sq_nonneg _
    linarith
  have hEncardLePow : G + 10 ^ 5 * S₂ ^ 2 ≤ 10 ^ 6 * S₃ ^ 2 := by
    have k1Impl : S₂ ^ 2 ≤ S₃ ^ 2 := pow_le_pow_left₀ (by linarith) hEqv_5 2
    have k2Impl : G ≤ S₂ := by rw [hS₂]; linarith
    have k3 : S₂ ≤ S₂ ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) hEqv_6
    linarith
  have s1 := expLePow (S := S₁) (B := T ^ 8) (B' := G) (Λ := Λ) hEqv_2 coefficientNormInProof hB₁ (hPowBoundIdentity_12.2.trans hΛ)
  have s2 := expLePow (S := S₃) (B := G) (B' := 10 ^ 5 * S₂ ^ 2) (Λ := Λ) (by linarith) coefficientNormInProof hEncardLePow (hPowBoundIdentity_19.2.trans hΛ)
  have e3Impl : 3 / T ^ 2 ≤ 2 / T := by
    rw [div_le_div_iff₀ (by positivity) hT0Impl]
    have := mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ 2 * T by linarith) hT0Impl.le
    nlinarith
  have e4 : 1 / T ^ 2 + 1 / T ^ 2 + 1 / T ^ 2 = 3 / T ^ 2 := by ring
  linarith

private theorem distLeAdd_56 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {L a u v z : X} {c₁ c₂ : ℝ}
    (h₁ : dist L (a ⊞₂ u) ≤ c₁) (h₂ : dist u (v ⊞₂ z) ≤ c₂) : dist L (a ⊞₂ (v ⊞₂ z)) ≤ c₁ + c₂ := by
  have k := RadialMetricAction.distBound a u a (v ⊞₂ z)
  rw [dist_self, zero_add] at k
  linarith [dist_triangle L (a ⊞₂ u) (a ⊞₂ (v ⊞₂ z))]

private theorem powLeAdd_31 {o T : ℝ} (ho : 0 ≤ o) (coefficientNormInProof : 100 ≤ T) :
    2 * (o + (o + 2 / T ^ 2) + 4 * (1 / T ^ 2)) + 1 / T ^ 2 + (2 * (1 / T ^ 2 + o + 4 * (1 / T ^ 2)) + 1 / T ^ 2) ≤
      60 * o + 61 / T := by
  have hT0Impl : 0 < T := by linarith
  have e : 2 * (o + (o + 2 / T ^ 2) + 4 * (1 / T ^ 2)) + 1 / T ^ 2 +
      (2 * (1 / T ^ 2 + o + 4 * (1 / T ^ 2)) + 1 / T ^ 2) = 6 * o + 24 / T ^ 2 := by ring
  have e5 : 24 / T ^ 2 ≤ 61 / T := by
    rw [div_le_div_iff₀ (by positivity) hT0Impl]
    have := mul_le_mul_of_nonneg_left (show (24 : ℝ) ≤ 61 * T by linarith) hT0Impl.le
    nlinarith
  linarith

theorem isUnitIdentity_3 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc)
    (cardInProof_127 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {ξ : FamImpl w (∀ α, ZMod (Q α))} {y : FamImpl w (∀ α, ZMod (q α))}
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (rationalPoint_11 : FamilyOperations.RationalPointInProof ξ sc.G sc.G o) (hyR : FamilyOperations.RationalPointInProof y sc.G sc.G o) :
    sc.ω.EvalGtNcardCondition (2 / sc.T) fun P => ∀ (A : MixedSampleSpace → ∀ α, ZMod (Q α)) (X : MixedSampleSpace → ∀ α, ZMod (q α)),
      IsUniformLocal (fun o => (A o, X o)) →
      dist (w.A.reduceFiltration P (ξ.Y A ⊞₂ (FamImpl.famInProof_4 (FamImpl.productSubmodules fun _ : σ => FamImpl.filterLocal θ) y).Y X))
        (w.A.reduceFiltration P (ξ.Y A) ⊞₂ (normLeBoundedContinuousFunction (w.A.res P) (fun α o => X o α) (fun _ => θ) ⊞₂ w.A.reduceFiltration P (y.Y X))) ≤
          60 * o + 61 / sc.T ∧
      dist (w.A.reduceFiltration P (ξ.Y (fun o => zMod_2 (A o) (X o)) ⊞₂ (FamImpl.famInProof_4 (FamImpl.productSubmodules fun _ : σ => FamImpl.filterLocal θ) y).Y X))
        (w.A.reduceFiltration P (ξ.Y (fun o => zMod_2 (A o) (X o))) ⊞₂
          (normLeBoundedContinuousFunction (w.A.res P) (fun α o => X o α) (fun _ => θ) ⊞₂ w.A.reduceFiltration P (y.Y X))) ≤ 60 * o + 61 / sc.T := by
  classical
  have coefficientNormInProof : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have hIndepGt : sc.T ≤ sc.G := sc.maxBound
  have hG0Impl : 0 < sc.G := by linarith
  have hΛ := powBoundInProof_15 sc hT
  have hPowEqHo_2 : o ≤ sc.T ^ (-(1 / 2 : ℝ)) := ho
  have hTleImpl : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := powLeT_5 (by linarith)
  obtain ⟨Z, hZImpl, -⟩ := isRatLeSqrt ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α))) (Z := fun _ : MixedSampleSpace => (0 : ℕ))
    ⟨∅, by intro x y _; rfl⟩
  set A₀ : MixedSampleSpace → ∀ α, ZMod (Q α) := fun o => (Z o).1 with submoduleZMod_154
  set X₀ : MixedSampleSpace → ∀ α, ZMod (q α) := fun o => (Z o).2 with submoduleZMod_155
  have modInProof : IsUniformLocal fun o => (A₀ o, X₀ o) := hZImpl
  have hA : IsUniformLocal A₀ := submoduleSubmoduleHA modInProof
  have hX : IsUniformLocal X₀ := submoduleHASubmodule modInProof
  have hA' : IsUniformLocal fun o => zMod_2 (A₀ o) (X₀ o) := (SubtypeProdEquivProdMulModLeftTheory.zModLeAdd_2 1 modInProof).1
  have hONonneg_2 : 0 ≤ o := by
    obtain ⟨z, -, hz⟩ := rationalPoint_11 A₀ hA
    exact dist_nonneg.trans hz
  set m₀ := normLeBoundedContinuousFunction w.A.toGaussianGeometry (fun α o => X₀ o α) (fun _ => θ) with hm₀
  have hKQ : ∃ a : ℚ, a ≠ 0 ∧ a ≠ 1 := ⟨2, by norm_num, by norm_num⟩
  have hI : MutuallyIndependent fun α (o : MixedSampleSpace) => X₀ o α := ((iffCardSubmoduleIndep (E := fun α o => X₀ o α)).1 hX).2
  have hXIdentity_5 : ∀ α, IsUniformLocal fun o => X₀ o α := ((iffCardSubmoduleIndep (E := fun α o => X₀ o α)).1 hX).1
  have hL : ∀ α, Loc fun o => X₀ o α := fun α => (hXIdentity_5 α).1
  have sqrtLog_7 : radius m₀ ≤ sc.T ^ 2 := by
    have h1 : radius m₀ ^ 2 = ∑ α, (θ : ℝ) * θ * H (fun o => X₀ o α) := by
      rw [← matrixEqPow]; exact matrixEqAdd w.A.toGaussianGeometry hKQ hI hL _ _
    have h2 : ∀ α, (θ : ℝ) * θ * H (fun o => X₀ o α) ≤ sc.T * sc.T * sc.T := by
      intro α
      rw [IsUniformLocal.H (hXIdentity_5 α), ZMod.card]
      have hAlgebraMapNeZero : 0 ≤ Real.log (q α) := Real.log_natCast_nonneg _
      have expInProof_156 : (θ : ℝ) ≤ sc.T := hθ.trans hTleImpl
      have := mul_le_mul (mul_le_mul expInProof_156 expInProof_156 θ.coe_nonneg hT0Impl.le) ((hlq α).trans hTleImpl) hAlgebraMapNeZero (by positivity)
      exact this
    have h3 : radius m₀ ^ 2 ≤ (sc.T ^ 2) ^ 2 := by
      rw [h1]
      calc ∑ α, (θ : ℝ) * θ * H (fun o => X₀ o α) ≤ ∑ _α : σ, sc.T * sc.T * sc.T := Finset.sum_le_sum fun α _ => h2 α
        _ = (Fintype.card σ : ℝ) * (sc.T * sc.T * sc.T) := by simp
        _ ≤ sc.T * (sc.T * sc.T * sc.T) := mul_le_mul_of_nonneg_right (cardInProof_127.trans hTleImpl) (by positivity)
        _ = (sc.T ^ 2) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (valueNonneg _) (by positivity) two_ne_zero).1 h3
  obtain ⟨normEqCastGt, hxP, hxF⟩ := cardZModLocGt (A := w.A) (fun _ : σ => θ) hX
  have hT2Impl : (1 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have hm : w.IsHomogeneousSubalgebraCondition m₀ (sc.T ^ 8) (sc.T ^ 8) (1 / sc.T ^ 2) := by
    have h := algebraMapInProof_25 w hxP (N := sc.T ^ 2) (e := 1 / sc.T ^ 3) hT2Impl (by positivity)
      (by rw [div_le_one (by positivity)]; nlinarith) (by rw [hxF]; exact sqrtLog_7)
    rw [hxF] at h
    refine PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w h ?_ ?_ ?_
    · rw [div_div_eq_mul_div, div_one]
      have : (10 : ℝ) ≤ sc.T := by linarith
      calc 10 * (sc.T ^ 2) ^ 2 * sc.T ^ 3 = 10 * sc.T ^ 7 := by ring
        _ ≤ sc.T * sc.T ^ 7 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = sc.T ^ 8 := by ring
    · have h6Impl : (4000 : ℝ) ≤ sc.T ^ 6 := by nlinarith [pow_le_pow_left₀ (by norm_num) coefficientNormInProof 6]
      nlinarith
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  set S₁ : ℝ := sc.T ^ 8 + sc.G + 1 with hS₁
  set S₂ : ℝ := sc.T ^ 8 + sc.G with hS₂
  set S₃ : ℝ := sc.G + 2 * S₂ + 1 with hMvPolynomialIdentity_13
  have hderivPowAt : sc.T ^ 2 ≤ sc.T ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hδ1 : 1 / sc.T ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hT2Impl
  have M1Impl := PairMemDomUpperData.addGtDist w hm (hyR X₀ hX) (δ := 1 / sc.T ^ 2) (S := S₁)
    (K := 1 / (8 * S₁ * sc.T ^ 4)) (by positivity) (by rw [hS₁]; linarith) (by rw [hS₁]; nlinarith)
    (by positivity) sc.ω
  have subringIdentity_57 : w.IsHomogeneousSubalgebraCondition (m₀ ⊞₂ y.Y X₀) (2 * S₂) (10 ^ 5 * S₂ ^ 2) (o + 2 / sc.T ^ 2) := by
    have hmarkedImpl : (100 : ℝ) ≤ S₂ := by rw [hS₂]; nlinarith
    have hPowEqLeTrans_10 : S₂ ^ 10 ≤ sc.ω.Λ := by
      refine le_trans ?_ hΛ
      exact (powBoundInProof_1351 coefficientNormInProof hIndepGt (by rw [hS₂]; positivity) (by rw [hS₂]; nlinarith)).1
    have h := ArtinLSeries.BoxShearEstimates.MeasureTheoryBigOperatorsTheory_2.logInProof_56 (w := w) sc.ω hmarkedImpl (by rw [hS₂]; linarith)
      (by rw [hS₂]; nlinarith) (by rw [hS₂]; linarith) (by rw [hS₂]; nlinarith) hPowEqLeTrans_10 hm (hyR X₀ hX)
    refine PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w h ?_ ?_ ?_
    · have : 1 / S₂ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      rw [hS₂] at this ⊢; linarith
    · have hl : Real.log S₂ ≤ S₂ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have hAlgebraMapNeZero : 0 ≤ Real.log S₂ := Real.log_nonneg (by linarith)
      have k : 10 ^ 4 * (sc.T ^ 8 + sc.G + 1) * Real.log S₂ ≤ 10 ^ 4 * (2 * S₂) * S₂ := by
        have : sc.T ^ 8 + sc.G + 1 ≤ 2 * S₂ := by rw [hS₂]; linarith
        exact mul_le_mul (mul_le_mul_of_nonneg_left this (by norm_num)) hl hAlgebraMapNeZero (by positivity)
      rw [hS₂] at k ⊢; nlinarith
    · have : 1 / S₂ ≤ 1 / sc.T ^ 2 := by
        rw [div_le_div_iff₀ (by linarith) (by positivity)]; rw [hS₂]; linarith
      have e2 : 2 / sc.T ^ 2 = 1 / sc.T ^ 2 + 1 / sc.T ^ 2 := by ring
      linarith
  have M2 := PairMemDomUpperData.addGtDist w (rationalPoint_11 A₀ hA) subringIdentity_57 (δ := 1 / sc.T ^ 2) (S := S₃)
    (K := 1 / (8 * S₃ * sc.T ^ 4)) (by positivity) (by rw [hMvPolynomialIdentity_13]; nlinarith) (by rw [hMvPolynomialIdentity_13]; linarith)
    (by positivity) sc.ω
  have M3Impl := PairMemDomUpperData.addGtDist w (rationalPoint_11 _ hA') subringIdentity_57 (δ := 1 / sc.T ^ 2) (S := S₃)
    (K := 1 / (8 * S₃ * sc.T ^ 4)) (by positivity) (by rw [hMvPolynomialIdentity_13]; nlinarith) (by rw [hMvPolynomialIdentity_13]; linarith)
    (by positivity) sc.ω
  have hMulNonnegIdentity : 0 < S₁ := by rw [hS₁]; positivity
  have hEqv_3 : 0 < S₃ := by rw [hMvPolynomialIdentity_13, hS₂]; positivity
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω M1Impl M2) M3Impl)
    (powBoundInProof_1330 coefficientNormInProof hIndepGt hΛ) ?_
  rintro P - ⟨⟨h1, h2⟩, h3⟩ A X hU
  rw [powIdentity_1071 hMulNonnegIdentity hT0Impl] at h1
  rw [powIdentity_1071 hEqv_3 hT0Impl] at h2 h3
  have hb : ∀ a : w.A.M.F,
      dist (w.A.reduceFiltration P (a ⊞₂ (m₀ ⊞₂ y.Y X₀))) (w.A.reduceFiltration P a ⊞₂ w.A.reduceFiltration P (m₀ ⊞₂ y.Y X₀)) ≤
        2 * (o + (o + 2 / sc.T ^ 2) + 4 * (1 / sc.T ^ 2)) + 1 / sc.T ^ 2 →
      dist (w.A.reduceFiltration P (a ⊞₂ (m₀ ⊞₂ y.Y X₀))) (w.A.reduceFiltration P a ⊞₂ (w.A.reduceFiltration P m₀ ⊞₂ w.A.reduceFiltration P (y.Y X₀))) ≤
        60 * o + 61 / sc.T :=
    fun a ha => (distLeAdd_56 ha h1).trans (powLeAdd_31 hONonneg_2 coefficientNormInProof)
  obtain ⟨g, hgA, hSubmoduleSubfieldIdentity_2⟩ := IsUniformLocal.residualByPowEqDecayLog (E₀ := A₀) (schemeIdealSheafData_4 := X₀) modInProof hU
  subst hgA hSubmoduleSubfieldIdentity_2
  have hGDivisibility : IsUniformLocal (moveVar g X₀) := submoduleHASubmodule hU
  have hCircleIntegrableEqCongrCodiscrete : MutuallyIndependent fun α (o : MixedSampleSpace) => moveVar g X₀ o α := ((iffCardSubmoduleIndep (E := fun α o => moveVar g X₀ o α)).1 hGDivisibility).2
  have hAddLeL : ∀ α, Loc fun o => moveVar g X₀ o α :=
    fun α => (((iffCardSubmoduleIndep (E := fun α o => moveVar g X₀ o α)).1 hGDivisibility).1 α).1
  have mvPolynomialInProof_12 : (FamImpl.famInProof_4 (FamImpl.productSubmodules fun _ : σ => FamImpl.filterLocal θ) y).Y (moveVar g X₀) = g • (m₀ ⊞₂ y.Y X₀) :=
    ((FamImpl.famInProof_4 (FamImpl.productSubmodules fun _ : σ => FamImpl.filterLocal θ) y).eqv g X₀ hX).symm
  have em : normLeBoundedContinuousFunction (w.A.res P) (fun α o => moveVar g X₀ o α) (fun _ => θ) = g • w.A.reduceFiltration P m₀ := by
    rw [← resIdentity_7, ← resIdentity_25 w P hCircleIntegrableEqCongrCodiscrete hAddLeL]
    congr 1
    exact ((FamImpl.productSubmodules (w := w) (Γ := fun α => ZMod (q α)) fun _ => FamImpl.filterLocal θ).eqv g X₀ hX).symm
  have eyImpl : y.Y (moveVar g X₀) = g • y.Y X₀ := (y.eqv g X₀ hX).symm
  have eA : ξ.Y (moveVar g A₀) = g • ξ.Y A₀ := (ξ.eqv g A₀ hA).symm
  have factorialBoundTransEq : ξ.Y (fun o => zMod_2 (moveVar g A₀ o) (moveVar g X₀ o)) = g • ξ.Y (fun o => zMod_2 (A₀ o) (X₀ o)) :=
    (ξ.eqv g _ hA').symm
  rw [mvPolynomialInProof_12, em, eyImpl, eA, factorialBoundTransEq]
  simp only [resIdentity_7, artinLSeriesEq_13, _root_.dist_smul]
  exact ⟨hb _ h2, hb _ h3⟩

end ArtinLSeries.SetoidSizeCarrier
