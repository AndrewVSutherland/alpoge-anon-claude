module

public import P.ResidueBoxFamilies.GaloisShiftParameters.ComapIffValuation
public import P.GaloisPrimeEstimates.ModulusChanges.AttachHS
public import P.ResidueBoxFamilies.GaloisShiftParameters.PowLeIco
public import P.ResidueConePoints.GaloisConjugateShifts.CardLeMatrix
public import P.ResidueBoxFamilies.GaloisShiftParameters.IntegralIdentityCoeffIdentity
public import P.ResidueBoxFamilies.GaloisShiftParameters.RpowLeRpowOfExponentLeAbsNonneg
public import P.ResidueBoxFamilies.GaloisShiftParameters.SqrtBound2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.RpowLeOneOfOneLeOfNonposRpowNegOneTheory

open ArtinLSeries ArtinLSeries.GaloisConjugateShifts

theorem arithmeticPos {A x η : ℝ} (hA : 0 ≤ A) (hx : (2 : ℝ) ^ 11 ≤ x) (hη : η ≤ x ^ (-(2 * A + 8))) :
    η ≤ 1 / (2 : ℝ) ^ galInProof_2 A x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx
  have hg := FlatCondition.galLePow hA hx1
  have h1 : (2 : ℝ) ^ galInProof_2 A x ≤ x ^ (2 * A + 8) := by
    have e : x ^ (2 * A + 8) = x * x ^ (2 * A + 7) := by
      rw [show (2 * A + 8 : ℝ) = 1 + (2 * A + 7) by ring, Real.rpow_add hx0, Real.rpow_one]
    rw [e]
    exact le_trans hg (mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hx0.le _))
  rw [Real.rpow_neg hx0.le] at hη
  rw [one_div]
  exact le_trans hη (inv_anti₀ (by positivity) h1)

theorem finsuppLeCard {x A aQ c₀ P m G : ℝ} (hx : 2 ≤ x) (hc₀ : 0 ≤ c₀)
    (hP : P ≤ x ^ aQ) (hm0 : 0 ≤ m) (hm : m ≤ 51 * x) (hG0Impl : 0 ≤ G) (hG : G ≤ 2 ^ 11 * x ^ (2 * A + 7)) :
    P * m * G ≤ x ^ (3 * c₀ + |aQ| + 2 * A + 25) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have h1 : x ^ aQ ≤ x ^ |aQ| := Real.rpow_le_rpow_of_exponent_le hx1 (le_abs_self _)
  have h2 : (2 : ℝ) ^ 17 ≤ x ^ (17 : ℝ) := by
    rw [show (17 : ℝ) = ((17 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by norm_num) hx 17
  have h3 : 1 ≤ x ^ (3 * c₀) := Real.one_le_rpow hx1 (by linarith)
  have e : x ^ (3 * c₀ + |aQ| + 2 * A + 25) =
      x ^ (3 * c₀) * x ^ (17 : ℝ) * (x ^ |aQ| * x ^ (1 : ℝ) * x ^ (2 * A + 7)) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    congr 1; ring
  rw [e, Real.rpow_one]
  have hu : 0 ≤ x ^ |aQ| * x * x ^ (2 * A + 7) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _) hx0.le) (Real.rpow_nonneg hx0.le _)
  have htsImpl : (51 * 2 ^ 11 : ℝ) ≤ x ^ (3 * c₀) * x ^ (17 : ℝ) := by
    have := mul_le_mul h3 h2 (by norm_num) (Real.rpow_nonneg hx0.le _)
    linarith
  calc P * m * G ≤ x ^ |aQ| * (51 * x) * (2 ^ 11 * x ^ (2 * A + 7)) :=
        mul_le_mul (mul_le_mul (le_trans hP h1) hm hm0 (Real.rpow_nonneg hx0.le _)) hG hG0Impl
          (mul_nonneg (Real.rpow_nonneg hx0.le _) (by linarith))
    _ = (51 * 2 ^ 11) * (x ^ |aQ| * x * x ^ (2 * A + 7)) := by ring
    _ ≤ (x ^ (3 * c₀) * x ^ (17 : ℝ)) * (x ^ |aQ| * x * x ^ (2 * A + 7)) :=
        mul_le_mul_of_nonneg_right htsImpl hu

theorem bMembershipLePow {x c₀ aQ A : ℝ} (hx : 1 ≤ x) (hA : 0 ≤ A) {N n M : ℕ} (hN : 1 ≤ N)
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hP : ((N * n * M : ℕ) : ℝ) ≤ x ^ aQ) :
    (x ^ c₀) ^ 3 / (bMembership N n M : ℝ) ≤ x ^ (3 * c₀ + |aQ| + 2 * A + 25) := by
  have hx0 : 0 < x := by linarith
  have hP1 : (1 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.mul_pos (Nat.mul_pos hN hn) hM)
  have hP0 : (0 : ℝ) < ((N * n * M : ℕ) : ℝ) := by linarith
  have ha : (bMembership N n M : ℝ) = ((N * n * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
    unfold bMembership; exact Real.coe_toNNReal _ (Real.rpow_nonneg hP0.le _)
  have ha' : ((N * n * M : ℕ) : ℝ)⁻¹ ≤ (bMembership N n M : ℝ) := by
    rw [ha, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
  have hBMembershipEqLtOfLtOfLe : 0 < (bMembership N n M : ℝ) := lt_of_lt_of_le (inv_pos.2 hP0) ha'
  have hPa : 1 ≤ ((N * n * M : ℕ) : ℝ) * (bMembership N n M : ℝ) := by
    calc (1 : ℝ) = ((N * n * M : ℕ) : ℝ) * ((N * n * M : ℕ) : ℝ)⁻¹ := (mul_inv_cancel₀ hP0.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left ha' hP0.le
  have hS : 0 ≤ (x ^ c₀) ^ 3 := pow_nonneg (Real.rpow_nonneg hx0.le _) 3
  have hE : 0 ≤ x ^ |aQ| := Real.rpow_nonneg hx0.le _
  have h1 : x ^ aQ ≤ x ^ |aQ| := Real.rpow_le_rpow_of_exponent_le hx (le_abs_self _)
  have h2 : 1 ≤ x ^ (2 * A + 25) := Real.one_le_rpow hx (by linarith)
  have e : x ^ (3 * c₀ + |aQ| + 2 * A + 25) =
      x ^ c₀ * x ^ c₀ * x ^ c₀ * x ^ |aQ| * x ^ (2 * A + 25) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    congr 1; ring
  have hQ : ((N * n * M : ℕ) : ℝ) * (bMembership N n M : ℝ) ≤ x ^ |aQ| * x ^ (2 * A + 25) * (bMembership N n M : ℝ) := by
    refine mul_le_mul_of_nonneg_right ?_ hBMembershipEqLtOfLtOfLe.le
    calc ((N * n * M : ℕ) : ℝ) ≤ x ^ |aQ| := le_trans hP h1
      _ = x ^ |aQ| * 1 := (mul_one _).symm
      _ ≤ x ^ |aQ| * x ^ (2 * A + 25) := mul_le_mul_of_nonneg_left h2 hE
  rw [e, div_le_iff₀ hBMembershipEqLtOfLtOfLe]
  calc (x ^ c₀) ^ 3 = (x ^ c₀) ^ 3 * 1 := (mul_one _).symm
    _ ≤ (x ^ c₀) ^ 3 * (((N * n * M : ℕ) : ℝ) * (bMembership N n M : ℝ)) := mul_le_mul_of_nonneg_left hPa hS
    _ ≤ (x ^ c₀) ^ 3 * (x ^ |aQ| * x ^ (2 * A + 25) * (bMembership N n M : ℝ)) := mul_le_mul_of_nonneg_left hQ hS
    _ = _ := by ring

end ArtinLSeries.GaloisConjugateShifts.RpowLeOneOfOneLeOfNonposRpowNegOneTheory

namespace ArtinLSeries.GaloisConjugateShifts

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem SubmoduleExpIdentityCondition_2.mono {w : PairMemDomUpperData L} {σ : Type} [Fintype σ] [DecidableEq σ] {sc : UltrafilterTendstoAtTopRepData} {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.MulSemiringActionCarrier sc (q α) (a α)}
    {R R' D D' ε ε' : ℝ} (h : SubmoduleExpIdentityCondition_2 w J R D ε) (hR : R ≤ R') (hD : D ≤ D') (hε : ε ≤ ε') :
    SubmoduleExpIdentityCondition_2 w J R' D' ε' := fun X hX =>
  ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w (h X hX) hR hD (mul_le_mul_of_nonneg_right hε (Real.sqrt_nonneg _))

def matrixLog_2 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (h η β₀ : ℝ) (q₃ : ℕ) (C matrixLog_16 x : ℝ) : ℝ :=
  h * (∑ α : Fin N × Fin n × Fin M, MatrixInProof.wt (MatrixInProof.matrixInProof_42 fun k => f α.1 k - α.2.1) η n 0 (artinLSeries_8 β₀ η)) *
      Real.log q₃ + (N * n * M : ℕ) * h * n ^ 2 * (C * Real.log n + matrixLog_16 * Real.log x)

def matrixArtinLSeries_2 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) (η x β₀ : ℝ) (τ : L ≃ₐ[ℚ] L) : ℝ :=
  ∑ ν : Fin (cardInProof_47 N n M g) ⊕ Fin (cardInProof_42 N n M g), ∑ τ' : L ≃ₐ[ℚ] L,
    MatrixInProof.wt (MatrixInProof.matrixInProof_42 (ArtinLSeries.inlInr_24 L (cardInProof_44 f g) (cardInProof_46 f g η x) τ ν τ')) η n 0 (artinLSeries_8 β₀ η)

def cardBMembership (w₀ : PairMemDomUpperData L) (ϖ : 𝓞 L) {N n M : ℕ} (f : Fin N → ℤ → ℕ) (h η β₀ : ℝ) (q₃ : ℕ) (C matrixLog_16 x S ν scInProof_12 : ℝ) : ℝ :=
  rangeInclusionLog (Fintype.card (L ≃ₐ[ℚ] L)) n (bMembership N n M) (matrixLog_2 (n := n) (M := M) f h η β₀ q₃ C matrixLog_16 x) S h ν (intermediateFieldAdjoin_9 w₀ ϖ)
    (rangeInclusion_6 (Fintype.card (L ≃ₐ[ℚ] L)) n scInProof_12 S)

theorem sqrtBound_18 (w₀ : PairMemDomUpperData L) (ϖ : 𝓞 L) {β₀ c₁ : ℝ} (hβ₀ : 0 < β₀) (hLe_68 : β₀ ≤ 1 / 100) (hc₁ : 0 < c₁)
    (C : ℝ) :
    ∃ c₁' C' : ℝ, 0 < c₁' ∧ ∀ ϑ : ℝ, 0 < ϑ → ∀ δ : ℝ, 0 < δ → ∃ matrixLog_16 : ℝ, 0 < matrixLog_16 ∧ ∀ A a aQ : ℝ, 0 ≤ A → ∃ scInProof_10 : ℝ, ∀ c₀ : ℝ,
    scInProof_10 ≤ c₀ → ∃ a' x₂ : ℝ, ∀ x : ℝ, x₂ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-(2 * A + 8)) → ∀ n : ℕ, 1 ≤ n → x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) →
    ∀ (N M : ℕ) (f : Fin N → ℤ → ℕ), 1 ≤ N → 1 ≤ M → ((N * n * M : ℕ) : ℝ) ≤ x ^ aQ →
    (∀ t, ArtinLSeriesCondition_3 β₀ η n (f t)) → c₁ * n ≤ icoInProof_2 β₀ η f →
    (1 ≤ cardInProof_47 N n M (galInProof_2 A x) ∧ (cardInProof_42 N n M (galInProof_2 A x) : ℝ) ≤ C' * cardInProof_47 N n M (galInProof_2 A x) ∧
      ((cardInProof_47 N n M (galInProof_2 A x) + cardInProof_42 N n M (galInProof_2 A x) : ℕ) : ℝ) ≤ x ^ a' ∧
      (∀ t, ArtinLSeriesCondition_3 β₀ η n (cardInProof_44 (n := n) (M := M) f (galInProof_2 A x) t)) ∧ (∀ t b, ArtinLSeriesCondition_3 β₀ η n (cardInProof_46 (n := n) (M := M) f (galInProof_2 A x) η x t b)) ∧
      c₁' * n ≤ icoInProof_2 β₀ η (cardInProof_44 (n := n) (M := M) f (galInProof_2 A x))) ∧
    ∀ h : ℝ, 1 ≤ h → (x ^ c₀) ^ 50 ≤ h → ∀ q q₃ : ℕ, x ^ 2 ≤ Real.log q → Real.log q ≤ 2 * x ^ 2 → x ^ 2 ≤ Real.log q₃ →
    Real.log q₃ ≤ Real.log q + comapIffValuation_2 w₀ ϖ * n + Real.log x ^ 3 → ∀ ν : ℝ, 0 ≤ ν →
    ν ^ 2 ≤ 2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 → ∀ τ : L ≃ₐ[ℚ] L,
      (x ^ (-(3 * A + 12)) ≤ 1 ∧ 0 ≤ matrixLog_2 (n := n) (M := M) f h η β₀ q₃ C matrixLog_16 x ∧
        matrixLog_2 (n := n) (M := M) f h η β₀ q₃ C matrixLog_16 x ≤ h ^ 2 * x ^ (100 * c₀) ∧
        (2 : ℝ) ^ galInProof_2 A x * (rangeInclusion_6 (Fintype.card (L ≃ₐ[ℚ] L)) n (x ^ (-(3 * A + 12))) (x ^ c₀) +
          3 * galInProof_2 A x / x ^ c₀) ≤ 1 ∧
        cardBMembership w₀ ϖ (n := n) (M := M) f h η β₀ q₃ C matrixLog_16 x (x ^ c₀) ν (x ^ (-(3 * A + 12))) + galInProof_2 A x * (x ^ c₀) ^ 46 ≤
          h ^ 2 * x ^ (100 * c₀) ∧
        (2 : ℝ) ^ galInProof_2 A x / (64 * n) * (cardBMembership w₀ ϖ (n := n) (M := M) f h η β₀ q₃ C matrixLog_16 x (x ^ c₀) ν (x ^ (-(3 * A + 12))) +
          galInProof_2 A x * (x ^ c₀) ^ 46) ≤ h ^ 2 * x ^ (100 * c₀)) ∧
      (x ^ c₀) ^ 3 / bMembership N n M ≤ x ^ a' ∧
      artinLSeries_19 (galInProof_2 A x) (64 * n) (bMembership N n M) (cardBMembership w₀ ϖ (n := n) (M := M) f h η β₀ q₃ C matrixLog_16 x (x ^ c₀) ν (x ^ (-(3 * A + 12))))
          (x ^ c₀) ≤
        h * matrixArtinLSeries_2 (n := n) (M := M) f (galInProof_2 A x) η x β₀ τ * Real.log q + cardInProof_47 N n M (galInProof_2 A x) * h * n ^ 2 *
          (C' * Real.log n + δ * Real.log x) ∧
      artinLSeries_44 (galInProof_2 A x) (64 * n) (bMembership N n M) (rangeInclusion_6 (Fintype.card (L ≃ₐ[ℚ] L)) n (x ^ (-(3 * A + 12))) (x ^ c₀))
          (x ^ c₀) (Real.sqrt (N * n * M * (rangeInclusion n + 1) * Fintype.card (L ≃ₐ[ℚ] L) * 4 * n)) /
        Real.sqrt (cardInProof_47 N n M (galInProof_2 A x) + cardInProof_42 N n M (galInProof_2 A x)) ≤ x ^ (-A) := by
  have hd : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have hdR : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by exact_mod_cast hd
  have hcmImpl : 0 ≤ comapIffValuation_2 w₀ ϖ := by
    unfold comapIffValuation_2
    have := Real.log_nonneg (show (1 : ℝ) ≤ max (intermediateFieldAdjoin_6 w₀ ϖ) 4 from le_trans (by norm_num) (le_max_right _ _))
    linarith
  have hs : 1 ≤ |C| + comapIffValuation_2 w₀ ϖ + |intermediateFieldAdjoin_9 w₀ ϖ| + 1 := by
    have := abs_nonneg C; have := abs_nonneg (intermediateFieldAdjoin_9 w₀ ϖ); linarith
  have hC' : (60 : ℝ) ≤ 1000 * Fintype.card (L ≃ₐ[ℚ] L) * (|C| + comapIffValuation_2 w₀ ϖ + |intermediateFieldAdjoin_9 w₀ ϖ| + 1) := by
    have := mul_le_mul hdR hs zero_le_one (by linarith)
    nlinarith
  refine ⟨c₁ ^ 2 / (4 * β₀), 1000 * Fintype.card (L ≃ₐ[ℚ] L) * (|C| + comapIffValuation_2 w₀ ϖ + |intermediateFieldAdjoin_9 w₀ ϖ| + 1),
    div_pos (pow_pos hc₁ 2) (by linarith), ?_⟩
  intro ϑ hValuePos_4 δ hδ
  refine ⟨δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)), div_pos hδ (by linarith), ?_⟩
  intro A a aQ hA
  refine ⟨2 * A + |aQ| + 20, ?_⟩
  intro c₀ hc₀
  have hPowerSeriesDistinct_2 : 0 ≤ c₀ := by have := abs_nonneg aQ; linarith
  obtain ⟨x₁, hx₁⟩ := FlatCondition.integralIdentityCoeffIdentity w₀ ϖ hβ₀ hLe_68 C hValuePos_4 hδ hA hc₀
  obtain ⟨x₃, hx₃⟩ := FlatCondition.rootInProof w₀ ϖ hβ₀ hLe_68 hc₁ C hδ hA hc₀
  obtain ⟨x₄, hSubalgebraEqLeTrans_4⟩ := FlatCondition.sqrtBound_14 hA hc₀ (Fintype.card (L ≃ₐ[ℚ] L)) hd
  refine ⟨3 * c₀ + |aQ| + 2 * A + 25, max (max x₁ x₃) (max x₄ ((2 : ℝ) ^ 11)), ?_⟩
  intro x hx η hAddIdentity_16 algebraMapInProof_165 n hn rpowAdd_3 hnx N M f hN hM hMulEqOneLeCast hIcoInclusion hENNRealGt
  have hm1 := le_max_left x₁ x₃
  have hm2Impl := le_max_right x₁ x₃
  have hMBound := le_max_left x₄ ((2 : ℝ) ^ 11)
  have hltInProof_2 := le_max_right x₄ ((2 : ℝ) ^ 11)
  have hDvdIdentity := le_max_left (max x₁ x₃) (max x₄ ((2 : ℝ) ^ 11))
  have realInProof_44 := le_max_right (max x₁ x₃) (max x₄ ((2 : ℝ) ^ 11))
  have hWithTopIdentity : x₁ ≤ x := by linarith
  have hRpowAdd_5 : x₃ ≤ x := by linarith
  have hRpowAdd : x₄ ≤ x := by linarith
  have hx2 : (2 : ℝ) ^ 11 ≤ x := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx2
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx2
  have hxt : (2 : ℝ) ≤ x := le_trans (by norm_num) hx2
  have hg : 10 ≤ galInProof_2 A x := FlatCondition.galBound A x
  have hValueNonneg_21 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hAddIdentity_16
  have derivationAlgebraicClosure : η ≤ 1 / (2 : ℝ) ^ galInProof_2 A x := RpowLeOneOfOneLeOfNonposRpowNegOneTheory.arithmeticPos hA hx2 algebraMapInProof_165
  have hByIdentity_68 : η ≤ 1 / 100 := by
    have h10Impl : (2 : ℝ) ^ 10 ≤ 2 ^ galInProof_2 A x := pow_le_pow_right₀ (by norm_num) hg
    have h11Impl := one_div_le_one_div_of_le (by norm_num) h10Impl
    have h12 : (1 : ℝ) / 2 ^ 10 ≤ 1 / 100 := by norm_num
    linarith
  have hSqrtIdentity_3 : (n : ℝ) ≤ x := by
    have h := Real.rpow_le_rpow_of_exponent_le hx1 (show (0.9 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at h
    linarith
  have depInProof_135 := FlatCondition.addEqRangeInclusion_2 N n M (galInProof_2 A x)
  have hB := FlatCondition.mulBoundInProof_182 N n M hn hg
  have hK := FlatCondition.oneBound_195 hN hn hM hg
  have integerInProof_17 : (cardInProof_42 N n M (galInProof_2 A x) : ℝ) ≤ 60 * cardInProof_47 N n M (galInProof_2 A x) := by exact_mod_cast hB
  have hToRealEqBy : ((N * n * M : ℕ) : ℝ) * (c₁ ^ 2 * n / (4 * β₀)) ≤
      ∑ α : Fin N × Fin n × Fin M, MatrixInProof.wt (MatrixInProof.matrixInProof_42 fun k => f α.1 k - α.2.1) η n 0 (artinLSeries_8 β₀ η) := by
    refine le_trans (FlatCondition.powLeIco_3 f hIcoInclusion hβ₀ hValueNonneg_21 hN hn hM hc₁.le hENNRealGt) ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun α _ =>
      FlatCondition.icoLeMatrix hValueNonneg_21 fun k => le_trans (Nat.sub_le _ _) ((hIcoInclusion α.1).1 k)
  have hMatrixGtSub : (∑ α : Fin N × Fin n × Fin M, MatrixInProof.wt (MatrixInProof.matrixInProof_42 fun k => f α.1 k - α.2.1) η n 0
      (artinLSeries_8 β₀ η)) ≤ ((N * n * M : ℕ) : ℝ) * n := by
    calc _ ≤ ∑ _α : Fin N × Fin n × Fin M, (n : ℝ) :=
          Finset.sum_le_sum fun α _ => FlatCondition.matrixLeM_2 _ hβ₀ hLe_68 hValueNonneg_21 hByIdentity_68 n
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_prod, Fintype.card_fin]
          push_cast
          ring
  have hPolynomialGtAlgebraMap : 0 ≤ ∑ α : Fin N × Fin n × Fin M,
      MatrixInProof.wt (MatrixInProof.matrixInProof_42 fun k => f α.1 k - α.2.1) η n 0 (artinLSeries_8 β₀ η) :=
    le_trans (mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (by linarith))) hToRealEqBy
  have hcountImpl : ((cardInProof_47 N n M (galInProof_2 A x) + cardInProof_42 N n M (galInProof_2 A x) : ℕ) : ℝ) ≤
      x ^ (3 * c₀ + |aQ| + 2 * A + 25) := by
    rw [depInProof_135]
    have hrrImpl : ((rangeInclusion n : ℕ) : ℝ) = 50 * n := by unfold rangeInclusion; push_cast; ring
    have e : ((N * n * M * ((rangeInclusion n + 1) * 2 ^ galInProof_2 A x) : ℕ) : ℝ) =
        ((N * n * M : ℕ) : ℝ) * ((rangeInclusion n : ℝ) + 1) * (2 : ℝ) ^ galInProof_2 A x := by push_cast; ring
    rw [e]
    exact RpowLeOneOfOneLeOfNonposRpowNegOneTheory.finsuppLeCard hxt hPowerSeriesDistinct_2 hMulEqOneLeCast (by positivity) (by rw [hrrImpl]; linarith)
      (by positivity) (FlatCondition.galLePow hA hx1)
  refine ⟨⟨hK, le_trans integerInProof_17 (mul_le_mul_of_nonneg_right hC' (Nat.cast_nonneg _)), hcountImpl,
    fun t => FlatCondition.equivFinLeTrans_2 f _ hIcoInclusion t,
    fun t b => FlatCondition.leCeilOnePos f _ hIcoInclusion hLe_68 hValueNonneg_21 derivationAlgebraicClosure hn hSqrtIdentity_3 t b, ?_⟩, ?_⟩
  · have := FlatCondition.powLeIco (M := M) f hIcoInclusion hβ₀ hValueNonneg_21 hN hn hM hg hc₁.le hENNRealGt
    calc c₁ ^ 2 / (4 * β₀) * n = c₁ ^ 2 * n / (4 * β₀) := by ring
      _ ≤ _ := this
  intro h hh1Impl rpowAdd q q₃ hq1Impl hq2Impl rpowAdd_4 rpowAdd_2 ν realInProof_32 hν τ
  have hLogIdentity_405 : Real.log q₃ ≤ 2 * x ^ 2 + comapIffValuation_2 w₀ ϖ * n + Real.log x ^ 3 := by linarith
  obtain ⟨hELNonneg, hRpowAdd_9, hRpowAdd_8⟩ := hSubalgebraEqLeTrans_4 x hRpowAdd n hn hnx N M hN hM hMulEqOneLeCast
  have hS : 0 < x ^ c₀ := Real.rpow_pos_of_pos hx0 _
  have hELLeOne : rangeInclusion_6 (Fintype.card (L ≃ₐ[ℚ] L)) n (x ^ (-(3 * A + 12))) (x ^ c₀) ≤ 1 := by
    have h2g : (1 : ℝ) ≤ 2 ^ galInProof_2 A x := one_le_pow₀ (by norm_num)
    have h3 : 0 ≤ 3 * (galInProof_2 A x : ℝ) / x ^ c₀ := div_nonneg (by positivity) hS.le
    exact le_trans (le_add_of_nonneg_right h3)
      (le_trans (le_mul_of_one_le_left (add_nonneg hELNonneg h3) h2g) hRpowAdd_9)
  obtain ⟨hRpowAdd_7, hMvPolynomialIdentity_8, hLogEqMulNonneg_2, hAddEqBy_58⟩ := hx₃ x hRpowAdd_5 n hn hnx N M hN hM hMulEqOneLeCast _ hToRealEqBy hMatrixGtSub h hh1Impl rpowAdd
    (Real.log q₃) rpowAdd_4 hLogIdentity_405 ν realInProof_32 hν _ hELNonneg hELLeOne
  have hRangeInclusionEqBy_3 : ((N * n * M * ((rangeInclusion n + 1) * 2 ^ galInProof_2 A x) : ℕ) : ℝ) ≤ 61 * (cardInProof_47 N n M (galInProof_2 A x) : ℝ) := by
    rw [← depInProof_135]; push_cast; linarith
  have hWcImpl := FlatCondition.cardLeMatrix_13 (M := M) f (galInProof_2 A x) hIcoInclusion hβ₀ hLe_68 hValueNonneg_21 derivationAlgebraicClosure hn hSqrtIdentity_3 τ
  have hex := hx₁ x hWithTopIdentity n hn rpowAdd_3 hnx N M hN hM hMulEqOneLeCast _ _ _ hPolynomialGtAlgebraMap hMatrixGtSub hRangeInclusionEqBy_3 hWcImpl h hh1Impl rpowAdd
    (Real.log q) (Real.log q₃) hq1Impl hq2Impl rpowAdd_4 rpowAdd_2 ν realInProof_32 hν _ hELNonneg hELLeOne
  have mulEqZero_2 : x ^ (-(3 * A + 12)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  refine ⟨⟨mulEqZero_2, hRpowAdd_7, hMvPolynomialIdentity_8, hRpowAdd_9, hLogEqMulNonneg_2, hAddEqBy_58⟩, RpowLeOneOfOneLeOfNonposRpowNegOneTheory.bMembershipLePow hx1 hA hN hn hM hMulEqOneLeCast, hex, ?_⟩
  rw [← Nat.cast_add, depInProof_135]
  exact hRpowAdd_8

end ArtinLSeries.GaloisConjugateShifts

