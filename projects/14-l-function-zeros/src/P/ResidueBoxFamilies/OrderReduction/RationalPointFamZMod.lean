module
public import P.GaloisReductionEstimates.PrimeDigitCones.MoveIsRat
import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn
import P.GaloisPrimeEstimates.ScaleParameters.DistHS

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.FamilyOperations.OneDivLeOneDivOfLeCoeNonnegTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}
variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {q : σ' → ℕ} [∀ α, NeZero (q α)]

theorem zModGt_19 (q' : σ' → ℕ) [∀ α, NeZero (q' α)] :
    SubmoduleCondition_3 fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => zMod_2 a.1 a.2 := by
  intro c
  have e : {a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) // zMod_2 a.1 a.2 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.2
      invFun := fun d => ⟨(fun α => c α - ((d α).val : ZMod (q α)), d), by
        funext α; simp only [zMod_2]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨x, d⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        funext α
        have h' := congrFun h α
        simp only [zMod_2] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem zModGt_86 (q' : σ' → ℕ) [∀ α, NeZero (q' α)] :
    SubmoduleCondition_3 fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => zMod_2 a.2 a.1 := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // zMod_2 a.2 a.1 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((d α).val : ZMod (q α))), by
        funext α; simp only [zMod_2]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [zMod_2] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem cardEqProd_2 (q : σ' → ℕ) [∀ α, NeZero (q α)] :
    (Fintype.card (∀ α, ZMod (q α)) : ℝ) = ∏ α, (q α : ℝ) := by
  rw [Fintype.card_pi]
  push_cast
  simp [ZMod.card]

omit [DecidableEq σ'] in
theorem prodBound_6 (q : σ' → ℕ) [∀ α, NeZero (q α)] : (1 : ℝ) ≤ ∏ α, (q α : ℝ) := by
  have h : 0 < ∏ α, q α := Finset.prod_pos fun α _ => Nat.pos_of_ne_zero (NeZero.ne (q α))
  have : (1 : ℝ) ≤ ((∏ α, q α : ℕ) : ℝ) := by exact_mod_cast h
  simpa using this

namespace ParWidthFactorialBoundTestData

variable {S S₁ δ : ℝ}

theorem logBound_207 (hr : ParWidthFactorialBoundTestData S S₁ δ) : 2 * 10 ^ 9 * (2 * 10 ^ 6 * S₁ ^ 4 * Real.log S) ≤ S₁ ^ 6 * Real.log S := by
  obtain ⟨h1, -, -, -, -, hl1Impl, -⟩ := hr.logEqExp
  have hS₁ := hr.hPowBound_6
  have h2 : 2 * 10 ^ 9 * (2 * 10 ^ 6) * S₁ ^ 4 ≤ S₁ ^ 6 := by
    have : (2 * 10 ^ 9 * (2 * 10 ^ 6) : ℝ) ≤ S₁ ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right this (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
    calc 2 * 10 ^ 9 * (2 * 10 ^ 6) * S₁ ^ 4 ≤ S₁ ^ 2 * S₁ ^ 4 := this
      _ = S₁ ^ 6 := by ring
  have := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ Real.log S by linarith)
  linarith

theorem logBound_467 (hr : ParWidthFactorialBoundTestData S S₁ δ) : 2 * 10 ^ 8 * S₁ ^ 5 * Real.log S ≤ S₁ ^ 6 * Real.log S := by
  obtain ⟨h1, -, -, -, -, hl1Impl, -⟩ := hr.logEqExp
  have hS₁ := hr.hPowBound_6
  have h2 : 2 * 10 ^ 8 * S₁ ^ 5 ≤ S₁ ^ 6 := by
    have := mul_le_mul_of_nonneg_right (show (2 * 10 ^ 8 : ℝ) ≤ S₁ by linarith)
      (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 5)
    calc 2 * 10 ^ 8 * S₁ ^ 5 ≤ S₁ * S₁ ^ 5 := this
      _ = S₁ ^ 6 := by ring
  exact mul_le_mul_of_nonneg_right h2 (by linarith)

end ParWidthFactorialBoundTestData

theorem rationalPointRestrict_2 {S S₁ δ : ℝ} (hr : ParWidthFactorialBoundTestData S S₁ δ) (hδ : 1 / S₁ ≤ δ) (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ S₁)
    (q' : σ' → ℕ) [∀ α, NeZero (q' α)] {σ : ℝ} (hσ : 1 ≤ σ) (hPowIdentity_12 : σ ≤ S₁)
    (hH : Real.log (∏ α, (q α : ℝ)) ≤ σ ^ 2) {y : FamImpl w (∀ α, ZMod (q α))} {R D o : ℝ} (hR : R ≤ S₁)
    (hR' : R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + 2 ≤ S₁) (hD : D ≤ S / 10 ^ 9) (h : RationalPointInProof y R D o) :
    RationalPointInProof (restrictImpl ρ q' y) (R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + 2) (D + 2 * S₁ ^ 6 * Real.log S)
      (o + (2 * ρ + 3) * δ) := by
  intro X hX
  obtain ⟨U, hU, hind⟩ := isRatLeSqrt (∀ α, ZMod (q α)) hX.1
  have evalInProof_31 : IsUniformLocal (pairVariables X U) := indepIff.2 ⟨hX, hU, hind.symm⟩
  rw [show restrictImpl ρ q' y = push (famZMod_5 ρ q' y) from rfl, pushIdentity _ X U evalInProof_31]
  obtain ⟨h1, hDetFinThree, hS, hValueNonneg, hinv, hl1Impl, -⟩ := hr.logEqExp
  have hδ1 := hr.hOneBound
  have differentiableOnEqExp := hr.logBound_7
  have h4 := hr.logBound_207
  have h5 := hr.logBound_467
  have hS₁ := hr.hPowBound_6
  have hsh := comapGt (zModGt_86 (q := q) q') (pairVariables X U) evalInProof_31
  have hZImpl : Loc fun o => (pairVariables X U o).2 := evalInProof_31.1.comp Prod.snd
  have hHUImpl : H (fun o => (pairVariables X U o).2) ≤ σ ^ 2 := by
    show H U ≤ σ ^ 2
    rw [IsUniformLocal.H hU, cardEqProd_2]
    exact hH
  have hη : 1 / (8 * S₁) ≤ δ := le_trans (one_div_le_one_div_of_le (by positivity) (by linarith)) hδ
  have hA := logInProof_58 hr (h _ hsh) hR (by linarith) ρ hρ hZImpl hσ hPowIdentity_12 hHUImpl hinv hδ1
  have hLogEqLogNonneg_14 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ hValueNonneg]; linarith)
  have kInProof : (0 : ℝ) ≤ ρ := NNReal.coe_nonneg ρ
  have hSqrtEqBy_4 : 0 ≤ (ρ : ℝ) * σ := mul_nonneg kInProof (by linarith)
  have hLogEqMulNonneg_33 : 0 ≤ (ρ : ℝ) * σ * Real.log (σ / δ) := mul_nonneg hSqrtEqBy_4 hLogEqLogNonneg_14
  have hMulEqLeMulOfOneLeLeft : 0 ≤ (ρ : ℝ) * δ := mul_nonneg kInProof hValueNonneg.le
  have h6Impl : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have hP := logInProof_76 hr hA (by linarith) (by linarith) hX.1 hη hδ1
  exact PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono _ hP (by linarith) (by linarith) (by linarith)

theorem rationalPointFamZMod_4 {S S₁ δ : ℝ} (hr : ParWidthFactorialBoundTestData S S₁ δ) (hδ : 1 / S₁ ≤ δ) (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ S₁)
    (q' : σ' → ℕ) [∀ α, NeZero (q' α)] {σ : ℝ} (hσ : 1 ≤ σ) (hPowIdentity_12 : σ ≤ S₁)
    (hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ σ ^ 2) {y : FamImpl w (∀ α, ZMod (q α))}
    {R D o : ℝ} (hR : R ≤ S₁) (hR' : R + 100 * (θ + 2) * σ * (1 + Real.log (σ / δ)) + 10 ≤ S₁)
    (hD : D ≤ S / 10 ^ 9) (h : RationalPointInProof y R D o) :
    RationalPointInProof (famZMod_2 θ q' y) (R + 100 * (θ + 2) * σ * (1 + Real.log (σ / δ)) + 10)
      (D + 10 * S₁ ^ 6 * Real.log S) (o + (10 + 2 * θ) * δ) := by
  intro X hX
  obtain ⟨U, hU, hind⟩ := isRatLeSqrt (∀ α, ZMod (q' α)) hX.1
  have evalInProof_31 : IsUniformLocal (pairVariables X U) := indepIff.2 ⟨hX, hU, hind.symm⟩
  rw [show famZMod_2 θ q' y = push (toExtLeMatrix 2 Prod.fst Prod.snd (famZMod_7 θ q' y)) from rfl, pushIdentity _ X U evalInProof_31]
  obtain ⟨h1, hDetFinThree, hS, hValueNonneg, hinv, hl1Impl, -⟩ := hr.logEqExp
  have hδ1 := hr.hOneBound
  have differentiableOnEqExp := hr.logBound_7
  have h4 := hr.logBound_207
  have h5 := hr.logBound_467
  have hS₁ := hr.hPowBound_6
  have hsh := comapGt (zModGt_19 (q := q) q') (pairVariables X U) evalInProof_31
  have hq1Impl := prodBound_6 q
  have hResDistinct := prodBound_6 q'
  have hlq : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) =
      Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) := Real.log_mul (by positivity) (by positivity)
  have hLogEqLogNonneg_7 : 0 ≤ Real.log (∏ α, (q α : ℝ)) := Real.log_nonneg hq1Impl
  have hLogEqLogNonneg : 0 ≤ Real.log (∏ α, (q' α : ℝ)) := Real.log_nonneg hResDistinct
  have hZ1 : Loc fun o => (pairVariables X U o).1 := evalInProof_31.1.comp Prod.fst
  have hZ2 : Loc fun o => (pairVariables X U o).2 := evalInProof_31.1.comp Prod.snd
  have hHLeAdd : H (fun o => (pairVariables X U o).1) ≤ σ ^ 2 := by
    show H X ≤ σ ^ 2
    rw [IsUniformLocal.H hX, cardEqProd_2]
    linarith
  have hHUImpl : H (fun o => (pairVariables X U o).2) ≤ σ ^ 2 := by
    show H U ≤ σ ^ 2
    rw [IsUniformLocal.H hU, cardEqProd_2]
    linarith
  have hHV : Real.log (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))) ≤ σ ^ 2 := by
    rw [Fintype.card_prod, Nat.cast_mul, cardEqProd_2, cardEqProd_2]
    exact hH
  have hLogEqLogNonneg_14 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ hValueNonneg]; linarith)
  have hValuePos_26 : (0 : ℝ) ≤ θ := NNReal.coe_nonneg θ
  have hMulEqMulNonneg_14 : 0 ≤ (θ : ℝ) * σ := mul_nonneg hValuePos_26 (by linarith)
  have hLogEqMulNonneg_13 : 0 ≤ (θ : ℝ) * σ * Real.log (σ / δ) := mul_nonneg hMulEqMulNonneg_14 hLogEqLogNonneg_14
  have hAddBound_26 : 0 ≤ σ * Real.log (σ / δ) := mul_nonneg (by linarith) hLogEqLogNonneg_14
  have idealInProof_70 : 0 ≤ (θ : ℝ) * δ := mul_nonneg hValuePos_26 hValueNonneg.le
  have h2 : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
  have hη : 1 / (8 * S₁) ≤ δ / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := hδ
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hOneBound_22 : δ / 8 ≤ 1 := by linarith
  have hSBound_7 : 1 / S ≤ δ / 8 := le_trans (one_div_le_one_div_of_le (by positivity) hDetFinThree) hη
  have h6Impl : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have hPowEqLeRfl : ((2 : ℝ≥0) : ℝ) ≤ S₁ := by rw [h2]; linarith
  have hA1 := logInProof_58 hr (h _ hsh) hR (by linarith) θ hθ hZ2 hσ hPowIdentity_12 hHUImpl hSBound_7 hOneBound_22
  have hA2 := logInProof_58 hr hA1 (by linarith) (by linarith) 2 hPowEqLeRfl hZ1 hσ hPowIdentity_12 hHLeAdd hSBound_7 hOneBound_22
  rw [h2] at hA2
  have hA3 := logInProof_58 hr hA2 (by linarith) (by linarith) 2 hPowEqLeRfl hZ2 hσ hPowIdentity_12 hHUImpl hSBound_7 hOneBound_22
  rw [h2] at hA3
  have hfix := (distDistBound 2 Prod.snd (distDistBound 2 Prod.fst (famZMod_7 θ q' y))).fix (pairVariables X U) evalInProof_31
  have frameInProof_4 := logInProof_43 hr hη hOneBound_22 evalInProof_31 hfix 2 hPowEqLeRfl hσ hPowIdentity_12 hHV hA3 (by rw [h2]; linarith) (by linarith)
  rw [h2] at frameInProof_4
  have hMap_10 := logInProof_76 hr frameInProof_4 (by linarith) (by linarith) hX.1 hη hOneBound_22
  exact PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono _ hMap_10 (by linarith) (by linarith) (by linarith)

end ArtinLSeries.FamilyOperations.OneDivLeOneDivOfLeCoeNonnegTheory
