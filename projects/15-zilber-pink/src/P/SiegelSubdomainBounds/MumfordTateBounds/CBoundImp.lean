import Mathlib
import P.SiegelSubdomainBounds.SiegelReductionTheory.CardFactorial2
import P.SiegelSubdomainBounds.SiegelReductionTheory.HcCardFactorial2

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma addIdentity_323 (v : DerivationConstLinOrdCases g ℝ) (X Y : matrixSymplecticGroup g ℝ) : eNNRealIdentity v (X + Y) = eNNRealIdentity v X + eNNRealIdentity v Y := by
  ext i j
  simp [eNNRealIdentity, mul_add, Finset.sum_add_distrib]

private lemma mulSumMulLeftCommEq (v : DerivationConstLinOrdCases g ℝ) (a : ℝ) (X : matrixSymplecticGroup g ℝ) : eNNRealIdentity v (a • X) = a • eNNRealIdentity v X := by
  ext i j
  simp [eNNRealIdentity, Finset.mul_sum, mul_left_comm]

private lemma matrixIdentity_562 (v : DerivationConstLinOrdCases g ℝ) (w : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g → ℝ) :
    v *ᵥ w = fun q => eNNRealIdentity v (Matrix.of fun i j => w (i, j)) q.1 q.2 :=
  rfl

private lemma matrixIdentity_779 (v : DerivationConstLinOrdCases g ℝ) (w : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g → ℝ) :
    (Matrix.of fun i j => (v *ᵥ w) (i, j)) = eNNRealIdentity v (Matrix.of fun i j => w (i, j)) :=
  rfl

private lemma kroneckerMapEqMatrix (M M' : matrixSymplecticGroup g ℝ) (x y : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g → ℝ) :
    x ⬝ᵥ kroneckerMap (· * ·) M M' *ᵥ y =
      ((Matrix.of fun i j => x (i, j))ᵀ * M * (Matrix.of fun i j => y (i, j)) * M'ᵀ).trace := by
  simp only [dotProduct, mulVec, trace, diag, mul_apply, transpose_apply, of_apply,
    kroneckerMap_apply, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => ?_
  conv_lhs =>
    rw [Finset.sum_comm]
    enter [2, b]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma traceLeCard_3 {κ : Type} [Fintype κ] [DecidableEq κ] (P : Matrix κ κ ℝ)
    (h : P * P = P) : P.trace ≤ Fintype.card κ := by
  have hf : IsIdempotentElem (Matrix.toLin' P) := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ hf).trace]
  have := Submodule.finrank_le (LinearMap.range (Matrix.toLin' P))
  rw [Module.finrank_fintype_fun_eq_card] at this
  exact_mod_cast this

private lemma mIdentity_25 {κ : Type} [Fintype κ] [DecidableEq κ] (M M' : Matrix κ κ ℝ)
    (h : ∀ x y : κ → ℝ, x ⬝ᵥ M *ᵥ y = x ⬝ᵥ M' *ᵥ y) : M = M' := by
  ext a b
  simpa [mulVec_single, single_dotProduct] using h (Pi.single a 1) (Pi.single b 1)

private lemma mulEqZ {𝔩 : Lie g} (h : MatrixMatrixCondition 𝔩) {Z : matrixSymplecticGroup g ℝ} (hZImpl : Z ∈ submoduleInProof_2 𝔩) :
    J (Fin g) ℝ * Zᵀ * J (Fin g) ℝ = Z := by
  have hJImpl : (Rat.castHom ℝ).mapMatrix (J (Fin g) ℚ) = J (Fin g) ℝ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.J, Matrix.one_apply, apply_ite]
  have key : Zᵀ * J (Fin g) ℝ + J (Fin g) ℝ * Z = 0 := by
    change Z ∈ Submodule.span ℝ _ at hZImpl
    induction hZImpl using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      have h₀ := congrArg (Rat.castHom ℝ).mapMatrix (h A hA)
      rw [map_add, map_mul, map_mul, map_zero, hJImpl] at h₀
      simpa [RingHom.mapMatrix_apply, Matrix.transpose_map] using h₀
    | zero => simp
    | add x y _ _ hx hy =>
      rw [transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
    | smul a x _ hx =>
      rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]
  have h₁ : Zᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * Z) := eq_neg_of_add_eq_zero_left key
  rw [Matrix.mul_assoc, h₁, Matrix.mul_neg, ← Matrix.mul_assoc, J_squared, Matrix.neg_mul,
    Matrix.one_mul, neg_neg]

private lemma mulIdentity_792 (e : matrixSymplecticGroup g ℝ → matrixSymplecticGroup g ℝ) (C : matrixSymplecticGroup g ℝ) (hC : C * C = -1)
    (haddImpl : ∀ X Y, e (X + Y) = e X + e Y) (hsmulImpl : ∀ (a : ℝ) X, e (a • X) = a • e X)
    (hcomm : ∀ Y, e (C * Y - Y * C) = C * e Y - e Y * C) (Y : matrixSymplecticGroup g ℝ) :
    e (C * Y * C) = C * e Y * C := by
  have hneg : ∀ X, e (-X) = -e X := fun X => by simpa using hsmulImpl (-1) X
  have key : ∀ M : matrixSymplecticGroup g ℝ,
      C * M * C = -M - (1 / 2 : ℝ) • (C * (C * M - M * C) - (C * M - M * C) * C) := by
    intro M
    have h2 : C * (C * M - M * C) - (C * M - M * C) * C =
        C * C * M - C * M * C - C * M * C + M * (C * C) := by noncomm_ring
    rw [h2, hC]
    simp only [neg_mul, one_mul, mul_neg, mul_one]
    module
  rw [key Y, key (e Y), sub_eq_add_neg, haddImpl, hneg, hneg, hsmulImpl, hcomm, hcomm, ← sub_eq_add_neg]

private lemma mulIdentity_801 {𝔩 : Lie g} (h : MatrixMatrixCondition 𝔩) (e : matrixSymplecticGroup g ℝ → matrixSymplecticGroup g ℝ) (N : ℝ)
    (hnd : ∀ Y ∈ submoduleInProof_2 𝔩, (∀ Z ∈ submoduleInProof_2 𝔩, (Y * Z).trace = 0) → Y = 0)
    (he1 : ∀ Y, e Y ∈ submoduleInProof_2 𝔩) (he2Impl : ∀ Y ∈ submoduleInProof_2 𝔩, e Y = N • Y)
    (hExpIdentity_2 : ∀ Y Z, (e Y * Z).trace = (Y * e Z).trace) (X : matrixSymplecticGroup g ℝ) :
    e (J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ) = J (Fin g) ℝ * (e X)ᵀ * J (Fin g) ℝ := by
  rw [mulEqZ h (he1 X)]
  refine sub_eq_zero.1 (hnd _ (sub_mem (he1 _) (he1 _)) fun Z hZImpl => ?_)
  have hX : (J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ * Z).trace = (X * Z).trace := by
    calc (J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ * Z).trace
        = ((J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ * Z)ᵀ).trace := (trace_transpose _).symm
      _ = (Zᵀ * (J (Fin g) ℝ)ᵀ * X * (J (Fin g) ℝ)ᵀ).trace := by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = ((J (Fin g) ℝ)ᵀ * Zᵀ * (J (Fin g) ℝ)ᵀ * X).trace := by
        rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = (Z * X).trace := by
        simp only [J_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          mulEqZ h hZImpl]
      _ = (X * Z).trace := trace_mul_comm _ _
  rw [Matrix.sub_mul, trace_sub, hExpIdentity_2, hExpIdentity_2, he2Impl Z hZImpl, Matrix.mul_smul, Matrix.mul_smul, trace_smul,
    trace_smul, hX, sub_self]

private lemma matrixEqTrace_7 (τ : Pt g) (hC : ofRealIdentity τ * ofRealIdentity τ = -1) (X Y : matrixSymplecticGroup g ℝ) :
    (Xᵀ * matrixInProof_17 τ * Y * (matrixInProof_17 τ)⁻¹).trace =
      (J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ * (ofRealIdentity τ * Y * ofRealIdentity τ)).trace := by
  have hinv : (matrixInProof_17 τ)⁻¹ = -(ofRealIdentity τ * J (Fin g) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [matrixInProof_17, neg_mul_neg, show J (Fin g) ℝ * ofRealIdentity τ * (ofRealIdentity τ * J (Fin g) ℝ) =
      J (Fin g) ℝ * (ofRealIdentity τ * ofRealIdentity τ) * J (Fin g) ℝ by simp only [Matrix.mul_assoc], hC,
      mul_neg_one, neg_mul, J_squared, neg_neg]
  rw [hinv, matrixInProof_17]
  simp only [mul_neg, neg_mul, neg_neg]
  rw [show Xᵀ * (J (Fin g) ℝ * ofRealIdentity τ) * Y * (ofRealIdentity τ * J (Fin g) ℝ) =
      Xᵀ * J (Fin g) ℝ * (ofRealIdentity τ * Y * ofRealIdentity τ) * J (Fin g) ℝ by simp only [Matrix.mul_assoc],
    trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem cBound_41 (hL1Impl : coefficientNormImpl) (frameInProof_10 : LieSubmoduleCondition) (g : ℕ) (c : ℝ) (R₀ : ℕ) (hR : SiegelOptimalBounds.ContainsSpecialLinearImpl R₀) (hκ : g ≤ R₀) (hc : 0 < c)
    (hcR : c⁻¹ ≤ R₀) : ∃ C : ℝ, C ≤ SiegelOptimalBounds.E 10 R₀ ∧ SiegelOptimalBounds.FlipConditionCondition g c C := by
  have frameInProof_2 := kroneckerMapInProof
  obtain ⟨c₁, b1Impl, hc₁, h₄⟩ := cardFactorial_3 g c hc R₀ hR hκ hcR
  obtain ⟨c₂, b2Impl, hc₂, h₁⟩ := cardFactorial_6 (idealMvPowerSeries_2 g) c₁ hc₁ _ (hR.E 2) (SiegelOptimalBounds.up (SiegelOptimalBounds.cardBound_14 hR hκ)) b1Impl
  rw [SiegelOptimalBounds.addIdentity_3] at b2Impl
  have hc₃ : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  have b3Impl : (min c₁ c₂ ^ 2)⁻¹ ≤ SiegelOptimalBounds.E 4 R₀ := SiegelOptimalBounds.xLeAdd (k := 3) hR (by
    have := SiegelOptimalBounds.minLeR (SiegelOptimalBounds.castLeRBound (k := 3) b1Impl) (SiegelOptimalBounds.castLeRBound b2Impl); repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.sqrtInProof_2 (by with_reducible assumption) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound)
  obtain ⟨_, -, -, h₁'⟩ := cardFactorial_6 (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) (min c₁ c₂ ^ 2) (by positivity) _ (hR.E 4) (SiegelOptimalBounds.up (SiegelOptimalBounds.cardBound_43 hR hκ)) b3Impl
  obtain ⟨C₅, pointSubmoduleLePow, h₅⟩ := hcCardFactorial (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) (min c₁ c₂ ^ 2) (by positivity) _ (hR.E 4) (SiegelOptimalBounds.up (SiegelOptimalBounds.cardBound_43 hR hκ)) b3Impl
  rw [SiegelOptimalBounds.addIdentity_3] at pointSubmoduleLePow
  refine ⟨C₅ * (4 * g ^ 2 + 1), SiegelOptimalBounds.mulLeAdd_6 (k := 9) hR (SiegelOptimalBounds.castLeRBound pointSubmoduleLePow) (by positivity) (by have := SiegelOptimalBounds.cardLeMinpoly 9 hκ; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.sqrtInProof_2 (by with_reducible assumption) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound),
    fun 𝔩 τ N hτ hN hD => ?_⟩
  clear b1Impl b2Impl b3Impl pointSubmoduleLePow hcR hκ hR
  set Q := matrixInProof_17 τ
  obtain ⟨hW, -⟩ := h₄ τ hτ
  obtain ⟨-, hW'⟩ := h₁ _ _ hW
  have hW₃ := (frameInProof_2 (idealMvPowerSeries_2 g) (idealMvPowerSeries_2 g) c₁ Q _ hc₁ hW).1 _ hc₃ (min_le_left _ _)
  have hHWIdentity := (frameInProof_2 (idealMvPowerSeries_2 g) (idealMvPowerSeries_2 g) c₂ Q⁻¹ _ hc₂ hW').1 _ hc₃ (min_le_right _ _)
  have hK := ((frameInProof_2 (idealMvPowerSeries_2 g) (idealMvPowerSeries_2 g) _ Q _ hc₃ hW₃).2 Q⁻¹ _ hHWIdentity).1
  set K := kroneckerMap (· * ·) Q Q⁻¹
  have hKu : IsUnit K.det := (isUnit_iff_isUnit_det K).1 (PosDef.isUnit (h₁' K _ hK).1)
  have hC : ofRealIdentity τ * ofRealIdentity τ = -1 := ((hL1Impl g).1 τ hτ.1).1
  obtain ⟨-, hnd, -, existsMemOfMeasureNeZeroOfAe, -, hFrame_77⟩ := frameInProof_10 g 𝔩 τ hN
  obtain ⟨v, hvImpl⟩ := (existsMemOfMeasureNeZeroOfAe N).1 hD
  have inlInr : (0 : ℝ) < N := by exact_mod_cast hvImpl.1
  obtain ⟨he1, he2Impl, hExpIdentity_2, hBijectiveKerEqSpanEq⟩ := hFrame_77 N v hvImpl
  set V : DerivationConstLinOrdCases g ℝ := v.map (Int.cast : ℤ → ℝ)
  have hVV : V * V = (N : ℝ) • V := by
    refine ext_of_mulVec_single fun b => ?_
    rw [← mulVec_mulVec, smul_mulVec, matrixIdentity_562 V (V *ᵥ _), matrixIdentity_779, he2Impl _ (he1 _)]
    rfl
  have hsym : K * V = Vᵀ * K := by
    refine mIdentity_25 _ _ fun x y => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Vᵀ, vecMul_transpose,
      kroneckerMapEqMatrix, kroneckerMapEqMatrix, hW'.1.eq, matrixEqTrace_7 τ hC,
      matrixEqTrace_7 τ hC, matrixIdentity_562 V x, matrixIdentity_562 V y]
    change (J (Fin g) ℝ * (Matrix.of fun i j => x (i, j))ᵀ * J (Fin g) ℝ *
        (ofRealIdentity τ * eNNRealIdentity V (Matrix.of fun i j => y (i, j)) * ofRealIdentity τ)).trace =
      (J (Fin g) ℝ * (eNNRealIdentity V (Matrix.of fun i j => x (i, j)))ᵀ * J (Fin g) ℝ *
        (ofRealIdentity τ * (Matrix.of fun i j => y (i, j)) * ofRealIdentity τ)).trace
    rw [← mulIdentity_801 hN.2.1 (eNNRealIdentity V) N hnd he1 he2Impl hExpIdentity_2, hExpIdentity_2,
      mulIdentity_792 (eNNRealIdentity V) (ofRealIdentity τ) hC (addIdentity_323 V) (mulSumMulLeftCommEq V) hBijectiveKerEqSpanEq]
  have hadj : K⁻¹ * Vᵀ * K = V := by
    rw [Matrix.mul_assoc, ← hsym, ← Matrix.mul_assoc, nonsing_inv_mul K hKu, Matrix.one_mul]
  have htrImpl : (Vᵀ * K * V * K⁻¹).trace ≤ (4 * g ^ 2 + 1) * (N : ℝ) ^ 2 := by
    have hP : ((N : ℝ)⁻¹ • V) * ((N : ℝ)⁻¹ • V) = (N : ℝ)⁻¹ • V := by
      rw [smul_mul_smul_comm, hVV, smul_smul]
      congr 1
      field_simp
    have h1 := traceLeCard_3 _ hP
    rw [trace_smul, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, smul_eq_mul] at h1
    have h2 : V.trace ≤ N * ((g + g) * (g + g) : ℕ) := by
      rw [inv_mul_le_iff₀ inlInr] at h1
      exact h1
    rw [← hsym, Matrix.mul_assoc K, Matrix.mul_assoc K, trace_mul_comm K, Matrix.mul_assoc,
      nonsing_inv_mul K hKu, Matrix.mul_one, hVV, trace_smul, smul_eq_mul]
    push_cast at h2
    nlinarith
  have hν : (0 : ℝ) < (4 * g ^ 2 + 1) * (N : ℝ) ^ 2 := by positivity
  have hb := h₅ K _ _ {v} hK hν (by rintro A rfl; exact htrImpl) v rfl
    (by change K⁻¹ * Vᵀ * K ∈ _; rw [hadj]; exact Submodule.subset_span ⟨v, rfl, rfl⟩)
  refine ⟨v, fun a b => ?_, hvImpl.2⟩
  calc |(v a b : ℝ)| ≤ C₅ * ((4 * g ^ 2 + 1) * (N : ℝ) ^ 2) := hb a b
    _ = C₅ * (4 * g ^ 2 + 1) * (N : ℝ) ^ 2 := by ring

theorem cBoundImp (hL1Impl : coefficientNormImpl) (frameInProof_10 : LieSubmoduleCondition) : SiegelOptimalBounds.ContainsSpecialLinearCondition_5 := fun g c R₀ hR hκ hc hcR 𝔩 τ N h1 h2 h3 =>
  let ⟨_, b, H⟩ := cBound_41 hL1Impl frameInProof_10 g c R₀ hR hκ hc hcR
  (H 𝔩 τ N h1 h2 h3).imp fun _ h => ⟨fun i j => (h.1 i j).trans
    (mul_le_mul_of_nonneg_right (SiegelOptimalBounds.castLeRBound b) (by positivity)), h.2⟩

end SiegelModularVarieties


