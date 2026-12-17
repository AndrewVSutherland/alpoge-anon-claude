import P.NumberFieldAbc.FixedDegreeInequality.First
import P.NumberFieldAbc.FixedDegreeInequality.Index2

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm modularFormCard
open Arithmetic.AllDegreesForm Arithmetic.RelativeForm
open Arithmetic.One (lead AbsoluteValueMatrixCondition)
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)
open AbcStatement (ht)
open Fintype (card)

section Hyp
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} {φ : Type}

def FactorialRelativeInequalityAt (d : NumberFieldMatrixInfinitePlaceData F s r) (k θ g : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r) (c : 𝓛.γ → F)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (Fin s ⊕ Fin r) F)
    (S : Finset (FinitePlace F)) : Prop :=
  0 < k ∧ 0 < s ∧ 0 < r ∧ s + r ≤ d.K ∧ d.D + 1 ≤ d.T ∧ d.T ≤ d.W ∧ (d.K + 1) ^ d.K ≤ d.W ∧
  r * d.T + 3 ≤ θ + d.y ∧
  20 * k * (d.K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1))) ≤ d.T ∧
  d.W ≤ g ∧ 𝓛.CardNatAbsCondition g ∧ EtalePointTangentFrames 𝓛 c d.x V A ∧ (existsLogCard 0 2 g : ℝ) * (heightImpl c + cfInProof_2 F) ≤ d.J ∧
  ∑ l, ht (d.x l) ≤ d.K * d.J ∧ ¬ MatrixVecMulCondition_2 d.x V (d.J / k) ∧
  (∀ a l, QuotOfSize ((g + 1) ^ 3) (Sum.elim c d.x) (V a l)) ∧
  InfinitePlaceShiftConditionCondition d.K d.D d.W d.x d.J d.u d.infinitePlaceInProof d.κ₁ S ∧
  MatrixDetCondition_13 d.x V (fun w => matrixInProof_138 (d.κ₁ w) (d.u false)) d.ν d.L ∧ (∀ a, d.J / k < d.L a) ∧
  d.t = existsLogCard 0 2 g

def ShapeClsCondition (d : NumberFieldMatrixInfinitePlaceData F s r) (g : ℕ) (ch : ShapeOrderClsShapeData s r φ) : Prop :=
  (∀ f, (ch.shape f).ShiftCondition d.W) ∧
  (∀ κ, κ.ShiftCondition d.W → ∀ τ, ch.shape (ch.cls κ τ) = κ ∧ ch.order (ch.cls κ τ) = τ) ∧
  (∀ j : Fin (s + 1), ((d.fieldIdentity (ch.π j) j).submatrix finSumFinEquiv.symm id).det ≠ 0) ∧
  d.J ≤ existsLogCard 0 2 g * ht (d.x ch.l₁)

def isLocalRingMaximalIdeal (d : NumberFieldMatrixInfinitePlaceData F s r) (S : Finset (FinitePlace F)) : ℝ :=
  -(∑ w ∈ S with (d.κ₁ w).kind = 1, Real.log (w (d.u false)))

def NumberFieldMatrixInfinitePlaceData.mvPolynomialInProof_4 (d : NumberFieldMatrixInfinitePlaceData F s r) [Fintype φ] (ch : ShapeOrderClsShapeData s r φ) (j : Fin (s + 1)) :
    ℝ :=
  -(∑ w : InfinitePlace F, w.mult * ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.matrixInProof_155 ch (d.clsInfinitePlace ch w) j).2 i i)) +
    ∑ᶠ w : FinitePlace F, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.matrixInProof_155 ch (d.clsMatrix ch w) j).2 i i)))
end Hyp

def NumberFieldFinitePlaceCondition_43 (P : ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (φ : Type) [Fintype φ],
    NumberFieldMatrixInfinitePlaceData F s r → ℕ → ℕ → ℕ → ShapeOrderClsShapeData s r φ → Finset (FinitePlace F) → Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (φ : Type) [Fintype φ] (d : NumberFieldMatrixInfinitePlaceData F s r)
    (k θ g : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r) (c : 𝓛.γ → F) V A (S : Finset (FinitePlace F))
    (ch : ShapeOrderClsShapeData s r φ), FactorialRelativeInequalityAt d k θ g 𝓛 c V A S → ShapeClsCondition d g ch → P F s r φ d k θ g ch S

def NumberFieldMatrixCondition_19 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (d : NumberFieldMatrixInfinitePlaceData F s r)
  (V : Matrix (Fin s) (Fin s ⊕ Fin r) F), (∀ l, d.x l ≠ 0) →
  (∀ i j, V i (.inl j) = if i = j then 1 else 0) →
  (∃ C : Matrix (Fin s) (Fin s) F, C.det ≠ 0 ∧ d.ν = matrixInProof_153 d.x V * C) →
  ∃ π : ℕ → Fin (s + r) → Fin s ⊕ Fin r,
    ∀ j : Fin (s + 1), ((d.fieldIdentity (π j) j).submatrix finSumFinEquiv.symm id).det ≠ 0

def CardBoundCondition : Prop := MonotoneConditionCondition → NumberFieldQuotOfSizeCondition (existsLogCard 0 1) → NumberFieldFinitePlaceCondition_43
  fun _ _ _ _ _ _ _ d _ θ g ch _ => (d.cardBound_3 ch).NumberFieldLogHeightCondition d.W d.T θ (existsLogCard 0 2 g)

def CardBoundCondition_4 : Prop := MatrixLeadCondition → NumberFieldFinitePlaceCondition_43
  fun _ _ _ _ _ _ _ d _ _ _ ch _ => ∀ e, (d.cardBound_3 ch).SignIdentityWittVectorCondition (d.finrankEqLogHeight ch e) d.D d.W d.T e d.t

def CardBoundCondition_3 : Prop := MatrixLeadCondition → NumberFieldFinitePlaceCondition_43
  fun _ _ _ _ _ _ _ d _ _ _ ch _ => ∀ e, (d.cardBound_3 ch).FieldIdentitySubmatrixCondition (d.finrankEqLogHeight ch e) (· ≠ 0)

def CardBoundCondition_2 : Prop := MonotoneConditionCondition → NumberFieldQuotOfSizeCondition (existsLogCard 0 1) → MatrixLeadCondition → NumberFieldFinitePlaceCondition_43
  fun _ _ _ _ _ _ _ d _ _ g ch _ => ∀ e,
    (d.cardBound_3 ch).EvalIdentityShapeCondition (d.finrankEqLogHeight ch e) (ht · ≤ existsLogCard 0 2 g * d.J)

def NumberFieldFinitePlaceCondition_12 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (φ : Type) [Fintype φ]
  (d : NumberFieldMatrixInfinitePlaceData F s r) (k θ g : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r) (c : 𝓛.γ → F) V A
  (S : Finset (FinitePlace F)) (ch : ShapeOrderClsShapeData s r φ), FactorialRelativeInequalityAt d k θ g 𝓛 c V A S →
  ShapeClsCondition d g ch → ∀ e i, evalEqZero_4 (fun i => subst c (𝓛.ρ i)) (d.finrankEqLogHeight ch e) i = 0

def InfinitePlaceCardBoundCondition : Prop := AbsoluteValueMatrixCondition → MatrixLeadCondition → NumberFieldFinitePlaceCondition_43
  fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e j (w : InfinitePlace F) i,
    w ((d.cardBound_3 ch).evalIdentity_2 (d.finrankEqLogHeight ch e) j (d.clsInfinitePlace ch w) i) ≤ 1

def FinitePlaceCardBoundCondition : Prop := AbsoluteValueMatrixCondition → MatrixLeadCondition → NumberFieldFinitePlaceCondition_43
  fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e j (w : FinitePlace F) i,
    w ((d.cardBound_3 ch).evalIdentity_2 (d.finrankEqLogHeight ch e) j (d.clsMatrix ch w) i) ≤ 1

def FinrankSizeCondition : Prop := AbsoluteValueMatrixCondition → MatrixLeadCondition → NumberFieldFinitePlaceCondition_43
  fun F _ _ s r _ _ d _ _ _ ch S => ∀ j : Fin (s + 1), isLocalRingMaximalIdeal d S +
    finrank ℚ F * (∑ k : Fin s with k.val < j.val, d.L k +
      ∑ i : Fin (s + r) with j.val ≤ i.val, d.size j i * d.logEvalIff -
      (((s + r) ^ 2 : ℕ) * Real.log 2 + 2 * (s + r + 1) ^ 2 * cfInProof_2 F)) ≤ d.mvPolynomialInProof_4 ch j

def SizeLogCondition : Prop := NumberFieldFinitePlaceCondition_43 fun F _ _ s r _ _ d _ _ _ _ _ => ∀ j : Fin (s + 1),
  d.first ≤ j.val → ∀ R Γ : ℝ, 0 ≤ R → R ≤ 2 * d.K * d.J →
  R + ∑ k : Fin s with k.val < j.val, d.L k +
      ∑ i : Fin (s + r) with j.val ≤ i.val, d.size j i * d.logEvalIff -
      (((s + r) ^ 2 : ℕ) * Real.log 2 + 2 * (s + r + 1) ^ 2 * cfInProof_2 F) ≤ Γ →
  d.J ≤ (d.T - 2 * d.polynomialMvPolynomial_2 j - 1 : ℕ) * Γ - (d.D + 1) * R - 10 * (d.K + 1) ^ 2 * d.J -
    d.existsSubalgebraAlgebraicIndependent j * d.logEvalIff

def FinrankCondition_3 : Prop := AbsoluteValueMatrixCondition → MatrixLeadCondition → FinrankSizeCondition → SizeLogCondition → NumberFieldInfinitePlaceCondition_9 →
  NumberFieldFinitePlaceCondition_43 fun F _ _ s _ _ _ d _ _ _ ch _ => ∀ e (j : Fin (s + 1)), d.first ≤ j.val →
    finrank ℚ F * d.J ≤ infinitePlaceMult_2 ((d.finrankEqLogHeight ch e).β (some j)) (d.clsInfinitePlace ch) (d.clsMatrix ch)

def FinrankCondition_4 : Prop := NumberFieldInfinitePlaceCondition_7 → NumberFieldFinitePlaceCondition_43 fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e,
  finrank ℚ F * d.J ≤ infinitePlaceMult_2 ((d.finrankEqLogHeight ch e).β none) (d.clsInfinitePlace ch) (d.clsMatrix ch)

def NumberFieldFactorialCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k s r W T y g : ℕ) (γ : Type)
  [Fintype γ] (c : γ → F) (J : ℝ), 0 < k → 0 < s → s + r ≤ K → T ≤ W → (K + 1) ^ K ≤ W →
  20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) ≤ T → W ≤ g →
  (existsLogCard 0 2 g : ℝ) * (heightImpl c + cfInProof_2 F) ≤ J → k ≤ g ∧ s + r ≤ g ∧ 0 ≤ J

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Arithmetic.V.GrowthSteps Arithmetic.RelativeForm
open Arithmetic.One (AbsoluteValueMatrixCondition)

theorem infinitePlaceHbalanced (hz : NumberFieldMatrixCondition_11) (hh : NumberFieldRelativeInequalityAt_2)
    (hb : NumberFieldFactorialCondition) (hfc : NumberFieldMatrixCondition_19) (hn : CardBoundCondition) (hfi : CardBoundCondition_4)
    (hu : CardBoundCondition_3) (he : CardBoundCondition_2) (hrel : NumberFieldFinitePlaceCondition_12) (hinf : InfinitePlaceCardBoundCondition)
    (hfin : FinitePlaceCardBoundCondition) (heightOneSpectrum_6 : FinrankCondition_3) (hg : FinrankSizeCondition) (hm : SizeLogCondition)
    (hx : NumberFieldInfinitePlaceCondition_9) (hend : FinrankCondition_4) (hMulEqZero_10 : NumberFieldInfinitePlaceCondition_7) : ArithmeticFixedDegreeCondition_6 := by
  intro hF hB hBD hQ hP hD hC F _ _ K k s r D W T θ y g 𝓛 c x V A J u infinitePlaceInProof κ₁ S ν L hk hs hK hbalanced
    hTSubsetIcc hKW hθ hT hTotalDegreeLeG hL isIntegralInProof_181 hJImpl hxJ hsvImpl hAevalIdentity_26 hUnivEqCardLeUniv hminImpl hPowBound_81
  obtain ⟨hKLeG, hsg, hJ0Impl⟩ := hb F K k s r W T y g 𝓛.γ c J hk hs hK hTSubsetIcc hKW hT hTotalDegreeLeG hJImpl
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact absurd (hz F s x V (J / k) hs (div_nonneg hJ0Impl (Nat.cast_nonneg _)) isIntegralInProof_181.ne_zero isIntegralInProof_181.dual)
      hsvImpl
  obtain ⟨l₁, hl₁⟩ := hh hF hBD hQ F k s r g 𝓛 c x V A J hk hs hKLeG hsg isIntegralInProof_181 hAevalIdentity_26 hJImpl hsvImpl
  let d : NumberFieldMatrixInfinitePlaceData F s r := ⟨K, D, W, T, y, existsLogCard 0 2 g, J, x, ν, L, u, infinitePlaceInProof, κ₁⟩
  obtain ⟨π, hπ⟩ := hfc F s r d V isIntegralInProof_181.ne_zero isIntegralInProof_181.dual hminImpl.1
  obtain ⟨φ, hφ, κ, τ, hcard, hValueNeZero_21, hsurj⟩ := hC s r K W hs hK hKW
  classical
  have hInlIdentity_17 : (⟨0, false, 0, .inl ⟨0, hs⟩⟩ : DepTauCardDepData (Fin s ⊕ Fin r)).ShiftCondition W :=
    ⟨fun _ => by simp, fun _ => rfl, fun h => absurd h (by simp)⟩
  have hNeInProof : Nonempty φ := ⟨(hsurj _ hInlIdentity_17 fun _ => finSumFinEquiv.symm).choose⟩
  let cls : DepTauCardDepData (Fin s ⊕ Fin r) → (Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) → φ :=
    fun κ' τ' => if h : κ'.ShiftCondition W then (hsurj κ' h τ').choose else Classical.choice hNeInProof
  let ch : ShapeOrderClsShapeData s r φ := ⟨π, l₁, κ, τ, cls⟩
  have hp : FactorialRelativeInequalityAt d k θ g 𝓛 c V A S :=
    ⟨hk, hs, hr, hK, hbalanced, hTSubsetIcc, hKW, hθ, hT, hTotalDegreeLeG, hL, isIntegralInProof_181, hJImpl, hxJ, hsvImpl, hAevalIdentity_26, hUnivEqCardLeUniv, hminImpl, hPowBound_81,
      rfl⟩
  have hc : ShapeClsCondition d g ch := by
    refine ⟨hValueNeZero_21, fun κ' h τ' => ?_, hπ, hl₁⟩
    have hAevalIdentity_7 : cls κ' τ' = (hsurj κ' h τ').choose := by
      have h' : κ'.ShiftCondition W := h
      simp only [cls]
      split_ifs
      rfl
    show κ (cls κ' τ') = κ' ∧ τ (cls κ' τ') = τ'
    rw [hAevalIdentity_7]
    exact (hsurj κ' h τ').choose_spec
  refine ⟨φ, hφ, d.cardBound_3 ch, hcard, hn hF hQ F s r φ d k θ g 𝓛 c V A S ch hp hc, fun e =>
    ⟨d.finrankEqLogHeight ch e, d.clsInfinitePlace ch, d.clsMatrix ch, rfl,
      hfi hD F s r φ d k θ g 𝓛 c V A S ch hp hc e, hu hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      he hF hQ hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hrel F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hinf hP hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hfin hP hD F s r φ d k θ g 𝓛 c V A S ch hp hc e, fun j hj => ?_⟩⟩
  cases j with
  | none => exact hend hMulEqZero_10 F s r φ d k θ g 𝓛 c V A S ch hp hc e
  | some j' => exact heightOneSpectrum_6 hP hD hg hm hx F s r φ d k θ g 𝓛 c V A S ch hp hc e j' (hj j' rfl)

end Arithmetic.FixedDegree

end

namespace Arithmetic.FixedDegree
open Arithmetic.V.GrowthSteps

def ArithmeticFixedDegreeCondition_26 : Prop := MonotoneConditionCondition → SizeLogCondition

end Arithmetic.FixedDegree

namespace Arithmetic.FixedDegree
open Arithmetic.V.GrowthSteps

def ArithmeticFixedDegreeCondition_22 : Prop := MonotoneConditionCondition → InfinitePlaceCardBoundCondition

def ArithmeticFixedDegreeCondition_50 : Prop := MonotoneConditionCondition → FinrankSizeCondition

def FinrankConditionCondition : Prop := MonotoneConditionCondition → FinrankCondition_3

end Arithmetic.FixedDegree

namespace Arithmetic.FixedDegree

theorem arithmeticFixedDegree_15 (hz : NumberFieldMatrixCondition_11) (hh : NumberFieldRelativeInequalityAt_2)
    (hb : NumberFieldFactorialCondition) (hfc : NumberFieldMatrixCondition_19) (hn : CardBoundCondition) (hfi : CardBoundCondition_4)
    (hu : CardBoundCondition_3) (he : CardBoundCondition_2) (hrel : NumberFieldFinitePlaceCondition_12) (hinf : ArithmeticFixedDegreeCondition_22)
    (hfin : FinitePlaceCardBoundCondition)
    (heightOneSpectrum_6 : FinrankConditionCondition) (hg : ArithmeticFixedDegreeCondition_50) (hm : ArithmeticFixedDegreeCondition_26) (hx : NumberFieldInfinitePlaceCondition_9)
    (hend : FinrankCondition_4) (hMulEqZero_10 : NumberFieldInfinitePlaceCondition_7) : ArithmeticFixedDegreeCondition_6 := fun hF =>
  infinitePlaceHbalanced hz hh hb hfc hn hfi hu he hrel
    (hinf hF) hfin (heightOneSpectrum_6 hF) (hg hF) (hm hF) hx hend hMulEqZero_10 hF

end Arithmetic.FixedDegree

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps Arithmetic.RelativeForm
open AbcStatement (ht logarithmicRadical)

def NumberFieldFinrankCondition_214 (r n C B : ℕ) : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F]
  [NumberField F]
  [Algebra k F], finrank k F = r → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical x + Real.log |(discr F : ℝ)| / finrank ℚ F) + C *
      logFinrank B k

def FactorialCondition_16 : Prop := ∀ r n : ℕ,
  NumberFieldFinrankCondition_214 r n (2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))
    (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))

def FactorialConditionCondition_14 : Prop := NumberFieldLogFinrankCondition → MonotoneConditionCondition → NumberFieldCardCondition_2 → (∀ d, NumberFieldHeightCondition_2 d (existsLogCard d
  3)) →
  NumberFieldFinrankCondition_26 → NumberFieldFinrankCondition_24 → FactorialCondition_16

theorem sharpInequalityFixedDegree_3 (h : FactorialCondition_16) : SharpInequalityFixedDegree := fun d n F _ _ hF x h₀ h₁ => by
  have := h d n ℚ F hF x h₀ h₁
  rw [hF] at this
  simpa [logFinrank, cfInProof, discr_rat] using this

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
  Arithmetic.RelativeForm
open AbcStatement (ht logarithmicRadical)

def arithmeticFixedDegree_3 (d : ℕ) : ℕ := 8 * (d + 3) + 1460 * (d + 11)

def arithmeticFixedDegree_5 (d L : ℕ) : ℕ := existsLogCard d 3 (2 ^ 2 ^ (L + 8 * (d + 3)))

def finrankBound_11 (d n L : ℕ) : ℕ := factorialInProof_16 (Arithmetic.One.factorialInProof_3 d ^ 3) (2 * (n + 2)) (L + 8
  * (d + 3)) d

def finrankBound_23 (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => existsLogCard d 3 (2 ^ 2 ^ L)
  | s + 1, L => 2 ^ 2 ^ finrankBound_11 d n L * (arithmeticFixedDegree_5 d L + 1) ^ (d + 1) *
      finrankBound_23 d n s (L + arithmeticFixedDegree_3 d)

def maxFinrankBound (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | s + 1, L => max (2 ^ finrankBound_11 d n L) (maxFinrankBound d n s (L + arithmeticFixedDegree_3 d))

def ArithmeticFixedDegreeCondition_44 : Prop := ∀ (σ : Type) (r : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (g g' : ℕ), g ≤ g' → 𝓛.CardNatAbsCondition g →
  𝓛.CardNatAbsCondition g'

def NumberFieldHeightCondition_6 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d : ℕ), ∃ (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin d) 0)
  (c : 𝓛.γ → k),
  𝓛.s = d ∧ 𝓛.CardNatAbsCondition 0 ∧ heightImpl c = 1 ∧ ∀ a, LamAevalCondition 𝓛 c a

def ArithmeticFixedDegreeCondition_8 : Prop := ∀ d b : ℕ, b ≤ existsLogCard d 3 b

def ArithmeticFixedDegreeCondition_28 : Prop := ∀ d b b' : ℕ, b ≤ b' → existsLogCard d 3 b ≤ existsLogCard d 3 b'

def ArithmeticFixedDegreeCondition_36 : Prop := ∀ d L : ℕ, (arithmeticFixedDegree_5 d L + 2) ^ (d + 3) ≤ 2 ^ 2 ^ (L + arithmeticFixedDegree_3 d)

def NumberFieldFinrankCondition_27 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra
  k F]
  (d n L s : ℕ) (x₀ : F) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  𝓛.s = s + 1 → 𝓛.CardNatAbsCondition (2 ^ 2 ^ L) → LamAevalCondition 𝓛 c (lmulCharpoly k d x₀) → d + n + 2 ≤ L →
  ht x₀ / (n + 2) ≤ integralIdentityCoeffIdentity x₀ →
  (2 ^ 2 ^ finrankBound_11 d n L : ℕ) * (heightImpl c + logFinrank (2 ^ finrankBound_11 d n L) k) ≤
    ht x₀ →
  ∃ (renameInProof_8 : IsAlgClosedCharZeroCondition_2 (Fin d) 0) (c' : renameInProof_8.γ → k), renameInProof_8.s = s ∧ renameInProof_8.CardNatAbsCondition (2 ^ 2 ^ (L + arithmeticFixedDegree_3 d)) ∧
    LamAevalCondition renameInProof_8 c' (lmulCharpoly k d x₀) ∧ heightImpl c' ≤ ((arithmeticFixedDegree_5 d L + 1) ^ (d + 1) : ℕ) *
      heightImpl c

def NumberFieldFinrankCondition_162 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
  [Algebra k F]
  (d n s L : ℕ) (x₀ : F) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  𝓛.s = s → 𝓛.CardNatAbsCondition (2 ^ 2 ^ L) → LamAevalCondition 𝓛 c (lmulCharpoly k d x₀) → d + n + 2 ≤ L →
  ht x₀ / (n + 2) ≤ integralIdentityCoeffIdentity x₀ →
  (finrankBound_23 d n s L : ℝ) * (heightImpl c + logFinrank (maxFinrankBound d n s L) k) ≤ ht x₀ → False

def NumberFieldLogarithmicRadical_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (x₀ : F) (Y : ℝ), 0 ≤
  Y →
  (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) + Y < ht x₀ →
  ht x₀ / (n + 2) ≤ integralIdentityCoeffIdentity x₀ ∧ Y < ht x₀

def FinrankBoundCondition_4 : Prop := ∀ r n : ℕ,
  NumberFieldFinrankCondition_214 r n (2 * finrankBound_23 r n r (r + n + 2)) (maxFinrankBound r n r (r + n + 2))

def FinrankBoundCondition_2 : Prop := ∀ d n s L : ℕ,
  finrankBound_23 d n s L ≤ 2 ^ 2 ^ (finrankBound_11 d n (L + (s + 1) * arithmeticFixedDegree_3 d) + s + 2)

def FinrankBoundCondition_3 : Prop := ∀ d n s L : ℕ, maxFinrankBound d n s L ≤ 2 ^ finrankBound_11 d n (L + s *
  arithmeticFixedDegree_3 d)

def FinrankBoundFactorialCondition : Prop := ∀ d n : ℕ, 1 ≤ d →
  finrankBound_11 d n (d + n + 2 + (d + 1) * arithmeticFixedDegree_3 d) + d + 3 ≤ (d + 3).factorial ^ 160 * (n
    + 2) ^ 2

def ArithmeticFixedDegreeCondition_38 : Prop := MonotoneConditionCondition → ArithmeticFixedDegreeCondition_8
def ArithmeticFixedDegreeCondition_31 : Prop := MonotoneConditionCondition → ArithmeticFixedDegreeCondition_28
def ArithmeticFixedDegreeCondition_33 : Prop := MonotoneConditionCondition → ArithmeticFixedDegreeCondition_36
def ArithmeticFixedDegreeCondition_4 : Prop := NumberFieldLogFinrankCondition → NumberFieldCardCondition_2 → NumberFieldFinrankCondition_24 → ArithmeticFixedDegreeCondition_8 → ArithmeticFixedDegreeCondition_36 →
  ArithmeticFixedDegreeCondition_44 → NumberFieldFinrankCondition_27
def FactorialConditionCondition_15 : Prop := NumberFieldLogFinrankCondition → ArithmeticFixedDegreeCondition_8 → NumberFieldFinrankCondition_27 → (∀ d, NumberFieldHeightCondition_2 d (existsLogCard d 3)) →
  NumberFieldFinrankCondition_26 → NumberFieldFinrankCondition_162
def FactorialConditionCondition_12 : Prop := NumberFieldLogFinrankCondition → NumberFieldHeightCondition_6 → ArithmeticFixedDegreeCondition_44 → NumberFieldLogarithmicRadical_2 →
  NumberFieldFinrankCondition_162 →
  FinrankBoundCondition_4
def FactorialConditionCondition_3 : Prop := ArithmeticFixedDegreeCondition_28 → ArithmeticFixedDegreeCondition_36 → FinrankBoundCondition_2
def FactorialConditionCondition_16 : Prop := NumberFieldLogFinrankCondition → FinrankBoundCondition_4 → FinrankBoundCondition_2 → FinrankBoundCondition_3 →
  FinrankBoundFactorialCondition →
  FactorialCondition_16

end Arithmetic.FixedDegree

end
