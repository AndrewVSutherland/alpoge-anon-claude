module
public import P.GaloisPrimeEstimates.WitnessPrimePowers.NeZeroLeRflOfApplyPhiData
public import P.GaloisPrimeEstimates.ResidueVariableParts.ValuationCondition
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv2
public import P.GaloisPrimeEstimates.WitnessPrimePowers.InrLast
public import P.GaloisPrimeEstimates.WitnessPrimePowers.CardBound
public import P.GaloisPrimeEstimates.WitnessPrimePowers.AddLeExp

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CoeffCondition
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def inlInr_79 {κ : Type} {Ps : Finset (valuationSubringInProof L)} (σ : L ≃ₐ[ℚ] L) (n : ℕ) : QuantitativeCarrier κ Ps n → Prop
  | Sum.inl _ => True
  | Sum.inr x => σ ≠ 1 ∧ x.2.2 ≠ Fin.last (2 * n)

open Classical in
theorem existsNeZeroLeRfl_7 (cH c₂ cF : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → DepTauCardDepData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.MulSemiringActionCarrier sc (q α) (fun τ' => (leRfl_2 σ (g.leRfl (iA α) (tA α)) (S α) τ').of_applyInProof))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (V : ∀ α, MixedSampleSpace → Θ α) (Ps : Finset (valuationSubringInProof L)) (s : κ → valuationSubringInProof L → ℝ),
      NeZeroSubmoduleExpIdentityPhiData w c sc g σ iA tA S q X V Ps s →
    ∀ sc₂ : UltrafilterTendstoAtTopRepData, QuantitativeCondition_2 w sc sc₂ g c₂ cF → ∀ sc₁ : UltrafilterTendstoAtTopRepData,
      (sc₁.ω = sc.ω ∧ sc₁.n = sc.n ∧ sc₁.lo = sc.lo ∧ sc₁.Y = sc.Y) → sc₁.T = sc₂.T → sc₁.τ = sc₂.τ →
      sc₁.e = (sc₂.T ^ (c₂ + 10))⁻¹ → sc.e ≤ sc₁.e → sc.G ≤ sc₁.G → sc₂.T ^ 3 * sc₁.G ≤ sc₂.G →
      Real.log (sc₁.G / sc₁.e) ≤ sc₂.T →
      (∀ (lab : L ≃ₐ[ℚ] L) (a : ℕ → ℝ → ℝ≥0) (N : ℕ) [NeZero N], MeasurableCondition sc.n a →
        (logLeFloor g sc.T).LamCondition a → (∀ m μ, a m μ ≤ 1) → sc.Y ^ sc.n * (g.β * sc₂.T) ^ cH ≤ N →
        (Fintype.card w.D : ℝ) * Real.log N ≤ sc₂.T →
        ∃ J' : w.AtTopMeasureCondition sc₁ lab N a, ∀ X', IsUniformLocal X' → w.IsHomogeneousSubalgebraCondition (J'.Y X') (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) sc₁.e) →
      ∀ (_ : ∀ γ : QuantitativeCarrier κ Ps sc.n, NeZero (elimFind (Ps := Ps) g sc.T sc.n q γ)),
      ∃ Λ : w.FamImpl sc₂ (QuantitativeCarrier κ Ps sc.n) (elimFind (Ps := Ps) g sc.T sc.n q) (inlLeRfl g σ sc.n iA tA S)
          (sc₂.T ^ 5)⁻¹,
        (∀ α (X' : MixedSampleSpace → expIdentity w.D (q α)), Λ.part (Sum.inl α) X' = w.pderivIdentity (J α) X') ∧
        (∀ (p : Ps) (α : κ), Λ.part (Sum.inr (p, α, Fin.last (2 * sc.n))) = 0) ∧
        ∀ x (X' : MixedSampleSpace → expIdentity w.D (elimFind (Ps := Ps) g sc.T sc.n q (Sum.inr x))), IsUniformLocal X' →
          ∃ y : (L ≃ₐ[ℚ] L) → w.W.M.F, Λ.part (Sum.inr x) X' = boxSum Finset.univ y ∧
            ∀ τ', y τ' = 0 ∨ (IsPolarToInvariants (y τ') ∧ w.IsHomogeneousSubalgebraCondition (y τ') (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) sc₁.e) := by
  obtain ⟨c₀, hc₀⟩ := CardEqNatCardHundredTheory.cardBound_108 (L := L) cH c₂ cF
  refine ⟨c₀, fun c hc w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s h sc₂ hI sc₁ h₁ hT₁ hτ₁ he₁ hee liftInProof_38 hG₂
    differentiableOnEqExp matrixInProof_954 hNeInProof => ?_⟩
  haveI := hNeInProof
  have hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T := fun α => (J α 1).hCardBound
  obtain ⟨prodMulDistribHprod, hCardBound_12, hcard, hdT⟩ := hc₀ c hc w sc g σ κ iA tA S q Θ X V Ps s h hq sc₂ hI
  clear hc₀
  obtain ⟨⟨hω₂, hn₂, -, hPowBound_84, hT₂⟩, he₂, ⟨hτ₂, -, -⟩, -, -, hLevelEqBy_3⟩ := hI
  obtain ⟨hω₁, hn₁, hClog, hCoeffMemExpBound_2⟩ := h₁
  have hW₂ : w.AlgebraMapCondition_4 c₂ sc₂ (logLeFloor g sc.T) sc₂.T := hLevelEqBy_3.2
  have hω : w.subalgebraInProof sc₂.ω := hW₂.2.1.subalgebraInProof_10
  have hW : w.AlgebraMapCondition_4 c sc g sc.T := h.logBound.2
  have hAlgebraMapLeT : w.algebraMapInProof ^ 10 ≤ sc.T := hW.2.2
  let inrInProof_2 : Finset (QuantitativeCarrier κ Ps sc.n × (L ≃ₐ[ℚ] L)) := Finset.univ.filter fun i => inlInr_79 σ sc.n i.1
  have ha0 : ∀ i ∉ inrInProof_2, inlLeRfl g σ sc.n iA tA S i = 0 := by
    rintro ⟨γ, τ'⟩ hi
    have hi' : ¬ inlInr_79 σ sc.n γ := fun hl => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
    rcases γ with α | x
    · exact (hi' trivial).elim
    · by_cases hσ : σ = 1
      · simp [inlLeRfl, hσ]
      · have hj : x.2.2 = Fin.last (2 * sc.n) := by
          by_contra hj
          exact hi' ⟨hσ, hj⟩
        obtain ⟨p, α, j⟩ := x
        simp only at hj
        subst hj
        exact ValLastIfFalseTheory.inrLast σ iA tA S h.depth p α τ'
  have hT : sc.T ≤ sc₁.T := by
    rw [hT₁, hT₂]
    exact le_self_pow₀ (by linarith [sc.tEqLeSelfPowLe]) (by norm_num)
  have hJlImpl : ∀ α τ', ∃ J' : w.AtTopMeasureCondition sc₁ τ' (q α) ((leRfl_2 σ (g.leRfl (iA α) (tA α)) (S α) τ').of_applyInProof),
      J'.Y = (J α τ').Y := fun α τ' =>
    PairMemDomUpperData.AtTopMeasureCondition.tendstoDistinct w (J α τ') hω₁ hn₁ hClog hCoeffMemExpBound_2 hT hee liftInProof_38 (by rw [hτ₁]; exact hτ₂)
      (by rw [hτ₁, hCoeffMemExpBound_2, hn₁]; exact prodMulDistribHprod α)
  have hInlIdentity_7 : ∀ (x : Ps × κ × Fin (2 * sc.n + 1)) (τ' : L ≃ₐ[ℚ] L),
      ∃ J' : w.AtTopMeasureCondition sc₁ τ' (elimFind (Ps := Ps) g sc.T sc.n q (Sum.inr x)) (inlLeRfl g σ sc.n iA tA S (Sum.inr x, τ')),
        ∀ X', IsUniformLocal X' → w.IsHomogeneousSubalgebraCondition (J'.Y X') (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) sc₁.e := fun x τ' =>
    matrixInProof_954 τ' _ _ (ValLastIfFalseTheory.measurableCondition_28 σ iA tA S h.depth sc.nBound x τ')
      (ValLastIfFalseTheory.inrOfApply σ iA tA S sc.T x τ') (ValLastIfFalseTheory.inrInProof_15 σ iA tA S x τ')
      (hCardBound_12 x).1 (hCardBound_12 x).2
  let quantitativeCarrier : ∀ (γ : QuantitativeCarrier κ Ps sc.n) (τ' : L ≃ₐ[ℚ] L),
      w.AtTopMeasureCondition sc₁ τ' (elimFind (Ps := Ps) g sc.T sc.n q γ) (inlLeRfl g σ sc.n iA tA S (γ, τ')) := fun γ τ' =>
    Sum.rec (motive := fun γ => w.AtTopMeasureCondition sc₁ τ' (elimFind (Ps := Ps) g sc.T sc.n q γ) (inlLeRfl g σ sc.n iA tA S (γ, τ')))
      (fun α => (hJlImpl α τ').choose) (fun x => (hInlIdentity_7 x τ').choose) γ
  let matrixMorGt : ∀ i : inrInProof_2, w.AtTopMeasureCondition sc₁ i.1.2 (elimFind (Ps := Ps) g sc.T sc.n q i.1.1) (inlLeRfl g σ sc.n iA tA S i.1) :=
    fun i => quantitativeCarrier i.1.1 i.1.2
  have hlive : (inrInProof_2.card : ℝ) ≤ sc.T ^ 5 := by
    have h1 : inrInProof_2.card ≤ Fintype.card (QuantitativeCarrier κ Ps sc.n) * Fintype.card (L ≃ₐ[ℚ] L) := by
      rw [← Fintype.card_prod]; exact Finset.card_le_univ _
    calc (inrInProof_2.card : ℝ) ≤ (Fintype.card (QuantitativeCarrier κ Ps sc.n) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) := by exact_mod_cast h1
      _ ≤ sc.T ^ 5 := by push_cast; linarith [hcard]
  obtain ⟨hε, he, hN, hG, hPrimrecSuccIdentity, ho, hc⟩ := OneDivLeOneDivOfLeInvAntiTheory.addLeExp sc.tEqLeSelfPowLe hT₂ he₁ he₂ sc₂.addLeLog hlive
    hdT hAlgebraMapLeT (by linarith [sc₁.maxBound, sc₁.tEqLeSelfPowLe]) hG₂
  have hst : ∀ i : QuantitativeCarrier κ Ps sc.n × (L ≃ₐ[ℚ] L), MeasurableCondition sc₂.n (inlLeRfl g σ sc.n iA tA S i) := by
    rintro ⟨γ | x, τ'⟩
    · rw [hn₂]; exact (J γ τ').of_applyInProof
    · rw [hn₂]; exact ValLastIfFalseTheory.measurableCondition_28 σ iA tA S h.depth sc.nBound x τ'
  obtain ⟨Λ, nonnegativeLeMax, hzeroImpl⟩ := PairMemDomUpperData.FamImpl.partEqZero w (sc := sc₂) (sc' := sc₁) inrInProof_2 ha0 matrixMorGt hω (hT₁ ▸ hc)
    (hω₁.trans hω₂.symm) (hn₁.trans hn₂.symm) hτ₁ (hCoeffMemExpBound_2.trans hPowBound_84.symm) hT₁.ge hst hε he differentiableOnEqExp hN hG hPrimrecSuccIdentity
    (by rw [hT₁]; exact ho)
  refine ⟨Λ, fun α X' => ?_, fun p α => hzeroImpl _ fun τ' => ?_, fun x X' hX' => ?_⟩
  · refine (nonnegativeLeMax (Sum.inl α) X').trans ?_
    unfold PairMemDomUpperData.spanUniv_11 PairMemDomUpperData.pderivIdentity
    refine congrArg (boxSum Finset.univ) (funext fun τ' => ?_)
    rw [dif_pos (show (Sum.inl α, τ') ∈ inrInProof_2 from Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩)]
    exact congrFun (hJlImpl α τ').choose_spec X'
  · exact fun hm => ((Finset.mem_filter.mp hm).2 : σ ≠ 1 ∧ _ ≠ _).2 rfl
  · rw [show Λ.part (Sum.inr x) X' = w.spanUniv_11 inrInProof_2 matrixMorGt (Sum.inr x) X' from nonnegativeLeMax _ X']
    unfold PairMemDomUpperData.spanUniv_11
    refine ⟨_, rfl, fun τ' => ?_⟩
    by_cases hm : (Sum.inr x, τ') ∈ inrInProof_2
    · right
      simp only [dif_pos hm]
      exact ⟨(matrixMorGt ⟨_, hm⟩).topInProof_2 X' hX', (hInlIdentity_7 x τ').choose_spec X' hX'⟩
    · left
      simp only [dif_neg hm]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CoeffCondition
