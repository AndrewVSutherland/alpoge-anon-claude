import P.SiegelModularVarieties.LieNormalizers.Base
import P.SiegelModularVarieties.AnalyticGerms.MatrixMatrixCondition
import P.SiegelModularVarieties.AnalyticGerms.AlgebraicIndependentIdentity

set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.CountImpl
open Matrix Complex IsAlgebraicSubringCondition

variable {g : ℕ}

theorem mulIff_56 {n : Type} (τ : Pt g) (Z : Matrix (idealMvPowerSeries_2 g) n ℂ) : matrixInProof_36 τ * Z = 0 ↔ matrixInProof_45 τ * Z = 0 := by
  have e1 : matrixInProof_45 τ = fromRows (1 : Pt g) (0 : Pt g) * matrixInProof_36 τ := by
    simp [matrixInProof_45, matrixInProof_36, fromRows_mul_fromCols]
  have e2 : matrixInProof_36 τ = fromCols (1 : Pt g) (0 : Pt g) * matrixInProof_45 τ := by
    simp [matrixInProof_45, matrixInProof_36, fromCols_mul_fromBlocks]
  exact ⟨fun h => by rw [e1, Matrix.mul_assoc, h, Matrix.mul_zero],
    fun h => by rw [e2, Matrix.mul_assoc, h, Matrix.mul_zero]⟩

theorem mulIff_73 {n : Type} (τ : Pt g) (Z : Matrix n (idealMvPowerSeries_2 g) ℂ) :
    Z * matrixInProof_37 τ = 0 ↔ Z * (1 - matrixInProof_45 τ) = 0 := by
  have e0 : 1 - matrixInProof_45 τ = fromBlocks 0 τ 0 1 := by
    rw [sub_eq_iff_eq_add, ← fromBlocks_one, matrixInProof_45, fromBlocks_add]
    simp
  have e1 : 1 - matrixInProof_45 τ = matrixInProof_37 τ * fromCols (0 : Pt g) (1 : Pt g) := by
    rw [e0, matrixInProof_37, fromRows_mul_fromCols]
    simp
  have e2 : matrixInProof_37 τ = (1 - matrixInProof_45 τ) * fromRows (0 : Pt g) (1 : Pt g) := by
    rw [e0, matrixInProof_37, fromBlocks_mul_fromRows]
    simp
  exact ⟨fun h => by rw [e1, ← Matrix.mul_assoc, h, Matrix.zero_mul],
    fun h => by rw [e2, ← Matrix.mul_assoc, h, Matrix.zero_mul]⟩

theorem sEqStep (v : DerivationConstLinOrdCases g ℂ) (τ : Pt g) : DifferentiableOnIccCondition v τ ↔ intermediateFieldAlgebraicClosure (matrixInProof_174 fun e => v e.1 e.2) (matrixInProof_45 τ) := by
  have h : ∀ Y : matrixSymplecticGroup g ℂ, matrixInProof_36 τ * Y * matrixInProof_37 τ = 0 ↔ matrixInProof_45 τ * Y * (1 - matrixInProof_45 τ) = 0 := fun Y => by
    rw [mulIff_73, Matrix.mul_assoc, mulIff_56, Matrix.mul_assoc]
  refine forall_congr' fun Y => ?_
  rw [h, h, mulIff_56, mulIff_56, mulIff_73, mulIff_73]
  rfl

theorem closureMembership_7 (ha : SummableAnalyticAtCondition) (M : ℕ) (hM : 0 < M) {K : ℕ} (w : Fin K → Fin g → ℤ)
    (hw : ∀ j a, ((2 * M : ℕ) : ℤ) ∣ w j a) {c : ℝ} (hc : 0 < c) (i : toLexInProof g M) :
    ∃ F : (Fin K → ℂ) → ℂ, (∀ ζ, F (ofRealIdentity_5 ζ) = spanBound M (rankLeMinpoly w ζ) i) ∧
      ∀ q ∈ closure (ofRealIdentity_5 '' {ζ | SubmoduleCondition c (rankLeMinpoly w ζ)}), AnalyticAt ℂ F q := by
  let a : Fin g → ℚ := fun j => -(((i (.inr j) : ℕ) : ℚ) / M)
  let b : Fin g → ℚ := fun j => ((i (.inl j) : ℕ) : ℚ) / M
  obtain ⟨F, h1, h2⟩ := subgroupInProof_8.algebraicIndependentIdentity ha M hM w hw (fun j => ((i (.inr j) : ℕ) : ℤ))
    (fun n => ex ((∑ j, (n j + a j) * b j - (∑ j, a j * b j) / 2 : ℚ) : ℂ)) (fun n => by
      generalize (∑ j, (n j + a j) * b j - (∑ j, a j * b j) / 2 : ℚ) = x
      rw [ex, Complex.norm_exp]
      simp) c hc
  refine ⟨F, fun ζ => (h1 ζ).trans (tsum_congr fun n => ?_), h2⟩
  simp only [ex, ← Complex.exp_add]
  congr 1
  simp only [a, b, dotProduct, sub_eq_add_neg]
  push_cast
  ring

theorem valuationCondition_70 {c : ℝ} (hc : 0 < c) {τ : Pt g} (h : MatrixIsSymmHermiteHermiteData c τ) : ValuationCondition c c⁻¹ (c * c) τ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1.1, fun a b => (h5 a b).trans (by norm_num), fun m => le_trans ?_ (h4 m),
    fun a => (τ a a).im, fun a => hc.trans_le (h2 a), fun a b => ?_, fun m => (h4 m).trans_eq ?_⟩
  · rw [mul_assoc, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_right (h2 a) (sq_nonneg _)) hc.le
  · rw [le_inv_mul_iff₀ hc]
    exact h3 a b
  · simp only [dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum, mul_assoc]

theorem matrixIff_37 (d : countInProof_3 g → ℂ) (τ : Pt g) :
    DifferentiableOnIccCondition (Matrix.of fun x y => d (x, y)) τ ↔ intermediateFieldAlgebraicClosure (matrixInProof_174 d) (matrixInProof_45 τ) := sEqStep _ _

theorem matrixIff_35 (v : DerivationConstLinOrdCases g ℤ) (τ : Pt g) :
    DifferentiableOnIccCondition (v.map (Int.cast : ℤ → ℂ)) τ ↔ intermediateFieldAlgebraicClosure (matrixInProof_174 fun e => ((v e.1 e.2 : ℤ) : ℂ)) (matrixInProof_45 τ) :=
  sEqStep _ _

theorem metricMembership_2 (Q : Pt g → Prop) (v : DerivationConstLinOrdCases g ℤ) (p : Pt g)
    (h : ValuationAlgebraMapNatTraceDualData (fun d τ => Q τ ∧ intermediateFieldAlgebraicClosure (matrixInProof_174 d) (matrixInProof_45 τ)) (fun e => v e.1 e.2) p) :
    ∃ (τ : ℂ → Pt g) (w : ℂ → DerivationConstLinOrdCases g ℂ),
      MetricBallCondition τ ∧ OpensDifferentiableAtToMulData (existsNeZeroInjective w) ∧ τ 0 = p ∧ w 0 = v.map (Int.cast : ℤ → ℂ) ∧ MvPolynomialMetricCondition 1 (existsNeZeroInjective w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, (τ t ∈ pNeEval g ∧ Q (τ t)) ∧ DifferentiableOnIccCondition (w t) (τ t) := by
  obtain ⟨τ, d, h1, h2, h3, h4, h5, h6Impl, h7⟩ := h
  have he : existsNeZeroInjective (fun t => Matrix.of fun x y => d t (x, y)) = d := rfl
  refine ⟨τ, fun t => Matrix.of fun x y => d t (x, y),
    ⟨fun q => h1 q.1 q.2, fun t ht => ⟨(h7 t ht).1, (h7 t ht).2.1⟩, h5⟩, ?_, h3, ?_, ?_,
    fun t ht => ⟨⟨⟨(h7 t ht).1, (h7 t ht).2.1⟩, (h7 t ht).2.2.1⟩,
      (matrixIff_37 (d t) (τ t)).2 (h7 t ht).2.2.2⟩⟩
  · rw [he]
    exact h2
  · ext x y
    exact congrFun h4 (x, y)
  · rw [he]
    intro j
    obtain ⟨H, hH, hz⟩ := h6Impl (j 0) (j 1)
    refine ⟨H, hH, fun t ht => ?_⟩
    have : (fun i => d t (j i)) = ![d t (j 0), d t (j 1)] := by
      funext i
      fin_cases i <;> rfl
    rw [this]
    exact hz t ht

theorem mvPolynomialMemClosure (ha : SummableAnalyticAtCondition) (M : ℕ) (hM : 0 < M) {K : ℕ} (w : Fin K → Fin g → ℤ)
    (hw : ∀ j a, ((2 * M : ℕ) : ℤ) ∣ w j a) {c : ℝ} (hc : 0 < c) (P : MvPolynomial (toLexInProof g M) ℂ) :
    ∃ F : (Fin K → ℂ) → ℂ, (∀ ζ, F (ofRealIdentity_5 ζ) = MvPolynomial.eval (spanBound M (rankLeMinpoly w ζ)) P) ∧
      ∀ q ∈ closure (ofRealIdentity_5 '' {ζ | SubmoduleCondition c (rankLeMinpoly w ζ)}), AnalyticAt ℂ F q := by
  choose F h1 h2 using closureMembership_7 ha M hM w hw hc
  refine ⟨fun x => MvPolynomial.eval (fun j => F j x) P, fun ζ => ?_,
    fun q hq => analyticAtGtMvPolynomial F q (fun j => h2 j q hq) _⟩
  exact congrArg (fun x => MvPolynomial.eval x P) (funext fun j => h1 j ζ)

theorem metricMembership (h0 : ClosureAnalyticAtCondition) (hch : ValuationSubringOverCondition_4) (ha : SummableAnalyticAtCondition) (M : ℕ) (hM : 0 < M) {α : Type} [Fintype α]
    (β : Type) [Fintype β] (P : α → MvPolynomial (toLexInProof g M) ℂ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (a : β → α → ℂ) (V : Set (Pt g)),
      V = {τ ∈ pNeEval g | ∀ k, ∑ i, a k i * MvPolynomial.eval (spanBound M τ) (P i) = 0} →
      ∀ (T : ℝ) (S : Finset (Pt g)) (v : Pt g → DerivationConstLinOrdCases g ℤ), 1 ≤ T →
      (∀ p ∈ S, p ∈ V ∧ MatrixIsSymmHermiteHermiteData c p ∧ DifferentiableOnIccCondition ((v p).map (Int.cast : ℤ → ℂ)) p ∧
        ∀ a b, |(v p a b : ℝ)| ≤ T) →
      C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → Pt g) (w : ℂ → DerivationConstLinOrdCases g ℂ),
        MetricBallCondition τ ∧ OpensDifferentiableAtToMulData (existsNeZeroInjective w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ MvPolynomialMetricCondition 1 (existsNeZeroInjective w) ∧
          ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ DifferentiableOnIccCondition (w t) (τ t) := by
  obtain ⟨C, hC⟩ := valuationCondition_40 h0 hch β (fun i τ => MvPolynomial.eval (spanBound M τ) (P i)) hε (2 * M)
    (by omega) c⁻¹ hc (mul_pos hc hc)
    (fun K w hw i => mvPolynomialMemClosure ha M hM w hw (mul_pos hc hc) (P i))
  refine ⟨C, fun a V hV T S v hT hS hcard => ?_⟩
  have hV' : ∀ τ, τ ∈ V ↔ τ ∈ pNeEval g ∧ ∀ k, ∑ i, a k i * MvPolynomial.eval (spanBound M τ) (P i) = 0 :=
    fun τ => by rw [hV]; rfl
  obtain ⟨p, hp, p', hp', hD⟩ := hC a T S (fun p e => v p e.1 e.2) hT
    (fun p hp => ⟨valuationCondition_70 hc (hS p hp).2.1, ((hV' p).1 (hS p hp).1).2,
      (matrixIff_35 (v p) p).1 (hS p hp).2.2.1, fun e => (hS p hp).2.2.2 e.1 e.2⟩) hcard
  obtain ⟨τ, w, h1, h2, h3, h4, h5, h6Impl⟩ := metricMembership_2
    (fun τ => ∀ k, ∑ i, a k i * MvPolynomial.eval (spanBound M τ) (P i) = 0) (v p') p hD
  exact ⟨p, hp, p', hp', τ, w, h1, h2, h3, h4, h5, fun t ht => ⟨(hV' _).2 (h6Impl t ht).1, (h6Impl t ht).2⟩⟩

theorem onePosMvPolynomial (h0 : ClosureAnalyticAtCondition) (hch : ValuationSubringOverCondition_4) (ha : SummableAnalyticAtCondition) : SiegelModularVarieties.IsAlgClosedIdealCondition := by
  intro g
  refine ⟨1, one_pos, fun M hM _ V c ε ⟨𝒯, degreeEqSum_2, hV⟩ hc hε => ?_⟩
  obtain ⟨n, P, hP⟩ := mvPolynomialIff_9 {Q : MvPolynomial (toLexInProof g M) ℂ |
    (fun τ => MvPolynomial.eval (spanBound M τ) Q) ∈ 𝒯}
  obtain ⟨C, hC⟩ := metricMembership h0 hch ha M hM (Fin n) P hc hε
  refine ⟨C, hC (fun k i => if k = i then 1 else 0) V ?_⟩
  rw [hV]
  ext τ
  refine and_congr_right fun _ => ?_
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, hP]
  refine ⟨fun h Q hQ => h _ hQ, fun h f hf => ?_⟩
  obtain ⟨k, Q, -, -, rfl⟩ := degreeEqSum_2 hf
  exact h Q hf

end SiegelModularVarieties.CountImpl
