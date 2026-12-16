import P.DiophantineApplications.TwoAdicOcticApproximation.ChoiceOne
import P.DiophantineApplications.TwoAdicOcticApproximation.ForallSpeed

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

namespace RevAtEqSelfOfLtCoeffReverseTheory
variable {K F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

theorem supportEqSup (w : Valuation F Γ) (P : Polynomial K) (S : Finset ℕ) (hS : ∀ n ∉ S, P.coeff n = 0) :
    P.support.sup (fun n => w (ι (P.coeff n))) = S.sup (fun n => w (ι (P.coeff n))) := by
  apply le_antisymm
  · refine Finset.sup_le fun n hn => Finset.le_sup (f := fun n => w (ι (P.coeff n))) ?_
    by_contra h
    exact (Polynomial.mem_support_iff.1 hn) (hS n h)
  · refine Finset.sup_le fun n _ => ?_
    by_cases h : P.coeff n = 0
    · simp [h]
    · exact Finset.le_sup (f := fun n => w (ι (P.coeff n))) (Polynomial.mem_support_iff.2 h)

theorem oneIdentity_150 {t : F} {w : Valuation F Γ} (hw : w ∈ valuationInProof K t) : w t = 1 := by
  have := hw.2 Polynomial.X
  simpa using this

theorem valuationInclusion (t : F) : valuationInProof K t ⊆ valuationInProof K t⁻¹ := by
  intro w hw
  refine ⟨hw.1, fun P => ?_⟩
  have ht := oneIdentity_150 hw
  have t0 : t ≠ 0 := by rintro rfl; simp at ht
  letI := invertibleOfNonzero (inv_ne_zero t0)
  have e := Polynomial.eval₂_reverse_mul_pow (algebraMap K F) t⁻¹ P
  rw [invOf_eq_inv, inv_inv] at e
  rw [Polynomial.aeval_def, ← e, map_mul, map_pow, map_inv₀, ht, inv_one, one_pow, mul_one,
    ← Polynomial.aeval_def, hw.2 P.reverse]
  have hd : ∀ n ∉ Finset.range (P.natDegree + 1), P.coeff n = 0 := fun n hn =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hn; omega)
  have hr : ∀ n ∉ Finset.range (P.natDegree + 1), P.reverse.coeff n = 0 := fun n hn => by
    simp at hn
    rw [Polynomial.coeff_reverse, Polynomial.revAt_eq_self_of_lt (by omega)]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [supportEqSup w _ _ hr, supportEqSup w _ _ hd]
  apply le_antisymm
  · refine Finset.sup_le fun n hn => ?_
    have hn' : n ≤ P.natDegree := by simp at hn; omega
    rw [Polynomial.coeff_reverse, Polynomial.revAt_le hn']
    exact Finset.le_sup (f := fun n => w (ι (P.coeff n))) (Finset.mem_range.2 (by omega))
  · refine Finset.sup_le fun n hn => ?_
    have hn' : n ≤ P.natDegree := by simp at hn; omega
    have : P.coeff n = P.reverse.coeff (P.natDegree - n) := by
      rw [Polynomial.coeff_reverse, Polynomial.revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hn']
    rw [this]
    exact Finset.le_sup (f := fun n => w (ι (P.reverse.coeff n))) (Finset.mem_range.2 (by omega))

theorem taylorIdentity (t : F) : valuationInProof K t⁻¹ = valuationInProof K t :=
  Set.Subset.antisymm (by simpa using valuationInclusion (K := K) t⁻¹) (valuationInclusion t)

theorem analyticAtEqEval_2 {t : F} {w : Valuation F Γ} (hw : w ∈ valuationInProof K t) (g : F) (n : ℕ) : w (g / t ^ n) = w g := by
  rw [map_div₀, map_pow, oneIdentity_150 hw, one_pow, div_one]

theorem algebraicIndependentEqZero {t g' g : F} (n : ℕ) (e : g' = g / t ^ n) (r : ℝ) : Le K t⁻¹ g' r ↔ Le K t g r := by
  unfold Le
  rw [taylorIdentity]
  constructor <;> intro H w hw c hc
  · have := H w hw c hc
    rwa [e, analyticAtEqEval_2 hw] at this
  · rw [e, analyticAtEqEval_2 hw]
    exact H w hw c hc

theorem iffExistsCongrAndCongrRight_2 {t g' g : F} (n : ℕ) (e : g' = g / t ^ n) (r : ℝ) : LtImpl K t⁻¹ g' r ↔ LtImpl K t g r :=
  exists_congr fun r' => and_congr_right fun _ => algebraicIndependentEqZero n e r'

theorem iffUnfoldValuation {t g : F} {r : ℝ} : Le K t (-g) r ↔ Le K t g r := by
  unfold Le
  simp only [Valuation.map_neg]

def mvPolynomialPolynomial_3 : Fin 4 → Fin 4 := ![2, 3, 0, 1]
theorem constantCoeffMembership : mvPolynomialPolynomial_3 0 = 2 := rfl
theorem singleInProof_4 : mvPolynomialPolynomial_3 1 = 3 := rfl
theorem valueEqZero_1288 : mvPolynomialPolynomial_3 2 = 0 := rfl
theorem oneIdentity_361 : mvPolynomialPolynomial_3 3 = 1 := rfl
theorem coeffReverseNe : ∀ i j : Fin 4, i ≠ j → mvPolynomialPolynomial_3 i ≠ mvPolynomialPolynomial_3 j := by decide

def submoduleSubfield_11 (a : Fin 4 → F) : Fin 4 → F := fun k => a (mvPolynomialPolynomial_3 k) / a 1

theorem powIdentity_931 (D : Derivation K F F) (b : Fin 4 → F) {s : F} (hs : s ≠ 0) (i j : Fin 4) :
    coordinateWronskian D (fun k => b k / s) i j = coordinateWronskian D b i j / s ^ 2 := by
  have hd : ∀ x, D (x / s) = (D x - x / s * D s) / s := fun x => by
    have e : D x = D (x / s * s) := by rw [div_mul_cancel₀ x hs]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at e
    rw [eq_div_iff hs]
    linear_combination -e
  simp only [coordinateWronskian, hd]
  field_simp
  ring

section
variable [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem submoduleSubfieldIdentity_14 (hs : IndepCondition D a la) : submoduleSubfield_11 a 1 = (a 1)⁻¹ := by
  simp only [submoduleSubfield_11, singleInProof_4, hs.one, one_div]

theorem submoduleSubfieldEqPow_4 (i : Fin 4) : submoduleSubfield_11 a i = a (mvPolynomialPolynomial_3 i) / a 1 ^ 1 := by rw [pow_one]; rfl

theorem submoduleSubfieldEqPow_2 (hs : IndepCondition D a la) (i j : Fin 4) :
    natDegreeEqEval D (submoduleSubfield_11 a) (-la) i j = -natDegreeEqEval D a la (mvPolynomialPolynomial_3 i) (mvPolynomialPolynomial_3 j) / a 1 ^ 2 := by
  simp only [natDegreeEqEval]
  rw [show submoduleSubfield_11 a = (fun k => a (mvPolynomialPolynomial_3 k) / a 1) from rfl, powIdentity_931 D _ (hs.bindEqAdd.ne 1)]
  show coordinateWronskian D a (mvPolynomialPolynomial_3 j) (mvPolynomialPolynomial_3 i) / a 1 ^ 2 / ι (-la) = -(coordinateWronskian D a (mvPolynomialPolynomial_3 j) (mvPolynomialPolynomial_3 i) / ι la) / a 1 ^ 2
  rw [map_neg, div_neg]
  ring

theorem indepConditionSubmoduleSubfield (hs : IndepCondition D a la) : IndepCondition D (submoduleSubfield_11 a) (-la) := by
  have a1 := hs.bindEqAdd.ne 1
  have e8 : a 0 ^ 8 + 1 = a 1 ^ 8 + a 2 ^ 8 := by simpa [hs.one] using hs.bindEqAdd.eq
  have h8Impl : ∀ x : F, (x / a 1) ^ 8 = x ^ 8 * (a 1 ^ 8)⁻¹ := fun x => by rw [div_pow, div_eq_mul_inv]
  refine ⟨hs.flow, hs.aevalEqAlgebraMap, ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_, neg_ne_zero.2 hs.ne, ?_, ?_⟩
  · simp only [submoduleSubfield_11, constantCoeffMembership, singleInProof_4, valueEqZero_1288, oneIdentity_361, hs.one, h8Impl]
    linear_combination (-(a 1 ^ 8)⁻¹) * e8
  · intro i
    exact div_ne_zero (hs.bindEqAdd.ne _) a1
  · intro h
    simp only [submoduleSubfield_11, constantCoeffMembership, singleInProof_4, hs.one, h8Impl] at h
    have h' := mul_right_cancel₀ (inv_ne_zero (pow_ne_zero 8 a1)) h
    exact hs.bindEqAdd.off.1 (by linear_combination e8 + h')
  · intro h
    simp only [submoduleSubfield_11, constantCoeffMembership, valueEqZero_1288, h8Impl] at h
    exact hs.bindEqAdd.off.2.1 (mul_right_cancel₀ (inv_ne_zero (pow_ne_zero 8 a1)) h).symm
  · intro h
    simp only [submoduleSubfield_11, constantCoeffMembership, oneIdentity_361, h8Impl, ← add_mul] at h
    have h' := (mul_eq_zero.1 h).resolve_right (inv_ne_zero (pow_ne_zero 8 a1))
    apply hs.bindEqAdd.off.2.2
    rw [hs.one]
    linear_combination e8 + h'
  · intro i j hij
    rw [show submoduleSubfield_11 a = (fun k => a (mvPolynomialPolynomial_3 k) / a 1) from rfl, powIdentity_931 D _ a1]
    exact div_ne_zero (hs.bindEqAdd.atTopAlgebraMap _ _ (coeffReverseNe i j hij)) (pow_ne_zero 2 a1)
  · intro u hu i j hij
    have hm : ∀ k, u (submoduleSubfield_11 a k) = u (a (mvPolynomialPolynomial_3 k)) * (u (a 1))⁻¹ := fun k => by
      rw [show submoduleSubfield_11 a k = a (mvPolynomialPolynomial_3 k) / a 1 from rfl, map_div₀, div_eq_mul_inv]
    have H := hs.filterInProof_10 u hu (mvPolynomialPolynomial_3 i) (mvPolynomialPolynomial_3 j) (coeffReverseNe i j hij)
    unfold FourTermSeventhPowers.maxCoordinateValuation at H ⊢
    simp only [hm]
    refine le_antisymm (max_le (Finset.le_sup (f := fun k => u (a (mvPolynomialPolynomial_3 k)) * (u (a 1))⁻¹) (Finset.mem_univ i))
      (Finset.le_sup (f := fun k => u (a (mvPolynomialPolynomial_3 k)) * (u (a 1))⁻¹) (Finset.mem_univ j))) (Finset.sup_le fun k _ => ?_)
    have hk : u (a (mvPolynomialPolynomial_3 k)) ≤ max (u (a (mvPolynomialPolynomial_3 i))) (u (a (mvPolynomialPolynomial_3 j))) :=
      (Finset.le_sup (f := fun k => u (a k)) (Finset.mem_univ (mvPolynomialPolynomial_3 k))).trans_eq H.symm
    rcases le_max_iff.1 hk with h | h
    · exact le_max_of_le_left (mul_le_mul_left h _)
    · exact le_max_of_le_right (mul_le_mul_left h _)
  · simp only [submoduleSubfield_11, oneIdentity_361]
    exact div_self a1
  · intro i j
    rw [submoduleSubfieldIdentity_14 hs]
    refine ⟨(algebraicIndependentEqZero 1 (submoduleSubfieldEqPow_4 i) 1).2 (hs.le (mvPolynomialPolynomial_3 i) (mvPolynomialPolynomial_3 j)).1, ?_⟩
    rw [algebraicIndependentEqZero 2 (submoduleSubfieldEqPow_2 hs i j) 1, iffUnfoldValuation]
    exact (hs.le _ _).2
  · rw [submoduleSubfieldIdentity_14 hs, iffExistsCongrAndCongrRight_2 2 (g := natDegreeEqEval D a la 0 2 - a 0 * a 2) ?_ 1]
    · exact hs.speed
    · rw [submoduleSubfieldEqPow_2 hs]
      simp only [submoduleSubfield_11, constantCoeffMembership, valueEqZero_1288, natDegreeEqEval, coordinateWronskian]
      ring

theorem transcendentalInProof_15 (hs : IndepCondition D a la) : Transcendental K (a 1) := by
  intro h
  obtain ⟨c, hc⟩ := hs.aevalEqAlgebraMap.2 _ h
  apply hs.bindEqAdd.atTopAlgebraMap 1 3 (by decide)
  simp [coordinateWronskian, hs.one, ← hc]

theorem transcendentalInProof_35 (hSp : ForAllDataTranscendentalCondition) (coeffReverse : ForAllDataIndepConditionCondition) (h2 : ‖(2 : K)‖ = 1 / 2) (hwi : SubringOrderExponentTestData D) (hs : IndepCondition D a la) :
    IntermediateFieldValMaskMaskData D a la :=
  ⟨hs, hSp K F D a la h2 hs.aevalEqAlgebraMap (transcendentalInProof_15 hs), coeffReverse K F D a la h2 hwi hs⟩

theorem submoduleSubfieldEqPow (hs : IndepCondition D a la) : siImpl (submoduleSubfield_11 a) = indepConditionFlow a / a 1 ^ 1 := by
  have a1 := hs.bindEqAdd.ne 1
  simp only [siImpl, indepConditionFlow, submoduleSubfield_11, valueEqZero_1288]
  field_simp <;> ring

theorem submoduleSubfieldEqPow_3 (hs : IndepCondition D a la) : indepConditionFlow (submoduleSubfield_11 a) = siImpl a / a 1 ^ 1 := by
  simp only [siImpl, indepConditionFlow, submoduleSubfield_11, constantCoeffMembership, singleInProof_4, hs.one]
  ring

theorem submoduleSubfieldIff_5 (hs : IndepCondition D a la) : DisjointSubgroupEquivCondition K (submoduleSubfield_11 a) ↔ DisjointSubgroupEquivCondition K a := by
  unfold DisjointSubgroupEquivCondition
  rw [submoduleSubfieldIdentity_14 hs, algebraicIndependentEqZero 1 (submoduleSubfieldEqPow hs), algebraicIndependentEqZero 1 (submoduleSubfieldEqPow_3 hs)]
  exact and_comm

theorem submoduleSubfieldIff_3 (hs : IndepCondition D a la) : NormedAddCommGroupInnerProduct K (submoduleSubfield_11 a) ↔ NormedAddCommGroupInnerProduct K a := by
  unfold NormedAddCommGroupInnerProduct
  rw [submoduleSubfieldIdentity_14 hs, iffExistsCongrAndCongrRight_2 1 (submoduleSubfieldEqPow hs), iffExistsCongrAndCongrRight_2 1 (submoduleSubfieldEqPow_3 hs)]
  exact and_comm

theorem submoduleSubfieldIff_4 (hs : IndepCondition D a la) (v : K) : StepSubmoduleSystemCondition K (submoduleSubfield_11 a) v ↔ StepSubmoduleSystemCondition K a v := by
  have a1 := hs.bindEqAdd.ne 1
  have e1 : siImpl (submoduleSubfield_11 a) - ι v * (1 + (a 1)⁻¹) = (indepConditionFlow a - ι v * (1 + a 1)) / a 1 ^ 1 := by
    simp only [siImpl, indepConditionFlow, submoduleSubfield_11, valueEqZero_1288]
    field_simp <;> ring
  have e2 : indepConditionFlow (submoduleSubfield_11 a) - ι v * (1 + (a 1)⁻¹) = (siImpl a - ι v * (1 + a 1)) / a 1 ^ 1 := by
    simp only [siImpl, indepConditionFlow, submoduleSubfield_11, constantCoeffMembership, singleInProof_4, hs.one]
    field_simp <;> ring
  unfold StepSubmoduleSystemCondition
  rw [submoduleSubfieldIdentity_14 hs, iffExistsCongrAndCongrRight_2 1 e1, iffExistsCongrAndCongrRight_2 1 e2]
  exact and_comm

theorem filterConditionIff (hs : IndepCondition D a la) : FilterCondition K (submoduleSubfield_11 a) ↔ FilterCondition K a := by
  unfold FilterCondition
  simp only [submoduleSubfieldIff_4 hs]

theorem submoduleSubfieldFieldSimp (hs : IndepCondition D a la) {r : ℝ} (h : arithmeticAbelianHeights_3 K (submoduleSubfield_11 a 1) (submoduleSubfield_11 a 0) (submoduleSubfield_11 a 1) (submoduleSubfield_11 a 2) r) :
    arithmeticAbelianHeights_3 K (a 1) (a 2) 1 (a 0 * a 1) r := by
  have a1 := hs.bindEqAdd.ne 1
  obtain ⟨k, c, hk, hc, h⟩ := h
  refine ⟨k, c, hk, hc, ?_⟩
  rw [submoduleSubfieldIdentity_14 hs] at h
  refine (algebraicIndependentEqZero 2 ?_ r).1 h
  simp only [submoduleSubfield_11, constantCoeffMembership, valueEqZero_1288]
  field_simp <;> ring

theorem filterCondition_7 (h2 : ‖(2 : K)‖ = 1 / 2) (hR : IntermediateFieldValMaskMaskData D a la) : FilterCondition K a → ¬ DisjointSubgroupEquivCondition K a := by
  rintro ⟨v, hvImpl, -, ⟨r', hr', hle⟩, -⟩ ⟨hd, -⟩
  haveI := hR.comapIdentity_2
  obtain ⟨Φ, -⟩ := hR.fieldIdentity ∅ Set.finite_empty
  have hw := Φ.algebraicIndependentIdentity Φ.root
  have hl : mvPolynomialInProof_3 (1 / 4) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  obtain ⟨c, hc1, hc2Impl⟩ := unitMapOne h2 (max_lt (hr'.trans_eq hvImpl) hl)
  have e1 := hle _ hw c ((le_max_left _ _).trans hc1)
  have e2 := hd _ hw c ((le_max_right _ _).trans hc1)
  have h1 : (Φ.S Φ.root).finsuppStrictBound (ι (1 : K)) = 1 := by simp
  have analyticAtEqDet : (Φ.S Φ.root).finsuppStrictBound (ι c) < 1 := by
    refine lt_of_not_ge fun h => ?_
    have := (hw.1 1 c).1 (by rw [h1]; exact h)
    rw [norm_one] at this
    linarith
  have sigmaInProof : (Φ.S Φ.root).finsuppStrictBound (ι v) = 1 := by
    rw [← h1]
    exact le_antisymm ((hw.1 v 1).2 (by rw [hvImpl, norm_one])) ((hw.1 1 v).2 (by rw [hvImpl, norm_one]))
  have wl : 1 ≤ (Φ.S Φ.root).finsuppStrictBound (1 + a 1) := by
    have := Φ.signIdentity Φ.root (-1)
    rwa [map_neg, map_one, sub_neg_eq_add, add_comm] at this
  have := Valuation.map_sub_le _ e2 e1
  rw [sub_sub_cancel, map_mul, sigmaInProof, one_mul] at this
  exact absurd (wl.trans this) (not_le.2 analyticAtEqDet)
end

theorem rangeEqIdeal [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] {D : Derivation K F F} {a : Fin 4 → F} {la : K}
    (hSp : ForAllDataTranscendentalCondition) (coeffReverse : ForAllDataIndepConditionCondition) (hOne : One) (factorialInProof_9 : KeepKeepData) (hTypeIDistinct : SubIffFamCondition_2)
    (argumentInProof_16 : SubDegLowFlagData) (hgateInProof : CharZeroIntermediateFieldCondition_2) (hRootInProof_9 : LatticeIndexCardCarrierCoordinate) (h2 : ‖(2 : K)‖ = 1 / 2) (hwi : SubringOrderExponentTestData D)
    (hs : IndepCondition D a la) (hg : FilterCondition K a ∨ NormedAddCommGroupInnerProduct K a ∧ AtTopHQCondition K a) : BoxCondition_2 (algebraMapIff a) := by
  have hR := transcendentalInProof_35 hSp coeffReverse h2 hwi hs
  have isLtInProof_6 := transcendentalInProof_35 hSp coeffReverse h2 hwi (indepConditionSubmoduleSubfield hs)
  have hnd : ¬ DisjointSubgroupEquivCondition K a := by
    rcases hg with g | ⟨-, f⟩
    · exact filterCondition_7 h2 hR g
    · exact hTypeIDistinct K F D a la h2 hR f
  have hgd : FilterCondition K a ∨ NormedAddCommGroupInnerProduct K a := hg.imp id And.left
  have hF := hOne K F D a la h2 hR hgd hnd
  obtain ⟨hC, hQ⟩ := factorialInProof_9 K F D a la h2 hR hF
  have monicInProof_34 := hOne K F D (submoduleSubfield_11 a) (-la) h2 isLtInProof_6 (by rwa [filterConditionIff hs, submoduleSubfieldIff_3 hs]) (by rwa [submoduleSubfieldIff_5 hs])
  obtain ⟨-, isMaximalInProof_12⟩ := factorialInProof_9 K F D (submoduleSubfield_11 a) (-la) h2 isLtInProof_6 monicInProof_34
  have hN : CondSuccCondition K a (mvPolynomialInProof_3 (1 / 2)) := ⟨hQ, submoduleSubfieldFieldSimp hs isMaximalInProof_12⟩
  obtain ⟨r, hr, hLogBound⟩ := argumentInProof_16 K F D a la h2 hR hC hN
  exact hRootInProof_9 K F D a la h2 hR hC (hgateInProof K F D a la h2 hR hC r hr hLogBound)

theorem boxCondition_12 {R : Type} [Field R] {u v : Fin 4 → R} (τ : Equiv.Perm (Fin 4)) (μ : R) (hμ : μ ≠ 0)
    (h : ∀ k, u k = μ ^ 8 * v (τ k)) : BoxCondition_2 u → BoxCondition_2 v := by
  rintro ⟨σ, α, A, B, C, E, hα, h0, h1, h2, h3, e1, e2⟩
  have modelInProof_4 : μ ^ 8 ≠ 0 := pow_ne_zero 8 hμ
  refine ⟨σ.trans τ, α, A / μ, B / μ, C / μ, E / μ, hα, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_pow, h0, h, Equiv.trans_apply, mul_div_cancel_left₀ _ modelInProof_4]
  · rw [div_pow, h1, h, Equiv.trans_apply, mul_div_cancel_left₀ _ modelInProof_4]
  · rw [div_pow, h2, h, Equiv.trans_apply, neg_div, mul_div_cancel_left₀ _ modelInProof_4]
  · rw [div_pow, h3, h, Equiv.trans_apply, neg_div, mul_div_cancel_left₀ _ modelInProof_4]
  · calc (A / μ) ^ 2 + (B / μ) ^ 2 = (A ^ 2 + B ^ 2) / μ ^ 2 := by ring
      _ = α * (C / μ) * (E / μ) := by rw [e1]; ring
  · calc (C / μ) ^ 2 + (E / μ) ^ 2 = (C ^ 2 + E ^ 2) / μ ^ 2 := by ring
      _ = α * (A / μ) * (B / μ) := by rw [e2]; ring

theorem pNeNatDegree_2 {D : Derivation K F F} {ζ : K} (hζ : ζ ^ 8 = -1) {a : Fin 4 → F} (hs : FourTermEighthPowers.SubMatrixRelEqCases D a) (i : Fin 3) :
    BoxCondition_2 (algebraMapIff fun j => FourTermEighthPowers.evalEqZero_3 (ι ζ) i a j / FourTermEighthPowers.evalEqZero_3 (ι ζ) i a 3) → BoxCondition_2 (algebraMapIff a) := by
  have hPowIdentity_39 : (ι ζ) ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  have z0 : ι ζ ≠ 0 := by
    intro h
    rw [h] at hPowIdentity_39
    norm_num at hPowIdentity_39
  have a0 := hs.ne
  have a1 := hs.ne 1
  have a3 := hs.ne 3
  fin_cases i
  · refine boxCondition_12 1 (a 3)⁻¹ (inv_ne_zero a3) fun k => ?_
    fin_cases k <;> simp [algebraMapIff, FourTermEighthPowers.evalEqZero_3, a3] <;> field_simp
  · refine boxCondition_12 (Equiv.swap 1 2) (a 3)⁻¹ (inv_ne_zero a3) fun k => ?_
    fin_cases k <;> simp [algebraMapIff, FourTermEighthPowers.evalEqZero_3, a3, Equiv.swap_apply_of_ne_of_ne] <;> field_simp
  · refine boxCondition_12 (Equiv.swap 1 3) (ι ζ / a 1) (div_ne_zero z0 a1) fun k => ?_
    fin_cases k <;> simp [algebraMapIff, FourTermEighthPowers.evalEqZero_3, a1, z0, div_pow, mul_pow, hPowIdentity_39, Equiv.swap_apply_of_ne_of_ne] <;>
      field_simp <;> ring
end RevAtEqSelfOfLtCoeffReverseTheory

theorem factorialIsAlgClosed : OneCondition_3 := by
  intro hSp coeffReverse hSt hOne factorialInProof_9 hTypeIDistinct argumentInProof_16 hgateInProof hRootInProof_9 K F _ _ _ _ _ _ D a _ h2 hfl hcu hwi aevalElim_16
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by norm_num : 0 < 8)
  obtain ⟨i, la, h⟩ := hSt K F D a ζ h2 hζ hfl hcu hwi aevalElim_16
  dsimp only at h
  exact RevAtEqSelfOfLtCoeffReverseTheory.pNeNatDegree_2 hζ aevalElim_16 i (RevAtEqSelfOfLtCoeffReverseTheory.rangeEqIdeal hSp coeffReverse hOne factorialInProof_9 hTypeIDistinct argumentInProof_16 hgateInProof hRootInProof_9 h2 hwi h.1 h.2)

end Arithmetic.TwoAdicEighthPowers
