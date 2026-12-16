import P.BombieriLangHeights.IdealSheafHeights.Index
import P.BombieriLangHeights.IdealSheafHeights.IntermediateFieldGen
import P.BombieriLangHeights.IdealSheafHeights.Arithmetic
import P.BombieriLangHeights.DivisorialModels.LogNonneg
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

noncomputable section

namespace Arithmetic.MilnorWood.TupleHeightInequality
open AbcStatement MvPolynomial NumberField Height Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.ExplicitHeights.LiftLangCondition
open Arithmetic.CompleteVarieties.IdealSheafHeights.LiftLiftConditionCondition (matrixDetEqProd dimBound)

variable {d : ℕ}

private def sizeZMod (a : Fin (d + 2)) : MvPolynomial (Fin (d + 1)) ℤ := Fin.cases 0 X a

variable (d) in
private def boundaryImpl : MvPolynomial (Fin (d + 1)) ℤ := ∏ p ∈ Finset.univ.offDiag, (sizeZMod p.1 - sizeZMod p.2)

private theorem boundaryMemUniv :
    (boundaryImpl d).IsHomogeneous (∑ _ ∈ (Finset.univ : Finset (Fin (d + 2))).offDiag, 1) :=
  have h : ∀ a : Fin (d + 2), (sizeZMod a).IsHomogeneous 1 :=
    Fin.cases (isHomogeneous_zero _ _ _) fun b => isHomogeneous_X _ b
  IsHomogeneous.prod _ _ _ fun p _ => (h p.1).sub (h p.2)

private theorem mvPolynomialEqMul_9 {F : Type} [CommRing F] {y : Fin (d + 2) → F} (h₀ : y 0 = 0) :
    aeval (y ∘ Fin.succ) (boundaryImpl d) = ∏ p ∈ Finset.univ.offDiag, (y p.1 - y p.2) := by
  have h : ∀ a, aeval (y ∘ Fin.succ) (sizeZMod a) = y a := Fin.cases (by simp [sizeZMod, h₀]) fun b => by simp [sizeZMod]
  simp [boundaryImpl, h]

private theorem boundedDegreeBoundary : Bounded ((d + 2) * (d + 2) * 2) (boundaryImpl d) := by
  have h : ∀ a : Fin (d + 2), Bounded 1 (sizeZMod a) :=
    Fin.cases (boundedDegree_2 _ Unit 1 1 0 0).2.1 (boundedDegree_2 _ Unit 1 1 0 0).2.2.1
  refine boundedDegree ?_ ((boundedDegree_2 _ _ 2 2 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun p _ => ?_).2
  · simp [Finset.offDiag_card]
  · rw [sub_eq_add_neg]
    exact (boundedDegree_2 _ Unit 1 1 _ _).2.2.2.2.2.1 (h _) ((boundedDegree_2 _ Unit 1 1 _ 0).2.2.2.2.1 (h _))

private theorem aevalNeZero_74 (X : LocMeasureCondition d) : aeval (X.y ∘ Fin.succ) (boundaryImpl d) ≠ 0 := by
  rw [mvPolynomialEqMul_9 X.zero]
  exact Finset.prod_ne_zero_iff.2 fun p hp => sub_ne_zero.2 (X.injective.ne (Finset.mem_offDiag.1 hp).2.2)

private theorem valuationCondition_50 (X : LocMeasureCondition d) (O : ValuationSubring X.K) (hO : ∀ q : ℚ, (q : X.K) ∈ O) (c : X.K)
    (hx : ∀ i : Fin (d + 1), X.y i.succ / c ∈ O)
    (h : O.valuation (aeval (fun i : Fin (d + 1) => X.y i.succ / c) (boundaryImpl d)) = 1) : X.ValuationCondition O := by
  have mem : ∀ a, X.y a / c ∈ O := Fin.cases (by simp [X.zero]) hx
  rw [show (fun i : Fin (d + 1) => X.y i.succ / c) = (fun a => X.y a / c) ∘ Fin.succ from rfl,
    mvPolynomialEqMul_9 (by simp [X.zero]), map_prod, Finset.prod_eq_one_iff_of_le_one' fun p _ =>
      (O.valuation_le_one_iff _).2 (O.toSubring.sub_mem (mem _) (mem _))] at h
  have hc : O.valuation c = 1 := by simpa [X.zero, X.one] using h (1, 0) (by simp)
  refine ⟨⟨hO, fun a => ?_⟩, fun a b hab => ?_⟩
  · have := (O.valuation_le_one_iff _).2 (mem a)
    rwa [map_div₀, hc, div_one, O.valuation_le_one_iff] at this
  · simpa [← sub_div, hc] using h (a, b) (by simpa using hab)

private theorem wMembership_29 {F : Type} [Field F] [NumberField F] {y : Fin (d + 2) → F} (h₀ : y 0 = 0) (h₁ : y 1 = 1)
    (w : FinitePlace F) (b : Fin (d + 1)) (e : ℕ) (h : w (aeval (y ∘ Fin.succ) (boundaryImpl d)) < w (y b.succ) ^ e) :
    w ∈ finitePlace y := by
  by_contra hw
  simp only [finitePlace, Set.mem_setOf_eq, not_exists, not_and, not_lt] at hw
  have one : ∀ i j, i ≠ j → w (y i - y j) = 1 := fun i j hij => le_antisymm
    (by simpa [h₀, h₁] using hw 1 0 i j one_ne_zero) (by simpa [h₀, h₁] using hw i j 1 0 hij)
  have hb : w (y b.succ) = 1 := by simpa [h₀] using one b.succ 0 (Fin.succ_ne_zero b)
  rw [mvPolynomialEqMul_9 h₀, map_prod, Finset.prod_eq_one fun p hp => one _ _ (Finset.mem_offDiag.1 hp).2.2, hb] at h
  simp at h

private theorem sMemEval (count : PairForm.PairNumberFieldCondition) (sumsImpl : CoversAndRothBounds.NumberFieldFinitePlaceCondition) {G : ℕ → ℕ} (hG : ValuationCondition G)
    (bGt : SizeCalculus.ModelCondition G) (small : FamAlgOfSizeCondition_3 G) {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} (impArithmeticGt : DivisorialModels.IsCMConditionIsAlgebraicCondition e err)
    {g : ℕ} (X : LocMeasureCondition d) (hy : X.FamImpl g X.y) : ∃ m : ℕ, 0 < m ∧ ∀ (F : Type) [Field F] [NumberField F]
      (y : Fin (d + 2) → F), Function.Injective y → Specialises X.y y →
      Exceptional (e (G^[5] g) (finrank ℚ F)) (y ∘ X.T) ∨ (1 - 2 / (g + 1)) * (logHeight y / finrank ℚ F) ≤
        primeSum (finitePlace y) / finrank ℚ F + err (G^[5] g) m (finrank ℚ F) (Real.log |(discr F : ℝ)|) / m := by
  classical
  obtain ⟨m, j, f, hm, hmjImpl, hgm, hf, hsize, hform⟩ := small g d X hy
  refine ⟨m, hm, fun F _ _ y hinj hspec => ?_⟩
  set P := X.abcStatementPair boundaryMemUniv (aevalNeZero_74 X) with hPdef
  have hd : d + 2 ≤ G^[0] g := hy.1
  have hP : ∀ i, 2 ≤ i → AlgebraicIndependentAlgOfSize (G^[i] g) P X.index := fun i hi => X.indexInProof _ _
    ⟨hG.up hd (Nat.zero_le i), fun a => algOfSize (hG.bLePow i g) (hy.2 a)⟩ (boundedDegree
      (hG.up (hG.mulLeMax (hG.mulLeMax hd hd) (hG.up (le_trans (by omega) hd) (Nat.zero_le 1))) hi) boundedDegreeBoundary)
  have hm₁ : m + j ≤ G^[1] g := hmjImpl
  have mvPolynomialBound_3 := fun {σ : Type} (i : σ) => (boundedDegree_2 σ Unit 1 1 0 0).2.2.1 i
  have boundedDegree_72 := fun {σ : Type} {s : ℕ} {p : MvPolynomial σ ℤ} => (boundedDegree_2 σ Unit s s p 0).2.2.2.2.2.2.2.1
  have boundedDegree_11 := fun {σ : Type} {s t : ℕ} {p q : MvPolynomial σ ℤ} => (boundedDegree_2 σ Unit s t p q).2.2.2.2.2.2.1
  let E : FieldCharZeroCharZeroQuotData := ⟨X.K, Fin X.n, P.x ∘ X.index, (hP 2 le_rfl).2.1⟩
  have hquot : ∀ i, QuotOfSize (G^[5] g) P.x (P.x i ^ j * f / P.matrixDet (P.x ∘ X.index) ^ m) := fun i => by
    have hn : X.n ≤ d + 2 := by simpa using Fintype.card_le_of_injective _ X.basis.1.injective.of_comp
    have h₄ : AlgOfSize (G (G^[3] g)) E.y (P.x i ^ j * f / P.matrixDet (P.x ∘ X.index) ^ m) := by
      refine (bGt.2.1 E _ (Option (Fin (d + 1)))).1 (fun o => o.elim f P.x) _ ?_
        ⟨MvPolynomial.X (some i) ^ j * MvPolynomial.X none * (∏ c, MvPolynomial.X (some (X.index c))) ^ m, 1,
          ?_, ?_, by simp, ?_⟩
      · rintro (_ | b)
        · change AlgOfSize _ ((X.y ∘ Fin.succ) ∘ X.index) f
          rw [X.succIdentity_7]
          exact algOfSize (hG.up (i := 1) le_rfl (by norm_num)) hsize
        · exact (hP 3 (by norm_num)).2.2.1 b
      · refine boundedDegree ?_ (boundedDegree_11 (boundedDegree_11 (boundedDegree_72 (mvPolynomialBound_3 _) j) (mvPolynomialBound_3 _)) (boundedDegree_72
          ((boundedDegree_2 _ _ 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun c _ => mvPolynomialBound_3 _).2 m))
        refine hG.add_memInProof (hG.up (le_trans (by omega) hm₁) (by norm_num)) (hG.mulLeMax (le_trans (by omega) hm₁) ?_)
        simpa using hG.up (hn.trans hd) (Nat.zero_le 1)
      · exact boundedDegree (Nat.zero_le _) (by simpa using boundedDegree_72 (mvPolynomialBound_3 none) 0)
      · simp [matrixDetEqProd (X.derivationInProof_14 _ (aevalNeZero_74 X)), P]
    rw [Function.iterate_succ_apply' G 4]
    rw [← Function.iterate_succ_apply' G 3] at h₄
    exact bGt.2.2.2.2.1 E _ _ P.x _ ⟨by simpa [E] using (dimBound (hP 4 (by norm_num))).1,
      by simpa using (dimBound (hP 4 (by norm_num))).2, (hP 4 (by norm_num)).2.2.1⟩ h₄ (P.hIntermediateFieldEqTop.ge trivial)
  have hdivImpl : ∀ i, DivisorialModels.ValuationSubringIsDivisorial P m 0 (P.x i ^ j * f) := fun i O b hO hx => by
    obtain ⟨u, hu, hle⟩ := hform i.succ O hO
    have hNeInProof : eNNReal_2 X.D u ≠ 0 := fun h => by
      simp [LocMeasureCondition.Le, h, hm.ne', hf, X.succNeZero] at hle
    refine ⟨u, by rwa [X.pairIdentity_4], ?_, fun ⟨_, h⟩ => hu (valuationCondition_50 X O hO.1 _ hx h)⟩
    rw [X.pairIdentity_4, pow_zero, one_mul, ← O.valuation_le_one_iff, map_div₀, map_pow]
    exact div_le_one_of_le₀ hle zero_le
  have h₀ : y 0 = 0 := by simpa using hspec (MvPolynomial.X 0) (by simp [X.zero])
  have h₁ : y 1 = 1 := by
    have h := hspec (MvPolynomial.X 1 - 1) (by simp [X.one])
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
  refine (impArithmeticGt (G^[5] g) P X.index m 0 (d + 1) _ (fun i => MvPolynomial.X i ^ j) f⁻¹
    ⟨hP 5 (by norm_num), hG.up (hG.add_memInProof (i := 1) (by omega) (hG.up (le_trans (by omega) hd) (by norm_num)))
      (by norm_num), hquot⟩ hdivImpl
    (fun i => boundedDegree (hG.up (le_trans (by omega) hm₁) (by norm_num)) (boundedDegree_72 (mvPolynomialBound_3 i) j))
    (fun i => by simp [mul_comm, hf]) F (y ∘ Fin.succ)
    (fun p hp => by simpa [aeval_rename] using hspec (rename Fin.succ p) (by rwa [aeval_rename]))).imp
    (by rw [X.succIdentity_7]; exact id) fun h => ?_
  have htail : logHeight (y ∘ Fin.succ) = logHeight y := by
    rw [← logHeight_cons_zero]
    congr 1
    exact funext (Fin.cases h₀.symm fun _ => rfl)
  have hpowImpl : logHeight (fun i => aeval (y ∘ Fin.succ) (MvPolynomial.X i ^ j : MvPolynomial (Fin (d + 1)) ℤ)) =
      j * logHeight y := by
    rw [← htail, ← logHeight_pow]
    congr 1
    ext i
    simp
  have hr : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have hcountImpl : P.heightOneSpectrumValuation (y ∘ Fin.succ) ≤ primeSum (finitePlace y) / finrank ℚ F := by
    rw [(count P F _).1]
    refine div_le_div_of_nonneg_right ((sumsImpl.1 F {w | PairForm.AevalDegCondition P (y ∘ Fin.succ) w} _).2
      (sumsImpl.2.1 F _ y hinj) fun w hw => ?_) hr.le
    obtain ⟨b, hb⟩ := hw 0
    exact wMembership_29 h₀ h₁ w b _ hb
  rw [hpowImpl, htail, mul_div_assoc] at h
  have ht : 0 ≤ logHeight y / finrank ℚ F := div_nonneg (logHeight_nonneg y) hr.le
  generalize logHeight y / finrank ℚ F = t at h ht
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hj : m * (1 - 1 / (g + 1) : ℝ) ≤ j := by
    have : (g : ℝ) * m ≤ (g + 1) * j := by exact_mod_cast hgm
    rw [one_sub_div hg.ne', ← mul_div_assoc, div_le_iff₀ hg]
    linarith
  have hε : (1 / ((G^[5] g : ℕ) + 1) : ℝ) ≤ m * (1 / (g + 1)) :=
    (one_div_le_one_div_of_le hg (by exact_mod_cast Nat.succ_le_succ (hG.bLePow 5 g))).trans
      (le_mul_of_one_le_left (by positivity) hm')
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity), show (2 / (g + 1) : ℝ) = 2 * (1 / (g + 1)) by ring]
  have a₁ := mul_le_mul_of_nonneg_right hj ht
  have a₂ := mul_le_mul_of_nonneg_right hε ht
  have a₃ := mul_le_mul_of_nonneg_left hcountImpl (zero_le_one.trans hm')
  push_cast at h
  nlinarith

theorem countSums : LiftLogConditionCondition_2 := by
  intro count sumsImpl G₀ G G' le hL bGt small
  have hG := hL.1
  refine ⟨fun v g d X hy F _ _ y hinj hspec => ?_, fun v g d X hy F _ _ y hinj hspec => ?_⟩ <;>
    obtain ⟨m, hm, h⟩ := sMemEval count sumsImpl hG bGt small v X hy <;>
    have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  · have hb : G₀ (G^[5] g + finrank ℚ F) ≤ G' (g + finrank ℚ F) := (le _).trans (hL.le (hG.powBoundInProof_4 (hG.add_memInProof
      (hG.powLeSize le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.bLePow 5 _)))) (by norm_num))
    refine (h F y hinj hspec).imp (exceptionalInProof hb) fun h => h.trans (add_le_add le_rfl ?_)
    rw [add_div, mul_div_cancel_left₀ _ (by positivity)]
    exact add_le_add le_rfl ((div_le_self (by positivity) hm').trans (Nat.cast_le.2 hb))
  · have hb : G₀ (G^[5] g) ≤ G' g := (le _).trans (hL.le (hG.powBoundInProof_4 le_rfl) (by norm_num))
    refine (h F y hinj hspec).imp (exceptionalInProof hb) fun h => h.trans (add_le_add le_rfl ?_)
    have hnGe := logNonneg F
    have hr : (1 : ℝ) ≤ 1 + Real.log (finrank ℚ F) := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
    refine (div_le_self (by positivity) hm').trans ?_
    exact mul_le_mul (Nat.cast_le.2 hb) (add_le_add le_rfl (pow_le_pow_right₀ hr hb)) (by positivity) (by positivity)

end Arithmetic.MilnorWood.TupleHeightInequality
