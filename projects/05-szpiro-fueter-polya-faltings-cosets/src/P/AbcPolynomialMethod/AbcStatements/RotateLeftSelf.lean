import P.AbcPolynomialMethod.AbcStatements.JumpBaseBound
import P.AbcPolynomialMethod.AbcStatements.SharpInequalityAtTowerCondition

namespace Arithmetic.WittVectorMethod.LamIdentityAbcStatementCondition
open AbcStatement Arithmetic.E.LamIdentityAbcStatementCondition Arithmetic.E.MonicCondition Arithmetic.V.UniformlyEncardCondition

theorem monicConditionLePow (S N : ℕ) : inlInProof_14 S N + 1 ≤ (N + 1) ^ 2 ^ S := by
  induction S generalizing N with
  | zero => simp [inlInProof_14]
  | succ S ih =>
    rw [pow_succ' 2, pow_mul]
    exact (ih (inlInProof_2 N)).trans (Nat.pow_le_pow_left (by rw [inlInProof_2]; nlinarith) _)

theorem powBoundInProof_357 (G c n : ℕ) : natDegreeMvPolynomial G c n ≤ 2 * c * (G + 2) ^ n := by
  induction n with
  | zero => simp only [natDegreeMvPolynomial, pow_zero]; omega
  | succ n ih =>
    rw [natDegreeMvPolynomial, pow_succ]
    nlinarith [Nat.mul_le_mul_left (G + 1) ih, Nat.le_mul_of_pos_right (2 * c) (show 0 < (G + 2) ^ n by positivity)]

theorem towerIdentity_6 (h y : ℕ) : tower (h + 1) y = tower h (2 ^ y) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [tower, ih, tower]

theorem towerBoundInProof_29 (h y c : ℕ) : tower h (y + c) ≤ tower (h + c) y := by
  induction c generalizing h with
  | zero => exact le_rfl
  | succ c ih =>
    rw [← add_assoc, ← add_assoc, add_right_comm h]
    exact ((monotoneTower h Nat.lt_two_pow_self).trans (towerIdentity_6 h _).ge).trans (ih _)

def ValuationSubringFiniteDimensional {α : Type} (s : α → ℕ) (j c : ℕ) (f : α → ℕ) : Prop :=
  ∀ h y x, 20 ≤ y → BelowInProof h y 0 (s x) → BelowInProof (h + j) y c (f x)

namespace ValuationSubringFiniteDimensional
variable {α : Type} {s f g : α → ℕ} {j j' c c' J C : ℕ}

theorem mono (h : ValuationSubringFiniteDimensional s j c f) (hj : j ≤ j') (hc : c ≤ c') : ValuationSubringFiniteDimensional s j' c' f := fun k y x hy hx => by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction i with
  | zero => exact (h k y x hy hx).mono hc
  | succ i ih => exact (ih (Nat.le_add_right _ _)).up
theorem lamInProof_2 (h : ValuationSubringFiniteDimensional s j c f) (hg : ∀ x, g x ≤ f x) : ValuationSubringFiniteDimensional s j c g := fun k y x hy hx =>
  (h k y x hy hx).lamInProof_2 (hg x)
theorem self : ValuationSubringFiniteDimensional s 0 0 s := fun _ _ _ _ hx => hx
theorem const (n : ℕ) : ValuationSubringFiniteDimensional s 0 n fun _ => n := fun _ _ _ _ _ =>
  belowInProof ((Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le)
theorem add (hf : ValuationSubringFiniteDimensional s j c f) (hg : ValuationSubringFiniteDimensional s j' c' g) : ValuationSubringFiniteDimensional s (max j j') (max c c' + 2) fun x => f x + g x :=
  fun k y x hy hx => (hf.mono (le_max_left _ _) le_rfl k y x hy hx).add (hg.mono (le_max_right _ _) le_rfl k y x hy hx)
theorem mul (hf : ValuationSubringFiniteDimensional s j c f) (hg : ValuationSubringFiniteDimensional s j' c' g) : ValuationSubringFiniteDimensional s (max j j') (max c c' + 2) fun x => f x * g x :=
  fun k y x hy hx => (hf.mono (le_max_left _ _) le_rfl k y x hy hx).mul (hg.mono (le_max_right _ _) le_rfl k y x hy hx)
theorem addGtPow_3 {e : ℕ} (hf : ValuationSubringFiniteDimensional s j c f) : ValuationSubringFiniteDimensional s j (c + e) fun x => f x ^ e :=
  fun k y x hy hx => (hf k y x hy hx).pow e
theorem pow (hf : ValuationSubringFiniteDimensional s j c f) (hg : ValuationSubringFiniteDimensional s j' c' g) :
    ValuationSubringFiniteDimensional s (max (j - 1) j' + 1) (max c c' + 2) fun x => f x ^ g x := fun k y x hy hx =>
  BelowInProof.belowMax (hf.mono (j' := max (j - 1) j' + 1) (by omega) le_rfl k y x hy hx)
    (hg.mono (le_max_right _ _) le_rfl k y x hy hx)
theorem instFactorialMax (hf : ValuationSubringFiniteDimensional s j c f) : ValuationSubringFiniteDimensional s (j + 1) (c + 2) fun x => (f x).factorial :=
  ((hf.pow hf).lamInProof_2 fun _ => Nat.factorial_le_pow _).mono (by omega) (by omega)
theorem intermediateFieldGt (hf : ValuationSubringFiniteDimensional s j c f) : ValuationSubringFiniteDimensional s j c fun x => f x - g x := hf.lamInProof_2 fun _ => Nat.sub_le _ _
theorem comp {β : Type} {t F : β → ℕ} {u : α → β} (hF : ValuationSubringFiniteDimensional t J C F) (hu : ValuationSubringFiniteDimensional s j c fun x => t (u x)) :
    ValuationSubringFiniteDimensional s (j + J) (c + C) fun x => F (u x) := fun k y x hy hx => by
  rw [← add_assoc]
  exact (hF _ _ _ (le_add_right hy) (hu k y x hy hx).isTranscendenceBasisInProof).belowInProof_5
theorem mprInProof {F : ℕ → ℕ} (hF : ValuationSubringFiniteDimensional (fun b => b) j c F) :
    ValuationSubringFiniteDimensional (fun b => b) j (max 3 c + 2) fun b => ∑ i ∈ Finset.range (b + 1), F i := fun k y b hy hb => by
  refine ((((self (s := fun b => b)).add (const 1)).mono j.zero_le le_rfl k y b hy hb).mul
    (b := 2 ^ 2 ^ tower (k + j) (y + c)) le_rfl).lamInProof_2 ?_
  exact (Finset.sum_le_card_nsmul _ _ _ fun i hi =>
    hF k y i hy (hb.lamInProof_2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))).trans (by rw [Finset.card_range, smul_eq_mul])
theorem logBound_15 (hf : ValuationSubringFiniteDimensional s j c f) (hc : c ≤ 10 ^ 6) : ValuationSubringFiniteDimensional s (j + 1) 0 f := fun k y x hy hx => by
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hy
  have : 20 + z + c ≤ 2 ^ (20 + z) := by
    have : z < 2 ^ z := Nat.lt_two_pow_self
    rw [pow_add]
    omega
  exact (hf k _ x hy hx).trans ((monotoneTower (k + j + 2) this).trans (towerIdentity_6 (k + j + 2) _).ge)
theorem eNNRealIdentity {F : ℕ → ℕ} (hF : ValuationSubringFiniteDimensional (fun b => b) J C F) (hf : ValuationSubringFiniteDimensional s j c f) :
    ValuationSubringFiniteDimensional s (j + J) (c + C) fun x => F (f x) := hF.comp hf
theorem valuationBound_8 (hf : ValuationSubringFiniteDimensional s j c f) : ValuationSubringFiniteDimensional s (j - 1) c fun x => Nat.log 2 (f x) := fun k y x hy hx =>
  (Nat.log_mono_right (hf.mono (j' := j - 1 + 1) (by omega) le_rfl k y x hy hx)).trans_eq (Nat.log_pow one_lt_two _)
theorem elim (hf : ValuationSubringFiniteDimensional s j c f) (hg : ValuationSubringFiniteDimensional s j' c' g) :
    ValuationSubringFiniteDimensional s (max j' (j + 2)) (max c c' + 10) fun x => inlInProof_14 (f x) (g x) :=
  (((hg.add (const 1)).pow ((const 2).pow hf)).lamInProof_2 fun _ => (Nat.le_succ _).trans (monicConditionLePow _ _)).mono (by omega) (by omega)
theorem pNeNatDegree {u : α → ℕ} (hf : ValuationSubringFiniteDimensional s j c f) (hg : ValuationSubringFiniteDimensional s j' c' g) (hu : ValuationSubringFiniteDimensional s J C u) :
    ValuationSubringFiniteDimensional s (max (max j j') (J + 1)) (max (max c c') C + 10) fun x => natDegreeMvPolynomial (f x) (g x) (u x) :=
  ((((const 2).mul hg).mul ((hf.add (const 2)).pow hu)).lamInProof_2 fun _ => powBoundInProof_357 _ _ _).mono (by omega) (by omega)
end ValuationSubringFiniteDimensional

section
open NumberFieldSide NumberFieldSide.FuncCoordsTheory ArithmeticCondition_3

theorem factorialGt_14 : ValuationSubringFiniteDimensional (fun b => b) 0 60 arithmeticSubmoduleMatrix_4 ∧ ValuationSubringFiniteDimensional (fun b => b) 0 60 NumberFieldLogHeightCondition_5.mulHeightInProof ∧
    ValuationSubringFiniteDimensional (fun b => b) 0 60 PrimeCharPCondition.arithmeticSubmoduleMatrix_3 ∧ ValuationSubringFiniteDimensional (fun b => b) 0 60 arithmeticSubmoduleMatrix_34 ∧
    ValuationSubringFiniteDimensional (fun b => b) 1 60 FinrankBotMulRelfinrankEqSelfTheory.arithmeticSubmoduleMatrix_37 ∧ ValuationSubringFiniteDimensional (fun b => b) 1 60 SumImageSumLeSumOfSubsetOfNonnegTheory.hcolsInProof ∧
    ValuationSubringFiniteDimensional (fun b => b) 0 60 MinpolyDivEqOfIsIntegrallyClosedTheory.factorialInProof_10 ∧ ValuationSubringFiniteDimensional (fun b => b) 1 60 FractionDerivTheory.factorialInProof_93 ∧
    ValuationSubringFiniteDimensional (fun b => b) 1 60 logInProof_15 ∧ ValuationSubringFiniteDimensional (fun b => b) 1 60 factorialInProof_100 ∧ ValuationSubringFiniteDimensional (fun b => b) 1 60 submoduleExtInl := by
  delta arithmeticSubmoduleMatrix_4 NumberFieldLogHeightCondition_5.mulHeightInProof PrimeCharPCondition.arithmeticSubmoduleMatrix_3 PrimeCharPCondition.arithmeticSubmoduleMatrix_19 PrimeCharPCondition.arithmeticSubmoduleMatrix_21
    PrimeCharPCondition.arithmeticSubmoduleMatrix_20 PrimeCharPCondition.arithmeticSubmoduleMatrix_23 arithmeticSubmoduleMatrix_34 FinrankBotMulRelfinrankEqSelfTheory.arithmeticSubmoduleMatrix_37 SumImageSumLeSumOfSubsetOfNonnegTheory.hcolsInProof
    SumImageSumLeSumOfSubsetOfNonnegTheory.hcolsInProof_5 SumImageSumLeSumOfSubsetOfNonnegTheory.hcolsInProof_2 SumImageSumLeSumOfSubsetOfNonnegTheory.hcolsInProof_4
    SumImageSumLeSumOfSubsetOfNonnegTheory.hcolsInProof_3 MinpolyDivEqOfIsIntegrallyClosedTheory.factorialInProof_10 MinpolyDivEqOfIsIntegrallyClosedTheory.minpolyDivInProof
    MinpolyDivEqOfIsIntegrallyClosedTheory.minpolyDivInProof_2 FractionDerivTheory.factorialInProof_93 FractionDerivTheory.factorialInProof_121 FractionDerivTheory.arithmeticSubmoduleMatrix_44 FractionDerivTheory.arithmeticSubmoduleMatrix_41
    FractionDerivTheory.arithmeticSubmoduleMatrix_42 logInProof_15 submoduleExtInl factorialInProof_100 factorialInProof_105
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply ValuationSubringFiniteDimensional.mono
    case h =>
      repeat' with_reducible first
        | assumption | exact ValuationSubringFiniteDimensional.self | exact ValuationSubringFiniteDimensional.const _ | apply ValuationSubringFiniteDimensional.add | apply ValuationSubringFiniteDimensional.mul
        | apply ValuationSubringFiniteDimensional.addGtPow_3 | apply ValuationSubringFiniteDimensional.pow | apply ValuationSubringFiniteDimensional.instFactorialMax | apply ValuationSubringFiniteDimensional.intermediateFieldGt
    all_goals decide

open ValuationSubringFiniteDimensional in
theorem factorialGtFieldGt : ValuationSubringFiniteDimensional (fun b => b) 20 2000 arithmeticInProof_20 := by
  obtain ⟨-, -, -, hP, hI, hE, hC, hF, hS, hN, -⟩ := factorialGt_14
  have field : ValuationSubringFiniteDimensional (fun b => b) 1 200 (FinrankBotMulRelfinrankEqSelfTheory.rangeInProof_45 arithmeticSubmoduleMatrix_34) :=
    ((hP.mprInProof.comp hI).add hI).mono (by decide) (by decide)
  have values : ValuationSubringFiniteDimensional (fun b => b) 2 130 submoduleFactorial :=
    (hF.comp ((((const 2).mul self).add (const 1)).add hS)).mono (by decide) (by decide)
  have u₁ := (values.add ((const 2).mul self)).add (const 2)
  have lamSubmodule := (hF.comp u₁).add u₁
  have family : ValuationSubringFiniteDimensional (fun b => b) 4 300 (SelfMemRangeSuccConsValTwoTheory.arithmeticExplicitInequalities_17 FractionDerivTheory.factorialInProof_93 submoduleFactorial) :=
    ((hF.comp lamSubmodule).add lamSubmodule).mono (by decide) (by decide)
  have v₀ := (const (s := fun b : ℕ => b) 2).mul ((self.mul self).add self)
  have v₁ := (self.add v₀).add (self.mul v₀)
  have v₂ := (hC.comp v₁).add v₁
  have v₃ := (self (s := fun b : ℕ => b)).add (const 1)
  have rep : ValuationSubringFiniteDimensional (fun b => b) 0 200 (adjoinRoot_3 MinpolyDivEqOfIsIntegrallyClosedTheory.factorialInProof_10) :=
    (v₃.mul (v₃.mul (v₂.add (self.mul (hC.comp v₂))))).mono (by decide) (by decide)
  have parts : ValuationSubringFiniteDimensional (fun b => b) 4 310 (fieldExchange (FinrankBotMulRelfinrankEqSelfTheory.rangeInProof_45 arithmeticSubmoduleMatrix_34)
      SumImageSumLeSumOfSubsetOfNonnegTheory.hcolsInProof MinpolyDivEqOfIsIntegrallyClosedTheory.factorialInProof_10) :=
    ((((field.add hE).add rep).add values).add family).mono (by decide) (by decide)
  delta arithmeticInProof_20
  generalize fieldExchange (FinrankBotMulRelfinrankEqSelfTheory.rangeInProof_45 arithmeticSubmoduleMatrix_34) SumImageSumLeSumOfSubsetOfNonnegTheory.hcolsInProof
    MinpolyDivEqOfIsIntegrallyClosedTheory.factorialInProof_10 = G at parts ⊢
  have step : ValuationSubringFiniteDimensional (fun b => b) 4 312 (arithmeticAbelianHeights_37 G) := self.add parts
  exact ((step.comp ((step.comp (step.comp (step.comp step))).add hN)).add (parts.add self).instFactorialMax).mono
    (by decide) (by decide)

open ValuationSubringFiniteDimensional in
theorem finrankBoundGt_6 {G : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (hG : ValuationSubringFiniteDimensional (fun b => b) 20 3000 G)
    (hT : ValuationSubringFiniteDimensional (fun p : ℕ × ℕ => p.1 + p.2) 15 3000 fun p => T p.1 p.2) (s : ℕ) :
    ValuationSubringFiniteDimensional (fun b => b) (96 * s + 21) 0 (finrankBound_11 G T s) := by
  induction s with
  | zero => exact hG.logBound_15 (by norm_num)
  | succ s ih =>
    have r : ValuationSubringFiniteDimensional (fun b => b) _ _ fun b => finrankBound_11 G T s (G^[4] b) :=
      ih.comp (hG.comp (hG.comp (hG.comp hG)))
    have t := hT.comp (u := fun b => (G b, 2 * finrankBound_11 G T s (G^[4] b))) (hG.add ((const 2).mul r))
    exact (((t.add ((const 4).mul r)).add ((const 2).mul (hG.comp hG))).logBound_15 (by norm_num)).mono (by omega) le_rfl
end

open ArithmeticCondition_3 Loc Loc.AddSubgroupMonoEqZeroOfNegEqZeroOf Loc.SizedImpl Loc.EpFinsetProdTheory CharPElimination IntegerPointTransfer IntegerPointTransfer.MvPolynomialIsHomogeneousCondition_22 BlowupSubstitution NatDegreeXLeCoreTheory in
theorem vIdentityGt : ValuationSubringFiniteDimensional (fun b => b) 2 50 (vIdentity_12 inlInProof_14) ∧
    (ValuationSubringFiniteDimensional (fun p : ℕ × ℕ => p.1 + p.2) 3 120 fun p => factorialVIdentityVIdentity inlInProof_14 p.1 p.2) ∧ ValuationSubringFiniteDimensional (fun b => b) 0 55 arithmeticSubmoduleMatrix_25 ∧
    ValuationSubringFiniteDimensional (fun b => b) 2 255 sizeSum_8 ∧ ValuationSubringFiniteDimensional (fun b => b) 2 2150 (logFactorial_4 sizeSum_4) := by
  have step : ∀ (j c : ℕ) {F F' : ℕ → ℕ} {P : Prop}, (∀ g, F g = F' g) → ValuationSubringFiniteDimensional (fun b => b) j c F' →
      (ValuationSubringFiniteDimensional (fun b => b) j c F → P) → P := fun _ _ _ _ _ e h k => k (h.lamInProof_2 fun g => (e g).le)
  have f : ValuationSubringFiniteDimensional (fun p : ℕ × ℕ => p.1 + p.2) 0 0 fun p => p.1 := ValuationSubringFiniteDimensional.self.lamInProof_2 fun _ => Nat.le_add_right _ _
  have g : ValuationSubringFiniteDimensional (fun p : ℕ × ℕ => p.1 + p.2) 0 0 fun p => p.2 := ValuationSubringFiniteDimensional.self.lamInProof_2 fun _ => Nat.le_add_left _ _
  refine step 0 10 (leMulSelf_2.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 20 (leMulSelf.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 40 (arithmeticSubmoduleMatrix_47.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 70 (sizeSum_9.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 75 (sizeSum_7.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 70 (sizeSum_2.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 90 (sizeSum_3.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 100 (sizeSum_6.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 135 (sizeSum_5.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 1 160 (sizeSum.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 1 30 (subringInProof_173.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 1 50 (subringInProof_157.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 1 60 (sizedInProof_11.eq_1 subringInProof_157) ?_ fun _ => ?_
  rotate_left
  refine step 1 65 (sizedInProof_8.eq_1 subringInProof_157) ?_ fun _ => ?_
  rotate_left
  refine step 1 50 (equivRefl_7.eq_1 arithmeticSubmoduleMatrix_30) ?_ fun _ => ?_
  rotate_left
  refine step 2 225 (equivRefl_8.eq_1 arithmeticSubmoduleMatrix_30 sizeSum) ?_ fun _ => ?_
  rotate_left
  refine step 2 235 (equivRefl_9.eq_1 arithmeticSubmoduleMatrix_30 (sizedInProof_11 subringInProof_157) (sizedInProof_8 subringInProof_157) sizeSum) ?_ fun _ => ?_
  rotate_left
  refine step 2 255 (factorialInProof_75.eq_1 arithmeticSubmoduleMatrix_30 (sizedInProof_11 subringInProof_157) (sizedInProof_8 subringInProof_157) sizeSum) ?_ fun _ => ?_
  rotate_left
  refine step 0 10 (vIdentity_26.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 25 (vIdentity_22.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 2 50 (vIdentity_12.eq_1 inlInProof_14) ?_ fun _ => ?_
  rotate_left
  refine step 0 45 (succMaxLe.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 40 (towerConstantsLamIdentity.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 55 (arithmeticSubmoduleMatrix_25.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 15 (factorialInProof_33.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 2020 (factorialInProof_116.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 20 (coeCastHom.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 2030 (factorialInProof_117.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 2050 (factorialInProof_129.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 1 2065 (elimInProof_12.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 2 2100 (elimLog_2.eq_1 sizeSum_4) ?_ fun _ => ?_
  rotate_left
  refine step 2 2115 (powLeAdd.eq_1 sizeSum_4) ?_ fun _ => ?_
  rotate_left
  refine step 2 2115 (elimLogLog.eq_1 sizeSum_4) ?_ fun _ => ?_
  rotate_left
  refine step 2 2150 (logFactorial_4.eq_1 sizeSum_4) ?_ fun _ => ?_
  rotate_left
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try delta factorialVIdentityVIdentity factorialVIdentity totalDegreeNatDegree arithmeticSubmoduleMatrix_24 factorialInProof_79 sizeMvPolynomial arithmeticSubmoduleMatrix_14 arithmeticSubmoduleMatrix_17 arithmeticSubmoduleMatrix_6 arithmeticSubmoduleMatrix_16 arithmeticSubmoduleMatrix_13
    try delta sizeSum_8 subringInProof_150 arithmeticSubmoduleMatrix_26 epInProof k2Impl arithmeticSubmoduleMatrix_22 HomSuccSubOneTheory.bound logPowBound_2 arithmeticSubmoduleMatrix_32
    apply ValuationSubringFiniteDimensional.mono
    case h =>
      repeat' with_reducible first
        | assumption | exact ValuationSubringFiniteDimensional.self | exact ValuationSubringFiniteDimensional.const _ | apply ValuationSubringFiniteDimensional.add | apply ValuationSubringFiniteDimensional.mul
        | apply ValuationSubringFiniteDimensional.addGtPow_3 | apply ValuationSubringFiniteDimensional.pow | apply ValuationSubringFiniteDimensional.instFactorialMax | apply ValuationSubringFiniteDimensional.valuationBound_8 | apply ValuationSubringFiniteDimensional.elim
        | apply ValuationSubringFiniteDimensional.pNeNatDegree | (apply ValuationSubringFiniteDimensional.eNNRealIdentity; assumption) | delta sizeSum_4 equivReflIooCarrier arithmeticSubmoduleMatrix_30
    all_goals decide

open ValuationSubringFiniteDimensional in
theorem addGt_188 {z : ℕ → ℕ} {T : ℕ → ℕ → ℕ} {j c J C : ℕ} (hz : ValuationSubringFiniteDimensional (fun b => b) j c z)
    (hT : ValuationSubringFiniteDimensional (fun p : ℕ × ℕ => p.1 + p.2) J C fun p => T p.1 p.2) :
    ValuationSubringFiniteDimensional (fun p : ℕ × ℕ => p.1 + p.2) (j + J) (c + C + 6) fun p => ArithmeticCondition_3.finrankBoundSize z T p.1 p.2 := by
  have f := hz.comp (self.lamInProof_2 fun p : ℕ × ℕ => Nat.le_add_right p.1 p.2)
  have t := hT.comp (u := fun p : ℕ × ℕ => (z p.1, p.2)) (f.add (self.lamInProof_2 fun p => Nat.le_add_left p.2 p.1))
  exact ((t.add (const 1)).mul f).mono (by omega) (by omega)

open ValuationSubringFiniteDimensional ArithmeticCondition_3 in
theorem towerBoundInProof_37 (d n : ℕ) : jumpBaseBound d n ≤ tower (100 * (d + 1)) (d + n) := by
  obtain ⟨hZImpl, hH, hD, -, -, -, -, -, -, -, hF⟩ := factorialGt_14
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := vIdentityGt
  have hB : ValuationSubringFiniteDimensional (fun b => b) 6 130 E.constantZero := fun _ _ _ hy hx => belowConstantZero hy hx
  have hK : ValuationSubringFiniteDimensional (fun b => b) 6 2510 (vIdentityInl sizeSum_4 sizeSum_8) := by
    delta vIdentityInl Function.comp
    exact h₀.eNNRealIdentity (h₂.eNNRealIdentity (h₃.eNNRealIdentity h₄))
  have hG := (((((hD.add hZImpl).add hH).add factorialGtFieldGt).add (hK.comp hF)).add
    ((const 100).mul (addGtPow_3 (e := 5) (self.add (const 1))))).mprInProof
  have hT := (const 2).mul (addGt_188 hF (addGt_188 h₄ (addGt_188 h₃ (addGt_188 h₂
    (T := fun g m => (E.constantZero (factorialVIdentityVIdentity inlInProof_14 g m) + 1) * factorialVIdentityVIdentity inlInProof_14 g m) (((hB.eNNRealIdentity h₁).add (const 1)).mul h₁)))))
  have h := finrankBoundGt_6 (T := fun b m => 2 * finrankBoundSize submoduleExtInl (logFactorialLog E.constantZero sizeSum_4 sizeSum_8) b m)
    (hG.mono (by decide) (by decide)) (hT.mono (by decide) (by decide)) d 0 (d + n + 20) (d + 2 * n + 5) (by omega)
    (belowInProof (a := d + 2 * n + 5) (by
      have : d + n < 2 ^ (d + n) := Nat.lt_two_pow_self
      rw [add_zero, pow_add]
      omega))
  have e : 100 * (d + 1) = 0 + (96 * d + 21) + 2 + (4 * d + 77) := by ring
  rw [e]
  exact (le_trans h (monotoneTower (0 + (96 * d + 21) + 2) (by omega))).trans (towerBoundInProof_29 _ _ _)

end Arithmetic.WittVectorMethod.LamIdentityAbcStatementCondition

theorem Arithmetic.WittVectorMethod.abcStatement : AbcStatement.SharpInequalityAtTowerCondition_2 := fun d n F _ _ hF x h0 h1 =>
  (abcStatementSharpInequalityAt_5 d n F hF x h0 h1).trans (add_le_add le_rfl (Nat.cast_le.2 (LamIdentityAbcStatementCondition.towerBoundInProof_37 d n)))
