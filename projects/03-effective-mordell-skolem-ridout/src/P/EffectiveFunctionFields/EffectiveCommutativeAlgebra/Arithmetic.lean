module
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.EtaleCoordinates
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

namespace Arithmetic.EffectiveAlgebra
open Arithmetic.V.EffectiveForm

def arithmeticInProof_297 : ℕ → ℕ := fun b => (b + 2) ^ (b + 2)

theorem valuationCondition_75 : ValuationCondition arithmeticInProof_297 :=
  ⟨fun a b h => (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)),
    fun _ => le_rfl⟩

theorem computableInProof_121 : Computable arithmeticInProof_297 := by
  have hpowImpl : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have haddImpl : Primrec fun b : ℕ => b + 2 := Primrec.nat_add.comp Primrec.id (Primrec.const 2)
  exact (hpowImpl.comp haddImpl haddImpl).to_comp

theorem computableInProof_68 (h : ComputableJumpCondition) : Computable jumpInProof_3 := by
  have hi : ∀ i, Computable (jump^[i] arithmeticInProof_297) := fun i => by
    induction i with
    | zero => exact computableInProof_121
    | succ i ih => rw [Function.iterate_succ_apply']; exact h _ ih
  exact hi 6

theorem jumpIdentity_7 : jumpInProof_3 = jump (jump (jump^[4] arithmeticInProof_297)) := by
  change jump^[4 + 1 + 1] arithmeticInProof_297 = _
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply']

theorem ackBound_8 (m n b : ℕ) : (ack m)^[n] b ≤ ack (m + 1) (n + b) := by
  induction n with
  | zero => simpa using (lt_ack_right _ _).le
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.add_right_comm, ack_succ_succ]
    exact ack_mono_right m ih

theorem powLeAck_6 {m : ℕ} (hm : 3 ≤ m) (x : ℕ) : 8 * 2 ^ x ≤ ack m x + 3 := by
  have h := ack_mono_left x hm
  have h₀ : 0 < 2 ^ x := Nat.two_pow_pos x
  simp only [ack_three, pow_add] at h
  omega

theorem jumpLeAck_2 {G : ℕ → ℕ} {m : ℕ} (hm : 4 ≤ m) (hG : ∀ b, G b ≤ (ack m)^[5] b) (b : ℕ) :
    jump G b ≤ (ack (m + 1))^[5] b := by
  have iter : ∀ n, G^[n] b ≤ ack (m + 1) (5 * n + b) := fun n => by
    refine le_trans (((ack_mono_right m).iterate 5).le_iterate_of_le hG n b) ?_
    rw [← Function.iterate_mul]
    exact ackBound_8 m _ b
  have mono := ack_mono_right (m + 1)
  have h₁ : b + 6 ≤ ack (m + 1) b := by have := add_add_one_le_ack (m + 1) b; omega
  have h₂ : 5 * 99 + b ≤ ack (m + 1) (ack (m + 1) b) := by
    have h₃ := powLeAck_6 (m := m + 1) (by omega) (b + 6)
    have h₄ : b < 2 ^ b := Nat.lt_two_pow_self
    have h₅ := mono h₁
    rw [pow_add] at h₃
    omega
  have h₆ := (iter 99).trans (mono h₂)
  have h₇ : b ≤ ack (m + 1) (ack (m + 1) (ack (m + 1) b)) :=
    le_trans (by omega) (lt_ack_right (m + 1) (ack (m + 1) (ack (m + 1) b))).le
  refine (iter _).trans (mono ?_)
  change _ ≤ ack (m + 1) (ack (m + 1) (ack (m + 1) (ack (m + 1) b)))
  generalize ack (m + 1) (ack (m + 1) (ack (m + 1) b)) = M at h₆ h₇ ⊢
  have h₈ := powLeAck_6 (m := m + 1) (by omega) M
  have h₉ : M < 2 ^ M := Nat.lt_two_pow_self
  omega

theorem jumpLeAck {G : ℕ → ℕ} (hG : ∀ b, G b ≤ (ack 4)^[5] b) (i b : ℕ) : jump^[i] G b ≤ (ack (4 + i))^[5] b := by
  induction i generalizing b with
  | zero => exact hG b
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact jumpLeAck_2 (by omega) ih b

theorem ackEqPow (n : ℕ) : ack 3 n + 3 = 2 ^ (n + 3) := by
  have h : 2 ^ 3 ≤ 2 ^ (n + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [ack_three]
  norm_num at h
  omega

theorem ackBound_35 (b : ℕ) : arithmeticInProof_297 b ≤ (ack 4)^[5] b := by
  have hx : b + 2 < 2 ^ (b + 2) := Nat.lt_two_pow_self
  have h₁ : arithmeticInProof_297 b ≤ 2 ^ 2 ^ (2 * b + 4) :=
    calc (b + 2) ^ (b + 2) ≤ (2 ^ (b + 2)) ^ (b + 2) := Nat.pow_le_pow_left hx.le _
      _ = 2 ^ ((b + 2) * (b + 2)) := by rw [← pow_mul]
      _ ≤ 2 ^ 2 ^ (2 * b + 4) := Nat.pow_le_pow_right (by norm_num) <|
        calc (b + 2) * (b + 2) ≤ 2 ^ (b + 2) * 2 ^ (b + 2) := Nat.mul_le_mul hx.le hx.le
          _ = 2 ^ (2 * b + 4) := by rw [← pow_add]; ring_nf
  have h₂ : 2 ^ 2 ^ (2 * b + 4) = ack 3 (ack 3 (2 * b + 1)) + 3 := by
    rw [ackEqPow, ackEqPow]
  have h₃ : ack 3 (ack 3 (2 * b + 1)) ≤ ack 4 (2 * b + 3) := by
    have h := ackBound_8 3 2 (2 * b + 1)
    rw [show 2 + (2 * b + 1) = 2 * b + 3 by ring] at h
    exact h
  have h₄ : ack 4 (2 * b + 3) + 3 ≤ ack 4 (2 * b + 4) := by
    have h : ack 4 (2 * b + 4) = ack 3 (ack 4 (2 * b + 3)) := ack_succ_succ 3 (2 * b + 3)
    have h' := add_add_one_le_ack 3 (ack 4 (2 * b + 3))
    omega
  have h₅ : 2 * b + 4 ≤ ack 4 b := by
    have h := ackEqPow b
    have h' : ack 3 b ≤ ack 4 b := ack_mono_left b (by norm_num)
    have hb : b < 2 ^ b := Nat.lt_two_pow_self
    have e : 2 ^ (b + 3) = 2 ^ b * 8 := by rw [pow_add]; norm_num
    omega
  have h₆ : ack 4 (ack 4 b) ≤ (ack 4)^[5] b :=
    calc ack 4 (ack 4 b) = (ack 4)^[2] b := rfl
      _ ≤ (ack 4)^[2] ((ack 4)^[3] b) :=
        (ack_mono_right 4).iterate 2 (Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 4 x).le) 3 b)
      _ = (ack 4)^[5] b := by rw [← Function.iterate_add_apply]
  have h₇ := ack_mono_right 4 h₅
  omega

theorem ackBound_50 (g : ℕ) : jumpInProof_3 g ≤ ack 11 (g + 5) := by
  rw [Nat.add_comm]
  exact (jumpLeAck ackBound_35 6 g).trans (ackBound_8 10 5 g)

theorem denNum (totalDegreeHomogeneousComponent : InfiniteMvPolynomialCondition_5) (totalDegreeDegreeMonomial : MvPolynomialCoeffCondition_5) (cardSubmatrix : MatrixMvPolynomialCondition_26)
    (hsizeHdiag : LiftIsFieldCondition_3) (hstepHcard : LiftIsFieldCondition_5) (leTransDegreeBound : LiftIsFieldCondition_4)
    (hcardCard_7 : LiftIsFieldCondition_2) (factorialDvdFactorialMulVecSmul : LiftIsFieldCondition_6) (leRflMono : LiftIsFieldCondition)
    (hcardMvPolynomial : LiftCondition_51) (hcardIdeal : LiftRegularCondition_2) (hcardAddBound : ArithmeticCondition_56) (leRflAddMem : LiftRegularCondition_3)
    (hcardHunit : LiftRegularCondition) (hcardDegreeBound : LiftCondition_137) (hGGHcard_3 : GermCondition)
    (finiteGenerator : ArithmeticCondition_22) (relativeInequalityAtLeRfl : LiftEtaleCoordinatesCondition_5) (hGGValuationCondition_2 : LiftEtaleCoordinatesCondition_3)
    (valuationConditionElim : LiftEtaleCoordinatesCondition_2) (awayInProof : LiftEtaleCoordinatesCondition) (hGGValuationCondition : LiftCondition_126)
    (specMonic : LiftCondition_159) (hGGHcoeff : LiftCondition_190) (charZeroFractionRing_2 : MvPolynomialTraceCondition)
    (hDAlgebraMap : SubalgebraMvPolynomialCondition_2) (hmonoNormalizationMonoid : MvPolynomialSubmoduleCondition_5) (valuationConditionEqZeroOrPos : LiftCondition_132)
    (hordBoundValuationCondition : ArithmeticCondition_95) (hsizeCard_2 : LiftCondition_205) (genIntermediateField : LiftCondition_196)
    (hGGInjective : LiftEtaleCoordinatesCondition_4) (size : ∀ G G', ClosedConditionDimCondition 3 G G' → SizeCalculus.ModelCondition G')
    (hspanHsize : SizeCalculus.LiftSpanCondition_2) (computableConst : ComputableJumpCondition) : BallEtaleSizedIteratesData := by
  have hHstepHcardIdentity : MatrixMvPolynomialCondition_18 := hstepHcard (hsizeHdiag totalDegreeHomogeneousComponent totalDegreeDegreeMonomial cardSubmatrix)
  have h₀ : ValuationCondition arithmeticInProof_297 := valuationCondition_75
  have key : ∀ S, ValuationCondition S → ChainLiftValidData S PairFilterLogUpdateCommData → ChainLiftValidData S DegreeBoundCondition → ChainLiftValidData S FamNatAbsCondition →
      ChainLiftValidData (jump (jump S)) fun G => PairFilterLogUpdateCommData G ∧ CharZeroIntermediateFieldCondition_2 G ∧ CharZeroDerivationCondition G := by
    intro S hS sizes degrees hJumpIdentity_14
    have step : ∀ {Q : (ℕ → ℕ) → Prop} (i : ℕ), (∀ G', Lift (S^[99 ^ i]) G' → Q G') →
        ChainLiftValidData (S^[99 ^ (i + 1)]) Q := fun i h G' hG' => h G' (hS.liftInProof_6 i hG')
    have polynomialInProof : ∀ {A : (ℕ → ℕ) → Prop} {j : ℕ} (i : ℕ), ChainLiftValidData (S^[99 ^ j]) A → j ≤ i → A (S^[99 ^ i]) :=
      fun i h hji => h _ fun b => hS.factorialBound_2 hji b
    have up : ∀ {A : (ℕ → ℕ) → Prop} {j : ℕ} (i : ℕ), ChainLiftValidData (S^[99 ^ j]) A → j ≤ i → ChainLiftValidData (S^[99 ^ i]) A :=
      fun i h hji G hG => h G fun b => (hS.factorialBound_2 hji b).trans (hG b)
    have hPowEqSizes : ChainLiftValidData (S^[99 ^ 0]) PairFilterLogUpdateCommData := fun G hG => sizes G fun b => by simpa using hG b
    have hPowEqDegrees : ChainLiftValidData (S^[99 ^ 0]) DegreeBoundCondition := fun G hG => degrees G fun b => by simpa using hG b
    have hPowIdentity_872 : ChainLiftValidData (S^[99 ^ 0]) FamNatAbsCondition := fun G hG =>
      hJumpIdentity_14 G fun b => by simpa using hG b
    have hIsFieldIdentity_2 : ChainLiftValidData (S^[99 ^ 1]) fun G => MatrixMvPolynomialCondition_28 G fun Λ _ => IsField Λ :=
      step 0 fun G' h => hcardCard_7 hHstepHcardIdentity _ G' h (polynomialInProof 0 hPowEqDegrees le_rfl)
    have solve : ChainLiftValidData (S^[99 ^ 1]) MatrixMvPolynomialCondition_5 :=
      step 0 fun G' h => hcardMvPolynomial hHstepHcardIdentity _ G' h (polynomialInProof 0 hPowEqDegrees le_rfl)
    have saturation : ChainLiftValidData (S^[99 ^ 1]) CharZeroIsAlgClosedCondition_21 :=
      step 0 fun G' h => hcardAddBound hHstepHcardIdentity _ G' h (polynomialInProof 0 hPowEqDegrees le_rfl)
    have hPowIdentity_574 : ChainLiftValidData (S^[99 ^ 1]) MvPolynomialCardCondition_43 :=
      step 0 fun G' h => hcardDegreeBound hHstepHcardIdentity _ G' h (polynomialInProof 0 hPowEqDegrees le_rfl)
    have hPowEqStep_3 : ChainLiftValidData (S^[99 ^ 1]) FamIsAlgebraicCondition_2 := step 0 fun G' h =>
      genIntermediateField _ G' h (polynomialInProof 0 hPowEqSizes le_rfl).1.2.1 (polynomialInProof 0 hPowEqSizes le_rfl).1.2.2.2.1
    have hPowEqStep_2 : ChainLiftValidData (S^[99 ^ 1]) MvPolynomialCardCondition_30 := step 0 fun G' h => hGGInjective _ G' h
    have cardIdentity_8 : ChainLiftValidData (S^[99 ^ 2]) NormedAddCommGroupInnerProduct_3 := step 1 fun G' h =>
      finiteGenerator _ G' h (polynomialInProof 1 hPowEqSizes (by norm_num)) (polynomialInProof 1 hPowIdentity_872 (by norm_num))
        (polynomialInProof 1 hPowEqStep_3 le_rfl) (polynomialInProof 1 hPowEqStep_2 le_rfl)
    have valueIdentity : ChainLiftValidData (S^[99 ^ 1]) EtaleCoordinates_2 :=
      step 0 fun G' h => hGGValuationCondition_2 _ G' h (polynomialInProof 0 hPowEqSizes le_rfl)
    have isTorsionFreeInProof : ChainLiftValidData (S^[99 ^ 2]) MatrixMvPolynomialCondition_31 :=
      step 1 fun G' h => factorialDvdFactorialMulVecSmul _ G' h (polynomialInProof 1 hIsFieldIdentity_2 le_rfl)
    have hYEqZero : ChainLiftValidData (S^[99 ^ 2]) MvPolynomialCardCondition_17 := step 1 fun G' h => hcardIdeal _ G' h (polynomialInProof 1 solve le_rfl)
    have syzygies : ChainLiftValidData (S^[99 ^ 3]) ArithmeticCondition_372 :=
      step 2 fun G' h => leRflMono _ G' h (polynomialInProof 2 hIsFieldIdentity_2 (by norm_num)) (polynomialInProof 2 isTorsionFreeInProof le_rfl)
    have hPowIdentity_870 : ChainLiftValidData (S^[99 ^ 3]) PolynomialMvPolynomialCondition_30 :=
      step 2 fun G' h => specMonic _ G' h (polynomialInProof 2 hYEqZero le_rfl)
    have hPowIdentity_877 : ChainLiftValidData (S^[99 ^ 4]) MatrixMvPolynomialCondition_14 :=
      step 3 fun G' h => leRflAddMem _ G' h (polynomialInProof 3 syzygies le_rfl)
    have regular : ChainLiftValidData (S^[99 ^ 5]) RegularImpl :=
      step 4 fun G' h => hcardHunit _ G' h (polynomialInProof 4 hPowIdentity_877 le_rfl) (polynomialInProof 4 solve (by norm_num))
    have valuationConditionIff : ChainLiftValidData (S^[99 ^ 5]) MatrixLinearIndependentCondition := step 4 fun G' h => hGGHcard_3 _ G' h (polynomialInProof 4 hPowIdentity_877 le_rfl)
    have linear : ChainLiftValidData (S^[99 ^ 5]) CharZeroIntermediateFieldCondition_2 := fun G hG =>
      ⟨up 5 syzygies (by norm_num) G hG, up 5 isTorsionFreeInProof (by norm_num) G hG, up 5 solve (by norm_num) G hG,
        up 5 hYEqZero (by norm_num) G hG, up 5 saturation (by norm_num) G hG, up 5 hPowIdentity_877 (by norm_num) G hG,
        regular G hG, up 5 hPowIdentity_574 (by norm_num) G hG, valuationConditionIff G hG⟩
    have relations : ChainLiftValidData (S^[99 ^ 6]) SpecialLinearGroupData :=
      step 5 fun G' h => relativeInequalityAtLeRfl _ G' h (polynomialInProof 5 linear le_rfl) (polynomialInProof 5 cardIdentity_8 (by norm_num))
    have rootIff_2 : ChainLiftValidData (S^[99 ^ 7]) ToLinearMapSmulEqZModAddRightData := step 6 fun G' h =>
      valuationConditionElim _ G' h (polynomialInProof 6 linear (by norm_num)) (polynomialInProof 6 relations le_rfl) (polynomialInProof 6 valueIdentity (by norm_num))
    have kernel : ChainLiftValidData (S^[99 ^ 7]) FamCardCondition := step 6 fun G' h =>
      awayInProof _ G' h (polynomialInProof 6 linear (by norm_num)) (polynomialInProof 6 relations le_rfl) (polynomialInProof 6 valueIdentity (by norm_num))
    have hPowEqStep_5 : ChainLiftValidData (S^[99 ^ 7]) FamFormallySmoothCondition := step 6 fun G' h =>
      hGGValuationCondition _ G' h (polynomialInProof 6 linear (by norm_num)) (polynomialInProof 6 relations le_rfl)
    have hPowEqStep_4 : ChainLiftValidData (S^[99 ^ 8]) MvPolynomialPolynomialCondition_8 := step 7 fun G' h =>
      hGGHcoeff _ G' h (polynomialInProof 7 hPowEqSizes (by norm_num)) (polynomialInProof 7 linear (by norm_num))
        (polynomialInProof 7 cardIdentity_8 (by norm_num)) (polynomialInProof 7 relations (by norm_num)) (polynomialInProof 7 rootIff_2 le_rfl)
        (polynomialInProof 7 hPowIdentity_870 (by norm_num))
    have hPowEqStep : ChainLiftValidData (S^[99 ^ 8]) MvPolynomialSubringCondition_16 := step 7 fun G' h =>
      valuationConditionEqZeroOrPos charZeroFractionRing_2 _ G' h (polynomialInProof 7 hPowEqSizes (by norm_num)) (polynomialInProof 7 kernel le_rfl)
    have below : ∀ {A : (ℕ → ℕ) → Prop} {j : ℕ}, ChainLiftValidData (S^[99 ^ j]) A → j ≤ 99 → A (jump S) :=
      fun h hj => h _ fun b => hS.powLeJump hj b
    have closure : ChainLiftValidData (jump (jump S)) ValuationSubringIdealCondition_2 := fun G hG =>
      hordBoundValuationCondition hDAlgebraMap hmonoNormalizationMonoid (jump S) G ⟨hS.jumpImpl, hG⟩ (below hPowEqSizes (by norm_num))
        (below cardIdentity_8 (by norm_num)) (below hPowEqStep (by norm_num))
    have top : ∀ {A : (ℕ → ℕ) → Prop} {j : ℕ}, ChainLiftValidData (S^[99 ^ j]) A → j ≤ 99 → ChainLiftValidData (jump (jump S)) A :=
      fun h hj G hG => h G fun b => ((hS.powLeJump hj b).trans (hS.jumpImpl.xLeJump b)).trans (hG b)
    exact fun G hG => ⟨top hPowEqSizes (by norm_num) G hG, top linear (by norm_num) G hG,
      ⟨top relations (by norm_num) G hG, top rootIff_2 (by norm_num) G hG, top kernel (by norm_num) G hG,
        top hPowEqStep_5 (by norm_num) G hG, top hPowEqStep_4 (by norm_num) G hG, closure G hG⟩⟩
  have hSizeIdentity_23 := size arithmeticInProof_297 (jump^[3] arithmeticInProof_297) ⟨h₀, fun _ => le_rfl⟩
  have sizes : ChainLiftValidData (jump^[4] arithmeticInProof_297) PairFilterLogUpdateCommData := fun G hG => by
    refine ⟨size arithmeticInProof_297 G ⟨h₀, fun b => (h₀.jumpLeRoot 3 1 b).trans (hG b)⟩,
      hspanHsize (jump^[3] arithmeticInProof_297) G ⟨h₀.valuationConditionEffectiveForm 3, fun b => ?_⟩ hSizeIdentity_23.1 hSizeIdentity_23.2.2.2.1⟩
    rw [Function.iterate_one, ← Function.iterate_succ_apply' jump 3 arithmeticInProof_297]
    exact hG b
  have degrees : ChainLiftValidData (jump^[4] arithmeticInProof_297) DegreeBoundCondition := fun G hG =>
    leTransDegreeBound (jump^[3] arithmeticInProof_297) G ⟨h₀.valuationConditionEffectiveForm 3, fun b => by
      rw [Function.iterate_one, ← Function.iterate_succ_apply' jump 3 arithmeticInProof_297]
      exact hG b⟩
  have hJumpIdentity_14 : ChainLiftValidData (jump^[4] arithmeticInProof_297) FamNatAbsCondition := fun G hG =>
    hsizeCard_2 (jump^[3] arithmeticInProof_297) G ⟨h₀.valuationConditionEffectiveForm 3, fun b => by
      rw [Function.iterate_one, ← Function.iterate_succ_apply' jump 3 arithmeticInProof_297]
      exact hG b⟩ hSizeIdentity_23.1 hSizeIdentity_23.2.2.2.1
  refine ⟨hHstepHcardIdentity, ?_, computableInProof_68 computableConst, ackBound_50, ?_⟩ <;> rw [jumpIdentity_7]
  · exact (h₀.valuationConditionEffectiveForm 4).jumpImpl.jumpImpl
  · exact key _ (h₀.valuationConditionEffectiveForm 4) sizes degrees hJumpIdentity_14

end Arithmetic.EffectiveAlgebra
