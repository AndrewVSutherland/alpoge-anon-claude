import P.BombieriLangHeights.HeightTransferSites.AboveGen
import P.BombieriLangHeights.HeightTransferSites.ExistsLift
import P.BombieriLangHeights.HeightTransferSites.LiftValuationCondition
import P.BombieriLangHeights.HeightTransferSites.RestrictDegreeDegreeOf
import P.BombieriLangHeights.HeightTransferSites.IsDiscreteValuationRingExistsBase
import P.BombieriLangHeights.HeightTransferSites.HfgHunit
import P.BombieriLangHeights.HeightTransferSites.PoleDivisorDen
import P.BombieriLangHeights.HeightTransferSites.DerivIdealSheafIteratePowLe

namespace Arithmetic.ProjectiveHeights

open V.EffectiveForm HeightTransfer MilnorWood Brody TwoTopTheory

theorem jumpInProof_43 {G : ℕ → ℕ} (h : ValuationCondition G) : ChainLiftValidData (jump^[5] G) MvPolynomialDataCondition_9 := by
  have t := TupleHeightInequality.denNum (h.valuationConditionEffectiveForm 3) fun _ h' => liftConditionHmonoHG _ _ ⟨h, h'⟩
  have maximalIdealIdentity_2 : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[5] G = f (f (f^[3] G)) := fun _ => rfl
  rw [maximalIdealIdentity_2]
  generalize jump (jump^[3] G) = H at t
  have h₀ := t.good
  have e := TupleHeightInequality.filterInProof_2
  have p := Cone.filterInProof_2
  have detMatrix := p.divisors p.present (e.liftCondition_59 t.langInProof_3 t.generatorInProof t.langInProof_2)
    (e.liftCondition_62 t.generatorInProof t.dual t.ext)
  have ul := h₀.liftInProof_3 0 fun _ h => e.liftCondition_68 t.conductor _ _ h (t.bGt.at h₀ 0) (t.generator.at h₀ 0)
  have psImpl := h₀.liftInProof_3 0 fun _ h => e.submoduleInProof_58 t.pole _ _ h (t.bGt.at h₀ 0) (t.generator.at h₀ 0)
  have isUnitComap := h₀.liftInProof_3 0 fun _ h => e.cut _ _ h (t.bGt.at h₀ 0)
  have cl := h₀.liftInProof_3 0 fun _ h => p.clear _ _ h
  have optionEquivLeftInProof_2 := h₀.liftInProof_3 1 fun _ h => p.normLeEval p.present _ _ h (ul.at h₀ 1) (psImpl.at h₀ 1)
    (e.generatorInProof_2 t.pole _ (t.finiteDimensionalIffFg.at h₀ 1)) (isUnitComap.at h₀ 1)
  have ce := h₀.liftInProof_3 2 fun _ h => poleDivisor t.pole detMatrix _ _ h (t.bGt.at h₀ 2) (optionEquivLeftInProof_2.at h₀ 2) (cl.at h₀ 2)
  exact (h₀.liftInProof_3 3 fun _ h => leTransOneLePow_3 (restrictDegreeInProof t.pole) isDiscreteValuationRingExists _ _ h (ce.at h₀ 3)).next h₀

theorem ackBound_51 {m k : ℕ} (h : m ≤ k) (b : ℕ) : (ack m)^[5] b ≤ (ack k)^[5] b :=
  (ack_mono_right _).iterate_le_of_le (fun x => ack_mono_left x h) 5 b

theorem monomialLeCard (k b : ℕ) : (ack k)^[5] b ≤ ack (k + 1) (b + 5) := Nat.add_comm 5 b ▸ ackBound_8 k 5 b

theorem jumpAck_5 {m : ℕ} (hm : 16 ≤ m) : SchemeBranchSmoothCurveIntegralData (jump (ack m)^[5]) :=
  jumpInProof_10 (valuationConditionAck (m := 4) (by norm_num)) (valuationConditionAck (by omega))
    (fun b => (jumpLeAck (fun _ => le_rfl) 9 b).trans (ackBound_51 (by omega) b))
    (fun b => (ackBound_18 b).trans (ackBound_51 hm b)) explicitInequalities_2.1.2.1

theorem jumpAck_4 (mono : MvPolynomialAlgebraicIndependent) {m : ℕ} (hm : 16 ≤ m) : ChainLiftValidData (jump (ack m)^[5])^[99 ^ 1] LevelWith :=
  have k := jumpAck_5 hm
  have hK : ValuationCondition (ack m)^[5] := valuationConditionAck (by omega)
  k.good.liftInProof_3 0 fun _ h => secInd mono hNposPowPos hglueHleadHlCommon ⟨hK, hK.powLeJump (i := 1) (by norm_num)⟩
    (jumpInProof_43 (valuationConditionAck (m := 4) (by norm_num)) _ fun b =>
      (jumpLeAck (fun _ => le_rfl) 5 b).trans (ackBound_51 (by omega) b)) h (k.impArithmeticGt _ fun _ => le_rfl)

theorem jumpLeAck_8 {m : ℕ} (hm : 4 ≤ m) (b : ℕ) : jump (jump (ack m)^[5]) b ≤ ack (m + 3) (b + 5) :=
  (jumpLeAck_2 (by omega) (jumpLeAck_2 hm fun _ => le_rfl) b).trans (monomialLeCard _ b)

theorem ackGt_30 (mono : MvPolynomialAlgebraicIndependent) {m : ℕ} (hm : 16 ≤ m) : LevelWith fun g => ack (m + 3) (g + 5) :=
  (jumpAck_4 mono hm).next (jumpAck_5 hm).good (by norm_num) _ (jumpLeAck_8 (by omega))

theorem ackGt_23 (mono : MvPolynomialAlgebraicIndependent) {j m : ℕ} (hj : j ≤ m) (hm : 16 ≤ m) (levels : CoeffCondition fun n => n * ack j (n + 1)) :
    (MvPolynomialDataCondition_6 fun g => ack (m + 3) (g + 5)) ∧ (FamGenCondition fun g => ack (m + 5) (g + 5)) ∧
      (SearchHeights.NumberFieldDimCondition → IsGeneralTypeSearchHeightsCondition → CharZeroNumberFieldCondition_3 fun g => ack (m + 5) (g + 5)) := by
  have k := jumpAck_5 hm
  have k' := jumpAck_5 (hm.trans m.le_succ)
  have hK : ValuationCondition (ack m)^[5] := valuationConditionAck (by omega)
  have hK' : ValuationCondition (ack (m + 1))^[5] := valuationConditionAck (by omega)
  have up : ∀ b, jump (ack m)^[5] b ≤ (ack (m + 1))^[5] b := jumpLeAck_2 (by omega) fun _ => le_rfl
  have small : ∀ b, ack j b ≤ jump (ack m)^[5] b := fun b => ((ack_mono_left b hj).trans
    (Function.id_le_iterate_of_id_le (fun x => (lt_ack_right m x).le) 4 _)).trans (hK.xLeJump b)
  have top : ∀ b, jump (jump (jump (ack (m + 1))^[5])) b ≤ ack (m + 5) (b + 5) := fun b =>
    (jumpLeAck_2 (by omega) (jumpLeAck_2 (by omega) (jumpLeAck_2 (m := m + 1) (by omega) fun _ => le_rfl)) b).trans
      (monomialLeCard _ b)
  have two := jumpLeAck_8 (m := m) (by omega)
  have le := jumpAck_4 mono hm
  have mid := hK'.powLeJump (i := 2) (by norm_num)
  generalize jump (ack m)^[5] = G at *
  generalize (ack (m + 1))^[5] = K at *
  have hG := k.good
  have singleMembership := hG.liftInProof_3 1 fun _ h => countableEqEval levels (fun n hn => Nat.mul_pos hn (ack_pos _ _))
    (fun n => hG.up (hG.mulLeMax (hG.bLePow 2 n) ((small _).trans (hG.powBoundInProof_4 (i := 1)
      ((Nat.le_succ _).trans (hG.addBound_4 n))))) (by norm_num)) h (le.at hG 1)
  have lift : Lift (jump (jump K)) fun g => ack (m + 5) (g + 5) :=
    ⟨k'.good.jumpImpl, fun b => (k'.good.jumpImpl.powLeJump (i := 1) (by norm_num) b).trans (top b)⟩
  have field := singleMembership _ fun b => (hG.1.iterate_le_of_le up _ b).trans (mid b)
  exact ⟨singleMembership.next hG (by norm_num) _ two, canonicalHeightsOneNeZero k'.good k'.good.xLeJump lift k'.bGt k'.algebraicIndependentGtIdeal field,
    fun dual all => aboveGen dual all k'.good k'.good.xLeJump lift k'.bGt k'.algebraicIndependentGtIdeal field⟩

end Arithmetic.ProjectiveHeights
