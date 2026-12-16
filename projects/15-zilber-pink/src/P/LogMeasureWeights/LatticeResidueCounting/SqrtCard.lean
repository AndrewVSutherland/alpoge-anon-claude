module
public import P.LogMeasureWeights.LatticeResidueCounting.ReprExpectEqSumDivCard
public import P.LogMeasureWeights.LatticeResidueCounting.LocNIdentity
public import P.LogMeasureWeights.LatticeResidueCounting.SubmoduleZModLamOnePointData
public import P.LogMeasureWeights.LatticeResidueCounting.SqrtLog
public import P.LogMeasureWeights.LatticeResidueCounting.SubmoduleConditionLeSqrt
public import P.LogMeasureWeights.LatticeResidueCounting.SubfieldNeZero
public import P.LogMeasureWeights.LatticeResidueCounting.ValuationConditionIffGeneral

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

namespace PairMemDomUpperData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)
variable {H' k : ℕ} {G : Subgroup mixedRenamingGroup} [Fintype G]

def ltOfLtOfLe_2 (hk : k ≤ H') (i : Fin k) : w.D → Fin H' := fun _ => ⟨i, lt_of_lt_of_le i.2 hk⟩

def nInProof (hk : k ≤ H') : Fin k → (Bool × (w.D → Fin H')) × G := fun i => ((false, w.ltOfLtOfLe_2 hk i), 1)

theorem numberFieldBound_2 {Y : ℕ} (hY : 1 ≤ Y) {a : 𝓞 L} (ha : NumberField.house (a : L) ≤ (Y : ℝ) ^ 2) (i j : Fin 2) :
    NumberField.house (((!![1, -a; 0, 1] : Matrix (Fin 2) (Fin 2) (𝓞 L)) i j : 𝓞 L) : L) ≤ ((Y ^ 2 : ℕ) : ℝ) := by
  have h1 : (1 : ℝ) ≤ ((Y ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hY
  have honeImpl : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_pow (1 : L) 0
  have hzeroImpl : NumberField.house (0 : L) = 0 := by simp [NumberField.house]
  have hneg : NumberField.house (-(a : L)) = NumberField.house (a : L) := by simp [NumberField.house]
  fin_cases i <;> fin_cases j <;> simp [honeImpl, hzeroImpl, hneg] <;> push_cast <;> linarith

end PairMemDomUpperData

namespace PairMemDomUpperData.IdealPrimesAlgebraMapAbsNormEqData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {Y : ℕ} {ζ : ℝ}
  (T : w.IdealPrimesAlgebraMapAbsNormEqData ω Y ζ)
variable {H' k : ℕ} {G : Subgroup mixedRenamingGroup} [Fintype G]

open Classical in
def injectiveSubfield (β : L ≃ₐ[ℚ] L) (hk : k ≤ H') (x : Fin k → (Bool × (w.D → Fin H')) × G) :
    Fin k → (Bool × (w.D → Fin H')) × G :=
  if Function.Injective (fun i => T.existsIdealMvPolynomial (w.subfieldInProof_6 β (x i).1)) then x else w.nInProof hk

theorem injectiveGtSubfield (β : L ≃ₐ[ℚ] L) (hD : 0 < Fintype.card w.D) (hk : k ≤ H')
    (x : Fin k → (Bool × (w.D → Fin H')) × G) :
    Function.Injective (fun i => T.existsIdealMvPolynomial (w.subfieldInProof_6 β (T.injectiveSubfield β hk x i).1)) := by
  unfold injectiveSubfield
  split_ifs with h
  · exact h
  · intro i j hij
    have hs : ∑ c, w.linearIndependentMemSubmodule β c ≠ 0 := by
      intro h0
      obtain ⟨c⟩ : Nonempty w.D := Fintype.card_pos_iff.mp hD
      have := Fintype.linearIndependent_iff.mp (w.linearIndependentMemSubmodule β).linearIndependent (fun _ => (1 : ℤ)) (by simpa using h0) c
      exact one_ne_zero this
    have hm : (T.m₀ : 𝓞 L) ≠ 0 := by exact_mod_cast T.hValuePos_17.ne'
    simp only [nInProof, ltOfLtOfLe_2, subfieldInProof_6, reprInProof_2, IdealPrimesAlgebraMapAbsNormEqData.existsIdealMvPolynomial, Bool.false_eq_true, ite_false] at hij
    rw [← Finset.smul_sum, ← Finset.smul_sum] at hij
    have h2 := smul_left_injective ℤ hs (mul_left_cancel₀ hm hij)
    exact Fin.ext (by omega)

theorem locInProof_30 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) : Loc (T.IntermediateFieldFiniteDimensional_2 β N' l) := by
  obtain ⟨I₀, h₀⟩ := T.locInProof_26 β (N' := N') 0
  obtain ⟨I₁, h₁⟩ := T.locInProof_26 β (N' := N') 1
  refine ⟨I₀ ∪ I₁, fun x y hxy => ?_⟩
  have e0 : T.U β N' x = T.U β N' y := by
    simpa [IdealPrimesAlgebraMapAbsNormEqData.V] using h₀ (fun i hi => hxy i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi))
  have e1 : T.U' β N' x - T.U β N' x = T.U' β N' y - T.U β N' y := by
    simpa [IdealPrimesAlgebraMapAbsNormEqData.V] using h₁ (fun i hi => hxy i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi))
  have e2 : T.U' β N' x = T.U' β N' y := by linear_combination e1 + e0
  unfold IdealPrimesAlgebraMapAbsNormEqData.IntermediateFieldFiniteDimensional_2 IdealPrimesAlgebraMapAbsNormEqData.Yv
  rw [e0, e2]

theorem setoidLeSqrt_2 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (l : Bool × 𝓞 L) :
    radius (w.W.F (PartitionPath.F (Setoid.ker (T.IntermediateFieldFiniteDimensional_2 β N' l)))) ≤
      Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2) := by
  exact ZeroFreeHalfPlane.Field.QuantitativeImpl.KerDefSuccPredEqOfPosTheory.setoidLeSqrt T β hY hN l

theorem submoduleConditionLeSqrt_2 {N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') {θ : ℝ≥0} (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (g : mixedRenamingGroup) :
    radius (w.W.F (((PartitionPath.negativeStep ⊤ (w.cardInProof_6 Y N')).dilate θ).move g.1)) ≤
      Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2) := by
  exact ZeroFreeHalfPlane.Field.QuantitativeImpl.KerDefSuccPredEqOfPosTheory.submoduleConditionLeSqrt w hY hN hθ hθ₁ g

theorem submoduleConditionCard {N' : ℕ} {θ : ℝ≥0} (hθ : 0 < θ) (g : mixedRenamingGroup) :
    (((PartitionPath.negativeStep ⊤ (w.cardInProof_6 Y N')).dilate θ).move g.1).IsFinitelySupportedFiltration := by
  exact ZeroFreeHalfPlane.FalseEqTrueOfCompIffTheory.submoduleConditionEvalIff Y (w.cardInProof_5 Y N') hθ g

def sqrtCard (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (t : ℝ) (θ : ℝ≥0) (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (hD : 0 < Fintype.card w.D) (hk : k ≤ H') (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (logMax_18 : ∀ b : Bool × (w.D → Fin H'), NumberField.house ((T.existsIdealMvPolynomial (w.subfieldInProof_6 β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2)
    (flagInProof : ∀ b : Bool × (w.D → Fin H'), T.existsIdealMvPolynomial (w.subfieldInProof_6 β b) ≠ 0)
    (x : Fin k → (Bool × (w.D → Fin H')) × G) :
    LamMatrixDetEqToNNRealData w (Y ^ 2) t (k * t) (Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2)) where
  k := k
  existsIsUnitFactorial i := !![1, -T.existsIdealMvPolynomial (w.subfieldInProof_6 β (T.injectiveSubfield β hk x i).1); 0, 1]
  det_eq i := by simp [Matrix.det_fin_two]
  matrixInProof_15 i j hij h := hij (T.injectiveGtSubfield β hD hk x (by simpa [eq_comm] using h))
  normLeHeight v i j := PairMemDomUpperData.numberFieldBound_2 (L := L) (by omega) (logMax_18 _) i j
  hMulEqLam := rfl
  filterLocal i := PartitionPath.F (Setoid.ker (T.IntermediateFieldFiniteDimensional_2 β N' (w.subfieldInProof_6 β (T.injectiveSubfield β hk x i).1)))
  finiteIndexInProof_2 i := ((PartitionPath.negativeStep ⊤ (w.cardInProof_6 Y N')).dilate θ).move ((T.injectiveSubfield β hk x i).2 : mixedRenamingGroup).1
  plus i := ⟨setoidKer (T.locInProof_30 β _), IdealPrimesAlgebraMapAbsNormEqData.submoduleConditionCard (w := w) (Y := Y) (N' := N') hθ _⟩
  filterLeB i := ⟨T.setoidLeSqrt_2 β hY hN _, IdealPrimesAlgebraMapAbsNormEqData.submoduleConditionLeSqrt_2 (w := w) (N' := N') hY hN hθ hθ₁ _⟩
  read i := by simpa using flagInProof _

theorem numberFieldLePow_2 (β : L ≃ₐ[ℚ] L) {S : ℝ} (hc1 : 100 ≤ w.algebraMapInProof) (hd : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof)
    (hζ : ζ ≤ S⁻¹ ^ 300) (hS : 100 ≤ S) (h3 : 3 * w.algebraMapInProof ^ 2 * w.cardInProof_9 Y S ≤ w.cardInProof_8 Y)
    (h2 : 2 * w.algebraMapInProof * w.cardInProof_8 Y ≤ (Y : ℝ) ^ 2) (b : Bool × (w.D → Fin (w.cardInProof_9 Y S))) :
    NumberField.house ((T.existsIdealMvPolynomial (w.subfieldInProof_6 β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2 := by
  exact ZeroFreeHalfPlane.Field.QuantitativeImpl.FalseEqTrueOfCompIffTheory.numberFieldLePow_3 T β hc1 hd hζ hS h3 h2 b

theorem subfieldNeZero_2 (β : L ≃ₐ[ℚ] L) {S : ℝ} (hc1 : 100 ≤ w.algebraMapInProof) (hd : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof)
    (hS : 100 ≤ S) (hc : w.algebraMapInProof ^ 10 ≤ S) (h3 : 3 * w.algebraMapInProof ^ 2 * w.cardInProof_9 Y S ≤ w.cardInProof_8 Y)
    (b : Bool × (w.D → Fin (w.cardInProof_9 Y S))) :
    T.existsIdealMvPolynomial (w.subfieldInProof_6 β b) ≠ 0 := by
  exact ZeroFreeHalfPlane.Field.QuantitativeImpl.FalseEqTrueOfCompIffTheory.subfieldNeZero_3 T β hc1 hd hS hc h3 b

theorem sqrtCardIffGeneralPosition (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {t : ℝ} {θ : ℝ≥0} (hY : 2 ≤ Y)
    (hN : 2 ≤ N') (hD : 0 < Fintype.card w.D) (hk : k ≤ H') (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (logMax_18 : ∀ b : Bool × (w.D → Fin H'), NumberField.house ((T.existsIdealMvPolynomial (w.subfieldInProof_6 β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2)
    (flagInProof : ∀ b : Bool × (w.D → Fin H'), T.existsIdealMvPolynomial (w.subfieldInProof_6 β b) ≠ 0) {P : Nat.Primes} {n : ℕ} (hIn : w.subalgebraInProof ω)
    (hP : P ∈ ω.S) (hn : 1 ≤ n) {N'' : Finset (ZMod P)}
    (hoff : ∀ b : Bool × (w.D → Fin H'), ((T.idealInProof P n (w.subfieldInProof_6 β b) : ℤ) : ZMod P) ∉ N'')
    (x : Fin k → (Bool × (w.D → Fin H')) × G) :
    (T.sqrtCard β N' t θ hY hN hD hk hθ hθ₁ logMax_18 flagInProof x).ValuationCondition P ↔
      InjectiveClsCondition (GeneralPositionImpl.onePointSubfield_3 (P : ℕ) (T.idealInProof P n ∘ w.subfieldInProof_6 β) G) (GeneralPositionImpl.onePointSubfield_4 (P : ℕ) N'') (T.injectiveSubfield β hk x) := by
  exact ZeroFreeHalfPlane.Field.QuantitativeImpl.ValCoeUnitCoprimeOfCompIffTheory.valuationConditionIffGeneral (G := G) T β (T.sqrtCard β N' t θ hY hN hD hk hθ hθ₁ logMax_18 flagInProof x)
    (T.injectiveSubfield β hk x) (fun _ => rfl) hIn hP hn hoff

theorem injectiveSubfieldEqX (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} {n : ℕ} (hk : k ≤ H') {N'' : Finset (ZMod P)}
    {x : Fin k → (Bool × (w.D → Fin H')) × G}
    (hx : InjectiveClsCondition (GeneralPositionImpl.onePointSubfield_3 (P : ℕ) (T.idealInProof P n ∘ w.subfieldInProof_6 β) G) (GeneralPositionImpl.onePointSubfield_4 (P : ℕ) N'') x) :
    T.injectiveSubfield β hk x = x := by
  unfold injectiveSubfield
  rw [if_pos]
  intro i j hij
  apply hx.1
  dsimp only at hij
  simp only [Function.comp, GeneralPositionImpl.onePointSubfield_3, IdealPrimesAlgebraMapAbsNormEqData.idealInProof, hij]

end PairMemDomUpperData.IdealPrimesAlgebraMapAbsNormEqData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
