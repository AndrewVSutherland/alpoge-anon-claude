module
public import P.LogMeasureWeights.WeightFamilyBounds.SubmoduleZModLamOnePointData
public import P.LogMeasureWeights.LatticeResidueCounting.SubmoduleSizeLeSqrt
public import P.LogMeasureWeights.LatticeResidueCounting.AddMulEmodSelfLeft

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {Y N' H' k : ℕ} {G : Subgroup mixedRenamingGroup} [Fintype G]

def ltOfLtOfLe (hk : k ≤ H') : Fin k → (Bool × Fin H') × G :=
  fun j => ((false, ⟨j, lt_of_lt_of_le j.2 hk⟩), 1)

open Classical in
def injectiveInProof_52 (Y H' : ℕ) (hk : k ≤ H') (x : Fin k → (Bool × Fin H') × G) : Fin k → (Bool × Fin H') × G :=
  if Function.Injective (fun j => CoprimeCardCondition.existsIdealMvPolynomial Y H' (x j).1) then x else ltOfLtOfLe hk

namespace FalseEqTrueOfCompIffTheory

theorem rLeSqrt (Y N' : ℕ) {r : ℝ} (h : r ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N'))) :
    r ≤ Real.sqrt (2 * Real.log ((Y * N' : ℕ) : ℝ) + 2) :=
  h.trans (Real.sqrt_le_sqrt (by push_cast; linarith))

theorem oneBound_163 (Y H' : ℕ) (y : Bool × Fin H') : 1 ≤ CoprimeCardCondition.existsIdealMvPolynomial Y H' y := by
  unfold CoprimeCardCondition.existsIdealMvPolynomial; split_ifs <;> omega

theorem addBound_266 (Y H' : ℕ) (y : Bool × Fin H') : CoprimeCardCondition.existsIdealMvPolynomial Y H' y ≤ Y + H' := by
  have := y.2.2
  unfold CoprimeCardCondition.existsIdealMvPolynomial; split_ifs <;> omega

omit [Fintype G] in
theorem injectiveGt_21 (Y H' : ℕ) (hk : k ≤ H') (x : Fin k → (Bool × Fin H') × G) :
    Function.Injective (fun j => CoprimeCardCondition.existsIdealMvPolynomial Y H' (injectiveInProof_52 Y H' hk x j).1) := by
  unfold injectiveInProof_52
  split_ifs with h
  · exact h
  · intro i j hij
    simp only [ltOfLtOfLe, CoprimeCardCondition.existsIdealMvPolynomial, Bool.false_eq_true, ite_false] at hij
    exact Fin.ext (by omega)

theorem submoduleConditionEvalIff (Y N' : ℕ) {θ : ℝ≥0} (hθ : 0 < θ) (g : mixedRenamingGroup) :
    (((PartitionPath.negativeStep ⊤ (zMod_20 Y N')).dilate θ).move g.1).IsFinitelySupportedFiltration :=
  aevalIffImpMap.move (aevalIffImpMap.scale (submoduleCondition _) (by exact_mod_cast hθ)) g.2

end FalseEqTrueOfCompIffTheory

open FalseEqTrueOfCompIffTheory in
def sqrtLog_5 (A : ArithmeticGaussianGeometry) (Y N' H' : ℕ) (t : ℝ) (θ : ℝ≥0) (hY : 2 ≤ Y) (hN : 2 ≤ N') (hHImpl : H' ≤ Y)
    (hk : k ≤ H') (ht : 0 < t) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (x : Fin k → (Bool × Fin H') × G) :
    LamMatrixDetEqToNNRealData A (2 * Y) t (k * t) (Real.sqrt (2 * Real.log ((Y * N' : ℕ) : ℝ) + 2)) where
  k := k
  existsIsUnitFactorial j := !![1, -CoprimeCardCondition.existsIdealMvPolynomial Y H' (injectiveInProof_52 Y H' hk x j).1; 0, 1]
  det_eq j := by simp [Matrix.det_fin_two]
  matrixInProof_15 i j hij := by
    intro h
    apply hij
    apply injectiveGt_21 Y H' hk x
    simp at h
    show CoprimeCardCondition.existsIdealMvPolynomial Y H' (injectiveInProof_52 Y H' hk x i).1 = CoprimeCardCondition.existsIdealMvPolynomial Y H' (injectiveInProof_52 Y H' hk x j).1
    omega
  sup_le j := by
    have h1 := oneBound_163 Y H' (injectiveInProof_52 Y H' hk x j).1
    have h2 := FalseEqTrueOfCompIffTheory.addBound_266 Y H' (injectiveInProof_52 Y H' hk x j).1
    have h3 : ((CoprimeCardCondition.existsIdealMvPolynomial Y H' (injectiveInProof_52 Y H' hk x j).1).natAbs : ℤ) = CoprimeCardCondition.existsIdealMvPolynomial Y H' (injectiveInProof_52 Y H' hk x j).1 :=
      Int.natAbs_of_nonneg (by omega)
    unfold maxEntryNatAbs
    refine Finset.sup_le fun q _ => ?_
    rcases q with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp <;> omega
  hMulEqLam := rfl
  filterLocal j := PartitionPath.F (Setoid.ker (submoduleInProof_96 Y N' (CoprimeCardCondition.existsIdealMvPolynomial Y H' (injectiveInProof_52 Y H' hk x j).1)))
  finiteIndexInProof_2 j := ((PartitionPath.negativeStep ⊤ (zMod_20 Y N')).dilate θ).move ((injectiveInProof_52 Y H' hk x j).2 : mixedRenamingGroup).1
  plus j := ⟨setoidKer (locInProof_16 _ _ _), submoduleConditionEvalIff Y N' hθ _⟩
  filterLeB j := by
    have hR := submoduleSizeLeSqrt A.toGaussianGeometry hY hN
    refine ⟨rLeSqrt Y N' (hR.2.1 _), ?_⟩
    have hs : ((PartitionPath.negativeStep ⊤ (zMod_20 Y N')).dilate θ).IsFinitelySupportedFiltration :=
      aevalIffImpMap.scale (submoduleCondition _) (by exact_mod_cast hθ)
    have g2 := ((injectiveInProof_52 Y H' hk x j).2 : mixedRenamingGroup).2
    show radius (A.F (((PartitionPath.negativeStep ⊤ (zMod_20 Y N')).dilate θ).move ((injectiveInProof_52 Y H' hk x j).2 : mixedRenamingGroup).1)) ≤ _
    rw [(GaussianGeometry.normIdentity _ (submoduleConditionEvalIff Y N' hθ _)).2, hs.moveEqNorm g2,
      (submoduleCondition _).evalIffEqNorm (by exact_mod_cast hθ), ← (GaussianGeometry.normIdentity A.toGaussianGeometry (submoduleCondition _)).2]
    have h0 : 0 ≤ radius (A.F (PartitionPath.negativeStep ⊤ (zMod_20 Y N'))) := dist_nonneg
    refine rLeSqrt Y N' ?_
    calc (θ : ℝ) * radius (A.F (PartitionPath.negativeStep ⊤ (zMod_20 Y N')))
        ≤ 1 * radius (A.F (PartitionPath.negativeStep ⊤ (zMod_20 Y N'))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hθ₁) h0
      _ = radius (negCoordinateFiltration A.toGaussianGeometry (zMod_20 Y N')) := one_mul _
      _ ≤ _ := hR.2.2
  read j := by
    have := oneBound_163 Y H' (injectiveInProof_52 Y H' hk x j).1
    simp
    omega

private theorem sqrtLogEqAlgebraMap (A : ArithmeticGaussianGeometry) {t : ℝ} {θ : ℝ≥0} (hY : 2 ≤ Y) (hN : 2 ≤ N') (hHImpl : H' ≤ Y)
    (hk : k ≤ H') (ht : 0 < t) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (x : Fin k → (Bool × Fin H') × G) (P : Nat.Primes)
    (j : Fin k) :
    (sqrtLog_5 A Y N' H' t θ hY hN hHImpl hk ht hθ hθ₁ x).existsIdealMvPolynomial P j =
      ((algebraMap (ZMod (P : ℕ)) (AlgebraicClosureZMod P) ((CoprimeCardCondition.existsIdealMvPolynomial Y H' (injectiveInProof_52 Y H' hk x j).1 : ℤ) : ZMod (P : ℕ)) :
        AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) := by
  rw [map_intCast]
  simp [sqrtLog_5, LamMatrixDetEqToNNRealData.existsIdealMvPolynomial]

private theorem injectiveIff_2 {P : Nat.Primes} (hYBound : Y ≤ (P : ℕ)) (hPY : (P : ℕ) ≤ Y + H')
    (hAddBound_18 : 4 * H' + k ≤ (P : ℕ)) (y : Fin k → (Bool × Fin H') × G) :
    InjectiveClsCondition (onePointSubfield_3 (P : ℕ) Y H' G) (onePointSubfield_4 (P : ℕ) H' k) y ↔
      Function.Injective (fun j => ((CoprimeCardCondition.existsIdealMvPolynomial Y H' (y j).1 : ℤ) : ZMod (P : ℕ))) ∧
        ∀ j, ((CoprimeCardCondition.existsIdealMvPolynomial Y H' (y j).1 : ℤ) : ZMod (P : ℕ)) ≠ 0 := by
  have hinj : Function.Injective (fun c : ZMod (P : ℕ) =>
      ((algebraMap (ZMod (P : ℕ)) (PrimeFieldClosure (P : ℕ)) c : PrimeFieldClosure (P : ℕ)) : OnePoint (PrimeFieldClosure (P : ℕ)))) :=
    OnePoint.coe_injective.comp (algebraMap (ZMod (P : ℕ)) (PrimeFieldClosure (P : ℕ))).injective
  unfold InjectiveClsCondition
  refine and_congr ⟨fun h i j hij => h (by simp only [Function.comp, onePointSubfield_3, hij]), fun h => hinj.comp h⟩
    (forall_congr' fun j => ⟨?_, fun h0 => ⟨_, rfl, CoprimeCardCondition.zModNotMem_2 hYBound hPY hAddBound_18 _, h0⟩⟩)
  rintro ⟨c, hcs, -, hc0⟩ h0
  exact hc0 ((hinj hcs).symm.trans h0)

theorem sqrtLogIffInjective (A : ArithmeticGaussianGeometry) {t : ℝ} {θ : ℝ≥0} (hY : 2 ≤ Y) (hN : 2 ≤ N') (hHImpl : H' ≤ Y) (hk : k ≤ H')
    (ht : 0 < t) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) {P : Nat.Primes} (hYBound : Y ≤ (P : ℕ)) (hPY : (P : ℕ) ≤ Y + H')
    (hAddBound_18 : 4 * H' + k ≤ (P : ℕ)) (x : Fin k → (Bool × Fin H') × G) :
    (sqrtLog_5 A Y N' H' t θ hY hN hHImpl hk ht hθ hθ₁ x).ValuationCondition P ↔
      InjectiveClsCondition (onePointSubfield_3 (P : ℕ) Y H' G) (onePointSubfield_4 (P : ℕ) H' k) (injectiveInProof_52 Y H' hk x) := by
  rw [injectiveIff_2 hYBound hPY hAddBound_18]
  have hinj : Function.Injective (fun c : ZMod (P : ℕ) =>
      ((algebraMap (ZMod (P : ℕ)) (AlgebraicClosureZMod P) c : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) :=
    OnePoint.coe_injective.comp (algebraMap (ZMod (P : ℕ)) (AlgebraicClosureZMod P)).injective
  have hf : (sqrtLog_5 A Y N' H' t θ hY hN hHImpl hk ht hθ hθ₁ x).existsIdealMvPolynomial P = fun j => (fun c : ZMod (P : ℕ) =>
      ((algebraMap (ZMod (P : ℕ)) (AlgebraicClosureZMod P) c : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)))
        ((CoprimeCardCondition.existsIdealMvPolynomial Y H' (injectiveInProof_52 Y H' hk x j).1 : ℤ) : ZMod (P : ℕ)) :=
    funext fun j => sqrtLogEqAlgebraMap A hY hN hHImpl hk ht hθ hθ₁ x P j
  unfold LamMatrixDetEqToNNRealData.ValuationCondition
  rw [hf]
  refine and_congr (hinj.of_comp_iff _) (forall_congr' fun j => ?_)
  have h0 : ((0 : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) = (fun c : ZMod (P : ℕ) =>
      ((algebraMap (ZMod (P : ℕ)) (AlgebraicClosureZMod P) c : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) 0 := by simp
  rw [h0]
  exact hinj.ne_iff

theorem injectiveEqX {P : Nat.Primes} (hk : k ≤ H') {x : Fin k → (Bool × Fin H') × G}
    (hx : InjectiveClsCondition (onePointSubfield_3 (P : ℕ) Y H' G) (onePointSubfield_4 (P : ℕ) H' k) x) : injectiveInProof_52 Y H' hk x = x := by
  unfold injectiveInProof_52
  rw [if_pos]
  intro i j hij
  apply hx.1
  dsimp only at hij
  simp only [Function.comp, onePointSubfield_3, hij]

open Classical in
theorem addBound_83 [NeZero H'] {P : Nat.Primes} (hHImpl : H' ≤ Y) (hk : k ≤ H') (hYBound : Y ≤ (P : ℕ))
    (hPY : (P : ℕ) ≤ Y + H') (hAddBound_18 : 4 * H' + k ≤ (P : ℕ)) :
    ((Finset.univ.filter fun x : Fin k → (Bool × Fin H') × G =>
        ¬ InjectiveClsCondition (onePointSubfield_3 (P : ℕ) Y H' G) (onePointSubfield_4 (P : ℕ) H' k) x).card : ℝ) /
      Fintype.card (Fin k → (Bool × Fin H') × G) ≤ (k : ℝ) * (k + 1) / H' := by
  set notInPrime : (Fin k → Bool × Fin H') → Prop := fun a =>
    ¬ (Function.Injective (fun i => ((CoprimeCardCondition.existsIdealMvPolynomial Y H' (a i) : ℤ) : ZMod (P : ℕ))) ∧
      ∀ i, ((CoprimeCardCondition.existsIdealMvPolynomial Y H' (a i) : ℤ) : ZMod (P : ℕ)) ≠ 0) with hBad
  have hfilt : (Finset.univ.filter fun x : Fin k → (Bool × Fin H') × G =>
      ¬ InjectiveClsCondition (onePointSubfield_3 (P : ℕ) Y H' G) (onePointSubfield_4 (P : ℕ) H' k) x) =
      Finset.univ.filter fun x : Fin k → (Bool × Fin H') × G => notInPrime (fun i => (x i).1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, injectiveIff_2 hYBound hPY hAddBound_18, hBad]
  have hcard : (Finset.univ.filter fun x : Fin k → (Bool × Fin H') × G => notInPrime (fun i => (x i).1)).card =
      (Finset.univ.filter notInPrime).card * Fintype.card (Fin k → G) := by
    rw [← Finset.card_univ (α := Fin k → G), ← Finset.card_product]
    refine Finset.card_nbij' (fun x => (fun i => (x i).1, fun i => (x i).2))
      (fun differentiableOnIdentity i => (differentiableOnIdentity.1 i, differentiableOnIdentity.2 i)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.coe_product,
        Finset.coe_univ, Set.mem_prod, Set.mem_univ, and_true] at hx ⊢
      exact hx
    · intro differentiableOnIdentity hab
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.coe_product,
        Finset.coe_univ, Set.mem_prod, Set.mem_univ, and_true] at hab ⊢
      exact hab
    · intro x _
      rfl
    · intro differentiableOnIdentity _
      rfl
  have hCardLeIdentity : Fintype.card (Fin k → (Bool × Fin H') × G) =
      Fintype.card (Fin k → Bool × Fin H') * Fintype.card (Fin k → G) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, mul_pow]
  have hG : 0 < Fintype.card (Fin k → G) := Fintype.card_pos
  rw [hfilt, hcard, hCardLeIdentity]
  push_cast
  rw [mul_div_mul_right _ _ (by exact_mod_cast hG.ne')]
  convert CoprimeCardCondition.rangeLeCard (H := Y) (p := (P : ℕ)) (by omega) (by omega) (by omega) k using 3

end ZeroFreeHalfPlane
