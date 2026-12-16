import P.AbcRelativeForms.TowerExponentBounds.MaxFieldWideLeafData
import P.FixedDegreeWittMethod.CharacteristicPElimination.PrimeCharP
import P.NumberFieldHouses.HouseAndTraceBounds.HnormValuePos
import P.NumberFieldHouses.HouseAndTraceBounds.HnormUnits
import P.NumberFieldHouses.HouseAndTraceBounds.HuFractionalIdeal
import P.EffectiveVojtaInequality.FunctionFieldDerivations.FractionalIdeal
import P.EffectiveVojtaInequality.FunctionFieldDerivations.FractionalIdealFinitePlace
import P.EffectiveVojtaInequality.FunctionFieldDerivations.IsEmptyIsEmptyElim
import P.EffectiveVojtaInequality.FunctionFieldDerivations.FractionalIdealHyNe
import P.EffectiveVojtaInequality.FunctionFieldDerivations.BasisFree
import P.EffectiveVojtaInequality.FunctionFieldDerivations.HkDen
import P.EffectiveVojtaInequality.FunctionFieldDerivations.OneBoundMax
import P.EffectiveVojtaInequality.FunctionFieldDerivations.PowBoundHk
import P.EffectiveVojtaInequality.FunctionFieldDerivations.DenDom

noncomputable section
namespace Arithmetic.RelativeForm
open Arithmetic.V.GrowthSteps Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps

namespace ExplicitInequalitiesEffectiveForm_5

theorem powBoundInProof_914 {y c i j : ℕ} (hy : 2 ≤ y) (hc : c ≤ 2 ^ j) (hij : i + j ≤ 100) :
    c * y ^ i ≤ y ^ 100 :=
  calc c * y ^ i ≤ y ^ j * y ^ i := Nat.mul_le_mul_right _ (hc.trans (Nat.pow_le_pow_left hy j))
    _ = y ^ (j + i) := (pow_add y j i).symm
    _ ≤ y ^ 100 := Nat.pow_le_pow_right (by omega) (by omega)

theorem powBoundInProof_752 {a : ℕ} {G G' : ℕ → ℕ} (hs : MatrixTranslateIsSymmPhaseCases a G G') (b : ℕ) : (b + 2) ^ 100 ≤ G' b := by
  obtain ⟨⟨hmono, hcastInProof⟩, hiterImpl⟩ := hs
  have hidImpl : id ≤ G := fun x => by
    have h1 : x + 2 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
      (by omega : x + 2 ≤ a + x + 2).trans (Nat.le_self_pow (by positivity) _)
    have h2 := hcastInProof x
    unfold arithmeticInProof at h2
    show x ≤ G x
    omega
  have hfb : (b + 2) ^ 100 ≤ G b := by
    have h2 := hcastInProof b
    unfold arithmeticInProof at h2
    have h3 : 100 ≤ (a + 10) ^ 2 := (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2).trans' (by norm_num)
    calc (b + 2) ^ 100 ≤ (a + b + 2) ^ 100 := Nat.pow_le_pow_left (by omega) 100
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3
      _ ≤ G b := h2
  calc (b + 2) ^ 100 ≤ G b := hfb
    _ ≤ G^[8] (G b) := Function.id_le_iterate_of_id_le hidImpl 8 (G b)
    _ = G^[9] b := (Function.iterate_succ_apply G 8 b).symm
    _ ≤ G' b := hiterImpl b

theorem powBoundInProof_791 {a : ℕ} {G G' : ℕ → ℕ} (hs : MatrixTranslateIsSymmPhaseCases a G G') (b : ℕ) : 16 * (b + 4) ^ 4 ≤ G' b := by
  have h1 : (b + 4) ^ 4 ≤ (2 * (b + 2)) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : 16 * (2 * (b + 2)) ^ 4 = 256 * (b + 2) ^ 4 := by ring
  have h3 : 256 * (b + 2) ^ 4 ≤ (b + 2) ^ 100 := powBoundInProof_914 (j := 8) (by omega) (by norm_num) (by norm_num)
  have h4 := powBoundInProof_752 hs b
  have h5 : 16 * (b + 4) ^ 4 ≤ 16 * (2 * (b + 2)) ^ 4 := Nat.mul_le_mul_left 16 h1
  omega

theorem powBoundInProof_925 {a : ℕ} {G G' : ℕ → ℕ} (hs : MatrixTranslateIsSymmPhaseCases a G G') (b : ℕ) : 100 * (b + 2) ^ 4 ≤ G' b :=
  (powBoundInProof_914 (j := 7) (by omega) (by norm_num) (by norm_num)).trans (powBoundInProof_752 hs b)

theorem addBound_248 {a : ℕ} {G G' : ℕ → ℕ} (hs : MatrixTranslateIsSymmPhaseCases a G G') (b : ℕ) : 20 * (b + 1) ≤ G' b := by
  have h1 : 32 * (b + 2) ^ 1 ≤ (b + 2) ^ 100 := powBoundInProof_914 (j := 5) (by omega) (by norm_num) (by norm_num)
  have h2 := powBoundInProof_752 hs b
  have h3 : 20 * (b + 1) ≤ 32 * (b + 2) ^ 1 := by rw [pow_one]; omega
  omega

end ExplicitInequalitiesEffectiveForm_5

open ExplicitInequalitiesEffectiveForm_5 Variants.BelowCondition Variants.BelowCondition.ExplicitInequalitiesCondition_2 Variants.BelowCondition.ExplicitInequalitiesCondition in
theorem shortFilter : ExplicitInequalitiesEffectiveForm_5 := by
  have short := isEmptyOrNonemptyIsEmptyElim (infinitePlaceExp_2 hnormValuePos) huFractionalIdeal
  have filterInProof_2 := hkDen V.arithmeticSubmoduleMatrix
  have merge := oneBoundMax (valuationDistinctOneIdentity hnormValuePos) (isEmptyIsEmptyElim hnormUnits)
    (hcoverFractionalIdeal hnormUnits hnormValuePos)
  refine ⟨fun a G G' hs => ?_, fun a G G' hs => ?_, fun a G G' hs => ?_⟩
  · intro μ _ _
    refine ⟨20 * ((Fintype.card μ : ℝ) + 1), ?_, short μ⟩
    exact_mod_cast addBound_248 hs (Fintype.card μ)
  · intro N n k a' a'' κ E hn
    refine ⟨(E + 1) * (N + 1) * (κ + 1) * (a'' + 1) + a' + k,
      (logLePow_2 N k a' a'' κ E _ (by omega)).trans (powBoundInProof_791 hs _),
      fun Γ k' hk' => filterInProof_2 N n k a' a'' κ E hn Γ k' ?_⟩
    exact (degreeLeTotalDegree N k a' a'' κ E Γ _ (by omega)).trans ((powBoundInProof_791 hs _).trans hk')
  · intro ζ φ _ _ A g C hcard hC
    exact ⟨cardMax ζ φ A C, (powBoundInProof_159 ζ φ A g C hcard hC).trans (powBoundInProof_925 hs g),
      merge ζ φ A C⟩

end Arithmetic.RelativeForm
