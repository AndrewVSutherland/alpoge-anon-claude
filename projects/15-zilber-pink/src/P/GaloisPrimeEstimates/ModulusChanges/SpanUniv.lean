module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.ModulusChanges.EuclideanSpaceSpace
public import P.GaloisPrimeEstimates.ModulusChanges.GaloisHuniq
public import P.ResidueBoxProfiles.RationalPointProperty.DistEqCone

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def mulSemiringActionInProof {ν : Type} (β : L ≃ₐ[ℚ] L) (a : ν → ℕ → ℝ → ℝ≥0) : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun i => if i.2 = β then a i.1 else 0

open Classical in
def leRfl_2 {g : TendstoFinsetSumCondition} (σ : L ≃ₐ[ℚ] L) (A B : DepTauCardDepData g) : (L ≃ₐ[ℚ] L) → DepTauCardDepData g := fun τ' =>
  { φ := fun _ => 1
    f := fun i => (if τ' = 1 then A.f i else 0) + (if τ' = σ then B.f i else 0)
    hOneBound_4 := fun _ => le_rfl
    φ_one := fun _ _ => rfl }

namespace ToRingHomApplyMeasureRealBiUnionTheory

theorem sumBound_4 {ι : Type} [Fintype ι] (A : ι → MixedSampleSpace → Prop) :
    eventProbability (fun o => ∃ i, A i o) ≤ ∑ i, eventProbability (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold eventProbability
  rw [e]
  exact measureReal_biUnion_finset_le _ _

end ToRingHomApplyMeasureRealBiUnionTheory

namespace PairMemDomUpperData
variable (w : PairMemDomUpperData L)

abbrev MulSemiringActionCarrier (sc : UltrafilterTendstoAtTopRepData) (q : ℕ) [NeZero q] (a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) : Type :=
  ∀ τ' : L ≃ₐ[ℚ] L, w.AtTopMeasureCondition sc τ' q (a τ')

def pderivIdentity {sc : UltrafilterTendstoAtTopRepData} {q : ℕ} [NeZero q] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : w.MulSemiringActionCarrier sc q a)
    (X : MixedSampleSpace → expIdentity w.D q) : w.W.M.F :=
  boxSum Finset.univ fun τ' => (J τ').Y X

def spanUniv_8 {σ : Type} [Fintype σ] {sc : UltrafilterTendstoAtTopRepData} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.MulSemiringActionCarrier sc (q α) (a α)) (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) :
    w.W.M.F :=
  boxSum Finset.univ fun α => w.pderivIdentity (J α) (X α)

theorem toExtOneSmulEq (τ : L ≃ₐ[ℚ] L) {q : ℕ} (X : MixedSampleSpace → expIdentity w.D q) (o : MixedSampleSpace) :
    w.submoduleInProof_5 τ X o = τ • w.submoduleInProof_5 1 X o := by
  simp only [submoduleInProof_5]
  rw [unfoldExtEq w.toExt τ, unfoldExtEq w.toExt 1, one_smul]

theorem bijectiveGtMulSemiringAction {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) (n : ℕ) :
    Function.Bijective (euclideanSpaceSpace (w.linearIndependentMemSubmodule 1)
      (fun τ' : L ≃ₐ[ℚ] L => (w.primesZMod P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))) :=
  bijectiveZMod (w.valuationCondition P hP) (w.primesZMod P hP n) (w.linearIndependentMemSubmodule 1)

theorem zModGt_4 {ν : Type} [Fintype ν] [DecidableEq ν] {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) (n : ℕ)
    {q : ν → ℕ} [∀ α, NeZero (q α)] (Q : ℕ) (hPQ : (P : ℕ) ^ n ≤ Q) (hQ : ∀ α, Q ≤ q α)
    (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (hX : IsUniformLocal fun o α => X α o) :
    ∃ E : ν × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n),
      w.ScCondition P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / Q) E (fun α => w.submoduleInProof_5 1 (X α)) := by
  classical
  haveI hm0 : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.prop.ne_zero⟩
  set m := (P : ℕ) ^ n
  let idealSpan_3 : ν × w.D → ℕ := fun k => q k.1
  haveI : ∀ k, NeZero (idealSpan_3 k) := fun k => inferInstanceAs (NeZero (q k.1))
  let hContinuousEqBy_2 : (k : ν × w.D) → MixedSampleSpace → ZMod (idealSpan_3 k) := fun k o => X k.1 o k.2
  let e : ((α : ν) → expIdentity w.D (q α)) ≃ ((k : ν × w.D) → ZMod (idealSpan_3 k)) :=
    { toFun := fun x k => x k.1 k.2
      invFun := fun y α j => y (α, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hXc : IsUniformLocal fun o k => hContinuousEqBy_2 k o := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep hX e
  obtain ⟨subalgebraInProof_29, squarefreeInProof_10, hMaxEqBy⟩ := ZeroFreeHalfPlane.zModLePow_2 (σ := ν × w.D) (q := idealSpan_3) (X := hContinuousEqBy_2) hXc (m := m)
    (fun k => hPQ.trans (hQ k.1))
  let e' : ((k : ν × w.D) → ZMod m) ≃ (ν → expIdentity w.D m) :=
    { toFun := fun y α j => y (α, j)
      invFun := fun x k => x k.1 k.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let Y : MixedSampleSpace → ν → expIdentity w.D m := fun o => e' fun k => subalgebraInProof_29 k o
  have hY : IsUniformLocal Y := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep squarefreeInProof_10 e'
  let mvPolynomialInProof_19 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.primesZMod P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19) := w.bijectiveGtMulSemiringAction hP n
  refine ⟨fun i o => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19 (Y o i.1) i.2, ?_, fun α τ' => ?_⟩
  · convert expIdentityZModGt (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19 hb hY
  · have hrd : ∀ a, w.fractionRingAlgebraMap P n a = w.primesZMod P hP n a := fun a => by rw [PairMemDomUpperData.fractionRingAlgebraMap, dif_pos hP]; rfl
    have hsub : ∀ o, euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19 (Y o α) τ' ≠ w.fractionRingAlgebraMap P n (τ' • w.submoduleInProof_5 1 (X α) o) →
        ∃ j : w.D, subalgebraInProof_29 (α, j) o ≠ submoduleInProof_2 m (ArithmeticProofFramework.ResidueGeometry.lieLeNorm (hContinuousEqBy_2 (α, j))) o := by
      intro o ho
      by_contra hc
      push_neg at hc
      apply ho
      have hYSubsetMulAction : Y o α = fun j => ((((X α o j).val : ℕ) : ℤ) : ZMod m) := by
        funext j
        exact hc j
      rw [hYSubsetMulAction, hrd]
      simp only [euclideanSpaceSpace, mvPolynomialInProof_19, submoduleInProof_5, ZeroFreeHalfPlane.Field.lieLeNorm, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
        Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm τ' (((X α o j).val : ℤ)), map_zsmul, zsmul_eq_mul]
    calc eventProbability (fun o => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19 (Y o α) τ' ≠ w.fractionRingAlgebraMap P n (τ' • w.submoduleInProof_5 1 (X α) o))
        ≤ eventProbability (fun o => ∃ j : w.D, subalgebraInProof_29 (α, j) o ≠ submoduleInProof_2 m (ArithmeticProofFramework.ResidueGeometry.lieLeNorm (hContinuousEqBy_2 (α, j))) o) :=
          measureReal_mono (fun o ho => hsub o ho)
      _ ≤ ∑ j : w.D, eventProbability (fun o => subalgebraInProof_29 (α, j) o ≠ submoduleInProof_2 m (ArithmeticProofFramework.ResidueGeometry.lieLeNorm (hContinuousEqBy_2 (α, j))) o) :=
          ToRingHomApplyMeasureRealBiUnionTheory.sumBound_4 _
      _ ≤ ∑ _j : w.D, ((m : ℕ) : ℝ) / Q := by
          refine Finset.sum_le_sum fun j _ => (hMaxEqBy (α, j)).trans ?_
          have hAevalGtElim : (0 : ℝ) < Q := by
            have : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
            exact_mod_cast this.trans_le hPQ
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hAevalGtElim (by exact_mod_cast hQ α)
      _ = (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / Q := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end PairMemDomUpperData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
