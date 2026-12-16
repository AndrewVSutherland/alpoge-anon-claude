module
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.Support
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.Bound
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.EffectiveAlgebra
open MvPolynomial Arithmetic.V.EffectiveForm Matrix Fintype
open scoped Nat

theorem totalDegreeBound_29 {Λ σ : Type} [CommRing Λ] (p : MvPolynomial σ ℤ) :
    (mvPolynomialInProof_39 Λ p).totalDegree ≤ p.totalDegree := by
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem powBoundInProof_1788 {G : ℕ → ℕ} (hG : ValuationCondition G) {g n a b β : ℕ} (hn : n ≤ g) (ha : a ≤ g) (hb
    : b ≤ g)
    (hβ : β ≤ G g) :
    n + b + b * (β + 1) ^ n ≤ G^[6] g ∧
      (b * (β + 1) ^ n + 1)! * (a * (β + g + 1) ^ n * (2 ^ g * 2 ^ g) + 1) ^ (b * (β + 1) ^ n + 1)
          ≤ G^[9] g ∧
      (b * (β + 1) ^ n + 1)! * (a * (β + g + 1) ^ n * (2 ^ g * 2 ^ g) + 1) ^ (b * (β + 1) ^ n + 1)
          + n * β +
        (β + 1) ^ n ≤ G^[11] g := by
  have g1 : g ≤ G^[1] g := hG.bLePow 1 g
  have hAevalEqDFunLike : β ≤ G^[1] g := by simpa using hβ
  have wittVector_7 : 1 ≤ G^[1] g := by have := hG.valuationStrictBound_2 g; simp only [Function.iterate_one]; omega
  have s2 : β + g ≤ G^[2] g := hG.add_memInProof hAevalEqDFunLike g1
  have hCardEqPolynomialIdentity : β + 1 ≤ G^[2] g := hG.add_memInProof hAevalEqDFunLike wittVector_7
  have s3Impl : β + g + 1 ≤ G^[3] g := hG.add_memInProof s2 (hG.up wittVector_7 (by norm_num))
  have primrecGtPair : (β + g + 1) ^ n ≤ G^[4] g := hG.derivIdealSheafIterate_pow_le s3Impl (hG.up (hn.trans g1) (by norm_num))
  have q4Impl : (β + 1) ^ n ≤ G^[4] g := hG.derivIdealSheafIterate_pow_le (hG.up hCardEqPolynomialIdentity (by norm_num)) (hG.up (hn.trans g1) (by
      norm_num))
  have MvPolynomialTotalDegreeCondition_10 : a * (β + g + 1) ^ n ≤ G^[5] g := hG.mulLeMax (hG.up (ha.trans g1) (by norm_num)) primrecGtPair
  have matrixLeSubmodule : b * (β + 1) ^ n ≤ G^[5] g := hG.mulLeMax (hG.up (hb.trans g1) (by norm_num)) q4Impl
  have t2 : 2 ^ g ≤ G^[2] g := hG.powLeExp g1
  have t3Impl : 2 ^ g * 2 ^ g ≤ G^[3] g := hG.mulLeMax t2 t2
  have AlgebraicNumbersProjCondition : a * (β + g + 1) ^ n * (2 ^ g * 2 ^ g) ≤ G^[6] g := hG.mulLeMax MvPolynomialTotalDegreeCondition_10 (hG.up t3Impl (by norm_num))
  have AlgebraicNumbersProjCondition_3 : a * (β + g + 1) ^ n * (2 ^ g * 2 ^ g) + 1 ≤ G^[7] g := hG.add_memInProof AlgebraicNumbersProjCondition (hG.up wittVector_7 (by
      norm_num))
  have evalNeEvalEval : b * (β + 1) ^ n + 1 ≤ G^[6] g := hG.add_memInProof matrixLeSubmodule (hG.up wittVector_7 (by norm_num))
  have euclideanSpace : (b * (β + 1) ^ n + 1)! ≤ G^[7] g := hG.factorialLeExp evalNeEvalEval
  have NumberFieldAlgebraicNumbersCondition_3 := hG.derivIdealSheafIterate_pow_le AlgebraicNumbersProjCondition_3 (hG.up evalNeEvalEval (by norm_num : 6 ≤ 7))
  have AckFrameCondition_2 := hG.mulLeMax (hG.up euclideanSpace (by norm_num : 7 ≤ 8)) NumberFieldAlgebraicNumbersCondition_3
  have nβ : n * β ≤ G^[2] g := hG.mulLeMax (hn.trans g1) hAevalEqDFunLike
  have AckFrameCondition := hG.add_memInProof AckFrameCondition_2 (hG.up nβ (by norm_num : 2 ≤ 9))
  have hAddMemIdentity_3 := hG.add_memInProof AckFrameCondition (hG.up q4Impl (by norm_num : 4 ≤ 10))
  have N2 : n + b ≤ G^[2] g := hG.add_memInProof (hn.trans g1) (hb.trans g1)
  exact ⟨hG.add_memInProof (hG.up N2 (by norm_num)) matrixLeSubmodule, AckFrameCondition_2, hAddMemIdentity_3⟩

theorem hcardCard_7 : LiftIsFieldCondition_2 := by
  intro hH G G' hL hD g σ μ ι _ _ _ A hA
  classical
  obtain ⟨hcard, hAb⟩ := hA
  have hG := hL.1
  set n := card σ with hn
  set β := degreeBoundImpl n g with hAddIdentity_9
  have hβ : β ≤ G g := hD n g (by omega)
  have hdegImpl : ∀ m i, (A m i).totalDegree ≤ g := fun m i => (hAb m i).1
  obtain ⟨d, v, hd0Impl, hdle, hvle, hTvImpl, hspanImpl⟩ :=
    DotProductSelfEqZeroColApplyTheory.sumIdentity_329 (CoeffIsAdmissibleCondition.matrixInProof_168 A β (β + g)) (H := 2 ^ g)
      (fun p q => CoeffIsAdmissibleCondition.matrixCoeffMulMonomial hAb p q)
  obtain ⟨hS1, hS2, frameInProof_2⟩ := powBoundInProof_1788 hG (n := n) (a := card μ) (b := card ι) (by omega)
      (by omega)
    (by omega) hβ
  set K := (card ι * (β + 1) ^ n + 1)! * (card μ * (β + g + 1) ^ n * (2 ^ g * 2 ^ g) + 1) ^
    (card ι * (β + 1) ^ n + 1) with hK
  have hbound : DotProductSelfEqZeroColApplyTheory.bound (μ × CoeffIsAdmissibleCondition.piFinsetRange σ (β + g)) (ι × CoeffIsAdmissibleCondition.piFinsetRange σ β) (2 ^
      g) = (K : ℤ) := by
    simp only [DotProductSelfEqZeroColApplyTheory.bound, Fintype.card_prod, Fintype.card_coe, CoeffIsAdmissibleCondition.cardIdentity_63, hK]
    push_cast
    ring
  rw [hbound] at hdle hvle
  have hValueEqZero_23 : ∀ j c, (v j c).natAbs ≤ 2 ^ K := by
    intro j c
    have h1 : ((v j c).natAbs : ℤ) ≤ K := by rw [← Int.abs_eq_natAbs]; exact hvle j c
    have h2 : K < 2 ^ K := Nat.lt_two_pow_self
    omega
  set e := Fintype.equivFin (ι × CoeffIsAdmissibleCondition.piFinsetRange σ β)
  refine ⟨card (ι × CoeffIsAdmissibleCondition.piFinsetRange σ β), Matrix.of fun i k => CoeffIsAdmissibleCondition.aevalIdentity_20 β (v (e.symm k)) i,
      ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe, CoeffIsAdmissibleCondition.cardIdentity_63]
    exact hL.le hS1 (by norm_num)
  · intro i k
    exact (boundedDegree_2 σ σ _ _ _ 0).1 (hL.le frameInProof_2 (by norm_num)) (CoeffIsAdmissibleCondition.boundedDegreeCard_14 _ (hValueEqZero_23 _) i)
  · refine Matrix.ext fun m k => ?_
    have := congrFun (CoeffIsAdmissibleCondition.aevalIdentityEqZero_13 hdegImpl (hTvImpl (e.symm k))) m
    simpa [Matrix.mul_apply, mulVec, dotProduct] using this
  · intro Λ _ hF hu x hx
    have hDLeCard : d.natAbs ≤ G' g := by
      have h1 : (d.natAbs : ℤ) ≤ K := by rw [← Int.abs_eq_natAbs]; exact hdle
      have h2 : K ≤ G' g := hL.le hS2 (by norm_num)
      omega
    have hIsUnitEqBy_36 : IsUnit ((d : ℤ) : Λ) := by
      have hdvd : d ∣ ((G' g)! : ℤ) :=
        Int.natAbs_dvd.mp (by exact_mod_cast Nat.dvd_factorial (Int.natAbs_pos.mpr hd0Impl) hDLeCard)
      obtain ⟨c, hc⟩ := hdvd
      have hc' : ((G' g)! : Λ) = (d : Λ) * (c : Λ) := by
        exact_mod_cast congrArg (Int.cast : ℤ → Λ) hc
      rw [hc'] at hu
      exact isUnit_of_mul_isUnit_left hu
    let _ : Field Λ := hF.toField
    have aevalElim_16 := hH g Λ σ μ ι (A.map (mvPolynomialInProof_39 Λ)) (by omega)
      (fun m i => (totalDegreeBound_29 (A m i)).trans (hdegImpl m i))
    have hx' := aevalElim_16.1 x hx
    set B : Matrix ι (Fin (card (ι × CoeffIsAdmissibleCondition.piFinsetRange σ β))) (MvPolynomial σ ℤ) :=
      Matrix.of fun i k => CoeffIsAdmissibleCondition.aevalIdentity_20 β (v (e.symm k)) i with hB
    have hcols : Submodule.span (MvPolynomial σ Λ)
        {y | A.map (mvPolynomialInProof_39 Λ) *ᵥ y = 0 ∧ ∀ i, (y i).totalDegree ≤ degreeBoundImpl (card σ) g} ≤
        LinearMap.range (B.map (mvPolynomialInProof_39 Λ)).mulVecLin := by
      rw [Submodule.span_le]
      rintro y ⟨hy0, distInProof_13⟩
      obtain ⟨a, ha⟩ := hspanImpl Λ hIsUnitEqBy_36 (CoeffIsAdmissibleCondition.supportInProof β y)
        (by simpa using CoeffIsAdmissibleCondition.supportEqZero_2 distInProof_13 hy0 (β + g))
      have hyeq : y = ∑ j, (C (a j) : MvPolynomial σ Λ) • CoeffIsAdmissibleCondition.aevalIdentity_20 β (fun q => (v j q : Λ)) :=
          by
        rw [← CoeffIsAdmissibleCondition.aevalIdentityEqMvPolynomial_2, ← ha, CoeffIsAdmissibleCondition.aevalIdentityEqX distInProof_13]
      rw [SetLike.mem_coe, hyeq]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ⟨Pi.single (e j) 1, ?_⟩
      funext i
      simp [hB, CoeffIsAdmissibleCondition.mvPolynomialEqAevalIdentity_3]
    obtain ⟨z, hz⟩ := hcols hx'
    exact ⟨z, hz⟩

end Arithmetic.EffectiveAlgebra
