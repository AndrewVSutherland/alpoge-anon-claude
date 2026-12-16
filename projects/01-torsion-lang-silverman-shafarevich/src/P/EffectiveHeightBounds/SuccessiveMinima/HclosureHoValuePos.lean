import P.EffectiveHeightBounds.SuccessiveMinima.ArithmeticFixedDegree
import P.EffectiveHeightBounds.SuccessiveMinima.HclosureHo
import P.EffectiveHeightBounds.SuccessiveMinima.HspanExistsLinearIndependent
import P.EffectiveHeightBounds.SuccessiveMinima.ValuePos
import P.EffectiveHeightBounds.SuccessiveMinima.AIdentityInlInr
import P.EffectiveHeightBounds.SuccessiveMinima.ZeroLeOne
import P.EffectiveHeightBounds.SuccessiveMinima.ToFunMapAdd
import P.EffectiveHeightBounds.SuccessiveMinima.ExistsMaxSubmatrix
import P.EffectiveHeightBounds.SuccessiveMinima.MatrixIndex
import P.EffectiveHeightBounds.SuccessiveMinima.Index
import P.EffectiveHeightBounds.SuccessiveMinima.MonicCondition
import P.EffectiveHeightBounds.SuccessiveMinima.FinrankLogDiscr
import P.EffectiveHeightBounds.SuccessiveMinima.HsingleHunit
import P.EffectiveHeightBounds.SuccessiveMinima.EqZeroOrPosInjective
import P.EffectiveHeightBounds.SuccessiveMinima.EquivPerm
import P.EffectiveHeightBounds.SuccessiveMinima.DefsMemCoe
import P.EffectiveHeightBounds.SuccessiveMinima.IsFractionRingDivSurjective
import P.EffectiveHeightBounds.SuccessiveMinima.MaximalIdealValuation
import P.EffectiveHeightBounds.SuccessiveMinima.MatrixSubring
import P.EffectiveHeightBounds.SuccessiveMinima.ToFunTail
import P.EffectiveHeightBounds.SuccessiveMinima.Matrix
import P.EffectiveHeightBounds.SuccessiveMinima.OneIdentityMatrix
import P.EffectiveHeightBounds.SuccessiveMinima.InjectiveMulVec
import P.EffectiveHeightBounds.SuccessiveMinima.HboundSubmatrix

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Matrix
open scoped Classical

namespace NumberFieldMatrixCondition_14
open NumberFieldMatrixCondition_7
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem iffIff_6 (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F) (a : Fin n → F) :
    a ∈ addSubgroupInProof_19 w B ↔ ∀ k, w ((B *ᵥ a) k) ≤ 1 := Iff.rfl

theorem oneBound_76 (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F)
    (hB : ∀ i k, w (B i k) ≤ 1) (a : Fin n → F) (ha : ∀ k, w (a k) ≤ 1) (r : Fin n) :
    w ((B *ᵥ a) r) ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine sumLeOne w _ _ fun k _ => ?_
  rw [map_mul]
  calc w (B r k) * w (a k) ≤ 1 * 1 :=
        mul_le_mul (hB r k) (ha k) (AbsoluteValue.nonneg w.1 _) zero_le_one
    _ = 1 := one_mul 1

theorem memCoeAddSubgroup : ArithmeticFixedDegreeCondition_24 := by
  intro hA locInProof_62 F _ _ n B w G hG hdetImpl hB
  have hRelIndex : ∀ a, a ∈ G ↔ (∀ r, w ((B *ᵥ a) r) ≤ 1) ∧ ∀ v ≠ w, ∀ k, v (a k) ≤ 1 := by
    intro a; rw [← SetLike.mem_coe, hG]; rfl
  have hI : G ⊓ addSubgroupInProof_17 n w = addSubgroupInProof_13 F n := by
    ext a
    simp only [AddSubgroup.mem_inf, hRelIndex]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩ k
      refine isIntegralInProof_20 fun v => ?_
      by_cases hvImpl : v = w
      · subst hvImpl; exact h2 k
      · exact h1 v hvImpl k
    · intro ha
      have ha' : ∀ v : FinitePlace F, ∀ k, v (a k) ≤ 1 := fun v k => oneBound_12 v (ha k)
      exact ⟨⟨oneBound_76 w B hB a (ha' w), fun v _ k => ha' v k⟩, ha' w⟩
  have hS : G ⊔ addSubgroupInProof_17 n w = addSubgroupInProof_19 w B := by
    apply le_antisymm
    · refine sup_le (fun a ha => ?_) (fun a ha => ?_)
      · exact ((hRelIndex a).mp ha).1
      · exact oneBound_76 w B hB a ha
    · intro x hx
      choose a ha1Impl ha2Impl using fun k => hA F w (x k)
      have hxa : x - a ∈ addSubgroupInProof_17 n w := fun k => ha1Impl k
      have haG : a ∈ G := by
        refine (hRelIndex a).mpr ⟨fun r => ?_, fun v hvImpl k => ha2Impl k v hvImpl⟩
        have e : B *ᵥ a = B *ᵥ x - B *ᵥ (x - a) := by
          rw [Matrix.mulVec_sub]; abel
        rw [e, Pi.sub_apply, sub_eq_add_neg]
        exact (FinitePlace.add_le w _ _).trans (max_le ((iffIff_6 w B x).mp hx r)
          (by rw [map_neg_eq_map]; exact oneBound_76 w B hB _ hxa r))
      have : x = a + (x - a) := by abel
      rw [this]
      exact AddSubgroup.add_mem_sup haG hxa
  have hcard := locInProof_62 F n w B hdetImpl hB
  rw [← hcard, equivFinInfinitePlace]
  apply le_of_eq
  change ((addSubgroupInProof_17 n w).relIndex (addSubgroupInProof_19 w B) : ℝ) = ((addSubgroupInProof_13 F n).relIndex G : ℝ)
  rw [← hS, AddSubgroup.relIndex_sup_right, ← hI, AddSubgroup.inf_relIndex_left]

end NumberFieldMatrixCondition_14

theorem hclosureHoValuePos : NumberFieldMatrixCondition_14 :=
  hclosureHo injectiveMulVecInjectiveOfDetNe
    (eqZeroOrPosInjective valuePos_47 hspanExistsLinearIndependent_2 existsMaxSubmatrix (lamHmono matrixIndexEmbedding)
      (hsingleHunit aIdentityInlInr carrierAddMem hunitHG
        (arithmeticFixedDegree_13 isFractionRingDivSurjective_2 maximalIdealValuation hunitIsUnit unfoldRelIndex
          existsMaxTransEq oneIdentityMatrix NumberFieldMatrixCondition_14.memCoeAddSubgroup hspanExistsLinearIndependent_2
          existsMaxSubmatrix injectiveMulVec_7 hboundSubmatrix)
        defsMemCoe submoduleSpanInProof_12) finrankLogDiscr)

end Arithmetic.FixedDegree
