import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.TakeStd
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.AckAckSuccRightLeAckSuccLeft

set_option autoImplicit false
namespace PureShimuraBounds.subalgebraInProof_2
open Matrix PureShimura PureShimura.ChevalleyGroups
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Decompositions (StdIsUnitSepKaData)
variable {n l R : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} (σ : Std H) (s : Sc R H.L) (h : 99 ≤ R)
include σ s h
theorem existsSubgroupNatAbs : ∃ c ≤ subgroupInProof R 3, 0 < c ∧ (∀ {i j m ν}, EvalDistinctExpSymCondition H i j m ν → m.natAbs ≤ c) ∧
    ∀ c', c ≤ c' → ∀ (A : Type) [CommRing A], IsUnit (c'.factorial : A) → StdIsUnitSepData H A :=
  ⟨_, le_rfl, Nat.pow_pos (by omega), natAbsLeSubgroup s h, fun _ e A _ u => (subalgebraInProof_57 σ s h e A u).1⟩
theorem existsSubgroupIsUnit : ∃ c ≤ subgroupInProof R 3, 0 < c ∧ ∀ c', c ≤ c' → ∀ (A : Type) [CommRing A], IsUnit (c'.factorial : A) → StdIsUnitSepData H A ∧ StdIsUnitSepKaData H A :=
  ⟨_, le_rfl, Nat.pow_pos (by omega), fun _ e A _ u => (subalgebraInProof_57 σ s h e A u).imp_right And.left⟩
theorem existsSubgroupIsUnit_2 : ∃ c ≤ subgroupInProof R 3, ∀ c', c ≤ c' → ∀ (A : Type) [CommRing A], IsUnit (c'.factorial : A) → StdIsUnitSepKaData H A :=
  ⟨_, le_rfl, fun _ e A _ u => (subalgebraInProof_57 σ s h e A u).2.1⟩
theorem existsSubgroupIsUnit_3 : ∃ c ≤ subgroupInProof R 3, ∀ c', c ≤ c' → ∀ (A : Type) [CommRing A], IsUnit (c'.factorial : A) → subalgebraInProof_8 H A :=
  ⟨_, le_rfl, fun _ e A _ u => (subalgebraInProof_57 σ s h e A u).2.2⟩
omit s in
theorem oneBound_108 {i j m ν} (c : EvalDistinctExpSymCondition H i j m ν) (k) : BoundedDegreeCondition_3 R 1 (ν k) := by
  obtain ⟨a, e⟩ := σ.base.1 k
  have := c.valuationLePow a
  rw [e, single_one_dotProduct] at this
  rw [BoundedDegreeCondition_3, pow_one]; omega
theorem detLeSubgroup {c} {V : Matrix (Fin l) (Fin l) ℤ} (a : c ≤ subgroupInProof R 3) (b : ∀ k, ∃ i j m, H.wt i = Pi.single k 1 ∧ EvalDistinctExpSymCondition H i j m (V k)) :
    c * V.det.natAbs ≤ subgroupInProof R 4 := (Nat.mul_le_mul a ((matrixDet_8 h ((lLeN σ).trans s.1) fun k j => let ⟨_, _, _, _, d⟩ := b k; oneBound_108 σ h d j).mapDomainEqDegree h
      (by nlinarith [Nat.mul_le_mul h h]))).trans ((sq _).symm.trans_le (subgroupBound_2 (e := 1) h (by rw [pow_one]; omega)))

end PureShimuraBounds.subalgebraInProof_2
