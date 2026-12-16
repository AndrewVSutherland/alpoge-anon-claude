import P.NumberFieldHouses.RestrictionOfScalars.MatrixOfApplyEq

open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module modularFormCard

section mapInf
variable {n ι κ : Type} [Fintype n] [DecidableEq n]

private theorem selInProof_5 {𝔽 : Type} [Field 𝔽] [Algebra ℚ 𝔽] (b : Basis n ℚ 𝔽) (f : κ → ι) :
    funcGtCardIdentity b (selImpl 𝔽 f) = selImpl ℚ (Prod.map f (id : n → n)) := by
  ext k i
  by_cases h1 : i.1 = f k.1 <;> by_cases h2 : k.2 = i.2 <;>
    simp [funcGtCardIdentity, selImpl, Matrix.one_apply, Prod.ext_iff, h1, h2, eq_comm]

end mapInf

namespace ClosedSubMatrixActData
variable {T T' : ClosedSubmoduleSystem} {n : Type} [Fintype n] [DecidableEq n] (h : ClosedSubMatrixActData T T' n) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem iffUnfoldClosed (S : T'.Sub ι) : T'.IsPure S ↔ T.IsPure (h.e ι S) := by
  unfold ClosedSubmoduleSystem.IsPure
  rw [← h.mem, ← h.o ι, (h.e ι).le_iff_le]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun t => imp_congr_right fun _ => ?_))
  rw [← h.finrankEqSubmodule, ← h.finrankEqSubmodule, ← (h.e ι).map_inf, (h.e ι).injective.eq_iff]

theorem cardIdentity_69 (S : T'.Sub ι) : T.localRank (h.e ι S) = Fintype.card n * T'.localRank S := by
  unfold ClosedSubmoduleSystem.localRank
  rw [← h.o ι, ← h.finrankEqSubmodule, ← h.rel, ENNReal.toReal_mul, ENNReal.toReal_natCast]

include h in
theorem subgroupEquivProd {ℓ : ℕ} (hT : T.SubmoduleSystemSubCondition ℓ) : T'.SubmoduleSystemSubCondition ℓ := by
  intro ι _ _ S hS q hq
  apply (h.e ι).injective
  rw [h.map, matrixIdentity_357, h.finrankEqSubmodule]
  exact hT _ ((h.mem S).1 hS) q hq

theorem directSumSubmodulesEqEquiv (S : T'.Sub ι) (S' : T'.Sub κ) :
    h.e (ι ⊕ κ) (S.directSum S') = (h.e ι S).comap (selImpl ℤ (Prod.map Sum.inl (id : n → n))) ⊓
      (h.e κ S').comap (selImpl ℤ (Prod.map Sum.inr (id : n → n))) := by
  rw [SubmoduleSystem.Sub.directSumSubmodulesEqComap, (h.e _).map_inf, h.comap, h.comap, selInProof, selInProof]

theorem submoduleSystemSubEq_3 : h.e Unit T'.o = T.o.pow (Unit × n) := by
  simpa only [SubmoduleSystem.Sub.nIdentity] using h.o Unit

end ClosedSubMatrixActData

namespace BasisBoundedLatticeHomSubActData
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽} {M : FiniteMassSubmoduleSystem.{0} ℚ}
  {N : FiniteMassSubmoduleSystem.{0} 𝔽} (st : BasisBoundedLatticeHomSubActData b M N) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem directSumSubmodulesEqEquiv (S : N.Sub ι) (S' : N.Sub κ) :
    st.e (ι ⊕ κ) (S.directSum S') = (st.e ι S).comap (selImpl ℚ (Prod.map Sum.inl (id : n → n))) ⊓
      (st.e κ S').comap (selImpl ℚ (Prod.map Sum.inr (id : n → n))) := by
  rw [SubmoduleSystem.Sub.directSumSubmodulesEqComap, map_inf, st.comap, st.comap, selInProof_5, selInProof_5]

theorem evalDistinctIdentity_9 (t : Matrix κ ι ℤ) (S : N.Sub ι) :
    st.e κ (S.map (intMatrixCast 𝔽 t)) = (st.e ι S).map (intMatrixCast ℚ (matrixInProof_109 n t)) := by
  rw [st.map, matrixOfApplyEq_2]

theorem comapSubmoduleIdentity_49 (t : Matrix κ ι ℤ) (S : N.Sub κ) :
    st.e ι (S.comap (intMatrixCast 𝔽 t)) = (st.e κ S).comap (intMatrixCast ℚ (matrixInProof_109 n t)) := by
  rw [st.comap, matrixOfApplyEq_2]

end BasisBoundedLatticeHomSubActData

theorem matrixEqS_2 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ι : Type} [Fintype ι] [DecidableEq ι] {a : K}
    (ha : a ≠ 0) (S : M.Sub ι) : S.map (a • (1 : Matrix ι ι K)) = S := by
  apply Subtype.ext
  rw [SubmoduleSystem.Sub.arithmeticActionIdentity_14, arithmeticActionIdentity_22, arithmeticActionEqLinearMap, Submodule.map_smul _ _ _ ha, Submodule.map_id]

end Arithmetic.AllDegreesForm
