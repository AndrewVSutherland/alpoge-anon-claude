import P.NumberFieldAbc.NumberFieldGaussianGeometry.NumberFieldBasisFinrankActData
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.KerCongr
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.EvalDistinctIdentity

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module modularFormCard

namespace StableProdCongrApplyTheory

section wordInProof_7
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ n : Type} [DecidableEq n]

theorem arithmeticActionIdentity_70 [Fintype ι] [Fintype n] (t : Matrix κ ι ℤ) (y : ι × n → W) :
    arithmeticAction W (intMatrixCast R (matrixInProof_109 n t)) y = fun p => arithmeticAction W (intMatrixCast R t) (fun i => y (i, p.2)) p.1 := by
  funext p
  rw [arithmeticActionEqSum, arithmeticActionEqSum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single p.2 (fun c _ hc => by simp [intMatrixCast, matrixInProof_109, Ne.symm hc]) (by simp)]
  simp [intMatrixCast, matrixInProof_109]

theorem selInProof (f : κ → ι) : matrixInProof_109 n (selImpl ℤ f) = selImpl ℤ (Prod.map f id : κ × n → ι × n) := by
  funext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixInProof_109, selImpl, Matrix.of_apply, Prod.map_apply, id, Prod.mk.injEq]
  by_cases h₁ : a = c <;> by_cases h₂ : i = f k <;> simp [h₁, h₂, eq_comm]

theorem prodCongrIdentity (e : ι ≃ κ) : matrixInProof_109 n (reindexMatrix ℤ e) = reindexMatrix ℤ (e.prodCongr (Equiv.refl n)) := by
  funext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixInProof_109, reindexMatrix, Matrix.of_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Prod.mk.injEq]
  by_cases h₁ : a = c <;> by_cases h₂ : e i = k <;> simp_all [eq_comm]
end wordInProof_7

section Regular
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) {ι κ : Type}

theorem matrixOfApplyEq_2 (t : Matrix κ ι ℤ) : funcGtCardIdentity b (intMatrixCast 𝔽 t) = intMatrixCast ℚ (matrixInProof_109 n t) := by
  funext k i
  have h : ((t k.1 i.1 : ℤ) : 𝔽) = algebraMap ℚ 𝔽 (t k.1 i.1) := by simp
  simp only [funcGtCardIdentity, intMatrixCast, Matrix.of_apply, Matrix.map_apply, matrixInProof_109]
  rw [h, AlgHom.commutes, Matrix.algebraMap_matrix_apply]
  by_cases hk : k.2 = i.2 <;> simp [hk]

theorem selIdentity_2 (R : Type) [CommRing R] (f : κ → ι) : intMatrixCast R (selImpl ℤ f) = selImpl R f := mulVecLinInProof_2 (Int.castRingHom R) f

theorem applyIteCastEq (R : Type) [CommRing R] (e : ι ≃ κ) : intMatrixCast R (reindexMatrix ℤ e) = reindexMatrix R e := by
  funext k i; simp [intMatrixCast, reindexMatrix, apply_ite (Int.cast : ℤ → R)]

theorem selIdentity_3 (f : κ → ι) : funcGtCardIdentity b (selImpl 𝔽 f) = selImpl ℚ (Prod.map f id : κ × n → ι × n) := by
  rw [← selIdentity_2, matrixOfApplyEq_2, selInProof, selIdentity_2]

end Regular

section Stable
variable {A : ArithmeticGaussianGeometry} {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {N : FiniteMassSubmoduleSystem.{0} 𝔽} (st : BasisBoundedLatticeHomSubActData b A.M N) {ι κ : Type} [Fintype ι] [Fintype κ]
include st

theorem directSumSubmodulesEqEquiv (S : N.Sub ι) (S' : N.Sub κ) :
    st.e (ι ⊕ κ) (S.directSum S') =
      ArithmeticGaussianGeometry.reindexSubspace (Equiv.sumProdDistrib ι κ n).symm (ArithmeticGaussianGeometry.directSumSubspace (st.e ι S) (st.e κ S')) := by
  have h : (S.directSum S' : N.Sub (ι ⊕ κ)) = S.comap (selImpl 𝔽 Sum.inl) ⊓ S'.comap (selImpl 𝔽 Sum.inr) :=
    SubmoduleSystem.Sub.aEqB fun x => by
      simp only [SubmoduleSystem.Sub.directSumSubmodulesIffInl, SubmoduleSystem.Sub.iffIff, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, arithmeticActionIdentity_7]; rfl
  rw [h, map_inf, st.comap, st.comap, selIdentity_3, selIdentity_3]
  refine SubmoduleSystem.Sub.aEqB fun x => ?_
  simp only [SubmoduleSystem.Sub.iffIff, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, arithmeticActionIdentity_7, MatrixDegreeCalculus.iffSub, SubmoduleSystem.Sub.directSumSubmodulesIffInl]
  rfl

end Stable

theorem equivIdentity_11 {A : ArithmeticGaussianGeometry} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]
    (X : A.M.Sub ((ι ⊕ κ) × n)) :
    A.globalImageDefect (projLeftMatrix (ι × n) (κ × n)) (ArithmeticGaussianGeometry.reindexSubspace (Equiv.sumProdDistrib ι κ n) X) = A.globalImageDefect (matrixInProof_109 n (projLeftMatrix ι κ)) X := by
  have h : (matrixInProof_109 n (projLeftMatrix ι κ)).submatrix (Equiv.refl (ι × n)).symm (Equiv.sumProdDistrib ι κ n).symm =
      projLeftMatrix (ι × n) (κ × n) := by
    funext ⟨i, a⟩ q
    rcases q with ⟨i', c⟩ | ⟨k, c⟩
    · by_cases h₁ : a = c <;> by_cases h₂ : i' = i <;> simp_all [matrixInProof_109, projLeftMatrix, eq_comm]
    · simp [matrixInProof_109, projLeftMatrix]
  rw [← h]
  exact WordSumSumSumCommTheory.submatrixIdentity_10 _ _ _ _

section NumberFieldLogHeightCondition
variable {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]

theorem leAntisymmSupLeEq_3 [Nonempty n] (g : Matrix κ ι ℤ) : maxEntryNatAbs (matrixInProof_109 n g) = maxEntryNatAbs g := by
  refine le_antisymm (Finset.sup_le fun p _ => ?_) (Finset.sup_le fun p _ => ?_)
  · simp only [matrixInProof_109, Matrix.of_apply]
    split_ifs
    · exact Finset.le_sup (f := fun p : κ × ι => (g p.1 p.2).natAbs) (Finset.mem_univ (p.1.1, p.2.1))
    · simp
  · obtain ⟨c⟩ := ‹Nonempty n›
    refine Finset.le_sup_of_le (f := fun p : (κ × n) × (ι × n) => (matrixInProof_109 n g p.1 p.2).natAbs)
      (Finset.mem_univ ((p.1, c), (p.2, c))) ?_
    simp [matrixInProof_109]

omit [Fintype κ] in
theorem mulVecIdentity_3 (g : Matrix κ ι ℤ) (v : ι × n → ℤ) (k : κ) (a : n) :
    (matrixInProof_109 n g).mulVec v (k, a) = g.mulVec (fun i => v (i, a)) k := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, matrixInProof_109, ite_mul]

omit [Fintype κ] in
theorem injectiveMulVec_6 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    Function.Injective (matrixInProof_109 n g).mulVec := by
  intro v w h
  funext ⟨i, a⟩
  have h' : g.mulVec (fun i => v (i, a)) = g.mulVec (fun i => w (i, a)) := funext fun k => by
    rw [← mulVecIdentity_3, ← mulVecIdentity_3, h]
  exact congrFun (hg h') i

theorem cardIdentity_50 (g : Matrix κ ι ℤ) : logRowSupportCost (matrixInProof_109 n g) = Fintype.card n * logRowSupportCost g := by
  classical
  have hc : ∀ k a, (Finset.univ.filter fun q : ι × n => matrixInProof_109 n g (k, a) q ≠ 0).card =
      (Finset.univ.filter fun i => g k i ≠ 0).card := by
    intro k a
    refine Finset.card_nbij' Prod.fst (fun i => (i, a)) ?_ ?_ ?_ ?_
    · rintro ⟨i, c⟩ h
      by_cases hc : a = c <;> simp_all [matrixInProof_109]
    · intro i h
      simp_all [matrixInProof_109]
    · rintro ⟨i, c⟩ h
      by_cases hc : a = c <;> simp_all [matrixInProof_109]
    · intro i _
      rfl
  unfold logRowSupportCost
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
end NumberFieldLogHeightCondition

section LamInsertRangeParData
variable {A : ArithmeticGaussianGeometry} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  {B : NumberFieldPrimesPlaceDegData A 𝔽} (parInProof_2 : NumberFieldBasisFinrankActData_2 (ω := ω) B) {ι κ : Type} [Fintype ι] [Fintype κ]
include parInProof_2

theorem summableFinrankNe (d : ArakelovDegree A) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) (hS : B.IsStepGenerated S) : B.primesENNReal t S ≠ ∞ := by
  have h := d.summable (matrixInProof_109 (Fin (finrank ℚ 𝔽)) t) (parInProof_2.st.e ι S) (parInProof_2.word ι S hS)
  have hd : (finrank ℚ 𝔽 : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  have e : A.globalImageDefectENNReal (matrixInProof_109 (Fin (finrank ℚ 𝔽)) t) (parInProof_2.st.e ι S) = finrank ℚ 𝔽 * B.primesENNReal t S := by
    simp only [ArithmeticGaussianGeometry.globalImageDefectENNReal, ← parInProof_2.tau, NumberFieldPrimesPlaceDegData.primesENNReal, ← ENNReal.tsum_mul_left]
    congr 1
    funext ℓ
    ring
  intro htop
  rw [e, htop, ENNReal.mul_top hd] at h
  exact h rfl
end LamInsertRangeParData

section Integral
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {n : Type} [Fintype n] [DecidableEq n] (ω : Basis n ℤ (𝓞 𝔽))
  {ι κ : Type} [Fintype ι]

def matrixInProof_597 (g : Matrix κ ι (𝓞 𝔽)) : Matrix (κ × n) (ι × n) ℤ :=
  Matrix.of fun k i => Algebra.leftMulMatrix ω (g k.1 i.1) k.2 i.2

omit [Fintype ι] [DecidableEq n] in
theorem reprIdentity_3 {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (z : 𝓞 𝔽) (a : n) :
    b.repr (z : 𝔽) a = ω.repr z a := by
  have h : (z : 𝔽) = ∑ j, (ω.repr z j : ℚ) • b j := by
    conv_lhs => rw [← ω.sum_repr z]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [h, b.repr_sum_self]

omit [Fintype ι] in
theorem matrixOfApplyEq {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (g : Matrix κ ι (𝓞 𝔽)) :
    funcGtCardIdentity b (mvPolynomialFractionRing g) = intMatrixCast ℚ (matrixInProof_597 ω g) := by
  funext k i
  simp only [funcGtCardIdentity, mvPolynomialFractionRing, intMatrixCast, matrixInProof_597, Matrix.of_apply, Matrix.map_apply]
  rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, hb,
    show algebraMap (𝓞 𝔽) 𝔽 (g k.1 i.1) * ((ω i.2 : 𝓞 𝔽) : 𝔽) = ((g k.1 i.1 * ω i.2 : 𝓞 𝔽) : 𝔽) by simp,
    reprIdentity_3 ω hb]

omit [NumberField 𝔽] in
theorem matrixEqRepr_2 (g : Matrix κ ι (𝓞 𝔽)) (v : ι × n → ℤ) (k : κ) (a : n) :
    (matrixInProof_597 ω g).mulVec v (k, a) = ω.repr (g.mulVec (fun i => ∑ c, v (i, c) • ω c) k) a := by
  have hvImpl : ∀ i, ⇑(ω.repr (∑ c, v (i, c) • ω c)) = fun c => v (i, c) := fun i => ω.repr_sum_self _
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrFun (Algebra.leftMulMatrix_mulVec_repr ω (g k i) (∑ c, v (i, c) • ω c)) a
  rw [hvImpl] at h
  rw [← h]
  simp [Matrix.mulVec, dotProduct, matrixInProof_597]

omit [NumberField 𝔽] in
theorem injectiveMatrix_16 {g : Matrix κ ι (𝓞 𝔽)} (hg : Function.Injective g.mulVec) :
    Function.Injective (matrixInProof_597 ω g).mulVec := by
  intro v w h
  have hu : (fun i => ∑ c, v (i, c) • ω c) = fun i => ∑ c, w (i, c) • ω c := by
    apply hg
    funext k
    apply ω.repr.injective
    ext a
    rw [← matrixEqRepr_2, ← matrixEqRepr_2, h]
  funext ⟨i, c⟩
  have := congrArg (fun x => ω.repr x c) (congrFun hu i)
  simpa only [ω.repr_sum_self] using this
end Integral

section Bounds

theorem cardBound_11 {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) :
    logRowSupportCost g ≤ Fintype.card κ * Real.log (1 + Fintype.card ι) := by
  classical
  unfold logRowSupportCost
  calc _ ≤ ∑ _k : κ, Real.log (1 + Fintype.card ι) := Finset.sum_le_sum fun k _ =>
        Real.log_le_log (by positivity) (by gcongr; exact_mod_cast Finset.card_le_univ _)
    _ = _ := by simp

theorem valueNonneg_84 {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (x : 𝓞 𝔽) : 0 ≤ varLocalHeight x :=
  Real.log_nonneg (le_max_left _ _)

theorem valueNonneg_48 (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] : 0 ≤ cfInProof 𝔽 := by
  have h : (1 : ℝ) ≤ |(discr 𝔽 : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero 𝔽)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (good : BasisFinrankHouseGramSchmidtData 𝔽 ω)
  {ι κ : Type} [Fintype ι] [Fintype κ]
include good

end Bounds

section Main
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  {B : NumberFieldPrimesPlaceDegData A 𝔽} (good : BasisFinrankHouseGramSchmidtData 𝔽 ω) (parInProof_2 : NumberFieldBasisFinrankActData_2 (ω := ω) B)

theorem finrankStrictBound_4 : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽))

end Main

end StableProdCongrApplyTheory

end Arithmetic.AllDegreesForm
