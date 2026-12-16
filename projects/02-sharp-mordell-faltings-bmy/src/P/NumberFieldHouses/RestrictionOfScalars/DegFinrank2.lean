import P.NumberFieldHouses.RestrictionOfScalars.NumberFieldBasisCondition2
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

theorem prodCongrIdentity_2 (e : ι ≃ κ) : funcGtCardIdentity b (reindexMatrix 𝔽 e) = reindexMatrix ℚ (e.prodCongr (Equiv.refl n)) := by
  rw [← applyIteCastEq, matrixOfApplyEq_2, prodCongrIdentity, applyIteCastEq]
end Regular

section Stable
variable {A : ArithmeticGaussianGeometry} {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {N : FiniteMassSubmoduleSystem.{0} 𝔽} (st : BasisBoundedLatticeHomSubActData b A.M N) {ι κ : Type} [Fintype ι] [Fintype κ]
include st

theorem evalDistinctIdentity_9 (t : Matrix κ ι ℤ) (S : N.Sub ι) :
    st.e κ (S.map (intMatrixCast 𝔽 t)) = ArithmeticGaussianGeometry.rationalImage (matrixInProof_109 n t) (st.e ι S) := by
  rw [st.map, matrixOfApplyEq_2]

theorem prodCongrIdentity_3 (e : ι ≃ κ) (S : N.Sub ι) :
    st.e κ (S.map (reindexMatrix 𝔽 e)) = ArithmeticGaussianGeometry.reindexSubspace (e.prodCongr (Equiv.refl n)) (st.e ι S) := by
  rw [st.map, prodCongrIdentity_2]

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

theorem comapSubmoduleEqFlat (S : N.Sub (ι ⊕ κ)) :
    st.e κ (S.comap (intMatrixCast 𝔽 (inclRightMatrix ι κ))) = ArithmeticGaussianGeometry.flat (ArithmeticGaussianGeometry.reindexSubspace (Equiv.sumProdDistrib ι κ n) (st.e (ι ⊕ κ) S)) := by
  rw [st.comap, matrixOfApplyEq_2]
  refine SubmoduleSystem.Sub.aEqB fun y => ?_
  simp only [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, arithmeticActionIdentity_70, MatrixDegreeCalculus.arithmeticActionCastRingHom, MatrixDegreeCalculus.iffSub]
  refine Iff.of_eq (congrArg (fun z => z ∈ (st.e (ι ⊕ κ) S).1) ?_)
  funext p
  rcases p with ⟨i | k, c⟩ <;> rfl

theorem elimIdentity_81 (S : N.Sub (ι ⊕ κ)) :
    st.e ι (S.map (intMatrixCast 𝔽 (projLeftMatrix ι κ))) = ArithmeticGaussianGeometry.firstProjection (ArithmeticGaussianGeometry.reindexSubspace (Equiv.sumProdDistrib ι κ n) (st.e (ι ⊕ κ) S)) := by
  rw [st.map, matrixOfApplyEq_2]
  refine SubmoduleSystem.Sub.aEqB fun y => ?_
  rw [SubmoduleSystem.Sub.specIffTop, SubmoduleSystem.Sub.specIffTop]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun q => x ((Equiv.sumProdDistrib ι κ n).symm q), MatrixDegreeCalculus.iffSub.2 (by simpa using hx), ?_⟩
    funext ⟨i, c⟩
    simp [arithmeticActionIdentity_70, MatrixDegreeCalculus.arithmeticActionEqInl]
  · rintro ⟨x, hx, rfl⟩
    rw [MatrixDegreeCalculus.iffSub] at hx
    refine ⟨_, hx, ?_⟩
    funext ⟨i, c⟩
    simp [arithmeticActionIdentity_70, MatrixDegreeCalculus.arithmeticActionEqInl]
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

theorem finrankIdentity_98 (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    A.globalImageDefect (matrixInProof_109 (Fin (finrank ℚ 𝔽)) t) (parInProof_2.st.e ι S) = finrank ℚ 𝔽 * B.rankLeMinpoly t S := by
  simp only [ArithmeticGaussianGeometry.globalImageDefect, ArithmeticGaussianGeometry.toRealIdentity, ← parInProof_2.tau, ENNReal.toReal_mul, ENNReal.toReal_natCast, NumberFieldPrimesPlaceDegData.rankLeMinpoly,
    ← tsum_mul_left]
  congr 1
  funext ℓ
  ring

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

omit [Fintype ι] [Fintype κ] in
theorem matrixExp_4 (g : Matrix κ ι (𝓞 𝔽)) (k : κ × Fin (finrank ℚ 𝔽)) (i : ι × Fin (finrank ℚ 𝔽)) :
    |(matrixInProof_597 ω g k i : ℝ)| ≤ expLog 𝔽 ^ 2 * Real.exp (cfInProof 𝔽) * Real.exp (varLocalHeight (g k.1 i.1)) := by
  simp only [matrixInProof_597, Matrix.of_apply, Algebra.leftMulMatrix_eq_repr_mul]
  refine (good.hReprLeExpLog _ _).trans ?_
  have h1 : house ((g k.1 i.1 * ω i.2 : 𝓞 𝔽) : 𝔽) ≤ house ((g k.1 i.1 : 𝓞 𝔽) : 𝔽) * house ((ω i.2 : 𝓞 𝔽) : 𝔽) := by
    push_cast
    exact house_mul_le _ _
  have h2 := good.normLeHeight i.2
  have h3 : house ((g k.1 i.1 : 𝓞 𝔽) : 𝔽) ≤ Real.exp (varLocalHeight (g k.1 i.1)) := by
    rw [varLocalHeight, Real.exp_log (by positivity)]
    exact le_max_right _ _
  have hB : 0 ≤ expLog 𝔽 := (Real.exp_pos _).le
  calc expLog 𝔽 * house ((g k.1 i.1 * ω i.2 : 𝓞 𝔽) : 𝔽)
      ≤ expLog 𝔽 * (house ((g k.1 i.1 : 𝓞 𝔽) : 𝔽) * house ((ω i.2 : 𝓞 𝔽) : 𝔽)) :=
        mul_le_mul_of_nonneg_left h1 hB
    _ ≤ expLog 𝔽 * (Real.exp (varLocalHeight (g k.1 i.1)) * (expLog 𝔽 * Real.exp (cfInProof 𝔽))) := by
        gcongr
        exact house_nonneg _
    _ = _ := by ring

theorem logBound_122 [Nonempty ι] [Nonempty κ] (g : Matrix κ ι (𝓞 𝔽)) (c : ℝ) (hc : ∀ k i, varLocalHeight (g k i) ≤ c) :
    Real.log (maxEntryNatAbs (matrixInProof_597 ω g)) ≤ c + 8 * (1 + Real.log (finrank ℚ 𝔽)) ^ 2 + cfInProof 𝔽 := by
  have hD : Nonempty (Fin (finrank ℚ 𝔽)) := ⟨⟨0, Module.finrank_pos⟩⟩
  have hc0 : 0 ≤ c := (valueNonneg_84 _).trans (hc (Classical.arbitrary κ) (Classical.arbitrary ι))
  have hb : 0 ≤ c + 8 * (1 + Real.log (finrank ℚ 𝔽)) ^ 2 + cfInProof 𝔽 := by
    have := valueNonneg_48 𝔽
    positivity
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun p : (κ × Fin (finrank ℚ 𝔽)) × (ι × Fin (finrank ℚ 𝔽)) => (matrixInProof_597 ω g p.1 p.2).natAbs)
  rw [maxEntryNatAbs, hp]
  rcases Nat.eq_zero_or_pos (matrixInProof_597 ω g p.1 p.2).natAbs with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact hb
  rw [Real.log_le_iff_le_exp (by exact_mod_cast hpos), Nat.cast_natAbs, Int.cast_abs]
  refine (matrixExp_4 good g p.1 p.2).trans ?_
  rw [expLog, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith [hc p.1.1 p.2.1])
end Bounds

section Main
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  {B : NumberFieldPrimesPlaceDegData A 𝔽} (good : BasisFinrankHouseGramSchmidtData 𝔽 ω) (parInProof_2 : NumberFieldBasisFinrankActData_2 (ω := ω) B)

theorem finrankStrictBound_4 : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽))

include parInProof_2 in
theorem evalDistinctIdentity_23 {ι : Type} [Fintype ι] (g : Matrix ι ι (𝓞 𝔽)) (S : B.M.Sub ι) :
    parInProof_2.st.e ι (S.map (mvPolynomialFractionRing g)) = ArithmeticGaussianGeometry.rationalImage (matrixInProof_597 ω g) (parInProof_2.st.e ι S) := by
  rw [parInProof_2.st.map, matrixOfApplyEq ω parInProof_2.b_eq]

include d good parInProof_2 in
theorem degBoundInProof_16 {ι : Type} [Fintype ι] (g : Matrix ι ι (𝓞 𝔽)) (S : B.M.Sub ι) (c : ℝ) (hS : B.IsStepGenerated S)
    (hg : Function.Injective g.mulVec) (hc : ∀ k i, varLocalHeight (g k i) ≤ c) :
    d.deg (parInProof_2.st.e ι S) / finrank ℚ 𝔽 - Fintype.card ι * (c + logFinrank_2 𝔽 + Real.log (1 + Fintype.card ι)) ≤
      d.deg (parInProof_2.st.e ι (S.map (mvPolynomialFractionRing g))) / finrank ℚ 𝔽 := by
  have hD := finrankStrictBound_4 (𝔽 := 𝔽)
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h : (S.map (mvPolynomialFractionRing g) : B.M.Sub ι) = S := SubmoduleSystem.Sub.aEqB fun x => by
      rw [Subsingleton.elim x 0]
      exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
    simp [h]
  set X := parInProof_2.st.e ι S
  set D : ℝ := (finrank ℚ 𝔽 : ℝ)
  set m : ℝ := (Fintype.card ι : ℝ)
  set s : ℝ := (1 + Real.log (finrank ℚ 𝔽)) ^ 2
  have hX := parInProof_2.word ι S hS
  have h := d.rationalImage (matrixInProof_597 ω g) X hX (injectiveMatrix_16 ω hg)
  rw [← evalDistinctIdentity_23 parInProof_2] at h
  have hUnfoldIdentity := WordSumSumSumCommTheory.valueNonneg_29 (matrixInProof_597 ω g) hX
  have hlg : FiniteMassSubmoduleSystem.rank X ≤ m * D := by
    refine (FiniteMassSubmoduleSystem.strictMono_rank.monotone le_top).trans_eq ?_
    rw [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, A.mass, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have hLogNonneg : 0 ≤ Real.log (maxEntryNatAbs (matrixInProof_597 ω g)) := Real.log_natCast_nonneg _
  have differentiableOnEqExp := logBound_122 good g c hc
  have hmgImpl := cardBound_11 (matrixInProof_597 ω g)
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hmgImpl
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hD1 : 1 ≤ D := Nat.one_le_cast.2 (Module.finrank_pos (R := ℚ) (M := 𝔽))
  have hsplit : Real.log (1 + m * D) ≤ Real.log (1 + m) + Real.log D := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hs : Real.log D ≤ s := by nlinarith [sq_nonneg (Real.log D + 1 / 2)]
  have hprodImpl : FiniteMassSubmoduleSystem.rank X * Real.log (maxEntryNatAbs (matrixInProof_597 ω g)) ≤
      m * D * (c + 8 * s + cfInProof 𝔽) :=
    mul_le_mul hlg differentiableOnEqExp hLogNonneg (by positivity)
  have hMLeD : 0 ≤ m * D := by positivity
  have hAddEqAddMul_2 : logRowSupportCost (matrixInProof_597 ω g) ≤ m * D * (Real.log (1 + m) + s) := by
    have h2 : Real.log (1 + m) + Real.log D ≤ Real.log (1 + m) + s := by linarith
    exact hmgImpl.trans (mul_le_mul_of_nonneg_left (hsplit.trans h2) hMLeD)
  rw [div_sub' hD.ne', div_le_div_iff_of_pos_right hD]
  unfold logFinrank_2
  nlinarith

include d good parInProof_2 in
def degFinrank_3 : NumberFieldDegSubDegData d B where
  deg S := d.deg (parInProof_2.st.e _ S) / finrank ℚ 𝔽
  summable t S hS := summableFinrankNe parInProof_2 d t S hS
  nonpos S hS := div_nonpos_of_nonpos_of_nonneg (d.nonpos _ (parInProof_2.word _ S hS)) (Nat.cast_nonneg _)
  directSumSubmodules S S' hS hS' := by
    rw [directSumSubmodulesEqEquiv parInProof_2.st, d.reindex _ _ (ArithmeticGaussianGeometry.submoduleSystemDirectSumSubmodules (parInProof_2.word _ S hS) (parInProof_2.word _ S' hS')),
      d.directSum _ _ (parInProof_2.word _ S hS) (parInProof_2.word _ S' hS'), add_div]
  reindex e S hS := by
    rw [prodCongrIdentity_3 parInProof_2.st, d.reindex _ _ (parInProof_2.word _ S hS)]
  act g := fun S hS => by
    rw [parInProof_2.act, d.act _ _ (parInProof_2.word _ S hS)]
  evalDistinct g S hS hg := by
    have hD := finrankStrictBound_4 (𝔽 := 𝔽)
    have : Nonempty (Fin (finrank ℚ 𝔽)) := ⟨⟨0, Module.finrank_pos⟩⟩
    have h := d.rationalImage (matrixInProof_109 (Fin (finrank ℚ 𝔽)) g) (parInProof_2.st.e _ S) (parInProof_2.word _ S hS) (injectiveMulVec_6 hg)
    rw [← evalDistinctIdentity_9 parInProof_2.st, leAntisymmSupLeEq_3, cardIdentity_50, finrankIdentity_98 parInProof_2, parInProof_2.st.logLeNatAbs, Fintype.card_fin] at h
    rw [div_add' _ _ _ hD.ne', div_sub' hD.ne', div_sub' hD.ne', div_le_div_iff_of_pos_right hD]
    linarith
  cut S hS := by
    have hD := finrankStrictBound_4 (𝔽 := 𝔽)
    have hX := parInProof_2.word _ S hS
    have h := d.cut _ (ArithmeticGaussianGeometry.subInProof_16 (reindexMatrix ℚ (Equiv.sumProdDistrib _ _ (Fin (finrank ℚ 𝔽)))) hX)
    rw [d.reindex _ _ hX, equivIdentity_11, finrankIdentity_98 parInProof_2, ← comapSubmoduleEqFlat parInProof_2.st, ← elimIdentity_81 parInProof_2.st] at h
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul] at h ⊢
    rw [← add_div, div_add' _ _ _ hD.ne', div_sub' hD.ne', div_le_div_iff_of_pos_right hD]
    linarith
  matrixSub_7 g S c hS hg hc := degBoundInProof_16 d good parInProof_2 g S c hS hg hc
  hDegIdentity U hU := by
    rw [parInProof_2.zEqW, MatrixDegreeCalculus.subEqDeg d _ _ fun _ => hU]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [(finrankStrictBound_4 (𝔽 := 𝔽)).ne']
end Main

end StableProdCongrApplyTheory

theorem goodDegFinrank : NumberFieldBasisCondition_13 := fun _A d goodPar _ _ _ω _B good parInProof_2 =>
  ⟨StableProdCongrApplyTheory.degFinrank_3 d good parInProof_2⟩

end Arithmetic.AllDegreesForm
