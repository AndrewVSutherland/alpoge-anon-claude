import P.MumfordTateHeights.ThetaFunctions.ExtendScalarsMemNonunitsIffOr
import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.CastAddAddCases
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.EffectiveLieBounds
open Matrix Complex SiegelModularVarieties NumberField
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast sInfAlg AlgImpl rtImpl IsSymmSubCondition LieTCondition SubValuationSubringCondition ArtinLSeriesCarrier SubNumberFieldCondition NumberFieldSubCondition submoduleField subInProof_28 ht submoduleInProof_3 NotInPrimeSubalgebraCondition IsAlgebraicValuationCondition MvPolynomialAevalCondition SubNumberFieldCondition_2 kroneckerMapTraceEnd ValuationCondition_3 DimFinrankCondition PrimrecConstCondition idealSpan_2)
open OptimalSubvarieties.ThetaValueBounds (SubmoduleMatrixCondition valuationLePow Ext PolynomialMonicCondition OnePointCenterInvariantCondition SubmoduleSubmonoidMatrixCondition NumberFieldFiniteDimensional MatrixSubmoduleMatrixCondition)
open OptimalSubvarieties.ThetaGaloisOrbits.G (matrixInProof_23 submoduleMatrixMembership vMembership_3 submoduleMatrixIff aMemU lieInProof_8 wMembership normalizerIffMul_2 ddImpl atTopElim pp ConeCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

section
variable {R : Type} [CommRing R] {n : Type} {f : Fin g₀ → Fin g} {h : Fin g₁ → Fin g}
theorem mulEqSubmatrix (f : Fin g₀ → Fin g) (A : Matrix (idealMvPowerSeries_2 g) n R) : (evalEqZero_2 R f)ᵀ * A = A.submatrix (Sum.map f f) id := by
  ext a b; simp [evalEqZero_2, mul_apply, one_apply]
theorem mulEqSubmatrix_3 (f : Fin g₀ → Fin g) (A : Matrix n (idealMvPowerSeries_2 g) R) : A * evalEqZero_2 R f = A.submatrix id (Sum.map f f) := by
  ext a b; simp [evalEqZero_2, mul_apply, one_apply]
theorem mulEqOne_31 (hf : Function.Injective f) : (evalEqZero_2 R f)ᵀ * evalEqZero_2 R f = 1 := by
  rw [mulEqSubmatrix]; exact submatrix_one _ (hf.sumMap hf)
theorem mulIdentity_839 (f : Fin g₀ → Fin g) (h : Fin g₁ → Fin g₀) : evalEqZero_2 R f * evalEqZero_2 R h = evalEqZero_2 R (f ∘ h) := by
  rw [mulEqSubmatrix_3]; ext a (b | b) <;> rfl
theorem oneIdentity_432 : evalEqZero_2 R (id : Fin g → Fin g) = 1 := by ext a (b | b) <;> rfl
theorem mulEqZero_5 (d : ∀ a b, f a ≠ h b) : (evalEqZero_2 R f)ᵀ * evalEqZero_2 R h = 0 := by
  rw [mulEqSubmatrix]; ext (a | a) (b | b) <;> simp [evalEqZero_2, one_apply, d]
theorem mulIdentity_137 (f : Fin g₀ → Fin g) : J (Fin g) R * evalEqZero_2 R f = evalEqZero_2 R f * J (Fin g₀) R := by
  have : evalEqZero_2 R f = fromBlocks ((1 : Matrix (Fin g) (Fin g) R).submatrix id f) 0 0 ((1 : Matrix (Fin g) (Fin g) R).submatrix id f) := by
    ext (a | a) (b | b) <;> simp [evalEqZero_2, one_apply]
  simp [this, J, fromBlocks_multiply]
theorem mulIdentity_197 (f : Fin g₀ → Fin g) : (evalEqZero_2 R f)ᵀ * J (Fin g) R = J (Fin g₀) R * (evalEqZero_2 R f)ᵀ := by
  have := congrArg transpose (mulIdentity_137 (R := R) f)
  simpa [J_transpose] using this
theorem diagonalIdentity_5 (d : idealMvPowerSeries_2 g → R) (f : Fin g₀ → Fin g) : diagonal d * evalEqZero_2 R f = evalEqZero_2 R f * diagonal (d ∘ Sum.map f f) := by
  ext a b
  by_cases e : a = Sum.map f f b <;> simp [evalEqZero_2, one_apply, e]
theorem oneApplyApplyIteEq {S : Type} [CommRing S] (φ : R →+* S) (f : Fin g₀ → Fin g) : (evalEqZero_2 R f).map φ = evalEqZero_2 S f := by
  ext a b; simp [evalEqZero_2, one_apply, apply_ite φ]
theorem submatrixMatrix_2 (hf : Function.Injective f) {N : ℕ} {B : Matrix (idealMvPowerSeries_2 g₀) n ℤ} (hB : ∀ i j, |B i j| ≤ N) (x j) :
    |(evalEqZero_2 ℤ f * B) x j| ≤ N := by
  by_cases e : ∃ a, x = Sum.map f f a
  · obtain ⟨a, rfl⟩ := e
    have : (evalEqZero_2 ℤ f * B).submatrix (Sum.map f f) id = B := by rw [← mulEqSubmatrix, ← Matrix.mul_assoc, mulEqOne_31 hf, Matrix.one_mul]
    exact (congrArg abs (congrFun (congrFun this a) j)).le.trans (hB a j)
  · push Not at e
    simp [evalEqZero_2, mul_apply, one_apply, e]
theorem boundedDegree_13 (hf : Function.Injective f) {N : ℕ} {B : matrixSymplecticGroup g₀ ℤ} (hB : ∀ i j, |B i j| ≤ N) (x y) : |up f B x y| ≤ N := by
  have := submatrixMatrix_2 hf (B := (evalEqZero_2 ℤ f * B)ᵀ) (fun i j => submatrixMatrix_2 hf hB j i) y x
  have e : evalEqZero_2 ℤ f * (evalEqZero_2 ℤ f * B)ᵀ = (up f B)ᵀ := by simp [up, Matrix.mul_assoc]
  rwa [e] at this
def toFunMapAdd_16 (R : Type) [CommRing R] (f : Fin g₀ → Fin g) : matrixSymplecticGroup g₀ R →ₗ[R] matrixSymplecticGroup g R where
  toFun := up f
  map_add' A B := by simp only [up, Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by simp only [up, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
theorem updateIdentity_3 (A B : matrixSymplecticGroup g₀ R) : up f (A + B) = up f A + up f B := (toFunMapAdd_16 R f).map_add A B
theorem subIdentity_45 (A B : matrixSymplecticGroup g₀ R) : up f (A - B) = up f A - up f B := (toFunMapAdd_16 R f).map_sub A B
theorem algebraMapIdentity_30 (c : R) (A : matrixSymplecticGroup g₀ R) : up f (c • A) = c • up f A := (toFunMapAdd_16 R f).map_smul c A
theorem onePointIdentity_2 : up f (0 : matrixSymplecticGroup g₀ R) = 0 := (toFunMapAdd_16 R f).map_zero
theorem mulIdentity_140 (hf : Function.Injective f) (A B : matrixSymplecticGroup g₀ R) : up f A * up f B = up f (A * B) := by
  simp only [up, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (evalEqZero_2 R f)ᵀ, mulEqOne_31 hf, Matrix.one_mul]
theorem mulEqZero_24 (d : ∀ a b, f a ≠ h b) (A : matrixSymplecticGroup g₀ R) (B : matrixSymplecticGroup g₁ R) : up f A * up h B = 0 := by
  simp only [up, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (evalEqZero_2 R f)ᵀ, mulEqZero_5 d, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]
theorem mvPolynomialInProof_158 (A : matrixSymplecticGroup g₀ R) : (up f A)ᵀ = up f Aᵀ := by simp [up, Matrix.mul_assoc]
theorem addIdentity_22 (f : Fin g₀ → Fin g) (h : Fin g₁ → Fin g₀) (A : matrixSymplecticGroup g₁ R) : up f (up h A) = up (f ∘ h) A := by
  simp only [up, ← mulIdentity_839, transpose_mul, Matrix.mul_assoc]
theorem aIdentity_105 (A : matrixSymplecticGroup g R) : up id A = A := by simp [up, oneIdentity_432]
theorem tagEq {X : matrixSymplecticGroup g R} {Y : matrixSymplecticGroup g₀ R} (e : X * evalEqZero_2 R f = evalEqZero_2 R f * Y) (A : matrixSymplecticGroup g₀ R) : X * up f A = up f (Y * A) := by
  simp only [up, ← Matrix.mul_assoc, e]
theorem mulIdentity_701 {X : matrixSymplecticGroup g R} {Y : matrixSymplecticGroup g₀ R} (e : (evalEqZero_2 R f)ᵀ * X = Y * (evalEqZero_2 R f)ᵀ) (A : matrixSymplecticGroup g₀ R) :
    up f A * X = up f (A * Y) := by simp only [up, Matrix.mul_assoc, e]
theorem mapMatrixIdentity_4 {S : Type} [CommRing S] (φ : R →+* S) (A : matrixSymplecticGroup g₀ R) : (up f A).map φ = up f (A.map φ) := by
  rw [up, Matrix.map_mul, Matrix.map_mul, transpose_map, oneApplyApplyIteEq]; rfl
theorem mulEqA_2 (hf : Function.Injective f) (A : matrixSymplecticGroup g₀ R) : (evalEqZero_2 R f)ᵀ * up f A * evalEqZero_2 R f = A := by
  simp only [up, Matrix.mul_assoc, mulEqOne_31 hf, Matrix.mul_one]
  rw [← Matrix.mul_assoc, mulEqOne_31 hf, Matrix.one_mul]
theorem injectiveInProof_26 (hf : Function.Injective f) {A B : matrixSymplecticGroup g₀ R} (e : up f A = up f B) : A = B := by
  rw [← mulEqA_2 hf A, e, mulEqA_2 hf]
theorem impMatrix {A : matrixSymplecticGroup g₀ R} (h : SubringIsHomogeneousOneData A) : SubringIsHomogeneousOneData (up f A) := by
  rw [SubringIsHomogeneousOneData, mvPolynomialInProof_158, mulIdentity_701 (mulIdentity_197 f), tagEq (mulIdentity_137 f), ← updateIdentity_3, h, onePointIdentity_2]
theorem reindexEqFromCols (e : Fin g₀ ⊕ Fin g₁ ≃ Fin g) (X : Matrix (idealMvPowerSeries_2 g₀ ⊕ idealMvPowerSeries_2 g₁) (idealMvPowerSeries_2 g₀ ⊕ idealMvPowerSeries_2 g₁) R) :
    reindex ((Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e)) ((Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e)) X =
      fromCols (evalEqZero_2 R (e ∘ .inl)) (evalEqZero_2 R (e ∘ .inr)) * X * (fromCols (evalEqZero_2 R (e ∘ .inl)) (evalEqZero_2 R (e ∘ .inr)))ᵀ := by
  have : fromCols (evalEqZero_2 R (e ∘ .inl)) (evalEqZero_2 R (e ∘ .inr)) =
      (1 : matrixSymplecticGroup g R).submatrix id ((Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e)) := by
    ext a ((b | b) | (b | b)) <;> rfl
  rw [this]
  generalize (Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e) = E
  ext x y
  obtain ⟨x, rfl⟩ := E.surjective x
  obtain ⟨y, rfl⟩ := E.surjective y
  simp [-Fintype.sum_sum_type, mul_apply, one_apply]
theorem reindexEqInl (e : Fin g₀ ⊕ Fin g₁ ≃ Fin g) (A : matrixSymplecticGroup g₀ R) (B : matrixSymplecticGroup g₁ R) :
    reindex ((Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e)) ((Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e))
      (fromBlocks A 0 0 B) = up (e ∘ .inl) A + up (e ∘ .inr) B := by
  simp [reindexEqFromCols, fromCols_mul_fromBlocks, transpose_fromCols, fromCols_mul_fromRows, up, -reindex_apply]
theorem castAddEqOne (a b : ℕ) : up (Fin.castAdd b) (1 : matrixSymplecticGroup a R) + up (Fin.natAdd a) (1 : matrixSymplecticGroup b R) = 1 :=
  (reindexEqInl finSumFinEquiv 1 1).symm.trans (by rw [fromBlocks_one]; exact submatrix_one_equiv _)
theorem fromBlocksIdentity_8 (A B : matrixSymplecticGroup (g + r) R) : rootMultiplicityEqD A B = up (ThetaGaloisOrbits.ixImpl false) A + up (ThetaGaloisOrbits.ixImpl true) B := reindexEqInl _ A B
theorem castAddIdentity_15 (f : Fin g₀ → Fin g) : ih r f ∘ Fin.castAdd r = Fin.castAdd r ∘ f := funext fun i => by simp [ih]
theorem natAddIdentity_5 (f : Fin g₀ → Fin g) : ih r f ∘ Fin.natAdd g₀ = Fin.natAdd g := funext fun i => by simp [ih]
theorem idIdentity : ih r (id : Fin g → Fin g) = id := funext fun i => by induction i using Fin.addCases <;> simp [ih]
theorem injectiveInProof_35 (hf : Function.Injective f) : Function.Injective (ih r f) := fun a b e => by
  induction a using Fin.addCases <;> induction b using Fin.addCases <;> simp [ih, Fin.ext_iff] at e ⊢
  · exact congrArg _ (hf (Fin.ext e))
  · rename_i i j; have := (f i).2; omega
  · rename_i i j; have := (f j).2; omega
  · exact e
theorem injectiveInProof_18 (b : Bool) : Function.Injective (ThetaGaloisOrbits.ixImpl (g := g) (r := r) b) := fun x y e => by
  cases b <;> simpa [ThetaGaloisOrbits.ixImpl] using e
theorem elimCardNe (x y : Fin (g + r)) : ThetaGaloisOrbits.ixImpl false x ≠ ThetaGaloisOrbits.ixImpl true y := by simp [ThetaGaloisOrbits.ixImpl]

def subalgebraInProof_8 {r₁ : ℕ} (h : Fin (g₁ + r₁) → Fin (g + r)) : Prop :=
  Function.Injective h ∧ ∀ (R : Type) [CommRing R] x, ddImpl g r R (h x) = ddImpl g₁ r₁ R x
theorem subalgebraInProof_109 (hf : Function.Injective f) : subalgebraInProof_8 (ih r f) :=
  ⟨injectiveInProof_35 hf, fun R _ x => by induction x using Fin.addCases <;> simp [ih, ddImpl]⟩
theorem subalgebraInProof_84 (b : Bool) : subalgebraInProof_8 (g := g + g) (r := r + r) (ThetaGaloisOrbits.ixImpl (g := g) (r := r) b) :=
  ⟨injectiveInProof_18 b, fun R _ x => by cases b <;> induction x using Fin.addCases <;> simp [ThetaGaloisOrbits.ixImpl, elimBoxEq, ddImpl]⟩
section
variable {r₁ : ℕ} {h : Fin (g₁ + r₁) → Fin (g + r)} (H : subalgebraInProof_8 h) (A : matrixSymplecticGroup (g₁ + r₁) R)
include H
theorem mulIdentity_1530 : atTopElim g r R * evalEqZero_2 R h = evalEqZero_2 R h * atTopElim g₁ r₁ R := by
  rw [atTopElim, diagonalIdentity_5, atTopElim]; congr 2; ext (a | a) <;> simp [H.2]
theorem mulIdentity_986 : pp g r R * evalEqZero_2 R h = evalEqZero_2 R h * pp g₁ r₁ R := by
  rw [pp, diagonalIdentity_5, pp]; congr 2; ext (a | a) <;> simp [H.2]
theorem mulIdentity_506 : atTopElim g r R * up h A = up h (atTopElim g₁ r₁ R * A) := tagEq (mulIdentity_1530 H) A
theorem mulIdentity_846 : pp g r R * up h A = up h (pp g₁ r₁ R * A) := tagEq (mulIdentity_986 H) A
theorem xIdentity_30 : up h A * atTopElim g r R = up h (A * atTopElim g₁ r₁ R) := mulIdentity_701 (by
  simpa [ThetaGaloisOrbits.G.diagonalTransposeOneApplyEq_2] using congrArg transpose (mulIdentity_1530 (R := R) H)) A
theorem mulIdentity_436 : up h A * pp g r R = up h (A * pp g₁ r₁ R) := mulIdentity_701 (by
  simpa [ThetaGaloisOrbits.G.diagonalTransposeOneApplyEq] using congrArg transpose (mulIdentity_986 (R := R) H)) A
end
theorem addEqNatAdd : atTopElim g r R + pp g r R = up (Fin.natAdd g) 1 := by
  rw [atTopElim, pp, diagonal_add, ← Matrix.mul_one (diagonal _), ← castAddEqOne g r, mul_add, tagEq (diagonalIdentity_5 _ _),
    tagEq (diagonalIdentity_5 _ _), mul_one, mul_one]
  convert zero_add _
  · rw [← onePointIdentity_2 (f := Fin.castAdd r), ← diagonal_zero]; congr 2; ext (a | a) <;> simp [ddImpl]
  · rw [← diagonal_one]; congr 1; ext (a | a) <;> simp [ddImpl]
theorem subEqUniv (f : Fin g₀ → Fin g) : up (ih r f) (1 : matrixSymplecticGroup (g₀ + r) R) = up (Fin.castAdd r ∘ f) 1 + (atTopElim g r R + pp g r R) := by
  rw [← castAddEqOne g₀ r, updateIdentity_3, addIdentity_22, addIdentity_22, castAddIdentity_15, natAddIdentity_5, addEqNatAdd]
theorem addIdentitySubalgebraEq (hf : Function.Injective f) : up (ih r f) (atTopElim g₀ r R) = atTopElim g r R := by
  have a : up (ih r f) (atTopElim g₀ r R + pp g₀ r R) = atTopElim g r R + pp g r R := by rw [addEqNatAdd, addEqNatAdd, addIdentity_22, natAddIdentity_5]
  have := congrArg (· * atTopElim g r R) a
  simpa only [xIdentity_30 (subalgebraInProof_109 hf), add_mul, ThetaGaloisOrbits.G.mulIdentity_408, ThetaGaloisOrbits.G.mulEqZero_26, add_zero] using this
theorem coneCondition_7 (hf : Function.Injective f) {c : R} {A : matrixSymplecticGroup (g₀ + r) R} (h : ConeCondition c A) : ConeCondition c (up (ih r f) A) :=
  ⟨impMatrix h.1, by rw [xIdentity_30 (subalgebraInProof_109 hf), h.2, algebraMapIdentity_30, addIdentitySubalgebraEq hf]⟩
end

section
variable {R : Type} [Field R] (c c' : R) (a a' : matrixSymplecticGroup g R) (v v' : OptimalSubvarieties.subringInProof_9 g r R) (S S' : subalgebraInProof_3 r R)
theorem mulIdentity_155 (f : Fin g₀ → Fin g) (c : R) (a : matrixSymplecticGroup g₀ R) (v : OptimalSubvarieties.subringInProof_9 g₀ r R) (S : subalgebraInProof_3 r R) :
    up (ih r f) (analyticAtIdentity c a v S) = analyticAtIdentity c (up f a) (evalEqZero_2 R f * v) S := by
  have w : ∀ (G : ℕ) (X : Matrix (idealMvPowerSeries_2 G ⊕ idealMvPowerSeries_2 r) (idealMvPowerSeries_2 G ⊕ idealMvPowerSeries_2 r) R), reindex (e3Impl G r) (e3Impl G r) X =
      fromCols (evalEqZero_2 R (Fin.castAdd r)) (evalEqZero_2 R (Fin.natAdd G)) * X *
        (fromCols (evalEqZero_2 R (Fin.castAdd r)) (evalEqZero_2 R (Fin.natAdd G)))ᵀ := fun G X => reindexEqFromCols finSumFinEquiv X
  have e : evalEqZero_2 R (ih r f) * fromCols (evalEqZero_2 R (Fin.castAdd r)) (evalEqZero_2 R (Fin.natAdd g₀)) =
      fromCols (evalEqZero_2 R (Fin.castAdd r)) (evalEqZero_2 R (Fin.natAdd g)) * fromBlocks (evalEqZero_2 R f) 0 0 (1 : matrixSymplecticGroup r R) := by
    rw [mul_fromCols, fromCols_mul_fromBlocks, mulIdentity_839, mulIdentity_839, mulIdentity_839, castAddIdentity_15, natAddIdentity_5]
    simp
  rw [analyticAtIdentity, analyticAtIdentity, detEqFromCols, detEqFromCols, w, w, up, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (evalEqZero_2 R _)ᵀ,
    ← transpose_mul, e, transpose_mul, ← Matrix.mul_assoc]
  congr 1
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  congr 1
  simp [fromBlocks_transpose, fromBlocks_multiply, mul_fromCols, fromRows_mul, Matrix.mul_assoc, mulIdentity_197, up]
theorem fromBlocksIdentity_4 (v' : Matrix (Fin r) (idealMvPowerSeries_2 g) R) (c d : subalgebraInProof_3 r R) (x y) :
    detEqFromCols a v v' S c d (e3Impl g r x) (e3Impl g r y) = fromBlocks a (fromCols 0 v) (fromRows v' 0) (fromBlocks c S 0 d) x y := by
  simp only [detEqFromCols, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
theorem mulIdentitySurjectiveEq {K : Type} [Field K] (l : R →+ K) : (analyticAtIdentity c a v S).map l = analyticAtIdentity (l c) (a.map l) (v.map l) (S.map l) := by
  ext x y
  obtain ⟨x, rfl⟩ := (e3Impl g r).surjective x
  obtain ⟨y, rfl⟩ := (e3Impl g r).surjective y
  simp only [analyticAtIdentity, map_apply, fromBlocksIdentity_4]
  rcases x with x | x | x <;> rcases y with (y | y) | y | y <;> simp [one_apply, apply_ite l, J, mul_apply]
theorem ofFnIdentity_2 : analyticAtIdentity (1 : R) 0 (0 : OptimalSubvarieties.subringInProof_9 g r R) 0 = pp g r R - atTopElim g r R := by
  ext x y
  obtain ⟨x, rfl⟩ := (e3Impl g r).surjective x
  obtain ⟨y, rfl⟩ := (e3Impl g r).surjective y
  simp only [analyticAtIdentity, fromBlocksIdentity_4, pp, atTopElim, Matrix.sub_apply, diagonal_apply, EmbeddingLike.apply_eq_iff_eq]
  rcases x with (x | x) | x | x <;> rcases y with (y | y) | y | y <;> simp [one_apply, e3Impl, ddImpl, neg_ite]
def subringSubalgebra (R : Type) [Field R] : OptimalSubvarieties.subringInProof_9 g r R →ₗ[R] OptimalSubvarieties.subringInProof_9 g r R →ₗ[R] subalgebraInProof_3 r R := LinearMap.mk₂ R bkImpl
  (fun a b c => by simp only [bkImpl, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [bkImpl, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
  (fun a b c => by simp only [bkImpl, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [bkImpl, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
theorem reindexIdentity : bkImpl v v' = subringSubalgebra R v v' := rfl
theorem negSubSubringEq : subringSubalgebra R v v' = -subringSubalgebra R v' v := (neg_sub _ _).symm
theorem valueEqZero_72 : subringSubalgebra R v v = 0 := sub_self _
variable (m1 : SubringSubalgebraCondition)
include m1
theorem bIdentity_2 : analyticAtIdentity c a v S = analyticAtIdentity c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S' :=
  ((m1 g r).1 R c c' 0 a a' v v' S S').2.1
theorem addIdentity_33 : analyticAtIdentity c a v S + analyticAtIdentity c' a' v' S' = analyticAtIdentity (c + c') (a + a') (v + v') (S + S') := by
  simpa only [one_smul, one_mul] using ((m1 g r).1 R c c' 1 a a' v v' S S').1
theorem existsAevalCompAevalApply : analyticAtIdentity c a v S - analyticAtIdentity c' a' v' S' = analyticAtIdentity (c - c') (a - a') (v - v') (S - S') := by
  simpa only [neg_smul, one_smul, neg_mul, one_mul, ← sub_eq_add_neg] using ((m1 g r).1 R c c' (-1) a a' v v' S S').1
theorem subringEqZero : analyticAtIdentity (0 : R) 0 (0 : OptimalSubvarieties.subringInProof_9 g r R) 0 = 0 := by
  simpa only [sub_self] using (existsAevalCompAevalApply (0 : R) 0 0 0 (0 : OptimalSubvarieties.subringInProof_9 g r R) 0 0 0 m1).symm
theorem mulIdentity_42 : c' • analyticAtIdentity c a v S = analyticAtIdentity (c' * c) (c' • a) (c' • v) (c' • S) := by
  simpa only [zero_add, subringEqZero m1] using ((m1 g r).1 R 0 c c' 0 a 0 v 0 S).1
theorem coneCondition_8 (h : SubringIsHomogeneousOneData a) (h' : S.IsSymm) : ConeCondition (-c) (analyticAtIdentity c a v S) :=
  (((m1 g r).2.1 R _ c).2 ⟨a, v, S, h, h', rfl⟩).imp_right ThetaGaloisOrbits.G.lowIffInl.1
end
end OptimalSubvarieties.EffectiveLieBounds
