import P.PureShimuraBounds.ZariskiClosureBounds.MvPolynomialIffEval
import P.PureShimuraBounds.ZariskiClosureBounds.NumDen
import P.PureShimuraBounds.ZariskiClosureBounds.AffineHeight
import P.PureShimuraBounds.CanonicalModels.ArithmeticAction
import P.MixedShimuraVarieties.MixedShimuraData.CenterInvariant

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace MixedShimuraBounds.E
open Matrix PureShimura PureShimura.L MixedShimura PureShimuraBounds.K PureShimuraBounds.AckLeAckLtAckRightTheory Filter
open MixedShimura.S hiding vEqZero_6 addSubmonoidInProof
open PureShimuraBounds (ContainsSpecialLinearImpl A IsAlgebraicSubringCondition MvPolynomialMatrixCondition LstSubgroupCondition contDiffAtEqFderiv intermediateFieldInProof_9)
open SiegelModularVarieties (idealMvPowerSeries_2 matrixSymplecticGroup)
open OptimalSubvarieties (analyticAtIdentity SubringSubalgebraCondition)
variable {s : Sc} {n m g r i j l R : ℕ} {D : Datum n} {K σ τ : Type} [Field K] [CharZero K] [Fintype σ] [Fintype τ]

instance mvPolynomialBound {x : MatrixMvPolynomialCondition n ℚ} [CsImpl ℚ s x j] : CsImpl K s (ofRealIdentity_3 K x) (j + 1) := ⟨fun y => (CsImpl.totalDegreeEqAeval (q := x y.1)).al y.2⟩
instance countableMvPolynomial {A : Matrix σ τ ℚ} [CsImpl ℚ s A j] : CsImpl K s (mvPolynomialInProof_5 K A) (j + 1) := .instCast
instance coeffIdentity_3 : CsImpl K s (2 : FlipCondition n K) 2 := ⟨one_add_one_eq_two (R := FlipCondition n K) ▸ integralBound s 2⟩
instance subringInProof_20 : CsImpl ℚ s (J (Fin g) ℚ) 2 := existsNeZeroInjective (by
  rintro (x | x) (y | y) <;> simp only [J, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂] <;> exact coeffGt s _)
theorem subalgebraMatrixOfReal [mulIdentity s g i] {c : ℚ} {a : matrixSymplecticGroup g ℚ} {v : OptimalSubvarieties.subringInProof_9 g r ℚ} {S : OptimalSubvarieties.subalgebraInProof_3 r ℚ} [CsImpl ℚ s c i] [CsImpl ℚ s a i] [CsImpl ℚ s v i] [CsImpl ℚ s S i] :
    PureShimuraBounds.subalgebraInProof_3 (s.mvPolynomialInProof_3 (i + 6)) (analyticAtIdentity c a v S) := fun x y => by
  obtain ⟨x | x | x, rfl⟩ := (OptimalSubvarieties.e3Impl g r).surjective x <;> obtain ⟨y | y | y, rfl⟩ := (OptimalSubvarieties.e3Impl g r).surjective y <;>
    simp only [analyticAtIdentity, OptimalSubvarieties.detEqFromCols, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, fromCols_apply_inl, fromCols_apply_inr, fromRows_apply_inl, fromRows_apply_inr] <;> exact coeffGt s _
variable [u : submoduleInProof_25 s D.L 0] [CsImpl ℚ s D.w 0]
instance cW : CsImpl K s (W D K) 4 := ⟨by unfold W; exact integralBound s _⟩
instance instSubgroupEquiv : CsImpl K s (subgroupEquiv_4 D K) 9 := have := u.dim; ⟨by unfold subgroupEquiv_4; exact integralBound s _⟩
instance mulIdentity_321 : CsImpl K s (colIdentityMemValuationSubring D K) 9 := have := u.dim; ⟨by unfold colIdentityMemValuationSubring; exact integralBound s _⟩
instance instBinaryPolynomial : CsImpl K s (BinaryPolynomialImpl D K) 9 := have := u.dim; ⟨by unfold BinaryPolynomialImpl; exact integralBound s _⟩
instance instMatrix {χ : MatrixMvPolynomialCondition n ℚ} [CsImpl ℚ s χ 0] : CsImpl ℚ s (matrixInProof_9 D ℚ χ) 15 := have := u.dim; ⟨by unfold matrixInProof_9; exact integralBound s _⟩
instance gam_2 {x : MatrixMvPolynomialCondition n ℚ} [CsImpl ℚ s x j] : CsImpl ℚ s (mapDomainEqDegree D ℚ x) (j + 14) := by
  have := u.dim
  have : CsImpl ℚ s (D.w ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ D.w) 8 := ⟨integralBound s _⟩
  have : CsImpl ℚ s ((D.w ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ D.w)⁻¹ • isKillingDistinct D.L ℚ *ᵥ D.w) 10 := ⟨integralBound s _⟩
  exact ⟨by unfold mapDomainEqDegree; exact integralBound s _⟩
instance instLogDetMax {α : Type} [LstSubgroupCondition ℝ α] {f : α → MatrixMvPolynomialCondition n ℝ} [h : MvPolynomialCarrier_3 ℝ s f i] [mulIdentity s l 0] : logDet intermediateFieldInProof_9 s (fun _ a => f a ∈ grImpl D.L D.w ℝ l) (i + 9) :=
  have := u.dim; have : mulIdentity s (contDiffAtEqFderiv ℝ α) i := ⟨h.p.c⟩
  (logDet.eq (f := fun a => W D ℝ *ᵥ f a) (g := fun a => (l : ℝ) • f a)).up

theorem matrixIdentity_516 [mulIdentity s r 0] {J₀ : MatrixMvPolynomialCondition n ℝ} (h : SubRelCondition D J₀) (χ : Fin r → MatrixMvPolynomialCondition n ℚ) [CsImpl ℚ s χ 0] (p : ∀ j, S.addSubmonoidInProof D J₀ (ofRealIdentity_3 ℝ (χ j))) :
    ∃ g ≤ r * n, ∃ k : IsSymmSubCondition D g r, k.χ = χ ∧ ∀ j, CsImpl ℚ s (k.F j) (20 * (r * n) + 20) ∧ k.E j = -J (Fin g) ℚ * ((k.F j)ᵀ * matrixInProof_9 D ℚ (χ j)) := by
  have := u.dim
  obtain ⟨B, hB⟩ : ∃ B : (Fin r → MatrixMvPolynomialCondition n ℚ) →ₗ[ℚ] (Fin r → MatrixMvPolynomialCondition n ℚ) →ₗ[ℚ] ℚ, ∀ u v, B u v = ∑ j, u j ⬝ᵥ matrixInProof_9 D ℚ (χ j) *ᵥ v j :=
    ⟨∑ j, (toLinearMap₂' ℚ (matrixInProof_9 D ℚ (χ j))).compl₁₂ (.proj j) (.proj j), fun u v => by simp [toLinearMap₂'_apply']⟩
  have sg : ∀ j v, Pi.single j (colIdentityMemValuationSubring D ℚ *ᵥ v) ∈ Submodule.pi Set.univ fun _ : Fin r => G D ℚ 1 := fun j v i _ => by
    by_cases e : i = j <;> simp [e, matrixEqOne_4]
  have cBImpl : ∀ {t x y}, CsImpl ℚ s x (t + 20) → CsImpl ℚ s y (t + 20) → CsImpl ℚ s (B x y) (t + 25) := fun _ _ => ⟨hB _ _ ▸ integralBound s _⟩
  obtain ⟨g, existsCastSubmatrix, b, b1Impl, b2Impl, b3Impl⟩ := vEqZero_6 B (fun u v => by
      simp only [hB, matrixIdentity_442, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [mulVecDotProductEq, dotProduct_neg])
    (fun t => {x | CsImpl ℚ s x (10 * t + 20)}) (fun _ _ _ _ q => ⟨q.up⟩) (fun t x (a : CsImpl _ _ _ _) y (b : CsImpl _ _ _ _) =>
      ⟨have := cBImpl b a; ⟨integralBound s _⟩, fun z (c : CsImpl _ _ _ _) => have := cBImpl a c; have := cBImpl b c; ⟨integralBound s _⟩⟩) (r * n) 0
    (Submodule.pi Set.univ fun _ => G D ℚ 1) ((Submodule.finrank_le _).trans (by simp [Module.finrank_pi_fintype])) (fun v m => by
      rw [← Finset.univ_sum_single v]
      refine sum_mem fun j _ => ?_
      rw [← (subgroupEquivEqBinaryPolynomial (m j trivial)).2.1, pi_eq_sum_univ' (v j), mulVec_sum, ← LinearMap.coe_single ℚ (fun _ : Fin r => MatrixMvPolynomialCondition n ℚ), map_sum]
      refine sum_mem fun i _ => ?_
      rw [mulVec_smul, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨sg j _, ⟨fun y => by
        change IsAlgebraicSubringCondition _ (Pi.single (M := fun _ => MatrixMvPolynomialCondition n ℚ) j _ y.1 y.2.1)
        rw [Pi.single_apply]
        split_ifs <;> exact coeffGt s _⟩⟩)) fun v m q => funext fun j => by_contra fun z => by
      have e : matrixInProof_9 D ℚ (χ j) *ᵥ v j = 0 := dotProduct_self_eq_zero.1 (by
        have := q _ (sg j (matrixInProof_9 D ℚ (χ j) *ᵥ v j))
        rw [hB, Finset.sum_eq_single j (fun i _ e => by simp [e]) (by simp), Pi.single_eq_same, matrixIdentity_442, (subgroupEquivEqBinaryPolynomial (matrixEqOne_4 _)).2.1] at this
        rwa [matrixIdentity_442])
      have m' : ofRealIdentity_3 ℝ (v j) ∈ G D ℝ 1 := generalLinearGroupMembership (Rat.castHom ℝ) (m j trivial)
      have := matrixIdentity_442 (D := D) (χ j) (ad D.L ℝ J₀ *ᵥ ofRealIdentity_3 ℝ (v j)) (ofRealIdentity_3 ℝ (v j))
      rw [← mvPolynomialEqMatrix_2, mvPolynomialIdentity_34, e, (subgroupEquivEqBinaryPolynomial m').2.1, (subgroupEquivEqBinaryPolynomial (addMembership_2 (j := 0) h.1 m')).2.1, mulVecDotProductEq (_ *ᵥ _), dotProduct_neg, neg_neg] at this
      exact (p j _ m' fun c => z (funext fun i => Rat.cast_eq_zero.1 (congrFun c i))).ne (.trans (by simp [dotProduct]) this)
  obtain ⟨F, pairIdentity, f1, f2, f3Impl⟩ : ∃ F : Fin r → Matrix (Fin n) (idealMvPowerSeries_2 g) ℚ, (∀ j, CsImpl ℚ s (F j) (20 * (r * n) + 20)) ∧ (∀ j c, F j *ᵥ c ∈ G D ℚ 1) ∧
      (∀ z k, B (b k) z = (∑ j, (F j)ᵀ *ᵥ matrixInProof_9 D ℚ (χ j) *ᵥ z j) k) ∧ ∑ j, (F j)ᵀ * (matrixInProof_9 D ℚ (χ j) * F j) = J (Fin g) ℚ :=
    ⟨fun j => of fun a i => b i j a, fun j => existsNeZeroInjective fun a i => (b1Impl i).2.up (by omega) (j, a, ()), fun j c => by
      rw [mulVec_eq_sum]; exact sum_mem fun i _ => Submodule.smul_mem _ (c i) ((b1Impl i).1 j trivial) |> (op_smul_eq_smul (c i) (b i j) ▸ ·),
      fun z k => by rw [hB, Finset.sum_apply]; rfl, Matrix.ext fun i k => by rw [← b2Impl, hB, Matrix.sum_apply]; rfl⟩
  have p1 : ∀ j, matrixInProof_9 D ℚ (χ j) * colIdentityMemValuationSubring D ℚ = matrixInProof_9 D ℚ (χ j) ∧ (colIdentityMemValuationSubring D ℚ)ᵀ * matrixInProof_9 D ℚ (χ j) = matrixInProof_9 D ℚ (χ j) := fun j =>
    ⟨mvPolynomialIdentity_4 fun u v => by rw [← mulVec_mulVec, matrixIdentity_442, matrixIdentity_442, (subgroupEquivEqBinaryPolynomial (matrixEqOne_4 _)).2.1], mvPolynomialIdentity_4 fun u v => by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, matrixIdentity_442, matrixIdentity_442, (subgroupEquivEqBinaryPolynomial (matrixEqOne_4 _)).2.1]⟩
  have jjImpl : ∀ M : Matrix (idealMvPowerSeries_2 g) (Fin n) ℚ, J (Fin g) ℚ * (-J (Fin g) ℚ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, mul_neg, J_squared, neg_neg, Matrix.one_mul]
  have ringHomEqMatrix : ∀ i j, F i * (-J (Fin g) ℚ * ((F j)ᵀ * matrixInProof_9 D ℚ (χ j))) = if i = j then colIdentityMemValuationSubring D ℚ else 0 := fun i j => aEqB_2 fun v => by
    have := congrFun (b3Impl ((fun i => F i *ᵥ (-J (Fin g) ℚ * ((F j)ᵀ * matrixInProof_9 D ℚ (χ j))) *ᵥ v) - Pi.single j (colIdentityMemValuationSubring D ℚ *ᵥ v))
      (sub_mem (fun i _ => f1 i _) (sg j v)) fun k => by
        rw [map_sub, f2, f2, Finset.sum_eq_single j (f := fun i => (F i)ᵀ *ᵥ _ *ᵥ Pi.single (M := fun _ => MatrixMvPolynomialCondition n ℚ) j _ i)
          (fun i _ e => by simp [e]) (by simp), Pi.single_eq_same]
        simp only [mulVec_mulVec (_ *ᵥ v)]
        rw [← sum_mulVec, f3Impl, mulVec_mulVec, jjImpl, mulVec_mulVec, Matrix.mul_assoc, (p1 j).1, sub_self]) i
    refine (mulVec_mulVec _ _ _).symm.trans ((sub_eq_zero.1 this).trans ?_)
    by_cases e : i = j <;> simp [e]
  refine ⟨g, existsCastSubmatrix, ⟨χ, fun j => -J (Fin g) ℚ * ((F j)ᵀ * matrixInProof_9 D ℚ (χ j)), F, ?_, ringHomEqMatrix, fun i j => ?_⟩, rfl, fun j => ⟨pairIdentity j, rfl⟩⟩
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_sum, f3Impl, neg_mul, J_squared, neg_neg]
  · rw [Matrix.mul_assoc, jjImpl, ← Matrix.mul_assoc, ← transpose_mul, ringHomEqMatrix]
    by_cases e : i = j <;> simp [e, eq_comm (a := j), p1]


theorem subalgebraMvPolynomial_6 [mulIdentity s g 0] [mulIdentity s r 0] (k : IsSymmSubCondition D g r) [CsImpl ℚ s k.χ 0] [∀ j, CsImpl ℚ s (k.F j) 0]
    (e : ∀ j, k.E j = -J (Fin g) ℚ * ((k.F j)ᵀ * matrixInProof_9 D ℚ (k.χ j))) (x : MatrixMvPolynomialCondition n ℚ) [CsImpl ℚ s x 1] :
    CsImpl ℚ s (k.s ℚ x) 30 ∧ PureShimuraBounds.subalgebraInProof_3 (s.mvPolynomialInProof_3 36) (k.ρ₀ ℚ x) := by
  have := u.dim
  have : ∀ j, CsImpl ℚ s (k.E j) 19 := fun j => ⟨e j ▸ integralBound s _⟩
  have : CsImpl ℚ s (k.s ℚ x) 30 := ⟨integralBound s _ (b := diagonal fun j => 2 * ofRealIdentity_3 ℚ (k.χ j) ⬝ᵥ BinaryPolynomialImpl D ℚ *ᵥ x)⟩
  have : CsImpl ℚ s (k.v ℚ x) 30 := ⟨integralBound s _ (b := of fun i j => (k.E j *ᵥ x) i)⟩
  have : CsImpl ℚ s (k.a ℚ x) 30 := ⟨integralBound s _ (b := ∑ j, k.E j * ad D.L ℚ x * k.F j - mapDomainEqDegree D ℚ x • 1)⟩
  have : CsImpl ℚ s (-mapDomainEqDegree D ℚ x) 30 := ⟨integralBound s _⟩
  have : mulIdentity s g 30 := ⟨subgroupEquivEval s _ _⟩
  exact ⟨inferInstance, subalgebraMatrixOfReal (i := 30)⟩
end MixedShimuraBounds.E
