import Mathlib
import P.SpecialClosureComplexity.AuxiliaryModularForms.ValuationConditionLieCondition
import P.PureShimuraVarieties.AdicGaloisImages.NoncommRingTwoSmul
import P.SpecialClosureComplexity.HilbertFunctionBounds.SubgroupZModEqSingle

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix

section chooseBasisIndex_7
variable {n : ℕ}

def basisFree_2 : Module.Basis (Module.Free.ChooseBasisIndex ℚ ℝ) ℚ ℝ := Module.Free.chooseBasis ℚ ℝ

def basisFreeRepr (k : Module.Free.ChooseBasisIndex ℚ ℝ) (z : MatrixMvPolynomialCondition n ℝ) : MatrixMvPolynomialCondition n ℚ := fun i => basisFree_2.repr (z i) k

theorem valueEqZero_1041 (k : Module.Free.ChooseBasisIndex ℚ ℝ) : basisFreeRepr k (0 : MatrixMvPolynomialCondition n ℝ) = 0 := by
  funext i; simp [basisFreeRepr]

theorem chooseBasisIndexEq (k : Module.Free.ChooseBasisIndex ℚ ℝ) (z : MatrixMvPolynomialCondition n ℝ) : basisFreeRepr k (-z) = -basisFreeRepr k z := by
  funext i; simp [basisFreeRepr]

theorem castInProof_47 (k : Module.Free.ChooseBasisIndex ℚ ℝ) (M : FlipCondition n ℚ) (z : MatrixMvPolynomialCondition n ℝ) :
    basisFreeRepr k (M.map (Rat.cast : ℚ → ℝ) *ᵥ z) = M *ᵥ basisFreeRepr k z := by
  funext i
  simp only [basisFreeRepr, Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Rat.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]

theorem uMembership_22 {U : CoeffConstantZeroCondition n} {z : MatrixMvPolynomialCondition n ℝ} (hz : z ∈ submoduleInProof_2 U) (k : Module.Free.ChooseBasisIndex ℚ ℝ) :
    basisFreeRepr k z ∈ U := by
  obtain ⟨m, f, g, rfl⟩ := Submodule.mem_span_set'.1 hz
  choose u hu hcu using fun l => (g l).2
  have e : basisFreeRepr k (∑ l, f l • (g l : MatrixMvPolynomialCondition n ℝ)) = ∑ l, (basisFree_2.repr (f l) k) • u l := by
    funext i
    simp only [basisFreeRepr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← hcu l]
    simp only [isAdicCompleteIdeal]
    rw [show f l * ((u l i : ℚ) : ℝ) = (u l i) • f l by rw [Rat.smul_def, mul_comm], map_smul,
      Finsupp.smul_apply, smul_eq_mul, mul_comm]
  rw [e]
  exact U.sum_mem fun l _ => U.smul_mem _ (hu l)

theorem zMemSubmodule_5 {U : CoeffConstantZeroCondition n} {z : MatrixMvPolynomialCondition n ℝ} (h : ∀ k, basisFreeRepr k z ∈ U) : z ∈ submoduleInProof_2 U := by
  classical
  let F := Finset.univ.biUnion fun i => (basisFree_2.repr (z i)).support
  have hz : z = ∑ k ∈ F, basisFree_2 k • isAdicCompleteIdeal (basisFreeRepr k z) := by
    funext i
    have e := basisFree_2.linearCombination_repr (z i)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset (basisFree_2.repr (z i)) (s := F)
      (fun k hk => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hk⟩) _ (fun k _ => zero_smul ℚ (basisFree_2 k))] at e
    rw [Finset.sum_apply]
    conv_lhs => rw [← e]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.smul_apply, isAdicCompleteIdeal, basisFreeRepr, smul_eq_mul, Rat.smul_def]
    ring
  rw [hz]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h k, rfl⟩)

theorem castInProof_94 (L : LieLattice n) (a : MatrixMvPolynomialCondition n ℚ) : ad L ℝ (isAdicCompleteIdeal a) = (ad L ℚ a).map (Rat.cast : ℚ → ℝ) := by
  ext i j; simp [ad, isAdicCompleteIdeal, Matrix.sum_apply]

theorem castEq_2 (L : LieLattice n) (y : MatrixMvPolynomialCondition n ℝ) (a : MatrixMvPolynomialCondition n ℚ) (k : Module.Free.ChooseBasisIndex ℚ ℝ) :
    basisFreeRepr k (ad L ℝ y *ᵥ isAdicCompleteIdeal a) = ad L ℚ (basisFreeRepr k y) *ᵥ a := by
  rw [PureShimura.L.mulVecDotProductEq y (isAdicCompleteIdeal a), castInProof_94, chooseBasisIndexEq, castInProof_47, ← PureShimura.L.mulVecDotProductEq (basisFreeRepr k y) a]

theorem valueNeZero_665 {e : MatrixMvPolynomialCondition n ℚ} (h : e ≠ 0) : isAdicCompleteIdeal e ≠ 0 := fun h0 => h (funext fun i => by
  have := congrFun h0 i; simpa [isAdicCompleteIdeal] using this)

theorem dotProductMatrixEq_2 (L : LieLattice n) (e v : MatrixMvPolynomialCondition n ℚ) :
    isAdicCompleteIdeal e ⬝ᵥ isKillingDistinct L ℝ *ᵥ isAdicCompleteIdeal v = ((e ⬝ᵥ isKillingDistinct L ℚ *ᵥ v : ℚ) : ℝ) := by
  simp [isAdicCompleteIdeal, dotProduct, Matrix.mulVec, isKillingDistinct]

theorem existsDenNum (v : MatrixMvPolynomialCondition n ℚ) : ∃ (d : ℕ) (a : MatrixMvPolynomialCondition n ℤ), 0 < d ∧ zeroLocusGt a = (d : ℚ) • v := by
  classical
  refine ⟨∏ i, (v i).den, fun i => (((∏ j, (v j).den) / (v i).den : ℕ) : ℤ) * (v i).num, ?_, ?_⟩
  · exact Finset.prod_pos fun i _ => (v i).den_pos
  · funext i
    have hd : (v i).den ∣ ∏ j, (v j).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have h0 : ((v i).den : ℚ) ≠ 0 := by exact_mod_cast (v i).den_ne_zero
    show (((((∏ j, (v j).den) / (v i).den : ℕ) : ℤ) * (v i).num : ℤ) : ℚ) = ((∏ j, (v j).den : ℕ) : ℚ) * v i
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hd h0, ← Rat.mul_den_eq_num]
    field_simp

theorem existsSubgroupZMod_3 (V : CoeffConstantZeroCondition n) : ∃ B : ℕ, AdelicGaloisAction.SubmoduleSpanCondition V B := by
  classical
  let bV := Module.finBasis ℚ V
  choose d a hd ha using fun j => existsDenNum ((bV j : V) : MatrixMvPolynomialCondition n ℚ)
  let B : ℕ := (Finset.univ : Finset (Fin (Module.finrank ℚ V) × Fin n)).sup fun p => (a p.1 p.2).natAbs
  have hB : ∀ j i, |a j i| ≤ (B : ℤ) := fun j i => by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Finset.le_sup (f := fun p : Fin (Module.finrank ℚ V) × Fin n => (a p.1 p.2).natAbs)
      (Finset.mem_univ (j, i))
  refine ⟨B, fun w hw => ?_⟩
  have hmem : ∀ j, ((bV j : V) : MatrixMvPolynomialCondition n ℚ) ∈
      Submodule.span ℚ {x ∈ V | ∃ a', x = zeroLocusGt a' ∧ ∀ i, |a' i| ≤ (B : ℤ)} := by
    intro j
    have hcz : zeroLocusGt (a j) ∈ V := by rw [ha j]; exact V.smul_mem _ (bV j).2
    have hinImpl : zeroLocusGt (a j) ∈ Submodule.span ℚ {x ∈ V | ∃ a', x = zeroLocusGt a' ∧ ∀ i, |a' i| ≤ (B : ℤ)} :=
      Submodule.subset_span ⟨hcz, a j, rfl, hB j⟩
    have e : ((bV j : V) : MatrixMvPolynomialCondition n ℚ) = ((d j : ℚ))⁻¹ • zeroLocusGt (a j) := by
      rw [ha j, smul_smul, inv_mul_cancel₀ (by exact_mod_cast (hd j).ne'), one_smul]
    rw [e]; exact Submodule.smul_mem _ _ hinImpl
  have hw' := congrArg Subtype.val (bV.sum_repr ⟨w, hw⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at hw'
  rw [← hw']
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hmem j)
end chooseBasisIndex_7

section chooseBasisIndex_5
variable (D : Dt)

def comapMulVecLin (U : CoeffConstantZeroCondition D.n) : CoeffConstantZeroCondition D.n := ⨅ b ∈ U, U.comap (-(ad D.L ℚ b)).mulVecLin

theorem iffSubmoduleMemIInf_6 {U : CoeffConstantZeroCondition D.n} {a : MatrixMvPolynomialCondition D.n ℚ} : a ∈ comapMulVecLin D U ↔ ∀ b ∈ U, ad D.L ℚ a *ᵥ b ∈ U := by
  simp only [comapMulVecLin, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply, Matrix.neg_mulVec]
  exact forall₂_congr fun b _ => by rw [← PureShimura.L.mulVecDotProductEq a b]

theorem subInProof_177 {U : CoeffConstantZeroCondition D.n} (hU : D.Sub U) : D.Sub (comapMulVecLin D U) := by
  intro a ha a' ha'
  rw [iffSubmoduleMemIInf_6] at ha ha' ⊢
  intro b hb
  rw [PureShimura.L.mulIdentity_3, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact U.sub_mem (ha _ (ha' b hb)) (ha' _ (ha b hb))

theorem uBound_4 {U : CoeffConstantZeroCondition D.n} (hU : D.Sub U) : U ≤ comapMulVecLin D U := fun a ha =>
  (iffSubmoduleMemIInf_6 D).2 fun b hb => hU a ha b hb

theorem cenIff_6 {U : CoeffConstantZeroCondition D.n} {c : MatrixMvPolynomialCondition D.n ℚ} : c ∈ D.cenImpl U ↔ ∀ x ∈ U, ad D.L ℚ x *ᵥ c = 0 := by
  simp [Dt.cenImpl, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply]

theorem cenBound_3 (U : CoeffConstantZeroCondition D.n) : D.cenImpl U ≤ comapMulVecLin D U := fun c hc => (iffSubmoduleMemIInf_6 D).2 fun b hb => by
  rw [PureShimura.L.mulVecDotProductEq c b, (cenIff_6 D).1 hc b hb, neg_zero]; exact U.zero_mem

def linearMapKer_7 (t : MatrixMvPolynomialCondition D.n ℚ) : CoeffConstantZeroCondition D.n := LinearMap.ker (ad D.L ℚ t).mulVecLin

theorem iffMatrixMulVecLinApply {t w : MatrixMvPolynomialCondition D.n ℚ} : w ∈ linearMapKer_7 D t ↔ ad D.L ℚ t *ᵥ w = 0 := by
  simp [linearMapKer_7, Matrix.mulVecLin_apply]

def linearMapKer_9 (A : CoeffConstantZeroCondition D.n) : CoeffConstantZeroCondition D.n := A ⊓ ⨅ c ∈ A, LinearMap.ker (ad D.L ℚ c).mulVecLin

theorem iffSubmoduleMemInf {A : CoeffConstantZeroCondition D.n} {a : MatrixMvPolynomialCondition D.n ℚ} : a ∈ linearMapKer_9 D A ↔ a ∈ A ∧ ∀ c ∈ A, ad D.L ℚ c *ᵥ a = 0 := by
  simp [linearMapKer_9, Submodule.mem_inf, Submodule.mem_iInf, Matrix.mulVecLin_apply]
end chooseBasisIndex_5

section chooseBasisIndex_6
variable {D : Dt} (V : CoeffConstantZeroCondition D.n)

def finrankBasis_2 : ℕ := Module.finrank ℚ (MatrixMvPolynomialCondition D.n ℚ ⧸ V)
def basisFinrankBasis : Module.Basis (Fin (finrankBasis_2 V)) ℚ (MatrixMvPolynomialCondition D.n ℚ ⧸ V) := Module.finBasis ℚ _
def submoduleQuotient_4 (j : Fin (finrankBasis_2 V)) : MatrixMvPolynomialCondition D.n ℚ := Classical.choose (Submodule.Quotient.mk_surjective V (basisFinrankBasis V j))
theorem submoduleIdentity_213 (j : Fin (finrankBasis_2 V)) : Submodule.Quotient.mk (submoduleQuotient_4 V j) = basisFinrankBasis V j :=
  Classical.choose_spec (Submodule.Quotient.mk_surjective V (basisFinrankBasis V j))
def finrankBasis_3 : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] (Fin (finrankBasis_2 V) → ℚ) := (basisFinrankBasis V).equivFun.toLinearMap ∘ₗ V.mkQ
def finrankBasis : (Fin (finrankBasis_2 V) → ℚ) →ₗ[ℚ] MatrixMvPolynomialCondition D.n ℚ :=
  ∑ j, (LinearMap.proj j : (Fin (finrankBasis_2 V) → ℚ) →ₗ[ℚ] ℚ).smulRight (submoduleQuotient_4 V j)

theorem finrankBasisIff {w : MatrixMvPolynomialCondition D.n ℚ} : finrankBasis_3 V w = 0 ↔ w ∈ V := by
  simp only [finrankBasis_3, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

theorem finrankBasisEqC (c : Fin (finrankBasis_2 V) → ℚ) : finrankBasis_3 V (finrankBasis V c) = c := by
  have : V.mkQ (finrankBasis V c) = (basisFinrankBasis V).equivFun.symm c := by
    simp only [finrankBasis, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      map_sum, map_smul, Submodule.mkQ_apply, submoduleIdentity_213, Module.Basis.equivFun_symm_apply]
  simp only [finrankBasis_3, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, this,
    LinearEquiv.apply_symm_apply]

def matrixFinrankBasis (a : MatrixMvPolynomialCondition D.n ℚ) : Matrix (Fin (finrankBasis_2 V)) (Fin (finrankBasis_2 V)) ℚ :=
  LinearMap.toMatrix' (finrankBasis_3 V) * ad D.L ℚ a * LinearMap.toMatrix' (finrankBasis V)

theorem finrankBasisIdentity (a : MatrixMvPolynomialCondition D.n ℚ) (c : Fin (finrankBasis_2 V) → ℚ) :
    matrixFinrankBasis V a *ᵥ c = finrankBasis_3 V (ad D.L ℚ a *ᵥ finrankBasis V c) := by
  simp only [matrixFinrankBasis, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]

theorem wMemV (hS : D.Sub V) {t : MatrixMvPolynomialCondition D.n ℚ} (ht : t ∈ V) (h : (matrixFinrankBasis V t).det ≠ 0) {w : MatrixMvPolynomialCondition D.n ℚ}
    (hw : ad D.L ℚ t *ᵥ w = 0) : w ∈ V := by
  have hvImpl : w - finrankBasis V (finrankBasis_3 V w) ∈ V := (finrankBasisIff V).1 (by rw [map_sub, finrankBasisEqC, sub_self])
  have h1 : matrixFinrankBasis V t *ᵥ finrankBasis_3 V w = 0 := by
    rw [finrankBasisIdentity, finrankBasisIff]
    have e : ad D.L ℚ t *ᵥ finrankBasis V (finrankBasis_3 V w) = -(ad D.L ℚ t *ᵥ (w - finrankBasis V (finrankBasis_3 V w))) := by
      rw [Matrix.mulVec_sub, hw, zero_sub, neg_neg]
    rw [e]; exact V.neg_mem (hS t ht _ hvImpl)
  exact (finrankBasisIff V).1 (Matrix.eq_zero_of_mulVec_eq_zero h h1)

theorem detNeZero_51 {a : MatrixMvPolynomialCondition D.n ℚ} (hc : ∀ w, ad D.L ℚ a *ᵥ w ∈ V → w ∈ V) : (matrixFinrankBasis V a).det ≠ 0 := by
  intro h0
  obtain ⟨c, hc0, hCNotMemAdjoin⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  rw [finrankBasisIdentity, finrankBasisIff] at hCNotMemAdjoin
  have := (finrankBasisIff V).2 (hc _ hCNotMemAdjoin)
  rw [finrankBasisEqC] at this
  exact hc0 this

def matrixFinrankBasis_2 : Matrix (Fin (finrankBasis_2 V)) (Fin (finrankBasis_2 V)) (MvPolynomial (Fin D.n) ℚ) :=
  Matrix.map (LinearMap.toMatrix' (finrankBasis_3 V)) (MvPolynomial.C : ℚ →+* MvPolynomial (Fin D.n) ℚ) *
    ad D.L (MvPolynomial (Fin D.n) ℚ) (MvPolynomial.X : Fin D.n → MvPolynomial (Fin D.n) ℚ) *
    Matrix.map (LinearMap.toMatrix' (finrankBasis V)) (MvPolynomial.C : ℚ →+* MvPolynomial (Fin D.n) ℚ)

def mvPolynomialInProof_697 : MvPolynomial (Fin D.n) ℚ := (matrixFinrankBasis_2 V).det

theorem mvPolynomialEqDet_3 (a : MatrixMvPolynomialCondition D.n ℚ) : MvPolynomial.eval a (mvPolynomialInProof_697 V) = (matrixFinrankBasis V a).det := by
  have e1 : Matrix.map (Matrix.map (LinearMap.toMatrix' (finrankBasis_3 V)) (MvPolynomial.C : ℚ →+* MvPolynomial (Fin D.n) ℚ))
      (MvPolynomial.eval a) = LinearMap.toMatrix' (finrankBasis_3 V) := by ext i j; simp
  have e3Impl : Matrix.map (Matrix.map (LinearMap.toMatrix' (finrankBasis V)) (MvPolynomial.C : ℚ →+* MvPolynomial (Fin D.n) ℚ))
      (MvPolynomial.eval a) = LinearMap.toMatrix' (finrankBasis V) := by ext i j; simp
  have e2 : Matrix.map (ad D.L (MvPolynomial (Fin D.n) ℚ) (MvPolynomial.X : Fin D.n → MvPolynomial (Fin D.n) ℚ))
      (MvPolynomial.eval a) = ad D.L ℚ a := by
    ext i j; simp [ad, Matrix.sum_apply]
  rw [mvPolynomialInProof_697, RingHom.map_det, RingHom.mapMatrix_apply, matrixFinrankBasis_2, Matrix.map_mul, Matrix.map_mul, e1, e2, e3Impl]
  rfl
end chooseBasisIndex_6

section chooseBasisIndex_4
variable {D : Dt}

theorem eEqZero_8 {V : CoeffConstantZeroCondition D.n} {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ pts D.L)
    (hOneIdentity_21 : ∀ z ∈ submoduleInProof_2 V, ad D.L ℝ y *ᵥ z ∈ submoduleInProof_2 V) (e : MatrixMvPolynomialCondition D.n ℚ) (he : e ∈ V)
    (h : ∀ v ∈ V, e ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ v = 0) : e = 0 := by
  by_contra h0
  let φ : MatrixMvPolynomialCondition D.n ℝ →ₗ[ℝ] ℝ := Matrix.toBilin' (isKillingDistinct D.L ℝ) (isAdicCompleteIdeal e)
  have hφ : ∀ z, φ z = isAdicCompleteIdeal e ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ z := fun z => Matrix.toBilin'_apply' _ _ _
  have hkerImpl : submoduleInProof_2 V ≤ LinearMap.ker φ := Submodule.span_le.2 (by
    rintro _ ⟨v, hvImpl, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, hφ, dotProductMatrixEq_2, h v hvImpl, Rat.cast_zero])
  have hz : isAdicCompleteIdeal e ∈ submoduleInProof_2 V := Submodule.subset_span ⟨e, he, rfl⟩
  have h2 := hOneIdentity_21 _ (hOneIdentity_21 _ hz)
  have hθ : (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ isAdicCompleteIdeal e ∈ submoduleInProof_2 V := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec]
    exact (submoduleInProof_2 V).add_mem hz ((submoduleInProof_2 V).smul_mem _ h2)
  have hpos := hy.2.dotProduct_mulVec_pos (valueNeZero_665 h0)
  have h3 : φ ((1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ isAdicCompleteIdeal e) = 0 := hkerImpl hθ
  rw [hφ] at h3
  have hs : star (isAdicCompleteIdeal e) = isAdicCompleteIdeal e := star_trivial _
  rw [hs, Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec, h3, neg_zero] at hpos
  exact lt_irrefl _ hpos

theorem wMemV_2 {V : CoeffConstantZeroCondition D.n} (hS : D.Sub V) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ pts D.L)
    (hOneIdentity_21 : ∀ z ∈ submoduleInProof_2 V, ad D.L ℝ y *ᵥ z ∈ submoduleInProof_2 V) {a : MatrixMvPolynomialCondition D.n ℚ} (ha : a ∈ V)
    (hz : ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ V) (w : MatrixMvPolynomialCondition D.n ℚ) (hw : ad D.L ℚ a *ᵥ w ∈ V) : w ∈ V := by
  let B : LinearMap.BilinForm ℚ (MatrixMvPolynomialCondition D.n ℚ) := Matrix.toBilin' (isKillingDistinct D.L ℚ)
  have hB : ∀ u v, B u v = u ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ v := fun u v => Matrix.toBilin'_apply' _ u v
  have refl : B.IsRefl := fun u v h => by rw [hB] at h ⊢; rwa [PureShimura.L.traceIdentityTraceMulCommEq]
  have hRestrictEqBy : (B.restrict V).Nondegenerate := by
    refine ⟨fun x hx => Subtype.ext (eEqZero_8 hy hOneIdentity_21 x x.2 fun v hvImpl => ?_),
      fun x hx => Subtype.ext (eEqZero_8 hy hOneIdentity_21 x x.2 fun v hvImpl => ?_)⟩
    · have := hx ⟨v, hvImpl⟩
      simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, hB] at this
      exact this
    · have := hx ⟨v, hvImpl⟩
      simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, hB] at this
      rw [PureShimura.L.traceIdentityTraceMulCommEq]; exact this
  have hc := LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate refl hRestrictEqBy
  have hw' : w ∈ V ⊔ B.orthogonal V := hc.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨v, hvImpl, u, hu, rfl⟩ := Submodule.mem_sup.1 hw'
  have hu' : ∀ e ∈ V, e ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ u = 0 := fun e he => by
    rw [← hB]; exact (LinearMap.BilinForm.mem_orthogonal_iff).1 hu e he
  have h1 : ad D.L ℚ a *ᵥ u ∈ V := by
    have e : ad D.L ℚ a *ᵥ u = ad D.L ℚ a *ᵥ (v + u) - ad D.L ℚ a *ᵥ v := by
      rw [Matrix.mulVec_add, add_sub_cancel_left]
    rw [e]; exact V.sub_mem hw (hS a ha v hvImpl)
  have h2 : ad D.L ℚ a *ᵥ u ∈ B.orthogonal V := (LinearMap.BilinForm.mem_orthogonal_iff).2 fun e he => by
    rw [hB]
    have := PureShimura.L.vecMulTransposeDotProductMulVecEq (L := D.L) a e u
    rw [hu' _ (hS a ha e he)] at this
    linarith
  have h3 : ad D.L ℚ a *ᵥ u = 0 := by
    have := hc.inf_eq_bot ▸ Submodule.mem_inf.2 ⟨h1, h2⟩
    exact (Submodule.mem_bot ℚ).1 this
  have h4 : u = 0 := by
    have := hc.inf_eq_bot ▸ Submodule.mem_inf.2 ⟨hz u h3, hu⟩
    exact (Submodule.mem_bot ℚ).1 this
  rw [h4, add_zero]; exact hvImpl
end chooseBasisIndex_4

theorem hadmissibleSub : ValuationConditionLieCondition := by
  intro D U y hN naturalInProof_41
  obtain ⟨distInProof_15, hUS, hUy⟩ := hN
  obtain ⟨a₀, hChooseBasisIndex_6, ha₀⟩ := naturalInProof_41
  have hadmissible : D.Sub (comapMulVecLin D U) := subInProof_177 D hUS
  have hUV : U ≤ comapMulVecLin D U := uBound_4 D hUS
  have hSymIdentity : ∀ k, basisFreeRepr k y ∈ comapMulVecLin D U := fun k => (iffSubmoduleMemIInf_6 D).2 fun b hb => by
    rw [← castEq_2]; exact uMembership_22 (hUy b hb) k
  have hyV : y ∈ submoduleInProof_2 (comapMulVecLin D U) := zMemSubmodule_5 hSymIdentity
  have hSubmoduleIdentity_82 : ∀ a ∈ comapMulVecLin D U, ad D.L ℝ y *ᵥ isAdicCompleteIdeal a ∈ submoduleInProof_2 (comapMulVecLin D U) := fun a ha => zMemSubmodule_5 fun k => by
    rw [castEq_2]; exact hadmissible _ (hSymIdentity k) _ ha
  have hOneIdentity_21 : ∀ z ∈ submoduleInProof_2 (comapMulVecLin D U), ad D.L ℝ y *ᵥ z ∈ submoduleInProof_2 (comapMulVecLin D U) := fun z hz => by
    have : submoduleInProof_2 (comapMulVecLin D U) ≤ (submoduleInProof_2 (comapMulVecLin D U)).comap (ad D.L ℝ y).mulVecLin := Submodule.span_le.2 (by
      rintro _ ⟨v, hvImpl, rfl⟩; exact hSubmoduleIdentity_82 v hvImpl)
    exact this hz
  have hNV : D.SubSubmoduleCondition (comapMulVecLin D U) y := ⟨distInProof_15, hadmissible, hSubmoduleIdentity_82⟩
  have hPtsEqConnectedComponentInSubset_2 : y ∈ pts D.L := connectedComponentIn_subset _ _ distInProof_15
  have hChooseBasisIndex : a₀ ∈ comapMulVecLin D U := hUV hChooseBasisIndex_6
  have hz₀ : ∀ b, ad D.L ℚ a₀ *ᵥ b = 0 → b ∈ comapMulVecLin D U := fun b hb =>
    sup_le hUV (cenBound_3 D U) (ha₀ b hb)
  have hdetImpl : (matrixFinrankBasis (comapMulVecLin D U) a₀).det ≠ 0 := detNeZero_51 _ (wMemV_2 hadmissible hPtsEqConnectedComponentInSubset_2 hOneIdentity_21 hChooseBasisIndex hz₀)
  obtain ⟨B, hB⟩ := existsSubgroupZMod_3 (comapMulVecLin D U)
  obtain ⟨c, hc⟩ := PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition.subgroupZModEqSingle D
  obtain ⟨t, x, hMvPolynomialTotalDegree, hWittVector, hEvalGtElim, -⟩ := hc (comapMulVecLin D U) y B (mvPolynomialInProof_697 (comapMulVecLin D U)).totalDegree
    (mvPolynomialInProof_697 (comapMulVecLin D U)) hNV hB le_rfl ⟨a₀, hChooseBasisIndex, by rw [mvPolynomialEqDet_3]; exact hdetImpl⟩
  rw [mvPolynomialEqDet_3] at hEvalGtElim
  obtain ⟨htV, hWittVector⟩ := hWittVector
  have hChooseBasisIndex_3 : linearMapKer_7 D (zeroLocusGt t) ≤ comapMulVecLin D U := fun w hw =>
    wMemV _ hadmissible htV hEvalGtElim ((iffMatrixMulVecLinApply D).1 hw)
  have hChooseBasisIndex_2 : zeroLocusGt t ∈ linearMapKer_9 D (linearMapKer_7 D (zeroLocusGt t)) := (iffSubmoduleMemInf D).2 ⟨(iffMatrixMulVecLinApply D).2 (PureShimura.L.valueEqZero_5 _),
    fun c hc => by rw [PureShimura.L.mulVecDotProductEq c (zeroLocusGt t), (iffMatrixMulVecLinApply D).1 hc, neg_zero]⟩
  have hxZImpl : x ∈ submoduleInProof_2 (linearMapKer_9 D (linearMapKer_7 D (zeroLocusGt t))) := zMemSubmodule_5 fun k => (iffSubmoduleMemInf D).2
    ⟨(iffMatrixMulVecLinApply D).2 (by
      rw [PureShimura.L.mulVecDotProductEq (zeroLocusGt t) (basisFreeRepr k x), ← castEq_2, hWittVector _ htV (PureShimura.L.valueEqZero_5 _), valueEqZero_1041, neg_zero]),
    fun c hc => by
      rw [PureShimura.L.mulVecDotProductEq c (basisFreeRepr k x), ← castEq_2, hWittVector c (hChooseBasisIndex_3 hc) (by
        rw [PureShimura.L.mulVecDotProductEq c (zeroLocusGt t), (iffMatrixMulVecLinApply D).1 hc, neg_zero]), valueEqZero_1041, neg_zero]⟩
  obtain ⟨T, ⟨hZT, hSetHasMaximalIffNoetherian, hQInProof_3⟩, hmax⟩ := (set_has_maximal_iff_noetherian (R := ℚ) (M := MatrixMvPolynomialCondition D.n ℚ)).2
    inferInstance {A : CoeffConstantZeroCondition D.n | linearMapKer_9 D (linearMapKer_7 D (zeroLocusGt t)) ≤ A ∧ A ≤ linearMapKer_7 D (zeroLocusGt t) ∧
      ∀ a ∈ A, ∀ b ∈ A, ad D.L ℚ a *ᵥ b = 0}
    ⟨linearMapKer_9 D (linearMapKer_7 D (zeroLocusGt t)), le_rfl, inf_le_left, fun a ha b hb => by
      rw [PureShimura.L.mulVecDotProductEq a b, ((iffSubmoduleMemInf D).1 ha).2 b ((iffSubmoduleMemInf D).1 hb).1, neg_zero]⟩
  have hcen : D.cenImpl T = T := by
    apply le_antisymm
    · intro c hc
      rw [cenIff_6] at hc
      have hChooseBasisIndex_4 : c ∈ linearMapKer_7 D (zeroLocusGt t) := (iffMatrixMulVecLinApply D).2 (hc _ (hZT hChooseBasisIndex_2))
      by_contra hcTImpl
      refine hmax (T ⊔ Submodule.span ℚ {c}) ⟨le_sup_of_le_left hZT,
        sup_le hSetHasMaximalIffNoetherian ((Submodule.span_singleton_le_iff_mem _ _).2 hChooseBasisIndex_4), ?_⟩
        (lt_of_le_of_ne le_sup_left fun h => hcTImpl (by
          rw [h]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self c)))
      intro a ha b hb
      obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 ha
      obtain ⟨p', hp', q', hq', rfl⟩ := Submodule.mem_sup.1 hb
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hq
      obtain ⟨r', rfl⟩ := Submodule.mem_span_singleton.1 hq'
      simp only [PureShimura.L.addIdentity_2, PureShimura.L.matrixMapSmulEq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
        Matrix.mulVec_smul, hQInProof_3 p hp p' hp', hc p hp, PureShimura.L.valueEqZero_5, PureShimura.L.mulVecDotProductEq c p', hc p' hp', neg_zero,
        smul_zero, add_zero]
    · intro a ha; rw [cenIff_6]; exact fun x hx => hQInProof_3 x hx a ha
  refine ⟨comapMulVecLin D U, x, T, ⟨distInProof_15, hadmissible, hyV⟩, fun a ha b hb => (iffSubmoduleMemIInf_6 D).1 ha b hb, hMvPolynomialTotalDegree,
    ⟨hMvPolynomialTotalDegree.1, fun a ha b hb => by rw [hQInProof_3 a ha b hb]; exact T.zero_mem,
      Submodule.span_mono (Set.image_mono (f := isAdicCompleteIdeal) (SetLike.coe_subset_coe.2 hZT)) hxZImpl⟩, hcen, hSetHasMaximalIffNoetherian.trans hChooseBasisIndex_3⟩

end PureShimura.E7
