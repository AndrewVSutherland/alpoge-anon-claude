import P.PureShimuraBounds.AlgebraicPointConditions.HImageDisjointAckConditionCondition
import P.PureShimuraBounds.AlgebraicPointConditions.CutOutInWeightContainsSpecial
import P.PureShimuraVarieties.HermitianSymmetricDomains.ConnectedComponentInSubsetReplace
import P.PureShimuraVarieties.HermitianSymmetricDomains.OfRealAmToLinearMap
import P.PureShimuraVarieties.GaloisActionOnPoints.OfRealHomMulVecInjective

set_option autoImplicit false
noncomputable section
namespace PureShimura.ProjectiveEmbedding.MapBindKerTheory
open Matrix PureShimura.L
open scoped ComplexOrder
open PureShimura.AdelicGaloisAction.FiniteDimensionalMatrixCondition hiding CutOutInWeightImpl
open ThetaFunctions (isAlgebraicIff)
open GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory (traceDivisibility)

section
variable {n X : ℕ} {U : CoeffConstantZeroCondition n} {μ : ℂ}
def subringInProof_10 (B : FlipCondition n ℂ) (μ : ℂ) : Prop := ∃ v ≠ 0, B *ᵥ v = μ • v
theorem iffMinpolyRootSet {B : FlipCondition n ℂ} : subringInProof_10 B μ ↔ B.charpoly.eval μ = 0 := by
  rw [eval_charpoly, ← exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [sub_mulVec, sub_eq_zero, eq_comm, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec]
theorem aevalIdentity_104 {B : FlipCondition n ℤ} : subringInProof_10 (B.map (algebraMap ℤ ℂ)) μ ↔ Polynomial.aeval μ B.charpoly = 0 := by
  rw [iffMinpolyRootSet, charpoly_map, Polynomial.eval_map_algebraMap]
theorem evalLeUniv_2 {B : FlipCondition n ℤ} (b : ∀ i j, |B i j| ≤ X) (h : subringInProof_10 (B.map (algebraMap ℤ ℂ)) μ) : ‖μ‖ ≤ (n * X : ℕ) := by
  obtain ⟨v, v0, e⟩ := h
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 v0)
  rw [← norm_smul, ← e]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (X * ‖v‖) fun j _ =>
    (norm_mul_le _ _).trans (mul_le_mul ?_ (norm_le_pi_norm v j) (norm_nonneg _) X.cast_nonneg)).trans_eq (by simp [mul_assoc]))
  exact (Complex.norm_intCast _).trans_le (by exact_mod_cast b i j)
theorem evalEqCoeff {e B : FlipCondition n ℂ} (i : e * e = e) (c : e * B = B * e) : ∃ τ : Fin n → ℂ, (e * B).trace = ∑ k, τ k ∧ ∀ k, τ k = 0 ∨ subringInProof_10 B (τ k) := by
  classical
  let ε := (Fintype.equivFinOfCardEq ((Multiset.card_coe _).trans (IsAlgClosed.card_roots_eq_natDegree.trans
    ((charpoly_natDegree_eq_dim (e * B)).trans (Fintype.card_fin n))))).symm
  refine ⟨fun k => ε k, by rw [trace_eq_sum_roots_charpoly, Multiset.sum_eq_sum_coe]; exact (ε.sum_comp _).symm, fun k => or_iff_not_imp_left.2 fun z => ?_⟩
  obtain ⟨v, v0, h⟩ := iffMinpolyRootSet.2 (Polynomial.isRoot_of_mem_roots (Multiset.coe_mem (x := ε k)))
  have : e *ᵥ v = v := smul_right_injective _ z (by simp only [← mulVec_smul, ← h, mulVec_mulVec, ← mul_assoc, i])
  exact ⟨v, v0, by rw [← h, c, ← mulVec_mulVec, this]⟩
theorem valueEqZero_375 {Q B : FlipCondition n ℝ} (h : Q.PosDef) (s : Bᵀ * Q = -(Q * B)) (e : subringInProof_10 (B.map Complex.ofReal) μ) : μ.re = 0 := by
  obtain ⟨v, v0, e⟩ := e
  have k := congrArg (fun A => star v ⬝ᵥ Complex.ofRealHom.mapMatrix A *ᵥ v) s
  simp only [map_mul, map_neg, neg_mulVec, ← mulVec_mulVec, RingHom.mapMatrix_apply] at k
  rw [dotProduct_mulVec, show Bᵀ.map Complex.ofRealHom = (B.map Complex.ofReal)ᴴ from Matrix.ext fun _ _ => (Complex.conj_ofReal _).symm,
    ← star_mulVec, show B.map Complex.ofRealHom *ᵥ v = _ from e, e, star_smul, smul_dotProduct, mulVec_smul, dotProduct_neg, dotProduct_smul,
    ← neg_smul] at k
  have := congrArg Complex.re (smul_left_injective ℂ ((ofRealPosDef h).dotProduct_mulVec_pos v0).ne' k)
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at this
  linarith
open Polynomial IntermediateField in
theorem rel {ι : Type} [Fintype ι] {N Y : ℕ} (q : Fin n → ℤ[X]) (m : ∀ j, (q j).Monic ∧ (q j).natDegree ≤ N)
    (r : ∀ j (μ : ℂ), aeval μ (q j) = 0 → μ.re = 0 ∧ ‖μ‖ ≤ Y) (τ : Fin n × ι → ℂ) (z : ∀ p, aeval (τ p) (q p.1) = 0) : ∃ G : FlipCondition n ℤ,
      (∀ i j, |G i j| ≤ (N ^ (n * Fintype.card ι) * (Fintype.card ι * Y) ^ 2 : ℕ)) ∧ ∀ s : MatrixMvPolynomialCondition n ℚ, ∑ j, s j • ∑ k, τ (j, k) = 0 ↔ s ᵥ* isAlgebraicIff G = 0 := by
  classical
  have it : ∀ p, IsIntegral ℤ (τ p) := fun p => ⟨_, (m _).1, z p⟩
  have := finiteDimensional_adjoin (K := ℚ) (S := Set.range τ) (Set.forall_mem_range.2 fun p => (it p).tower_top)
  let t := fun p => (⟨τ p, subset_adjoin ℚ _ ⟨p, rfl⟩⟩ : adjoin ℚ (Set.range τ))
  have rtImpl : ∀ (σ : _ →ₐ[ℚ] ℂ) p, aeval (σ (t p)) (q p.1) = 0 := fun σ p => (aeval_algHom_apply (σ.restrictScalars ℤ) _ _).trans (by
    rw [show aeval (t p) (q p.1) = 0 from Subtype.ext ((aeval_algHom_apply ((val _).restrictScalars ℤ) _ _).symm.trans (z p)), map_zero])
  have ia : ∀ j, IsIntegral ℤ (∑ k, t (j, k)) := fun j => .sum _ fun k _ => (isIntegral_algebraMap_iff (B := ℂ)).1 (it _)
  choose G g using fun j l => IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ) ((ia j).mul (ia l)))
  have nb : ∀ (σ : _ →ₐ[ℚ] ℂ) j, ‖σ (∑ k, t (j, k))‖ ≤ Fintype.card ι * Y := fun σ j => by
    rw [map_sum]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => (r _ _ (rtImpl σ _)).2).trans_eq (nsmul_eq_mul ..))
  have cd : Fintype.card (adjoin ℚ (Set.range τ) →ₐ[ℚ] ℂ) ≤ N ^ (n * Fintype.card ι) :=
    (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun p : Fin n × ι => ((q p.1).aroots ℂ).toFinset) (fun σ p => σ (t p))
      (fun σ _ => Fintype.mem_piFinset.2 fun p => Multiset.mem_toFinset.2 (mem_aroots.2 ⟨(m _).1.ne_zero, rtImpl σ p⟩))
      fun σ _ σ' _ e => adjoin_algHom_ext ℚ (by rintro _ ⟨p, rfl⟩; exact congrFun e p)).trans ((Fintype.card_piFinset _).trans_le
        ((Finset.prod_le_pow_card _ _ N fun p _ => (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
          (natDegree_map_le.trans (m _).2))).trans_eq (by simp)))
  have v : ∀ (s : MatrixMvPolynomialCondition n ℚ) l, (s ᵥ* isAlgebraicIff (of G)) l = Algebra.trace ℚ _ ((∑ j, s j • ∑ k, t (j, k)) * ∑ k, t (l, k)) := fun s l => by
    rw [Finset.sum_mul, map_sum, vecMul, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_mul_assoc, map_smul, ← g]; rfl
  refine ⟨of G, fun j l => ?_, fun s => ?_⟩
  · have e := trace_eq_sum_embeddings ℂ (K := ℚ) (x := (∑ k, t (j, k)) * ∑ k, t (l, k))
    have := ((congrArg norm e).trans_le (norm_sum_le _ _)).trans ((Finset.sum_le_card_nsmul _ _ _ fun σ _ => by
      rw [map_mul, norm_mul]; exact mul_le_mul (nb σ j) (nb σ l) (norm_nonneg _) (by positivity)).trans (nsmul_le_nsmul_left (by positivity) cd))
    rw [← g, eq_intCast, map_intCast, Complex.norm_intCast, nsmul_eq_mul, ← pow_two] at this
    exact_mod_cast this
  obtain ⟨x, e⟩ : ∃ x, x = ∑ j, s j • ∑ k, t (j, k) := ⟨_, rfl⟩
  rw [show ∑ j, s j • ∑ k, τ (j, k) = val _ x by simp only [e, map_sum, Rat.smul_def, map_mul, map_ratCast]; rfl]
  refine ⟨fun h => funext fun l => by rw [v, ← e, show x = 0 from Subtype.ext h, zero_mul, map_zero]; rfl, fun h => ?_⟩
  have a : ∀ σ : _ →ₐ[ℚ] ℂ, (σ x).re = 0 := fun σ => by simp [e, Rat.smul_def, fun j k => (r _ _ (rtImpl σ (j, k))).1]
  have b := congrArg Complex.re (trace_eq_sum_embeddings ℂ (K := ℚ) (x := x * x))
  rw [congrArg (x * ·) e, Finset.mul_sum, map_sum, Finset.sum_eq_zero fun l _ => by
    rw [mul_smul_comm, map_smul, e, ← v, h]; exact smul_zero _, ← Finset.mul_sum, ← e] at b
  simp only [map_zero, Complex.zero_re, Complex.re_sum, map_mul, Complex.mul_re, a, mul_zero, zero_sub, Finset.sum_neg_distrib, zero_eq_neg] at b
  exact Complex.ext (a _) (mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).1 b _ (Finset.mem_univ _)))
theorem zModMatrix (s : MatrixMvPolynomialCondition n ℚ) (A : FlipCondition n ℤ) : s ᵥ* isAlgebraicIff A = ∑ j, s j • zeroLocusGt (A j) := funext fun _ => by rw [Finset.sum_apply]; rfl
theorem sumIdentity_249 (s : MatrixMvPolynomialCondition n ℚ) (A : FlipCondition n ℤ) : isAdicCompleteIdeal (s ᵥ* isAlgebraicIff A) = ∑ j, (s j : ℝ) • isAdicCompleteIdeal (zeroLocusGt (A j)) := funext fun _ => by simp [zModMatrix, isAdicCompleteIdeal]
theorem evalEqZero_3 (h : AdelicGaloisAction.SubmoduleSpanCondition U X) : ∃ A : FlipCondition n ℤ, (∀ i j, |A i j| ≤ X) ∧ (∀ i, zeroLocusGt (A i) ∈ U) ∧ ∀ x, x ∈ U ↔ ∃ s, s ᵥ* isAlgebraicIff A = x := by
  obtain ⟨b, s, e, i⟩ := exists_linearIndependent ℚ {x ∈ U | ∃ a, x = zeroLocusGt a ∧ ∀ i, |a i| ≤ X}
  have := i.finite
  have := Fintype.ofFinite b
  obtain ⟨ε⟩ := Function.Embedding.nonempty_of_card_le (β := Fin n) (i.fintype_card_le_finrank.trans_eq (by simp))
  choose A a1 a2 a3 using fun j : Fin n => show ∃ a : MatrixMvPolynomialCondition n ℤ, (∀ i, |a i| ≤ X) ∧ zeroLocusGt a ∈ U ∧ ∀ x, ε x = j → zeroLocusGt a = x by
    by_cases o : ∃ x, ε x = j
    · obtain ⟨x, rfl⟩ := o
      obtain ⟨m, a, r, k⟩ := s x.2
      exact ⟨a, k, r ▸ m, fun y c => ε.injective c ▸ r.symm⟩
    · exact ⟨0, by simp, (show 0 = zeroLocusGt 0 from funext fun _ => Int.cast_zero.symm) ▸ zero_mem U, fun x c => absurd ⟨x, c⟩ o⟩
  refine ⟨of A, a1, a2, fun x => ⟨fun m => ?_, fun ⟨s, r⟩ => r ▸ zModMatrix s _ ▸ sum_mem fun j _ => U.smul_mem _ (a2 j)⟩⟩
  simp only [zModMatrix]
  exact (Submodule.mem_span_range_iff_exists_fun ℚ).1 (Submodule.span_mono (fun y k => (Set.mem_range (f := fun j => zeroLocusGt (A j))).2 ⟨_, a3 _ ⟨y, k⟩ rfl⟩) (e.ge (h m)))
theorem intermediateFieldGt {c : ℕ} (h : CutOutInWeightContainsSpecial n c) : ∀ (T : CoeffConstantZeroCondition n) (A G : FlipCondition n ℤ) (X Y : ℕ), (∀ i j, |A i j| ≤ X) → (∀ i j, |G i j| ≤ Y) → (∀ x ∈ T, ∃ s, s ᵥ* isAlgebraicIff A = x) →
    (∀ s, s ᵥ* isAlgebraicIff A ∈ T ↔ s ᵥ* isAlgebraicIff G = 0) → AdelicGaloisAction.SubmoduleSpanCondition T (n * ((Y + 2) ^ c * X)) := fun T A G X Y a g t e x m => by
  obtain ⟨s, rfl⟩ := t x m
  refine Submodule.mem_comap (f := (isAlgebraicIff A).vecMulLinear).1 (adjoinEqTop (h (T.comap (isAlgebraicIff A).vecMulLinear) Y ⟨.range Gᵀ, Set.forall_mem_range.2 fun j i => g i j,
    fun s => (e s).trans ⟨fun k => Set.forall_mem_range.2 (congrFun k), fun k => funext fun j => k _ ⟨j, rfl⟩⟩⟩) (fun b p q => ?_) m)
  exact Submodule.subset_span ⟨p, b ᵥ* A, funext fun i => ((Int.castRingHom ℚ).map_vecMul A b i).symm, fun i => valuationLePow q fun j => a j i⟩
end

variable {D : Dt} {U M : CoeffConstantZeroCondition D.n} {y : MatrixMvPolynomialCondition D.n ℝ}
theorem continuousLinearMapProj (h : D.SubSubmoduleCondition M y) : ∃ e : FlipCondition D.n ℚ, (∀ z, matrixInProof_4 e *ᵥ z ∈ submoduleInProof_2 M ∧ ∀ x ∈ submoduleInProof_2 M, (z - matrixInProof_4 e *ᵥ z) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ x = 0) ∧ matrixInProof_4 e * matrixInProof_4 e = matrixInProof_4 e ∧
    (∀ x ∈ submoduleInProof_2 M, matrixInProof_4 e *ᵥ x = x) ∧ (matrixInProof_4 e)ᵀ * isKillingDistinct D.L ℝ = isKillingDistinct D.L ℝ * matrixInProof_4 e ∧
      ∀ x, (∀ z ∈ submoduleInProof_2 M, ad D.L ℝ x *ᵥ z ∈ submoduleInProof_2 M) → matrixInProof_4 e * ad D.L ℝ x = ad D.L ℝ x * matrixInProof_4 e := by
  choose b b1Impl b2Impl using fun i => subEqZero_6 M (fun w a k => funext fun j => Rat.cast_eq_zero.1
    (congrFun (wEqZero_2 h _ (submoduleMembership a) (valueEqZero_60 k)) j)) (Pi.single i 1)
  have k : ∀ z, matrixInProof_4 (of b)ᵀ *ᵥ z ∈ submoduleInProof_2 M ∧ ∀ x ∈ submoduleInProof_2 M, (z - matrixInProof_4 (of b)ᵀ *ᵥ z) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ x = 0 := fun z => by
    rw [show matrixInProof_4 (of b)ᵀ *ᵥ z = ∑ i, z i • isAdicCompleteIdeal (b i) from funext fun j => by simp [matrixInProof_4, isAdicCompleteIdeal, mulVec, dotProduct, mul_comm]]
    refine ⟨sum_mem fun i _ => (submoduleInProof_2 M).smul_mem _ (submoduleMembership (b1Impl i)), fun x a => ?_⟩
    rw [congrArg (· - _) (pi_eq_sum_univ' z), ← Finset.sum_sub_distrib, sum_dotProduct]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← smul_sub, smul_dotProduct, show Pi.single i 1 - isAdicCompleteIdeal (b i) = isAdicCompleteIdeal (Pi.single i 1 - b i) from funext fun j => by
      simp [isAdicCompleteIdeal, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)], valueEqZero_60 (b2Impl i) x a, smul_zero]
  refine ⟨_, k, ?_⟩
  generalize matrixInProof_4 (of b)ᵀ = w at k
  have f : ∀ x ∈ submoduleInProof_2 M, w *ᵥ x = x := fun x m => (sub_eq_zero.1 (wEqZero_2 h _ (sub_mem m (k x).1) (k x).2)).symm
  have s : ∀ u v, u ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ w *ᵥ v = (w *ᵥ u) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ w *ᵥ v := fun u v =>
    sub_eq_zero.1 ((sub_dotProduct ..).symm.trans ((k u).2 _ (k v).1))
  refine ⟨ext_iff_mulVec.2 fun z => (mulVec_mulVec ..).symm.trans (f _ (k z).1), f, mvPolynomialIdentity_4 fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, s u, traceIdentityTraceMulCommEq, s v, traceIdentityTraceMulCommEq], fun x c => ext_iff_mulVec.2 fun z => ?_⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine sub_eq_zero.1 (wEqZero_2 h _ (sub_mem (k _).1 (c _ (k z).1)) fun u m => ?_)
  rw [← sub_sub_sub_cancel_left _ _ (ad D.L ℝ x *ᵥ z), sub_dotProduct, (k _).2 u m, ← mulVec_sub, vecMulTransposeDotProductMulVecEq, (k z).2 _ (c u m), neg_zero, sub_zero]
theorem idealIdentity_3 (h : D.IntegralIdentityLogCondition U y) (l : D.minpolyIdentity U y ≤ D.sd y) : ∀ x ∈ U, ∀ z ∈ D.subDep y, ad D.L ℚ x *ᵥ z ∈ D.subDep y := by
  have m := subDep_2 h.1
  have le : D.subDep y ≤ U := sInf_le h.2
  have e : submoduleInProof_2 (D.subDep y) ⊓ D.pp y = submoduleInProof_2 U ⊓ D.pp y := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (submoduleIff_2.2 le)) (by
    rw [finrankEqMinpolyIdentity (submoduleSpanInduction h), finrankEqMinpolyIdentity (submoduleSpanInduction m)]; exact Nat.mul_le_mul_left 2 l)
  have : D.subDep y ≤ D.subDep y ⊓ AdelicGaloisAction.matrixInProof_96 D U (D.subDep y) := sInf_le ⟨fun a p b q => ⟨m.2.1 a p.1 b q.1, submoduleIffMul.2 fun x u => by
      rw [arithmeticEqMvPolynomial]; exact add_mem (m.2.1 _ (submoduleIffMul.1 p.2 x u) b q.1) (m.2.1 a p.1 _ (submoduleIffMul.1 q.2 x u))⟩,
    toRMemSubmodule.2 fun φ => ⟨toRMemSubmodule.1 m.2.2 φ, submoduleIffMul.2 fun x u => by
      rw [mulVecDotProductEq, ← matrixIdentityMapNegEq]; exact neg_mem (toRMemSubmodule.1 (e.ge ⟨(submoduleSpanInduction h).2.2 x u, _, rfl⟩).1 φ)⟩⟩
  exact fun x u z k => submoduleIffMul.1 (this k).2 x u
theorem matrixInProof_58 (a b : MatrixMvPolynomialCondition D.n ℚ) : isAdicCompleteIdeal a ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ isAdicCompleteIdeal b = (a ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ b : ℚ) := by simp [isAdicCompleteIdeal, isKillingDistinct, mulVec, dotProduct]
theorem ofRealEqAlgebraMap (a : MatrixMvPolynomialCondition D.n ℤ) : (ad D.L ℝ (isAdicCompleteIdeal (zeroLocusGt a))).map Complex.ofReal = (ad D.L ℤ a).map (algebraMap ℤ ℂ) := by
  rw [matrixIdentity_12, matrixSumApplyEq]; ext; simp [matrixInProof_4, isAlgebraicIff]

open PureShimuraBounds.K in
set_option synthInstance.maxSize 9999 in
theorem ackBound {n c κ : ℕ} (b : PureShimuraBounds.ContainsSpecialLinearImpl κ) (l : n ≤ κ) (lc : c ≤ PureShimuraBounds.A 1 κ) : ((2 + 2) ^ c + n * (n * (n * (κ * κ) * 1) *
    (n * (((1 + (n + n)) ^ (n * (n + n)) * ((n + n) * (n * (n * (n * ((n * (n * (n * (n * (2 * κ) * (n * (2 * κ))))) + 2) ^ c * 2) * κ)))) ^ 2 + 2) ^ c *
      (n * ((n * (n * (n * (n * (2 * κ) * (n * (2 * κ))))) + 2) ^ c * 2))))) + 2) ^ c ≤ PureShimuraBounds.A 9 κ := by
  have k : mulIdentity (starIdentity_4 0 (containsSpecialLinear_4 b)) κ 0 := ⟨(lt_ack_right 6 κ).le⟩
  have : mulIdentity (starIdentity_4 0 (containsSpecialLinear_4 b)) n 0 := ⟨l.trans k.le⟩
  have : mulIdentity (starIdentity_4 0 (containsSpecialLinear_4 b)) c 0 := ⟨lc⟩
  have : mulIdentity (starIdentity_4 0 (containsSpecialLinear_4 b)) (n * ((n * (n * (n * (n * (2 * κ) * (n * (2 * κ))))) + 2) ^ c * 2)) 20 := ⟨subgroupEquivEval _ _ 20⟩
  generalize n * ((n * (n * (n * (n * (2 * κ) * (n * (2 * κ))))) + 2) ^ c * 2) = p at *
  exact (subgroupEquivEval _ _ 99).trans (ackLtAckRightLe_2 b)
open Polynomial in
theorem spanIdentity_17 : PureShimuraBounds.G.ContainsSpecialLinearMinpoly := fun D κ factorialBoundIdentity smImpl => by
  obtain ⟨c, lc, hc⟩ := existsCardFinTransLe factorialBoundIdentity smImpl.1
  have ha := intermediateFieldGt hc
  have hb := hc.aevalEqRange
  have hκ := mulBoundInProof_258 smImpl
  have hk := mulBoundInProof_228 smImpl
  generalize hκ' : D.n * (D.n * (κ * κ) * 1) = κ' at hk
  let p₁ : ℕ[X] := C D.n * ((C D.n * (C D.n * (C D.n * (C D.n * (X * C κ) * (C D.n * (X * C κ))))) + C 2) ^ c * X)
  let p₂ : ℕ[X] := C D.n * ((C ((1 + (D.n + D.n)) ^ (D.n * (D.n + D.n))) * (C (D.n + D.n) * (C D.n * (C D.n * (p₁ * C κ)))) ^ 2 + C 2) ^ c * p₁)
  refine fun U y x h l sp => mono ?_ ((Nat.le_of_succ_le (evalBoundInProof_11 (((X + C 2) ^ c + C D.n * (C κ' * p₂) + C 2) ^ c) x)).trans
    (Nat.pow_le_pow_right (by omega) (by
      simp only [p₂, p₁, eval_mul, eval_add, eval_pow, eval_C, eval_X, ← hκ']; exact ackBound factorialBoundIdentity smImpl.1 lc)))
  have m := subDep_2 h.1
  have le : D.subDep y ≤ U := sInf_le h.2
  have id := idealIdentity_3 h l
  have pyImpl := yMemPts h.1
  obtain ⟨e, e1, e2, e3Impl, e4, e5⟩ := continuousLinearMapProj (submoduleSpanInduction m)
  have e6 := fun x u => e5 x (submoduleMembership_3 (fun x u z k => submoduleMembership (id x u z k)) x u)
  obtain ⟨A, a1, a2, a3⟩ := evalEqZero_3 sp
  choose G g1 g2 using fun j l => show ∃ g : ℤ, |g| ≤ (D.n * (D.n * (D.n * (D.n * (x * κ) * (D.n * (x * κ))))) : ℕ) ∧
      (g : ℝ) = (matrixInProof_4 e * (ad D.L ℝ (isAdicCompleteIdeal (zeroLocusGt (A j))) * ad D.L ℝ (isAdicCompleteIdeal (zeroLocusGt (A l))))).trace by
    obtain ⟨τ, t1, t2⟩ := evalEqCoeff (e := Complex.ofRealHom.mapMatrix (matrixInProof_4 e)) (B := Complex.ofRealHom.mapMatrix (ad D.L ℝ (isAdicCompleteIdeal (zeroLocusGt (A j))) *
      ad D.L ℝ (isAdicCompleteIdeal (zeroLocusGt (A l))))) (by rw [← map_mul, e2]) (Commute.map (Commute.mul_right (e6 _ (submoduleMembership (a2 j))) (e6 _ (submoduleMembership (a2 l)))) _)
    rw [map_mul, show Complex.ofRealHom.mapMatrix _ = _ from ofRealEqAlgebraMap (A j), show Complex.ofRealHom.mapMatrix _ = _ from ofRealEqAlgebraMap (A l), ← Matrix.map_mul] at t2
    rw [← map_mul, RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace] at t1
    rw [matrixIdentity_12, matrixIdentity_12, ← mulIdentity_4, ← mulIdentity_4, show (matrixInProof_4 _).trace = _ from (AddMonoidHom.map_trace (Rat.castHom ℝ) _).symm] at t1 ⊢
    obtain ⟨g, r⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := ℂ)).1 (t1.symm ▸ IsIntegral.sum _ fun k _ =>
      (t2 k).elim (· ▸ isIntegral_zero) fun v => ⟨_, charpoly_monic _, aevalIdentity_104.1 v⟩ : IsIntegral ℤ (Complex.ofRealHom (Rat.castHom ℝ _))))
    rw [← r, eq_intCast, map_intCast] at t1 ⊢
    have := ((congrArg norm t1).trans_le (norm_sum_le _ _)).trans (Finset.sum_le_card_nsmul _ _ _ fun k _ => (t2 k).elim
      (fun z => by rw [z, norm_zero]; exact Nat.cast_nonneg _) (evalLeUniv_2 fun i i' => valuationLePow (hκ _ _ (a1 j) i) fun k => hκ _ _ (a1 l) k i'))
    rw [map_intCast, Complex.norm_intCast, Finset.card_fin, nsmul_eq_mul] at this
    exact ⟨g, by exact_mod_cast this, rfl⟩
  have s1 : AdelicGaloisAction.SubmoduleSpanCondition (U ⊓ D.cenImpl (D.subDep y)) (p₁.eval x) := by
    simp only [p₁, eval_mul, eval_add, eval_pow, eval_C, eval_X]
    refine ha _ A (of G) _ _ a1 g1 (fun z k => (a3 z).1 k.1) fun s => ?_
    have u := (a3 _).2 ⟨s, rfl⟩
    have v : ∀ l, (s ᵥ* isAlgebraicIff (of G)) l = (matrixInProof_4 e * ad D.L ℝ (isAdicCompleteIdeal (s ᵥ* isAlgebraicIff A)) * ad D.L ℝ (isAdicCompleteIdeal (zeroLocusGt (A l)))).trace := fun l => by
      simp only [sumIdentity_249, sumIdentity_2, matrixMapSmulEq, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, trace_sum, trace_smul, mul_assoc, ← g2]
      simp [zModMatrix, zeroLocusGt]
    generalize s ᵥ* isAlgebraicIff A = z at *
    refine ⟨fun k => funext fun l => Rat.cast_eq_zero.1 ((v l).trans ?_), fun k => ⟨u, submoduleIff_8.1 (submoduleIff_4.2 fun t w => ?_)⟩⟩
    · rw [e6 _ (submoduleMembership u), show ad D.L ℝ (isAdicCompleteIdeal z) * matrixInProof_4 e = 0 from ext_iff_mulVec.2 fun t => by
        rw [← mulVec_mulVec, mulVecDotProductEq, submoduleIff_4.1 (submoduleMembership k.2) _ (e1 t).1, neg_zero, zero_mulVec], zero_mul, trace_zero]
    have o : matrixInProof_21 D.L y *ᵥ isAdicCompleteIdeal z ∈ submoduleInProof_2 U := by
      rw [matrixInProof_21, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
      exact add_mem (submoduleMembership u) ((submoduleInProof_2 U).smul_mem _ (lieSub_2 h.2.1 _ h.2.2 _ (lieSub_2 h.2.1 _ h.2.2 _ (submoduleMembership u))))
    have t0 : (matrixInProof_4 e * ad D.L ℝ (isAdicCompleteIdeal z) * ad D.L ℝ (matrixInProof_21 D.L y *ᵥ isAdicCompleteIdeal z)).trace = 0 := (submoduleIff (W := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ
      LinearMap.mulLeft ℝ (matrixInProof_4 e * ad D.L ℝ (isAdicCompleteIdeal z)) ∘ₗ matrixInProof_14 D.L ℝ))).2 (fun t w => by
        obtain ⟨s, rfl⟩ := (a3 t).1 w
        exact sumIdentity_249 s A ▸ sum_mem fun l _ => Submodule.smul_mem _ _ ((v l).symm.trans (Rat.cast_eq_zero.2 (congrFun k l)))) o
    have c1 : Commute (matrixInProof_4 e) (matrixInProof_21 D.L y) := (Commute.one_right _).add_right ((Commute.pow_right (e6 y h.2.2) 2).smul_right _)
    have c2 := matrixInProof_71 pyImpl.1 (matrixInProof_21 D.L y *ᵥ isAdicCompleteIdeal z)
    rw [sumIffAeval pyImpl] at c2
    have := traceDivisibility (m := matrixInProof_4 e * ad D.L ℝ (isAdicCompleteIdeal z)) (m' := -(ad D.L ℝ (matrixInProof_21 D.L y *ᵥ isAdicCompleteIdeal z) * matrixInProof_4 e)) (matrixPosDef pyImpl) (by
      rw [transpose_mul, matrixInProof_17]
      linear_combination (norm := noncomm_ring) -((ad D.L ℝ (isAdicCompleteIdeal z))ᵀ * e4 * matrixInProof_21 D.L y) - mulIdentity_13 (L := D.L) (isAdicCompleteIdeal z) * matrixInProof_4 e * matrixInProof_21 D.L y +
        isKillingDistinct D.L ℝ * ad D.L ℝ (isAdicCompleteIdeal z) * c1.eq - isKillingDistinct D.L ℝ * c2 * matrixInProof_4 e) (by
      rw [mul_neg, trace_neg, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, e2, t0, neg_zero])
    rw [mulVecDotProductEq, ← e3Impl t w, mulVec_mulVec, ← e6 _ (submoduleMembership u), this, zero_mulVec, neg_zero]
  clear g1 g2 a1 a2 a3
  obtain ⟨A, a1, a2, a3⟩ := evalEqZero_3 s1
  have cm : ∀ j, Commute (ad D.L ℝ y) (ad D.L ℝ (isAdicCompleteIdeal (zeroLocusGt (A j)))) := fun j => sub_eq_zero.1 (by
    rw [← mulIdentity_3, submoduleIff_4.1 (submoduleMembership (a2 j).2) y m.2.2, valueEqZero])
  have cc' : ∀ j, Commute (D.ofRealIdentity_2 y) ((ad D.L ℤ (A j)).map (algebraMap ℤ ℂ)) := fun j => by
    rw [← ofRealEqAlgebraMap, Dt.ofRealIdentity_2, comapIdentityEqOfRealHom]; exact (cm j).map Complex.ofRealHom.mapMatrix
  have valuationSubringInProof_2 : ∀ B : FlipCondition D.n ℤ, (-B).map (algebraMap ℤ ℂ) = -B.map (algebraMap ℤ ℂ) := map_neg (algebraMap ℤ ℂ).mapMatrix
  choose τ t1 t2 using fun j => evalEqCoeff (mulIdentity_159 h.1).1 ((((cc' j).smul_left Complex.I).sub_left ((cc' j).pow_left 2)).smul_left _)
  choose τ' u1 primrecGtUnpair using fun j => evalEqCoeff (mulIdentity_159 h.1).2 ((((cc' j).smul_left Complex.I).add_left ((cc' j).pow_left 2)).smul_left _).neg_left.neg_right
  have r : ∀ j μ, subringInProof_10 ((ad D.L ℤ (A j)).map (algebraMap ℤ ℂ)) μ → μ.re = 0 ∧ ‖μ‖ ≤ (D.n * (D.n * (p₁.eval x * κ)) : ℕ) := fun j μ v =>
    ⟨valueEqZero_375 (matrixPosDef pyImpl) (by
      have : Commute (matrixInProof_21 D.L y) _ := (Commute.one_left _).add_left (((cm j).pow_left 2).smul_left _)
      rw [matrixInProof_17]
      linear_combination (norm := noncomm_ring) -(mulIdentity_13 (L := D.L) (isAdicCompleteIdeal (zeroLocusGt (A j))) * matrixInProof_21 D.L y) - isKillingDistinct D.L ℝ * this.eq) (ofRealEqAlgebraMap _ ▸ v),
      evalLeUniv_2 (hκ _ _ (a1 j)) v⟩
  obtain ⟨G, g1, g2⟩ := rel (N := 1 + (D.n + D.n)) (Y := D.n * (D.n * (p₁.eval x * κ))) (fun j => X * ((ad D.L ℤ (A j)).charpoly * (-ad D.L ℤ (A j)).charpoly))
    (fun j => ⟨monic_X.mul ((charpoly_monic _).mul (charpoly_monic _)), natDegree_mul_le.trans (add_le_add natDegree_X_le
      (natDegree_mul_le.trans (by simp)))⟩) (fun j μ z => by
      simp only [map_mul, aeval_X, mul_eq_zero, ← aevalIdentity_104, valuationSubringInProof_2] at z
      rcases z with rfl | z | ⟨v, v0, z⟩
      exacts [⟨rfl, norm_zero.trans_le (Nat.cast_nonneg _)⟩, r j μ z, by
        simpa only [Complex.neg_re, neg_eq_zero, norm_neg] using r j (-μ) ⟨v, v0, by rw [neg_smul, ← z, neg_mulVec, neg_neg]⟩])
    (fun p => Sum.elim (τ p.1) (τ' p.1) p.2) (by
      simp only [map_mul, aeval_X, mul_eq_zero, ← aevalIdentity_104, valuationSubringInProof_2]
      rintro ⟨j, k | k⟩
      exacts [(t2 j k).imp_right .inl, (primrecGtUnpair j k).imp_right .inr])
  let I : CoeffConstantZeroCondition D.n := U ⊓ ⨅ t ∈ D.subDep y, (inlIdentity_2 t).comap (isKillingDistinct D.L ℚ).mulVecLin
  have i1Impl : ∀ z, z ∈ I ↔ z ∈ U ∧ ∀ t ∈ D.subDep y, t ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ z = 0 := fun z => by simp only [I, Submodule.mem_inf, Submodule.mem_iInf]; rfl
  have nd : ∀ {V}, D.SubSubmoduleCondition V y → ∀ w ∈ V, (∀ t ∈ V, t ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ w = 0) → w = 0 := fun n w a k => funext fun j => Rat.cast_eq_zero.1
    (congrFun (wEqZero_2 n _ (submoduleMembership a) (valueEqZero_60 fun t b => (traceIdentityTraceMulCommEq ..).trans (k t b))) j)
  have s2 : AdelicGaloisAction.SubmoduleSpanCondition I (p₂.eval x) := by
    simp only [p₂, eval_mul, eval_add, eval_pow, eval_C]
    rw [Fintype.card_sum, Fintype.card_fin] at g1
    refine ha _ A G _ _ a1 g1 (fun z k => (a3 z).1 ⟨k.1, cenIff.2 fun t w => nd (submoduleSpanInduction m) _ (mulVecDotProductEq t z ▸ neg_mem (id z k.1 t w)) fun t' w' =>
      neg_eq_zero.1 ((vecMulTransposeDotProductMulVecEq ..).symm.trans (((i1Impl z).1 k).2 _ (m.2.1 t w t' w')))⟩) fun s => Iff.trans ?_ (g2 s)
    have u := (a3 _).2 ⟨s, rfl⟩
    rw [show ∑ j, s j • ∑ k, Sum.elim (τ j) (τ' j) k = Complex.I * (y ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ isAdicCompleteIdeal (s ᵥ* isAlgebraicIff A) : ℝ) by
      simp only [sumIdentity_249, mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul, Complex.ofReal_sum, Finset.mul_sum, traceIdentity, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, ← t1, ← u1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← trace_add, mul_neg, ← sub_eq_add_neg, ← sub_mul, show D.pm y - D.natDegreeNeEval_2 y = Complex.I • D.ofRealIdentity_2 y by rw [Dt.pm, Dt.natDegreeNeEval_2]; module,
        smul_mul_assoc, trace_smul, ← ofRealEqAlgebraMap, Dt.ofRealIdentity_2, comapIdentityEqOfRealHom]
      simp [Rat.smul_def, trace, mul_apply, mul_left_comm], mul_eq_zero_iff_left Complex.I_ne_zero, Complex.ofReal_eq_zero, i1Impl, and_iff_right (show _ ∈ U from u.1)]
    generalize s ᵥ* isAlgebraicIff A = z at *
    refine ⟨fun k => (traceIdentityTraceMulCommEq ..).trans (valueEqZero_60 (fun t w => (traceIdentityTraceMulCommEq ..).trans (k t w)) y m.2.2), fun k t w => (dotProduct_comm ..).trans ?_⟩
    refine (show D.subDep y ≤ D.subDep y ⊓ inlIdentity_2 (isKillingDistinct D.L ℚ *ᵥ z) from sInf_le ⟨fun a p b q => ⟨m.2.1 a p.1 b q.1, (dotProduct_comm (isKillingDistinct D.L ℚ *ᵥ z) _).trans ?_⟩,
      toRMemSubmodule.2 fun φ => ⟨toRMemSubmodule.1 m.2.2 φ, ?_⟩⟩) w |>.2
    · rw [vecMulTransposeDotProductMulVecEq, cenIff.1 u.2 a p.1, mulVec_zero, dotProduct_zero, neg_zero]
    · have := congrArg φ k
      rw [show isKillingDistinct D.L ℝ = matrixInProof_4 (isKillingDistinct D.L ℚ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, matrixIdentity_8, dotProduct, map_sum, map_zero] at this
      exact Eq.trans (a := ∑ i, (isKillingDistinct D.L ℚ *ᵥ z) i • φ (y i)) (Finset.sum_congr rfl fun i _ => ((φ.map_smul _ _).symm.trans (congrArg φ ((Rat.smul_def ..).trans (mul_comm ..))))) this
  obtain ⟨S, c1, c2⟩ := hb U x sp
  simp only [eval_mul, eval_add, eval_pow, eval_C, eval_X]
  have mulLeCast : ∀ z, zeroLocusGt (isKillingDistinct D.L ℤ *ᵥ z) = isKillingDistinct D.L ℚ *ᵥ zeroLocusGt z := fun z => funext fun i => (Int.castRingHom ℚ).map_mulVec _ z i
  refine hc _ _ ⟨S ∪ (isKillingDistinct D.L ℤ *ᵥ ·) '' {z | zeroLocusGt z ∈ I ∧ ∀ i, |z i| ≤ (p₂.eval x : ℕ)}, ?_, fun t => ⟨fun w => ?_, fun k => ?_⟩⟩
  · rintro _ (w | ⟨z, w, rfl⟩) i
    · exact (c1 _ w i).trans (Int.ofNat_le.2 (Nat.le_add_right ..))
    · exact (valuationLePow (hk i) w.2).trans (Int.ofNat_le.2 (Nat.le_add_left ..))
  · rintro _ (u | ⟨z, u, rfl⟩)
    exacts [(c2 t).1 (le w) _ u, mulLeCast z ▸ ((i1Impl _).1 u.1).2 t w]
  have supportEqUpdate : ∀ t ∈ U, ∃ b ∈ D.subDep y, t - b ∈ I := fun t u => (subEqZero_6 _ (fun w a k => nd (submoduleSpanInduction m) w a fun t b => (traceIdentityTraceMulCommEq ..).trans (k t b)) t).imp
    fun b v => ⟨v.1, (i1Impl _).2 ⟨sub_mem u (le v.1), fun t w => (traceIdentityTraceMulCommEq ..).trans (v.2 t w)⟩⟩
  obtain ⟨b, w, v⟩ := supportEqUpdate t ((c2 t).2 fun s w => k s (.inl w))
  have o := adjoinEqTop (W := (inlIdentity_2 t).comap (isKillingDistinct D.L ℚ).mulVecLin) s2 fun z p q => (congrArg _ (mulLeCast z)).symm.trans (k _ (.inr ⟨z, ⟨p, q⟩, rfl⟩))
  refine sub_eq_zero.1 (nd (submoduleSpanInduction h) _ v.1 fun s u => ?_) ▸ w
  obtain ⟨b', w', v'⟩ := supportEqUpdate s u
  rw [← sub_add_cancel s b', add_dotProduct, ((i1Impl _).1 v).2 b' w', add_zero, traceIdentityTraceMulCommEq, sub_dotProduct, ((i1Impl _).1 v').2 b w, sub_zero]
  exact o v'

end PureShimura.ProjectiveEmbedding.MapBindKerTheory
