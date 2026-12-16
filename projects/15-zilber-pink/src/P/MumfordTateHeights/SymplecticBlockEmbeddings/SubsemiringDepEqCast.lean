import P.MumfordTateHeights.SymplecticBlockEmbeddings.InlInr
import P.MumfordTateHeights.SymplecticBlockEmbeddings.ContainsSpecialLinearCondition

set_option autoImplicit false
open PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory (submoduleInProof_35 inlInr_2 adjoinMembership mulLePow_21 powBoundInProof_201 mvPolynomialGt_2 mvPolynomialGt)
variable {R₀ : ℕ} (B₀ : PureShimuraBounds.ContainsSpecialLinearImpl R₀)

section

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomialImpl.subringInProof_7
open Matrix Module PureShimura.L PureShimura.LT.A.K PureShimura.GaloisRepresentations.B Filter
open Algebra (adjoin)
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2)
open E (snocLast canonicalHeights_3 EqvSymCondition)
open SpecialClosureComplexity (mvPolynomialXCharpoly MvPolynomialCardCondition_2 adjugateMatrix MvPolynomialCharZeroCondition Ext)
open AdicIndexBounds (matrixInProof_25 subIffIdeal)
open GaloisRepresentations (PrimeMatrixLimTopData matrixInProof_61 SubmoduleFiniteDimensionalCondition NumberFieldMatrixCondition PrimeMatrixCondition_6 NumberFieldMvPolynomialCondition_2 MatrixPrimeCondition MatrixIsIntegralCondition CenLieCondition SubalgebraPrimeCondition_3)
open InvariantKernel (matrixInProof_8)
theorem indexIdentity_12 (fullCondition_65 : NumberFieldMatrixCondition) {c : ℕ} (h : PureShimuraBounds.ValInvImpTheory.primeSizedMatrix c) : PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.binaryPolynomialSubring c := fun k _ A τ r p₀ n tendstoGtAtTop ⟨k', _, o⟩ u u' => by
  have := existsNumberFieldFinrank k
  obtain ⟨p, v, a, b, b', ⟨g, d, e⟩, f⟩ := h (A.map (matrixInProof_61 k).subtype) τ r {p₀} ⟨k ⊔ k', inferInstance, fun σ m =>
    ⟨⟨σ, matrixBound_23 le_sup_left m⟩, o _ (matrixBound_23 le_sup_right m), rfl⟩⟩ (by rintro _ ⟨x, m, rfl⟩; exact ⟨_, n x m, rfl⟩) tendstoGtAtTop
    fun q O σ p n v i => ⟨⟨σ, u q O σ p n v i⟩, u' q O _ p n v i, rfl⟩
  exact ⟨p, v, g, d, a, b, Finset.notMem_singleton.1 b', (eq_inv_mul_iff_mul_eq.1 e).symm, by
    simpa [Subgroup.index_map_subtype, (fullCondition_65 k).1] using f⟩
end PureShimura.BinaryPolynomialImpl.subringInProof_7
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomialImpl.subringInProof_7
open Matrix Module PureShimura.L PureShimura.LT.A.K PureShimura.GaloisRepresentations.B Filter
open Algebra (adjoin)
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2)
open E (snocLast canonicalHeights_3 EqvSymCondition)
open SpecialClosureComplexity (mvPolynomialXCharpoly MvPolynomialCardCondition_2 adjugateMatrix MvPolynomialCharZeroCondition Ext)
open AdicIndexBounds (matrixInProof_25 subIffIdeal)
open GaloisRepresentations (PrimeMatrixLimTopData matrixInProof_61 SubmoduleFiniteDimensionalCondition NumberFieldMatrixCondition PrimeMatrixCondition_6 NumberFieldMvPolynomialCondition_2 MatrixPrimeCondition MatrixIsIntegralCondition CenLieCondition SubalgebraPrimeCondition_3)
open InvariantKernel (matrixInProof_8)
variable {S : EvenAevalIdentityValuationData} (natDegreeBound : PrimeMatrixCondition_6) (ne : MvPolynomialCharZeroCondition) (oneLtValuation : NumberFieldMvPolynomialCondition_2)
include natDegreeBound ne oneLtValuation
theorem existsCharZeroIsAlgClosed_4 (normedFieldEqNorm : PureShimuraBounds.ValInvImpTheory.AddBoundEvalGtCondition) (D : Dt) (l : ℕ) [Fact l.Prime] {c : ℕ} (h : PureShimuraBounds.ValInvImpTheory.sizedMatrix (Fin D.n) l (2 * D.n ^ 2) 1 c) :
    PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.binaryPolynomialSubring_2 D l c := by
  have q := normedFieldEqNorm D.n 1
  simp only [PureShimuraBounds.ValInvImpTheory.valuationLePow, one_mul, sub_self, add_zero] at q
  intro C k y R i G p ixImpl
  obtain ⟨τ, u, v⟩ := existsBddAboveSSupMem (S := K R (l ^ 2)) (ev R i) (fun _ => spectrumLeN _) ⟨1, one_mem _⟩
  obtain ⟨m, o, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero ixImpl τ
  obtain ⟨Q, q1Impl, q2Impl, q3Impl⟩ := q ((R.ϱ l (τ ^ m)).map i)
  obtain ⟨g₁, -, N, e, a2, -, -, ackBound_2, e0, ackBound_3, a7⟩ := h G ((R.ϱ l).comp G.subtype) i (fun _ => Q) ⊤ 1 (fun g => primeAbel (p g.2)) inferInstance
    (by simp) fun _ => ⟨q1Impl, ⟨_, w⟩, q2Impl⟩
  obtain ⟨j, z⟩ := exists_pow_lt_of_lt_one e0 (Padic.norm_p_lt_one (p := l))
  refine ⟨g₁, g₁.2, N.map G.subtype, Subgroup.map_subtype_le N, j, ?_, ?_,
    fun x b => ⟨⟨x, b.1⟩, ackBound_3 _ trivial fun u v => (primeAbel b.2 u v).trans_lt z, rfl⟩, ?_⟩
  · rintro _ ⟨x, b, rfl⟩; exact ⟨_, a2.1 x b g₁, rfl⟩
  · rw [Subgroup.index_map_subtype]
    exact Nat.mul_le_mul_right _ (Subgroup.relIndex_top_right N ▸ ackBound_2)
  · rintro _ ⟨x, b, rfl⟩ τ' t
    exact ((v τ' t).trans (uniformPoints_5 i oneLtValuation u o).ge).trans (q3Impl ((R.ϱ l (g₁ * x)).map i) (one_mul g₁ ▸ a7 x b 0))
end PureShimura.BinaryPolynomialImpl.subringInProof_7
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisRepresentations.B
open Matrix NumberField Module L AdicIndexBounds.NormNatCastEqOneIffPadicTheory
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 subringInProof)
open E (snocLast PushLamCondition canonicalHeights_3 EqvSymCondition)
open SpecialClosureComplexity hiding valuationSubringInProof GeneralPositionImpl InjInjectivePadicValNatData
open AdicIndexBounds (Val matrixInProof_25 valuationSubringInProof subIffIdeal)
open InvariantKernel (matrixInProof_8)
variable {S : EvenAevalIdentityValuationData}
theorem inlInrPrimeFactors {D : Dt} {c n : ℕ} (h : PureShimuraBounds.ValInvImpTheory.evalGtSubgroupZMod S D c n) : PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.fullConditionBinaryPolynomial S D (c + 4 * (n ^ 2 + 1) + 1) := by
  intro y k η R N X a b inlInr_2 p q
  obtain ⟨r, tendstoGtAtTop, r1, h⟩ := h y k η a b
  have := b.1
  have t : ∀ l ∈ N.primeFactors, 0 < l * Nat.card (GL (Fin n) (ZMod l)) ∧ l * Nat.card (GL (Fin n) (ZMod l)) ≤ l ^ (n ^ 2 + 1) :=
    fun l m => by
    have := Fact.mk (Nat.prime_of_mem_primeFactors m)
    exact ⟨mul_pos this.out.pos Nat.card_pos, pow_succ' l _ ▸ Nat.mul_le_mul_left _
      (cardEqPow_6 n l ▸ Nat.card_le_card_of_injective _ Units.val_injective)⟩
  have o := Finset.prod_pos fun l m => (t l m).1
  refine ⟨_, mul_pos tendstoGtAtTop o, ?_, fun j q O σ u v w i => (R.ex σ).elim fun γ m => (expSymIff (pow_pos inlInr_2 j) m).2 (h _ q O σ γ (pow_pos inlInr_2 j) u
    (mt (·.mul_right _) v) (fun l f g => mt (fun d => (d.trans (Finset.dvd_prod_of_mem (a := l) (fun l => l * Nat.card (GL (Fin n) (ZMod l))) (Nat.mem_primeFactors.2
      ⟨f, f.dvd_of_dvd_pow g, inlInr_2.ne'⟩))).mul_left _) v) w (fun a b c => i a c b) (matrixIff_2.1 σ.2) m)⟩
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  refine addLePow_6 (le_trans (by simp; positivity) p) (r1.trans (pow_le_pow_left₀ (by positivity) p c))
    ((Real.log_le_self (by positivity)).trans (le_trans ?_ (powMulPowLePowLeft q _)))
  exact_mod_cast (Finset.prod_le_prod fun l m => (t l m).2).trans (by
    rw [Finset.prod_pow]; exact Nat.pow_le_pow_left (Nat.le_of_dvd inlInr_2 N.prod_primeFactors_dvd) _)
end PureShimura.GaloisRepresentations.B
end
end
section

set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
namespace PureShimura.BinaryPolynomialImpl.idealMvPolynomial_6
open Matrix Complex PureShimura.L PureShimura.SymplecticEmbeddings Polynomial Submodule
open Lie (colIdentity)
open scoped ComplexOrder
variable {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ} {T U V A B : CoeffConstantZeroCondition D.n} {v : MatrixMvPolynomialCondition D.n ℚ}
theorem factorialInProof_164 (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (D : Dt) : PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.binaryPolynomialPrime_4 D (D.n.factorial * (1 + D.n ^ 2)) := by
  intro y hy
  obtain ⟨a, measureInProof_2, b, submoduleInProof_8, e⟩ := mem_sup.1 (submoduleIdentity_9.le (submoduleIff_2.2 (polynomialIdentity hy).ge (subDep_2 hy).2.2))
  have k := factorialComapIdentity hy measureInProof_2 submoduleInProof_8 e
  generalize D.n.factorial * (1 + D.n ^ 2) = c at k
  obtain ⟨Q, q⟩ := totalDegreeEqAeval (span ℂ {z ∈ integralBound (zzImpl y) | Zd c (ad D.L ℂ z)})
  have l : Q ≤ zzImpl y := fun x m => submoduleIff_8.1 (comapIdentityMemIntegralBound.1 (span_le.2 (fun _ => And.left) ((q x).1 m)))
  have d : _ ≤ integralBound Q := algebraMapIdentity_4 (fun _ => PureShimura.GaloisActionOnPoints.CosAddSinAddTheory.aIdentity_6 a2) (W := span ℂ {z ∈ integralBound (zzImpl y) | Zd c (ad D.L ℂ z)}) (fun τ w m => by
    induction m using span_induction with
    | mem z m =>
      refine subset_span ⟨integralBoundMembership_5 τ m.1, ?_⟩
      rw [show ad D.L ℂ (τ ∘ z) = τ.toRingHom.mapMatrix.toIntAlgHom (ad D.L ℂ z) by ext; simp [ad, Matrix.sum_apply], Zd,
        aeval_algHom_apply, m.2, map_zero]
    | zero => rw [show τ ∘ (0 : MatrixMvPolynomialCondition D.n ℂ) = 0 from funext fun _ => map_zero τ]; exact zero_mem _
    | add x z _ _ p r => rw [show τ ∘ (x + z) = τ ∘ x + τ ∘ z from funext fun _ => map_add τ _ _]; exact add_mem p r
    | smul s x _ p => rw [show τ ∘ (s • x) = τ s • τ ∘ x from funext fun _ => map_mul τ _ _]; exact smul_mem _ _ p)
    fun x m => by rw [← comapIdentityEqCastHom] at m ⊢; exact comapIffValuation_2 ((q x).2 m)
  have l' : Q ⊔ D.aevalEqPolynomial (D.subDep y) ≤ D.subDep y := sup_le (l.trans inf_le_left) (zilberPinkConjectureEqToL hy)
  have s : D.subDep y ≤ Q ⊔ D.aevalEqPolynomial (D.subDep y) := sInf_le ⟨fun _ a _ b => mem_sup_right (submoduleMembership_44 (l' a) (l' b)),
    submoduleIdentity_9.ge (mem_sup.2 ⟨a, comapIdentityMemIntegralBound.1 ((smul_mem_iff _ I_ne_zero).1 ((smul_mem_iff _ (Nat.cast_ne_zero.2 D.n.factorial_ne_zero)).1
      (d (subset_span ⟨smul_mem _ _ (smul_mem _ _ (comapIdentityMemIntegralBound.2 measureInProof_2)), k⟩)))), b, submoduleInProof_8, e⟩)⟩
  refine integralBoundLeLinearMap fun z m => (q z).1 ?_
  obtain ⟨u, u1, w, w1Impl, rfl⟩ := mem_sup.1 (s m.1)
  rwa [vEqZero_18 hy w1Impl ((Submodule.add_mem_iff_right _ (l u1)).1 m).2, add_zero]
end PureShimura.BinaryPolynomialImpl.idealMvPolynomial_6
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings
open Matrix Complex PureShimura.L PureShimura.BinaryPolynomialImpl Polynomial
open scoped Kronecker
variable {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ} {U : CoeffConstantZeroCondition D.n}
theorem preAddBound (w : LieAlgebraIsKillingCondition) (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (D : Dt) :
    True ∧ PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.binaryPolynomialPrime_3 D (4 * ((D.n + 1) ^ D.n * 2)) := ⟨trivial, fun y U 𝔢 h => by
    obtain ⟨m, hm, ρ, i, S, S', J, z1Impl, z2Impl, powMemAddSubmonoid, p⟩ := pre w a2 addBound_3 dimInProof_2 h
    obtain ⟨E, -⟩ := supIdentity S S' z1Impl z2Impl powMemAddSubmonoid
    obtain ⟨τ, -, u⟩ := p.subfieldIdentity_3 E
    obtain ⟨r, c⟩ := isMaximalIffAlgebraMap U ((E.Ψ ℚ).toLinearMap ∘ₗ ρ)
    exact ⟨_, by simpa using hm, _, τ, _, r, u, c⟩⟩
end PureShimura.SymplecticEmbeddings
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomialImpl.intermediateFieldAlgebraicNumbers_2
open Matrix Complex PureShimura.L W SymplecticEmbeddings
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n : ℕ} {L : LieLattice n} {ι : Type} [Fintype ι] [DecidableEq ι]
variable (ρ : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] Matrix ι ι ℚ)
variable {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ} {U : CoeffConstantZeroCondition D.n}
theorem intermediateFieldPos_3 {S : EvenAevalIdentityValuationData} (pl : ValuationSubringComapCondition) (ge : SubfieldSubringCondition S) {D : Dt} {U₀ : CoeffConstantZeroCondition D.n} {c : ℕ} (hc : PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.binaryPolynomial_6 S D U₀ c) : PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.binaryPolynomialMem_2 S D U₀ c := by
  intro y hy k η i ho U 𝔢 g ρ τ d r
  obtain ⟨p, b, T, pp, -, b0Impl, le, hs, h⟩ := hc y hy k η i ho 0
  refine ⟨p * b, ⟨Nat.mul_pos pp.pos b0Impl, fun A m cm a sp q O σ qp nd v s => ?_⟩, by exact_mod_cast le⟩
  have := Fact.mk qp
  obtain ⟨P⟩ := (pl q).1
  obtain ⟨e, ⟨e1, -, 𝔱, t1, t2, t3Impl⟩, e2⟩ := h q P fun z => nd (z ▸ dvd_mul_right _ _)
  obtain ⟨k1Impl, -, -, k2Impl⟩ := ge D y k q P i U 𝔢 d
  obtain ⟨C, c1, c2⟩ := (disjointCen d.2.1).exists_isCompl
  obtain ⟨ρ', r1, r2⟩ : ∃ ρ' : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] SiegelModularVarieties.matrixSymplecticGroup g ℚ, (∀ x : C, ρ' x = 0) ∧ ∀ x : U, ρ' x = ρ x :=
    ⟨LinearMap.ofIsCompl c2 0 (ρ ∘ₗ U.subtype), by simp, by simp⟩
  replace r1 : ∀ x ∈ 𝔢, ρ' x = 0 := fun x m => r1 ⟨x, c1 (d.2.2.2.1 m)⟩
  replace r2 : ∀ x ∈ U, ρ' x = ρ x := fun x m => r2 ⟨x, m⟩
  have x1 := integralBoundEqMatrix (L := D.L) ρ' (V := 𝔢 ⊔ U) ((Submodule.forall_mem_sup _ _).2 fun a p b q => (Submodule.forall_mem_sup _ _).2
    fun a' p' b' q' => by
      rw [addIdentity_2, add_mulVec, mulVec_add, mulVec_add, cenIff.1 (d.2.2.2.1 p') b q, mulVecDotProductEq a b', cenIff.1 (d.2.2.2.1 p) b' q']
      simp only [map_add, neg_zero, map_zero, r1 _ p, r1 _ p', r1 _ (d.1.1.1.2.1 a p a' p'), r2 _ q, r2 _ q',
        r2 _ (d.2.1.1.2.1 b q b' q'), zero_add, (r.2.2.2.1 b q).2 b' q'])
  have sl : ssImpl (S.C D) k y P ≤ integralBound (𝔢 ⊔ U) := d.2.2.1 ▸ inf_le_left
  have ul : integralBound U ≤ integralBound (𝔢 ⊔ U) := Submodule.span_mono (Set.image_mono (le_sup_right (a := 𝔢)))
  let R := reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := g) (n := g))
  have ch : ∀ a : ℂ, a ∈ spectrum ℂ (A.map (algebraMap ℚ ℂ)) ↔ Polynomial.aeval a A.charpoly = 0 := fun a => by
    rw [mem_spectrum_iff_isRoot_charpoly, charpoly_map, Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
  refine overSpec v s P hs (fun z => nd (z.mul_left _)) (t := fun x : Fin D.n × Fin D.n × Fin D.n => e x.1 x.2.1 x.2.2)
    (fun x => e2 _ _ _) A.charpoly_monic.ne_zero (fun φ f1 f2 a ha => sMemEval k1Impl e1 t1 t2
      (fun s m => t3Impl s (Submodule.mem_sup_left m)) (matrixInProof_30 ρ' ℂ) (fun x p z q => x1 x (sl p) z (sl q)) (matrixEqMapMatrix ρ') φ
      (fun x m => ⟨adjoinLeSubmodule f1 m, adjoinLeSubmodule (fun x => φ.symm_apply_eq.2 (f1 x).symm) m⟩) (fun χ => Matrix.ext fun i j => f2 (χ, i, j))
      (A := (Algebra.ofId ℚ ℂ).mapMatrix A) ?_ (fun x p => ?_) (Matrix.ext fun i j => map_ratCast φ.symm _) ((ch a).2 ha))
    ((ch a).1 sp)
  · refine Algebra.adjoin_le (S := ((Algebra.adjoin ℂ _).restrictScalars ℚ).comap (Algebra.ofId ℚ ℂ).mapMatrix) ?_ m
    rintro _ ⟨x, p, rfl⟩
    have := Algebra.adjoin_le (S := (Algebra.adjoin ℂ (matrixInProof_30 ρ' ℂ '' ssImpl (S.C D) k y P)).comap R.symm.toAlgHom) ?_
      (k2Impl _ (R.toLinearMap ∘ₗ matrixInProof_30 ρ' ℂ) (fun x p => ⟨fun z q => (congrArg R (x1 x (ul p) z (ul q))).trans (by
        rw [map_sub, map_mul, map_mul]; rfl), fun q τ => (map_pow R (matrixInProof_30 ρ' ℂ (τ ∘ x)) 2).symm.trans (by
          rw [← matrixEqMapMatrix, ← RingEquiv.mapMatrix_apply, ← map_pow, sNeMass r r2 p q, map_zero, map_zero])⟩) _
        (Submodule.subset_span ⟨x, p, rfl⟩))
    · rw [← r2 x p]
      change R.symm (R (matrixInProof_30 ρ' ℂ (comapIdentity (isAdicCompleteIdeal x)))) ∈ Algebra.adjoin ℂ _ at this
      rwa [R.symm_apply_apply, matrixEqOfId] at this
    rintro _ ⟨_, ⟨-, u⟩, rfl⟩
    obtain ⟨z, q, w, q', rfl⟩ := Submodule.mem_sup.1 u
    refine Algebra.subset_adjoin ⟨z, q, .symm ((R.symm_apply_apply (matrixInProof_30 ρ' ℂ (z + w))).trans ?_)⟩
    rw [map_add, show matrixInProof_30 ρ' ℂ w = 0 from integralBoundLeLinearMap (W := LinearMap.ker _) (fun x m => by
      rw [LinearMap.mem_ker, matrixEqOfId, r1 x m, map_zero]) q', add_zero]
  · refine integralBoundLeLinearMap (W := LinearMap.eqLocus (LinearMap.mulLeft ℂ _ ∘ₗ matrixInProof_30 ρ' ℂ) (LinearMap.mulRight ℂ _ ∘ₗ matrixInProof_30 ρ' ℂ))
      ((Submodule.forall_mem_sup _ _).2 fun a p b q => show _ * matrixInProof_30 ρ' ℂ _ = matrixInProof_30 ρ' ℂ _ * _ from ?_) (sl p)
    rw [matrixEqOfId, ← map_mul, ← map_mul, map_add, r1 a p, r2 b q, zero_add, cm b q]
end PureShimura.BinaryPolynomialImpl.intermediateFieldAlgebraicNumbers_2
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomialImpl
open Matrix
theorem addBound_405 {S : EvenAevalIdentityValuationData} (fixedFieldInProof : ValuationSubringComapCondition) {D : Dt} {U₀ : CoeffConstantZeroCondition D.n} {c0 addBound_2 : ℕ} (hc0 : PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.binaryPolynomialPrime_2 D c0) (hct : PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.binaryPolynomial_6 S D U₀ addBound_2) :
    PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.binaryPolynomialMem_4 S D U₀ (2 * factorialDet_3 D.L c0 + 4 * addBound_2) := by
  have hdk := detNeZero_17 D.L D.y₀ D.mem
  intro y hy k η hinImpl hAddNonneg_2
  obtain ⟨p, b, s, hp, -, hb, hpb, -, hP⟩ := hct y hy k η hinImpl hAddNonneg_2 1
  obtain ⟨p', b', s', hp', hpp', hb', hpb', -, hP'⟩ := hct y hy k η hinImpl hAddNonneg_2 p
  have hV := (hc0 y hinImpl.1).2.2.1
  have hl : ∀ (l : ℕ) [Fact l.Prime], ∃ bbImpl, (bbImpl = b ∨ bbImpl = b') ∧ ∃ O : ValuationSubring ℂ,
      (∀ q : ℚ, (q : ℂ) ∈ O → padicNorm l q ≤ 1) ∧ ∃ e : Fin D.n → FlipCondition D.n ℂ, CompleteOrthogonalIdempotents e ∧
        (∀ χ, DiagonalMvPolynomialCondition O ((bbImpl : ℂ) • e χ)) ∧ ∀ s ∈ integralBound (zzImpl y), ad D.L ℂ s ∈ Submodule.span ℂ (Set.range e) := by
    intro l _
    obtain ⟨P⟩ := (fixedFieldInProof l).1
    have hO : ∀ q : ℚ, (q : ℂ) ∈ P.O → padicNorm l q ≤ 1 := by
      intro q hq
      have h1 := (P.int (q : ℚ_[l])).1 (by rwa [map_ratCast])
      rw [Padic.eq_padicNorm] at h1
      exact_mod_cast h1
    by_cases hlpImpl : l = p
    · obtain ⟨e, ⟨he, hOMembership_5, 𝔱, -, -, hspImpl⟩, -⟩ := hP' l P (fun h => hpp' (h.symm.trans hlpImpl))
      exact ⟨b', Or.inr rfl, P.O, hO, e, he, hOMembership_5, fun s hs => hspImpl s (Submodule.mem_sup_right hs)⟩
    · obtain ⟨e, ⟨he, hOMembership_5, 𝔱, -, -, hspImpl⟩, -⟩ := hP l P hlpImpl
      exact ⟨b, Or.inl rfl, P.O, hO, e, he, hOMembership_5, fun s hs => hspImpl s (Submodule.mem_sup_right hs)⟩
  obtain ⟨N, inlInr, hNle, hInlInrHb⟩ := factorialDetEqZero D.L hdk (zzImpl y) c0 hV b b' hb hb' hl
  refine ⟨N, ⟨inlInr, hInlInrHb⟩, ?_⟩
  have hη : 0 ≤ η := hAddNonneg_2.1
  have hX2 : (2 : ℝ) ≤ (Module.finrank ℚ k : ℝ) + η + 2 := by
    have := (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)); linarith
  have hPowEqLtTwoPowSelf : ∀ (q bbImpl : ℕ), q.Prime → (q : ℝ) * bbImpl ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ addBound_2 →
      (bbImpl : ℝ) ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ addBound_2 := by
    intro q bbImpl hq h
    refine le_trans ?_ h
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_lt.le
    nlinarith [Nat.cast_nonneg (α := ℝ) bbImpl]
  have hK : (factorialDet_3 D.L c0 : ℝ) ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ factorialDet_3 D.L c0 := by
    calc (factorialDet_3 D.L c0 : ℝ) ≤ 2 ^ factorialDet_3 D.L c0 := by exact_mod_cast (Nat.lt_two_pow_self).le
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hX2 _
  calc (N : ℝ) ≤ (factorialDet_3 D.L c0 : ℝ) ^ 2 * (b : ℝ) ^ 2 * (b' : ℝ) ^ 2 := by exact_mod_cast hNle
    _ ≤ (((Module.finrank ℚ k : ℝ) + η + 2) ^ factorialDet_3 D.L c0) ^ 2 * (((Module.finrank ℚ k : ℝ) + η + 2) ^ addBound_2) ^ 2 *
        (((Module.finrank ℚ k : ℝ) + η + 2) ^ addBound_2) ^ 2 := by
        gcongr
        · exact hPowEqLtTwoPowSelf p b hp (by exact_mod_cast hpb)
        · exact hPowEqLtTwoPowSelf p' b' hp' (by exact_mod_cast hpb')
    _ = ((Module.finrank ℚ k : ℝ) + η + 2) ^ (2 * factorialDet_3 D.L c0 + 4 * addBound_2) := by ring

end PureShimura.BinaryPolynomialImpl
end
end
section

set_option autoImplicit false
namespace PureShimura.BinaryPolynomialImpl
theorem hNHN'le {S : EvenAevalIdentityValuationData} {D : Dt} {U₀ : CoeffConstantZeroCondition D.n} {sumEqCard_3 ce cc caImpl : ℕ} (hcs : PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.binaryPolynomialPrime_2 D sumEqCard_3) (hce : PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.subalgebraInProof_47 S D ce)
    (hcc : PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.binaryPolynomialMem_4 S D U₀ cc) (hca : PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.binaryPolynomialMem S D U₀ caImpl) : PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.topSubmoduleCondition S D U₀ (cc + ce + caImpl) := by
  intro y hy k η hinImpl hAddNonneg_2
  obtain ⟨⟨𝔢, U, hdec⟩, -, -, bIdentity_56⟩ := hcs y hinImpl.1
  obtain ⟨N, hN, hNle⟩ := hcc y hy k η hinImpl hAddNonneg_2
  obtain ⟨N', hN', hN'le⟩ := hce y k η 𝔢 hinImpl hAddNonneg_2 hdec.1
  obtain ⟨N'', hNLeM, hNInProof_11⟩ := hca y hy k η hinImpl hAddNonneg_2 U 𝔢 hdec
  refine ⟨N * N' * N'', (bIdentity_56 𝔢 U hdec).2.2 N N' N'' hN hN' hNLeM, ?_⟩
  have hX : (0 : ℝ) ≤ (Module.finrank ℚ k : ℝ) + η + 2 := by
    have := hAddNonneg_2.1; positivity
  push_cast
  rw [pow_add, pow_add]
  exact mul_le_mul (mul_le_mul hNle hN'le (by positivity) (pow_nonneg hX _)) hNInProof_11 (by positivity)
    (mul_nonneg (pow_nonneg hX _) (pow_nonneg hX _))


end PureShimura.BinaryPolynomialImpl
end
include B₀
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomialImpl.subringInProof_7
open Matrix Module PureShimura.L PureShimura.LT.A.K PureShimura.GaloisRepresentations.B Filter
open Algebra (adjoin)
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2)
open E (snocLast canonicalHeights_3 EqvSymCondition)
open SpecialClosureComplexity (mvPolynomialXCharpoly MvPolynomialCardCondition_2 adjugateMatrix MvPolynomialCharZeroCondition Ext)
open AdicIndexBounds (matrixInProof_25 subIffIdeal)
open GaloisRepresentations (PrimeMatrixLimTopData matrixInProof_61 SubmoduleFiniteDimensionalCondition NumberFieldMatrixCondition PrimeMatrixCondition_6 NumberFieldMvPolynomialCondition_2 MatrixPrimeCondition MatrixIsIntegralCondition CenLieCondition SubalgebraPrimeCondition_3)
open InvariantKernel (matrixInProof_8)
variable {S : EvenAevalIdentityValuationData} (natDegreeBound : PrimeMatrixCondition_6) (ne : MvPolynomialCharZeroCondition) (oneLtValuation : NumberFieldMvPolynomialCondition_2)
include natDegreeBound ne oneLtValuation
variable (chartAtEqFderiv : EqvSymCondition → SubmoduleFiniteDimensionalCondition) (fullCondition_65 : NumberFieldMatrixCondition) (submoduleBound_3 : MatrixPrimeCondition) (x : Ext S)
include chartAtEqFderiv fullCondition_65 submoduleBound_3 x
omit natDegreeBound ne oneLtValuation chartAtEqFderiv fullCondition_65 submoduleBound_3 x in
theorem expPos (I K a b b' c c' n : ℕ) (_ : I ≤ R₀) (_ : K ≤ R₀) (_ : a ≤ R₀) (_ : b ≤ R₀) (_ : b' ≤ R₀) (_ : c ≤ R₀) (_ : c' ≤ R₀)
    (_ : n ≤ R₀) : ∃ e, PureShimuraBounds.ValInvImpTheory.valuationLePow (fun _ : True => subMembershipLeAck I K a b b' c c' n) e ∧ e ≤ PureShimuraBounds.A 30 R₀ :=
  ⟨_, fun X _ _ _ _ _ _ _ _ _ _ x _ _ _ _ _ _ _ J d s t t' u p N N' B =>
    have x' := x.trans_eq (pow_one X).symm
    have p := p.trans (powMulPowLePowLeft (addLePow_6 x (addLePow_6 x (addLePow_6 x (powAddMulLeMul x (J.trans (powBoundInProof_41 x I)) d) (addLePow_6 x s (addLePow_6 x t (addLePow_6 x t' (u.trans (powBoundInProof_41 x K))))))
      (one_le_two.trans x')) x') c)
    powAddMulLeMul x p (B.trans (powMulPowLePowLeft (powAddMulLeMul x x' (powAddMulLeMul x (N.trans (powMulPowLePowLeft p c')) (N'.trans (powMulPowLePowLeft p c')))) n)), (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | with_reducible (first | apply PureShimuraBounds.ValInvImpTheory.ad B₀ | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity B₀ | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule B₀ | apply PureShimuraBounds.ValInvImpTheory.traceEqZero B₀ | apply PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.valuationBound_13) | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport B₀ (by decide))⟩
end PureShimura.BinaryPolynomialImpl.subringInProof_7
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomialImpl.subringInProof_7
open Matrix Module PureShimura.L PureShimura.LT.A.K PureShimura.GaloisRepresentations.B Filter
open Algebra (adjoin)
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2)
open E (snocLast canonicalHeights_3 EqvSymCondition)
open SpecialClosureComplexity (mvPolynomialXCharpoly MvPolynomialCardCondition_2 adjugateMatrix MvPolynomialCharZeroCondition Ext)
open AdicIndexBounds (matrixInProof_25 subIffIdeal)
open GaloisRepresentations (PrimeMatrixLimTopData matrixInProof_61 SubmoduleFiniteDimensionalCondition NumberFieldMatrixCondition PrimeMatrixCondition_6 NumberFieldMvPolynomialCondition_2 MatrixPrimeCondition MatrixIsIntegralCondition CenLieCondition SubalgebraPrimeCondition_3)
open InvariantKernel (matrixInProof_8)
variable {S : EvenAevalIdentityValuationData} (natDegreeBound : PrimeMatrixCondition_6) (ne : MvPolynomialCharZeroCondition) (oneLtValuation : NumberFieldMvPolynomialCondition_2)
include natDegreeBound ne oneLtValuation
variable (chartAtEqFderiv : EqvSymCondition → SubmoduleFiniteDimensionalCondition) (fullCondition_65 : NumberFieldMatrixCondition) (submoduleBound_3 : MatrixPrimeCondition) (x : Ext S)
include chartAtEqFderiv fullCondition_65 submoduleBound_3 x
theorem subsemiringDepEqCast (kf : PureShimuraBounds.K.ContainsSpecialLinearNcardCondition) (normedFieldEqNorm : PureShimuraBounds.ValInvImpTheory.AddBoundEvalGtCondition) (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (log : SpecialClosureComplexity.EncArrCondition) (fullCondition_66 : CenLieCondition) (powMemIdeal : MatrixIsIntegralCondition) (mk : SubalgebraPrimeCondition_3) (logLeNatAbs : EncArrCondition)
    (mvPolynomialIffValuation : ValuationSubringComapCondition) (injectiveIdentity : CastGtCardCondition) (addBoundLieClosure_2 : CanonicalHeightsLieCondition S) (gen : SubfieldSubringCondition S) {D : Dt} {U₀ : CoeffConstantZeroCondition D.n} (i₀ : PureShimuraBounds.ValInvImpTheory.SelMinpolyIdentityPrimeTopData S D U₀ R₀) (e₀ : PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.SubalgebraCardCondition S D R₀) :
    submoduleInProof_35 40 R₀ (PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.binaryPolynomial_6 S D U₀) := by
  have s := i₀.selImpl
  have n₀ := i₀.sz.1
  obtain ⟨r₀, r₁, _, r2, factorialBound, ⟨c, c', c₂, ζ, z₀, c0, az, prodEqZero⟩, -⟩ := i₀.prodEqZero
  obtain ⟨-, ⟨c₀, c₃, auxTerm⟩, ⟨c₁, c₄, valuationLtOne⟩, ⟨cp, diagonalInProof_6, pl⟩, a, a₀, st⟩ := e₀
  obtain ⟨_, id⟩ := powMemIdeal D
  obtain ⟨_, injectiveIdentity⟩ := injectiveIdentity D
  replace st := @existsCharZeroIsAlgClosed_4 natDegreeBound ne oneLtValuation normedFieldEqNorm D 3 _ _ st
  obtain ⟨b, b₀, zMod_10⟩ : submoduleInProof_35 6 R₀ (PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.fullConditionBinaryPolynomial S D) := by
    obtain ⟨c, _, n, _, h⟩ := i₀.hasDerivAtEqEta
    exact ⟨_, (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | with_reducible (first | apply PureShimuraBounds.ValInvImpTheory.ad B₀ | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity B₀ | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule B₀ | apply PureShimuraBounds.ValInvImpTheory.traceEqZero B₀ | apply PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.valuationBound_13) | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport B₀ (by decide)), @inlInrPrimeFactors _ _ _ _ h⟩
  replace pl := indexIdentity_12 fullCondition_65 pl
  dsimp only [PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.binaryPolynomialSubring_2, PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.fullConditionBinaryPolynomial, PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.binaryPolynomialSubring, PureShimuraBounds.ValInvImpTheory.valuationLePow] at st zMod_10 pl
  obtain ⟨i⟩ := (mvPolynomialIffValuation 3).1
  have idealEqTop := IntermediateField.mem_adjoin_simple_self ℚ ζ
  have := IntermediateField.adjoin.finiteDimensional az.isIntegral
  obtain ⟨-, -, -, -, -, -, -, f₀⟩ := kf R₀ {ζ} B₀ (by rintro _ rfl; exact z₀)
  generalize IntermediateField.adjoin ℚ {ζ} = F at *
  have := existsNumberFieldFinrank F
  obtain ⟨f₁, f₂⟩ := f₀
  obtain ⟨r', r₂, r1, u'⟩ : ∃ r ≤ PureShimuraBounds.A 1 R₀, 0 < r ∧ GaloisRepresentations.ValuationSubringIdealCondition r (matrixInProof_61 F) := ⟨_, by
    rw [Int.abs_eq_natAbs] at f₂; exact_mod_cast f₂, Int.natAbs_pos.2 (NumberField.discr_ne_zero F), (fullCondition_65 F).2⟩
  have M0 : 0 < 3 ^ 2 * r₀ := by positivity
  obtain ⟨e, h, e₁⟩ := expPos (PureShimuraBounds.ValInvImpTheory.factorialBound (j := 10) B₀) (a * ((3 ^ 2 * r₀) ^ D.n ^ 2 * finrank ℚ F)) (r' * (c' + 3).factorial) c₀
    (3 ^ 2 * r₀ * b) (3 ^ 2 * r₀ * c₁) cp c' (D.n ^ 2) (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | with_reducible (first | apply PureShimuraBounds.ValInvImpTheory.ad B₀ | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity B₀ | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule B₀ | apply PureShimuraBounds.ValInvImpTheory.traceEqZero B₀ | apply PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.valuationBound_13) | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport B₀ (by decide))
    (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | with_reducible (first | apply PureShimuraBounds.ValInvImpTheory.ad B₀ | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity B₀ | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule B₀ | apply PureShimuraBounds.ValInvImpTheory.traceEqZero B₀ | apply PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.valuationBound_13) | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport B₀ (by decide))
    (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | with_reducible (first | apply PureShimuraBounds.ValInvImpTheory.ad B₀ | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity B₀ | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule B₀ | apply PureShimuraBounds.ValInvImpTheory.traceEqZero B₀ | apply PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.valuationBound_13) | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport B₀ (by decide))
    (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | with_reducible (first | apply PureShimuraBounds.ValInvImpTheory.ad B₀ | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity B₀ | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule B₀ | apply PureShimuraBounds.ValInvImpTheory.traceEqZero B₀ | apply PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.valuationBound_13) | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport B₀ (by decide))
    (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | with_reducible (first | apply PureShimuraBounds.ValInvImpTheory.ad B₀ | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity B₀ | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule B₀ | apply PureShimuraBounds.ValInvImpTheory.traceEqZero B₀ | apply PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.valuationBound_13) | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport B₀ (by decide))
    (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | with_reducible (first | apply PureShimuraBounds.ValInvImpTheory.ad B₀ | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity B₀ | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule B₀ | apply PureShimuraBounds.ValInvImpTheory.traceEqZero B₀ | apply PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.valuationBound_13) | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport B₀ (by decide))
    (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | with_reducible (first | apply PureShimuraBounds.ValInvImpTheory.ad B₀ | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity B₀ | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule B₀ | apply PureShimuraBounds.ValInvImpTheory.traceEqZero B₀ | apply PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.valuationBound_13) | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport B₀ (by decide))
    (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | with_reducible (first | apply PureShimuraBounds.ValInvImpTheory.ad B₀ | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity B₀ | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule B₀ | apply PureShimuraBounds.ValInvImpTheory.traceEqZero B₀ | apply PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.valuationBound_13) | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport B₀ (by decide))
  refine ⟨e, e₁.trans_eq PureShimuraBounds.ValInvImpTheory.addIdentity_4, fun y hy k η hi' hh' p₀ => ?_⟩
  obtain ⟨k₀, _, kkImpl, hi, hh, derivationMvPolynomial⟩ := auxTerm y k η hi' hh'
  obtain ⟨R⟩ := mk D _ k₀ y hi
  have := hi'.2.1
  have hValuePos_3 := hh'.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := by positivity
  have d1 : (finrank ℚ k₀ : ℝ) ≤ finrank ℚ k := by exact_mod_cast Submodule.finrank_mono (s := k₀.toSubmodule) (t := k.toSubmodule) kkImpl
  generalize hX : finrank ℚ k + η + 2 = X at derivationMvPolynomial ⊢
  have x2Impl : 2 ≤ X := by linarith
  have powBoundInProof_2 : finrank ℚ k₀ + finrank ℚ k * η + 2 ≤ X ^ (3 ^ 2 * r₀) :=
    le_trans (by rw [← hX]; nlinarith [mul_nonneg d0 hValuePos_3]) (pow_le_pow_right₀ (by linarith) (by omega : 2 ≤ _))
  obtain ⟨t, t0, t1, t2⟩ := zMod_10 R _ _ hi hh M0 powBoundInProof_2 ((powBoundInProof_41 x2Impl _).trans (le_self_pow₀ (one_le_pow₀ (by linarith)) four_ne_zero))
  obtain ⟨r, tendstoGtAtTop, addBound, valuationLtOne⟩ := valuationLtOne y k₀ _ hi hh
  have o : submoduleInProof_28 (K R (3 ^ 2 * r₀) ⊓ (matrixInProof_61 F).subgroupOf (matrixInProof_61 k₀)) := (submoduleInProof_221 R M0).degreeOfLeN ⟨F, inferInstance, fun _ a => a⟩
  obtain ⟨g₁, a1, N, a2', j, a3, a4Impl, ackBound_2, ackBound_3⟩ := st R i.j _ (inf_le_left.trans (monotoneLe_2 (dvd_mul_right _ _))) (o.comapDistinct fullCondition_65)
  have mvPolynomialInProof := Int.natAbs_pos.2 (NumberField.discr_ne_zero k₀)
  obtain ⟨p, w, g, b1Impl, b2Impl, b3Impl, pointSubmoduleLePow, b4Impl, phiInProof⟩ := pl k₀ N g₁ ((NumberField.discr k₀).natAbs * (t * (r * (r' * (c' + 3).factorial)))) p₀ a3
    (by positivity) ((o.degreeOfLeN (submoduleInProof_221 R (pow_pos three_pos j))).mono ackBound_2) (finiteDimensionalMatrix (fullCondition_65 k₀).2 (dvd_mul_right _ _)) fun q O σ a b c d =>
      have := t2 (j + 1) q O σ a (mt (fun f => (f.mul_right _).mul_left _) b) c d
      ackBound_2 ⟨⟨monotoneLe_2 (dvd_pow_self _ j.succ_ne_zero) this, u' q O σ a (mt (fun f => (((f.mul_right _).mul_left _).mul_left _).mul_left _) b) c d⟩,
        monotoneLe_2 (pow_dvd_pow_of_dvd_of_le ((dvd_pow_self 3 two_ne_zero).mul_right r₀) j.le_succ) this⟩
  have p3Impl := cLtP w b3Impl ((((dvd_mul_left _ _).mul_left _).mul_left _).mul_left _)
  obtain ⟨m1, prodEqMul⟩ := mul_mem a1 (a2' b1Impl)
  replace ackBound_3 := ackBound_3 g b1Impl
  generalize g₁ * g = σ at *
  obtain ⟨γ, mk⟩ := R.ex σ
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, prodEqZero, -, ce, -⟩ := prodEqZero p w y γ b2Impl (factorialBound y hi.1 hy) ((expSymIff (by omega) mk).1 (monotoneLe_2 (dvd_mul_left _ _) m1))
    (by omega) (b4Impl ▸ matrixIff_2.1 prodEqMul _ idealEqTop) (valuationLtOne p w (mt (fun d => ((d.mul_right _).mul_left _).mul_left _) b3Impl) (b4Impl ▸ matrixIff_2.1 σ.2)) (b4Impl ▸ mk)
  obtain ⟨θ, e1, e2, e3Impl, ⟨n, n1, j', n2Impl⟩, n', toNNRealSubmodule, powBoundInProof_3, addLePow⟩ := ce x.ar.1
  obtain ⟨pairIdentity, -, g1, g2, ⟨_, -, continuousLinearMapInProof⟩, -⟩ := prodEqZero.frob
  have subringInProof_8 : matrixInProof_4 δ *ᵥ z = z := submoduleIff (W := (matrixInProof_4 δ).mulVecLin.eqLocus .id).2 (fun a h => (matrixIdentity_8 δ a).trans (congrArg isAdicCompleteIdeal (g2 a h))) prodEqZero.tor.1.2.2
  have cm : Commute (ad D.L ℝ z) (matrixInProof_4 θ) := Algebra.commute_of_mem_adjoin_singleton_of_commute
    (kMembership (Rat.castHom ℝ) e1) ((AdicIndexBounds.NormNatCastEqOneIffPadicTheory.mapMatrixInProof (Rat.castHom ℝ) g1.1 z).trans (congrArg (ad D.L ℝ · * _) subringInProof_8)).symm
  obtain ⟨sep, -⟩ := id z prodEqZero.tor.1.1 θ n n' (p ^ j') e3Impl.1 cm.eq.symm
    (fun ω h => (Algebra.commute_of_mem_adjoin_singleton_of_commute e1 ((fullCondition_66 D).1 𝔱 δ (Submodule.ext fun b =>
      cenIff.trans (prodEqZero.tor.2.1 b).symm) ⟨(isUnit_iff_isUnit_det _).2 continuousLinearMapInProof.2.1.isUnit, g1.1⟩ g2 ω h).symm).eq.symm) n2Impl powBoundInProof_3 addLePow
  obtain ⟨β, 𝒮, hValuePos_27, hAevalEqDFunLike, hCardEqPolynomialIdentity, hCardEqPolynomialIdentity_2⟩ := small a2 w.hp.1 (yMemPts prodEqZero.tor.1.1).2 (by
    rw [mul_neg, neg_mul, ← mul_assoc, mul_assoc _ _ (matrixInProof_4 θ), ((Commute.one_left _).add_left ((cm.pow_left 2).smul_left 2)).eq, ← mul_assoc]
    exact congrArg (-(· * _)) ((AdicIndexBounds.NormNatCastEqOneIffPadicTheory.mapMatrixInProof (Rat.castHom ℝ) e3Impl.1).isKillingDistinct (mul_nonsing_inv _
      ((Rat.castHom ℝ).map_det θ ▸ n2Impl.2.1.isUnit.map _)))) sep n2Impl powBoundInProof_3 addLePow
  refine ⟨p, β, 𝒮, w.hp.1, pointSubmoduleLePow, hValuePos_27, ?_, hCardEqPolynomialIdentity, fun l _ P lp => ?_⟩
  · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at phiInProof
    refine h X _ _ _ _ _ _ _ _ _ _ x2Impl (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) ?_ (by linarith) (by rwa [Nat.cast_natAbs, Int.cast_abs]) (pow_mul X _ b ▸ t1) (addBound.trans (powMulPowLePowLeft powBoundInProof_2 c₁))
      (Real.log_le_self (by positivity)) phiInProof (by exact_mod_cast n1) (by exact_mod_cast toNNRealSubmodule) hAevalEqDFunLike
    exact_mod_cast a4Impl.trans (Nat.mul_le_mul_left _ (Subgroup.index_inf_le.trans (Nat.mul_le_mul (indexDistinct R M0).2 (by
      have := (Subgroup.relIndex_top_right _).trans (fullCondition_65 F).1
      exact this ▸ Subgroup.relIndex_le_of_le_right le_top (this ▸ finrank_pos.ne')))))
  have t := submoduleBound_3 D _ k₀ y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk prodEqZero
  obtain ⟨W, -, w1Impl, -, submoduleExpSym, -⟩ := t l lp
  obtain ⟨W', -, submoduleInProof_20, -, mvPolynomialEval, -⟩ := t 3 (by omega)
  obtain ⟨T, ε, v1, v2, v3, gLePow, isDedekindDomainHeightOneSpectrum, v6⟩ := hCardEqPolynomialIdentity_2 l P W lp w1Impl.1.1 w1Impl.2.1 w1Impl.2.2
  obtain ⟨m, o, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (indexDistinct R (pow_pos (Fact.out : l.Prime).pos 2)).1 (σ ^ (c * f))
  obtain ⟨m', o', A, q1Impl, q2Impl, q3Impl⟩ := canonicalHeightsPos logLeNatAbs P log h
  rw [← pow_mul, ← pow_mul] at q2Impl q3Impl
  replace q2Impl := nMemAdjoin (v6 _ (pow_mem (kMembership (Rat.castHom ℂ) e2) _) _ (semiconjByMatrix P.j submoduleExpSym (m * m'))) q2Impl
  have valuationBound := mBound_23 logLeNatAbs P (mBound_20 natDegreeBound ne oneLtValuation chartAtEqFderiv fullCondition_65 submoduleBound_3 x s hy R i.j hi hh ackBound_3 l P.j)
  rw [← uniformPoints_5 i.j oneLtValuation (monotoneLe_2 (dvd_mul_right _ _) m1) (mul_pos (mul_pos c0 pairIdentity) (mul_pos o o')), elimCard_6 _ submoduleInProof_20 mvPolynomialEval, ← elimCard_6 P.j w1Impl submoduleExpSym] at valuationBound
  rw [← (addBoundLieClosure_2 D y k₀ l P hi).2.2 k kkImpl inferInstance] at q1Impl valuationBound
  obtain ⟨⟨𝔢, U, de⟩, s1, s2, -⟩ := injectiveIdentity y hi.1
  obtain ⟨hu, constantCoeffEqAdd, -⟩ := addBoundLieClosure_2 D y k l P hi'
  obtain ⟨k1Impl, k2Impl, -⟩ := gen D y k l P hi' U 𝔢 de
  obtain ⟨divisorsInProof_3, z1Impl, z2Impl, powMemAddSubmonoid⟩ := xMemIntegralBound_3 hu constantCoeffEqAdd rfl k1Impl k2Impl s1 s2 q1Impl (v1.subringLinearMap q2Impl) fun b q => (valuationBound b q).trans (spectrumBound_2 q3Impl)
  exact ⟨ε, ⟨v2, v3, divisorsInProof_3, z1Impl, z2Impl, fun s q => isDedekindDomainHeightOneSpectrum _ (nMemAdjoin q2Impl (powMemAddSubmonoid s q))⟩, gLePow⟩
end PureShimura.BinaryPolynomialImpl.subringInProof_7
end
end
