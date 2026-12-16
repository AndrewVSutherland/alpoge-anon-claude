import P.FunctionFieldValuations.GaussValuationExtensions.CardEqIdeal

noncomputable section
namespace Arithmetic.FunctionFieldValuations.CoeAevalGenApplyValuationLeOneIffTheory
open AlgebraicFunctionFields.V IsLocalRing Polynomial IntermediateField Module

theorem detMemS_4 {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (S : Subring R) (M : Matrix ι ι R)
    (hM : ∀ i j, M i j ∈ S) : M.det ∈ S := by
  rw [Matrix.det_apply]
  exact sum_mem fun σ _ => by rw [Units.smul_def]; exact zsmul_mem (prod_mem fun i _ => hM _ _) _

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem traceEqRepr (β : Basis ι K⟮f⟯ L) (hB : (Algebra.traceForm K⟮f⟯ L).Nondegenerate) (a : ι) (w : L) :
    Algebra.trace K⟮f⟯ L ((Algebra.traceForm K⟮f⟯ L).dualBasis hB β a * w) = β.repr w a := by
  conv_lhs => rw [← β.sum_repr w]
  rw [Finset.mul_sum, map_sum]
  simp_rw [mul_smul_comm, LinearMap.map_smul, ← Algebra.traceForm_apply, LinearMap.BilinForm.apply_dualBasis_left]
  simp

variable [IsAlgClosed K] [CharZero K] [submoduleInProof_4 K L] (h : ClosureContractData) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem dualExactsMem (hf : Transcendental K f) (β : Basis ι K⟮f⟯ L) (β' : ι → L)
    (hSpanGtWithLp : ∀ a w, Algebra.trace K⟮f⟯ L (β' a * w) = β.repr w a)
    (hcoImpl : ∀ x, (∀ V ∈ isReducedCompleteOrthogonal W f, x ∈ V.V) → ∀ a, ∀ V ∈ isReducedCompleteOrthogonal W f, (β.repr x a : L) ∈ V.V)
    (a : ι) :
    ∀ V ∈ isReducedCompleteOrthogonal W f, β' a ∈ V.V := by
  classical
  have cl := h.closure K L W hW f hf
  by_contra hc
  push_neg at hc
  obtain ⟨Vleft, hV1, hy1⟩ := hc
  have y0Impl : β' a ≠ 0 := fun e => hy1 (e ▸ Vleft.V.zero_mem)
  obtain ⟨t, t0, ht, valueEqZero_27, hV0, h1⟩ := evalIff h hW cl.1 cl.2.1 y0Impl
  have tendstoGtCoeff : W.valuation t⁻¹ < 1 := by
    refine (valuationIffIsLocalRing W (inv_ne_zero t0)).2 ?_
    rw [inv_inv]; intro mapDomainEqDegree; apply hy1
    have := Vleft.V.mul_mem _ _ (ht Vleft hV1) ((algebraMapMembership Vleft t).2 mapDomainEqDegree)
    rwa [div_mul_cancel₀ _ ((_root_.map_ne_zero (algebraMap K L)).2 t0)] at this
  obtain ⟨p, hp1, hCoeffMemComap⟩ := cl.2.2.2.2.2.2.1 (β' a / algebraMap K L t) ht
  set y' := aeval f p * (β' a / algebraMap K L t) with depInProof_148
  have hValuationIdentity_120 : valueEqZero_27.V.valuation y' = 1 := by rw [depInProof_148, Valuation.map_mul, hp1 valueEqZero_27 hV0, h1, one_mul]
  refine (valuationLtOne_42 h hW hf y' hCoeffMemComap ?_ valueEqZero_27 hV0).ne hValuationIdentity_120
  intro b hb q n hq
  obtain ⟨q', hq', hPolynomialConditionIdentity⟩ := cl.2.2.2.2.2.1 _ (mul_mem hCoeffMemComap hb)
  have qq : q = q' :=
    (transcendental_iff_injective.1 hf) ((algebraMapEqAeval_2 h hW hf hq).symm.trans (algebraMapEqAeval_2 h hW hf hq'))
  subst qq
  refine (valuationIff_27 h hW hf hV0 hPolynomialConditionIdentity).1 ?_ n
  rw [← algebraMapEqAeval_2 h hW hf hq]
  have e0 : y' * b = (aeval (AdjoinSimple.gen K f) p * algebraMap K K⟮f⟯ t⁻¹) • (β' a * b) := by
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, IntermediateField.coe_mul,
      AdjoinSimple.coe_aeval_gen_apply, IntermediateField.coe_algebraMap_apply, depInProof_148, map_inv₀]
    ring
  rw [e0, LinearMap.map_smul, hSpanGtWithLp, smul_eq_mul, IntermediateField.coe_mul, IntermediateField.coe_mul,
    AdjoinSimple.coe_aeval_gen_apply, IntermediateField.coe_algebraMap_apply, mul_comm (aeval f p), mul_assoc]
  exact valuationLtOne_17 valueEqZero_27.V ((valuationIff_14 valueEqZero_27 _).2 tendstoGtCoeff) (valueEqZero_27.V.mul_mem _ _
    ((valueEqZero_27.V.valuation_le_one_iff _).1 (hp1 valueEqZero_27 hV0).le) (hcoImpl b (xMembership_25 h hW hf hb) a valueEqZero_27 hV0))

theorem valuationEqOne_91 (hf : Transcendental K f) (β : Basis ι K⟮f⟯ L) (hSubringMembership_2 : ∀ a, β a ∈ subringInProof_23 W.toSubring f)
    (hcoImpl : ∀ x, (∀ V ∈ isReducedCompleteOrthogonal W f, x ∈ V.V) → ∀ a, ∀ V ∈ isReducedCompleteOrthogonal W f, (β.repr x a : L) ∈ V.V) :
    ∀ V ∈ isReducedCompleteOrthogonal W f,
      V.V.valuation ((Matrix.of fun a c => Algebra.trace K⟮f⟯ L (β a * β c)).det : L) = 1 := by
  classical
  haveI : FiniteDimensional K⟮f⟯ L := finiteDimensionalInProof hf
  have hB := traceForm_nondegenerate K⟮f⟯ L
  obtain ⟨β', hSpanGtWithLp⟩ : ∃ β' : ι → L, ∀ a w, Algebra.trace K⟮f⟯ L (β' a * w) = β.repr w a :=
    ⟨_, traceEqRepr β hB⟩
  have MvPolynomialAlgebraicIndependent_4 : (Matrix.of fun a c => Algebra.trace K⟮f⟯ L (β a * β c)) *
      (Matrix.of fun a c => Algebra.trace K⟮f⟯ L (β' a * β' c)) = 1 := by
    refine Matrix.ext fun a c => ?_
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    have e3Impl : β' c = ∑ b, Algebra.trace K⟮f⟯ L (β' b * β' c) • β b := by
      simp_rw [hSpanGtWithLp]; exact (β.sum_repr (β' c)).symm
    calc ∑ b, Algebra.trace K⟮f⟯ L (β a * β b) * Algebra.trace K⟮f⟯ L (β' b * β' c) =
        Algebra.trace K⟮f⟯ L (β a * β' c) := by
          conv_rhs => rw [e3Impl]
          rw [Finset.mul_sum, map_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [mul_smul_comm, LinearMap.map_smul, smul_eq_mul, mul_comm]
      _ = if a = c then 1 else 0 := by rw [mul_comm, hSpanGtWithLp, β.repr_self, Finsupp.single_apply]
  intro V hV
  have mvPolynomialInProof_44 : ∀ a, β' a ∈ V.V := fun a => dualExactsMem h hW hf β β' hSpanGtWithLp hcoImpl a V hV
  have bV : ∀ a, β a ∈ V.V := fun a => xMembership_25 h hW hf (hSubringMembership_2 a) V hV
  have mem : ∀ y : ι → L, (∀ a, ∀ V ∈ isReducedCompleteOrthogonal W f, y a ∈ V.V) →
      (((Matrix.of fun a c => Algebra.trace K⟮f⟯ L (y a * y c)).det : K⟮f⟯) : L) ∈ V.V := by
    intro y hy
    rw [← IntermediateField.algebraMap_apply, RingHom.map_det]
    exact detMemS_4 V.V.toSubring _ fun a c => traceMembership h hW hf
      (fun V' hV' => V'.V.mul_mem _ _ (hy a V' hV') (hy c V' hV')) hV
  have h1 := congrArg (fun x : K⟮f⟯ => V.V.valuation (x : L)) (congrArg Matrix.det MvPolynomialAlgebraicIndependent_4)
  simp only [Matrix.det_mul, Matrix.det_one, IntermediateField.coe_mul, IntermediateField.coe_one,
    Valuation.map_mul, Valuation.map_one] at h1
  have mG := mem β fun a V' hV' => xMembership_25 h hW hf (hSubringMembership_2 a) V' hV'
  have logInProof_21 := mem β' fun a V' hV' => dualExactsMem h hW hf β β' hSpanGtWithLp hcoImpl a V' hV'
  refine le_antisymm ((V.V.valuation_le_one_iff _).2 mG) ?_
  calc (1 : _) = _ := h1.symm
    _ ≤ _ := mul_le_of_le_one_right' ((V.V.valuation_le_one_iff _).2 logInProof_21)

end Arithmetic.FunctionFieldValuations.CoeAevalGenApplyValuationLeOneIffTheory
