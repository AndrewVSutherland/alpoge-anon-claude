import P.FunctionFieldValuations.GaussValuationExtensions.CenterInvariant

noncomputable section
namespace Arithmetic.FunctionFieldValuations.CoeAevalGenApplyValuationLeOneIffTheory
open AlgebraicFunctionFields.V IsLocalRing Polynomial IntermediateField Module

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} [IsAlgClosed K] [CharZero K]
  [submoduleInProof_4 K L] (h : ClosureContractData) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
include h hW

theorem algebraMapEqAeval_2 (hf : Transcendental K f) {y : L} {p : K[X]} (hp : TraceAevalCondition f y p) :
    (Algebra.trace K⟮f⟯ L y : L) = aeval f p := hp

theorem valuationLtOne_42 (hf : Transcendental K f) : ∀ y ∈ subringInProof_23 W.toSubring f, (∀ β ∈ subringInProof_23 W.toSubring f, ∀ p n,
    TraceAevalCondition f (y * β) p → W.valuation (p.coeff n) < 1) → ∀ V ∈ isReducedCompleteOrthogonal W f, V.V.valuation y < 1 := by
  intro y hy ht V hV
  haveI : FiniteDimensional K⟮f⟯ L := finiteDimensionalInProof hf
  have cl := h.closure K L W hW f hf
  refine valuationLtOne_74 (F := K⟮f⟯) V.V (fun q => by
    rw [← map_ratCast (algebraMap K L)]; exact (algebraMapMembership V _).2 (hW q)) (xMembership_25 h hW hf hy V hV) fun k hk => ?_
  have hA : y ^ (k - 1) ∈ subringInProof_23 W.toSubring f := pow_mem hy _
  obtain ⟨p, hp, hpW⟩ := cl.2.2.2.2.2.1 _ (mul_mem hy hA)
  have e : y * y ^ (k - 1) = y ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
  rw [IntermediateField.algebraMap_apply, ← e, algebraMapEqAeval_2 h hW hf hp]
  exact (valuationIff_27 h hW hf hV hpW).2 fun n => ht _ hA p n hp

theorem submoduleEqTop_2 (hf : Transcendental K f) (Λ : AbsoluteValueCastCondition W f) [Fintype (isReducedCompleteOrthogonal W f)] :
    Submodule.span K⟮f⟯ (Set.range Λ.b) = ⊤ := by
  classical
  haveI : FiniteDimensional K⟮f⟯ L := finiteDimensionalInProof hf
  have cl := h.closure K L W hW f hf
  by_contra hS
  obtain ⟨φ, hConstantCoeffEqZero, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hS)
  have hB := traceForm_nondegenerate K⟮f⟯ L
  set x := ((Algebra.traceForm K⟮f⟯ L).toDual hB).symm φ with hxdef
  have hx : ∀ z, Algebra.trace K⟮f⟯ L (x * z) = φ z := fun z => by
    rw [← Algebra.traceForm_apply, ← LinearMap.BilinForm.toDual_def hB, hxdef, LinearEquiv.apply_symm_apply]
  have x0 : x ≠ 0 := fun e => hConstantCoeffEqZero (by
    ext z; rw [LinearMap.zero_apply, ← hx z, e, zero_mul, map_zero])
  have startInProof : ∀ i, φ (Λ.b i) = 0 := fun i => hφ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨t, t0, ht, valueEqZero_27, hV0, h1⟩ := evalIff h hW cl.1 cl.2.1 x0
  obtain ⟨p, hp1, hCoeffMemComap⟩ := cl.2.2.2.2.2.2.1 (x / algebraMap K L t) ht
  set x' := aeval f p * (x / algebraMap K L t) with truncateInProof_7
  let g : K⟮f⟯ := aeval (AdjoinSimple.gen K f) p * (algebraMap K K⟮f⟯ t)⁻¹
  have hg : ∀ z, x' * z = g • (x * z) := fun z => by
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, IntermediateField.coe_mul,
      AdjoinSimple.coe_aeval_gen_apply, IntermediateField.coe_inv, IntermediateField.coe_algebraMap_apply, truncateInProof_7]
    ring
  have hx' : ∀ z, Algebra.trace K⟮f⟯ L (x' * z) = g * φ z := fun z => by
    rw [hg, LinearMap.map_smul, smul_eq_mul, hx]
  have hValuationIdentity_81 : valueEqZero_27.V.valuation x' = 1 := by rw [truncateInProof_7, Valuation.map_mul, hp1 valueEqZero_27 hV0, h1, one_mul]
  refine (valuationLtOne_42 h hW hf x' hCoeffMemComap ?_ valueEqZero_27 hV0).ne hValuationIdentity_81
  intro β hβ q n hq
  have hXMembershipIdentity_2 : ∀ V ∈ isReducedCompleteOrthogonal W f, β ∈ V.V := xMembership_25 h hW hf hβ
  have hμ : ∀ i : (Σ V : isReducedCompleteOrthogonal W f, Fin (Λ.d V)), (((Λ.c i.1).repr (i.1.1.polynomialIdentity β) i.2 : _) : i.1.1.AlgebraicClosureMvPolynomialCarrier) ∈
      (ResidueField W)⟮i.1.1.polynomialIdentity f⟯ := fun i => ((Λ.c i.1).repr (i.1.1.polynomialIdentity β) i.2).2
  choose r hGt_12 hRMembership_2 hrrImpl using fun i => polynomialIdentityIdentity_40 h hW i.1.2 (hμ i)
  set z := β - ∑ i, r i * Λ.b i with ratFunc_83
  have hValuationBoundIdentity : ∀ i, ∀ V ∈ isReducedCompleteOrthogonal W f, r i ∈ V.V := fun i V hV => xMembership_24 h hW hf (hGt_12 i) i.1.2 hV (hRMembership_2 i)
  have bV : ∀ i, ∀ V ∈ isReducedCompleteOrthogonal W f, Λ.b i ∈ V.V := fun i => xMembership_25 h hW hf (Λ.mem i)
  have hz : ∀ V ∈ isReducedCompleteOrthogonal W f, V.V.valuation z < 1 := by
    intro V hV
    have sV : ∑ i, r i * Λ.b i ∈ V.V := sum_mem fun i _ => V.V.mul_mem _ _ (hValuationBoundIdentity i V hV) (bV i V hV)
    refine (V.aevalAevalEqZero (sub_mem (hXMembershipIdentity_2 V hV) sV)).1 ?_
    rw [V.redIdentity (hXMembershipIdentity_2 V hV) sV, polynomialIdentityEqIsLocalRing _ _ _ fun i _ => V.V.mul_mem _ _ (hValuationBoundIdentity i V hV) (bV i V hV),
      Fintype.sum_sigma, Finset.sum_eq_single (⟨V, hV⟩ : isReducedCompleteOrthogonal W f), sub_eq_zero]
    · conv_lhs => rw [← (Λ.c ⟨V, hV⟩).sum_repr (V.polynomialIdentity β)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [V.polynomialIdentityIdentity (hValuationBoundIdentity _ V hV) (bV _ V hV), hrrImpl ⟨⟨V, hV⟩, j⟩, Algebra.smul_def]
      exact congrArg _ (Λ.self ⟨⟨V, hV⟩, j⟩).symm
    · intro V' _ hV'
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [V.polynomialIdentityIdentity (hValuationBoundIdentity _ V hV) (bV _ V hV), Λ.other ⟨V', j⟩ ⟨V, hV⟩ (Ne.symm hV'), mul_zero]
    · simp
  have hToDualDef : ∀ V ∈ isReducedCompleteOrthogonal W f, x' ∈ V.V := fun V hV => by
    rw [truncateInProof_7]; exact V.V.mul_mem _ _ ((V.V.valuation_le_one_iff _).1 (hp1 V hV).le) (ht V hV)
  have hsmImpl := valuationLtOne_58 h hW hf (x := x' * z) (fun V hV => valuationLtOne_46 V.V (hToDualDef V hV) (hz V hV)) hV0
  have htrImpl : Algebra.trace K⟮f⟯ L (x' * β) = Algebra.trace K⟮f⟯ L (x' * z) := by
    have e : x' * β = x' * z + ∑ i, (⟨r i, hGt_12 i⟩ : K⟮f⟯) • (x' * Λ.b i) := by
      simp only [ratFunc_83, Algebra.smul_def, IntermediateField.algebraMap_apply, mul_sub, Finset.mul_sum]
      have e2 : ∀ i, r i * (x' * Λ.b i) = x' * (r i * Λ.b i) := fun i => by ring
      simp only [e2, sub_add_cancel]
    rw [e, map_add, map_sum, add_eq_left]
    exact Finset.sum_eq_zero fun i _ => by rw [LinearMap.map_smul, hx', startInProof, mul_zero, smul_zero]
  obtain ⟨q', hq', hPolynomialConditionIdentity⟩ := cl.2.2.2.2.2.1 _ (mul_mem hCoeffMemComap hβ)
  have qq : q = q' := (transcendental_iff_injective.1 hf) ((algebraMapEqAeval_2 h hW hf hq).symm.trans (algebraMapEqAeval_2 h hW hf hq'))
  subst qq
  refine (valuationIff_27 h hW hf hV0 hPolynomialConditionIdentity).1 ?_ n
  rw [← algebraMapEqAeval_2 h hW hf hq, htrImpl]; exact hsmImpl

theorem cardEqIdeal (hf : Transcendental K f) (Λ : AbsoluteValueCastCondition W f) [Fintype (isReducedCompleteOrthogonal W f)] :
    Fintype.card (Σ V : isReducedCompleteOrthogonal W f, Fin (Λ.d V)) = finrank K⟮f⟯ L := by
  haveI : FiniteDimensional K⟮f⟯ L := finiteDimensionalInProof hf
  exact (finrank_eq_card_basis (Basis.mk (pEqZero h hW hf Λ) (submoduleEqTop_2 h hW hf Λ).ge)).symm

end Arithmetic.FunctionFieldValuations.CoeAevalGenApplyValuationLeOneIffTheory
