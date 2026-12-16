import P.FunctionFieldValuations.GaussValuationExtensions.TNeAlgebraMap

noncomputable section
namespace Arithmetic.FunctionFieldValuations.CoeAevalGenApplyValuationLeOneIffTheory
open AlgebraicFunctionFields.V IsLocalRing Polynomial IntermediateField Module

variable {K L : Type} [Field K] [Field L] [Algebra K L]

structure AbsoluteValueCastCondition (W : ValuationSubring K) (f : L) where
  d : isReducedCompleteOrthogonal W f → ℕ
  rank : ∀ V, d V = finrank ((ResidueField W)⟮V.1.polynomialIdentity f⟯) V.1.AlgebraicClosureMvPolynomialCarrier
  c : ∀ V : isReducedCompleteOrthogonal W f, Basis (Fin (d V)) ((ResidueField W)⟮V.1.polynomialIdentity f⟯) V.1.AlgebraicClosureMvPolynomialCarrier
  b : (Σ V : isReducedCompleteOrthogonal W f, Fin (d V)) → L
  mem : ∀ i, b i ∈ subringInProof_23 W.toSubring f
  self : ∀ i : (Σ V : isReducedCompleteOrthogonal W f, Fin (d V)), i.1.1.polynomialIdentity (b i) = c i.1 i.2
  other : ∀ (i : Σ V : isReducedCompleteOrthogonal W f, Fin (d V)) (V : isReducedCompleteOrthogonal W f), V ≠ i.1 → V.1.polynomialIdentity (b i) = 0

variable {W : ValuationSubring K} [IsAlgClosed K] [CharZero K] [submoduleInProof_4 K L] (h : ClosureContractData)
  (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
include h hW

theorem xMembership_25 (hf : Transcendental K f) {x : L} (hx : x ∈ subringInProof_23 W.toSubring f) : ∀ V ∈ isReducedCompleteOrthogonal W f, x ∈ V.V :=
  (((h.closure K L W hW f hf).2.2.2.2.1 x).1 hx).2

theorem basicClosure (hf : Transcendental K f) : Nonempty (AbsoluteValueCastCondition W f) := by
  classical
  have hb := h.basic K L W hW
  have cl := h.closure K L W hW f hf
  haveI : IsAlgClosed (ResidueField W) := hb.1
  have fd : ∀ V : isReducedCompleteOrthogonal W f, FiniteDimensional ((ResidueField W)⟮V.1.polynomialIdentity f⟯) V.1.AlgebraicClosureMvPolynomialCarrier := fun V => by
    haveI := (hb.2.2.1 V.1).1
    exact finiteDimensionalInProof (((hb.2.2.1 V.1).2.2.1 f).1 V.2)
  let d := fun V : isReducedCompleteOrthogonal W f => finrank ((ResidueField W)⟮V.1.polynomialIdentity f⟯) V.1.AlgebraicClosureMvPolynomialCarrier
  let c := fun V : isReducedCompleteOrthogonal W f => Module.finBasis ((ResidueField W)⟮V.1.polynomialIdentity f⟯) V.1.AlgebraicClosureMvPolynomialCarrier
  choose x hx using fun i : (Σ V : isReducedCompleteOrthogonal W f, Fin (d V)) =>
    cl.2.2.2.2.2.2.2.2 (Function.update (0 : ∀ V : OrderEmbOfFinCondition L W, V.AlgebraicClosureMvPolynomialCarrier) i.1.1 (c i.1 i.2))
  choose p hp1 hCoeffMemComap using fun i => cl.2.2.2.2.2.2.1 (x i) fun V hV => (hx i V hV).1
  have hw : ∀ i : (Σ V : isReducedCompleteOrthogonal W f, Fin (d V)), i.1.1.polynomialIdentity (aeval f (p i)) ≠ 0 := fun i =>
    OrderEmbOfFinCondition.polynomialIdentityIffValuation_2 _ |>.2 (hp1 i _ i.1.2)
  have hwmImpl : ∀ i : (Σ V : isReducedCompleteOrthogonal W f, Fin (d V)), i.1.1.polynomialIdentity (aeval f (p i)) ∈ (ResidueField W)⟮i.1.1.polynomialIdentity f⟯ :=
    fun i => polynomialIdentityMemResidueField_2 h hW i.1.2 ((aevalMemValuationSubring h hW i.1.2 _).1 ((i.1.1.V.valuation_le_one_iff _).1 (hp1 i _ i.1.2).le))
  let w : ∀ V : isReducedCompleteOrthogonal W f, Fin (d V) → ((ResidueField W)⟮V.1.polynomialIdentity f⟯)ˣ := fun V j =>
    Units.mk0 ⟨_, hwmImpl ⟨V, j⟩⟩ fun e => hw ⟨V, j⟩ (congrArg Subtype.val e)
  refine ⟨⟨d, fun _ => rfl, fun V => (c V).unitsSMul (w V), fun i => aeval f (p i) * x i, hCoeffMemComap, fun i => ?_,
    fun i V hV => ?_⟩⟩
  · have hm := (i.1.1.V.valuation_le_one_iff _).1 (hp1 i _ i.1.2).le
    rw [i.1.1.polynomialIdentityIdentity hm (hx i _ i.1.2).1, (hx i _ i.1.2).2, Function.update_self, Basis.unitsSMul_apply,
      Units.smul_def, Algebra.smul_def, IntermediateField.algebraMap_apply, Units.val_mk0]
  · have hm := (V.1.V.valuation_le_one_iff _).1 (hp1 i _ V.2).le
    rw [V.1.polynomialIdentityIdentity hm (hx i _ V.2).1, (hx i _ V.2).2, Function.update_of_ne (fun e => hV (Subtype.ext e)),
      Pi.zero_apply, mul_zero]

theorem centerInvariant (hf : Transcendental K f) (Λ : AbsoluteValueCastCondition W f) [Fintype (isReducedCompleteOrthogonal W f)]
    {a : (Σ V : isReducedCompleteOrthogonal W f, Fin (Λ.d V)) → L} (ha : ∀ i, a i ∈ K⟮f⟯) (hNeInProof : ∃ i, a i ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ (∀ i, ∀ V ∈ isReducedCompleteOrthogonal W f, a i / algebraMap K L t ∈ V.V) ∧
      ∃ V ∈ isReducedCompleteOrthogonal W f, V.V.valuation (∑ i, a i / algebraMap K L t * Λ.b i) = 1 := by
  classical
  obtain ⟨t, t0, ht, ⟨⟨V, hV⟩, j0Impl⟩, _, h1⟩ := tNeAlgebraMap_2 h hW hf ha hNeInProof
  refine ⟨t, t0, ht, V, hV, ?_⟩
  have bV : ∀ i, Λ.b i ∈ V.V := fun i => xMembership_25 h hW hf (Λ.mem i) V hV
  have sV : ∀ i, a i / algebraMap K L t ∈ V.V := fun i => ht i V hV
  let μ : Fin (Λ.d ⟨V, hV⟩) → (ResidueField W)⟮V.polynomialIdentity f⟯ := fun j =>
    ⟨V.polynomialIdentity (a ⟨⟨V, hV⟩, j⟩ / algebraMap K L t),
      polynomialIdentityMemResidueField h hW hf hV (div_mem (ha _) (IntermediateField.algebraMap_mem _ _)) (sV _)⟩
  have hred : V.polynomialIdentity (∑ i, a i / algebraMap K L t * Λ.b i) = ∑ j, μ j • Λ.c ⟨V, hV⟩ j := by
    rw [polynomialIdentityEqIsLocalRing _ _ _ fun i _ => V.V.mul_mem _ _ (sV i) (bV i), Fintype.sum_sigma,
      Finset.sum_eq_single (⟨V, hV⟩ : isReducedCompleteOrthogonal W f)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [V.polynomialIdentityIdentity (sV _) (bV _), Algebra.smul_def]
      exact congrArg _ (Λ.self ⟨⟨V, hV⟩, j⟩)
    · intro V' _ hV'
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [V.polynomialIdentityIdentity (sV _) (bV _), Λ.other ⟨V', j⟩ ⟨V, hV⟩ (Ne.symm hV'), mul_zero]
    · simp
  refine V.polynomialIdentityIffValuation_2.1 fun e => ?_
  rw [hred] at e
  have := Fintype.linearIndependent_iff.1 (Λ.c ⟨V, hV⟩).linearIndependent μ e j0Impl
  exact V.polynomialIdentityIffValuation_2.2 (h1 V hV) (congrArg Subtype.val this)

theorem pEqZero (hf : Transcendental K f) (Λ : AbsoluteValueCastCondition W f) [Fintype (isReducedCompleteOrthogonal W f)] :
    LinearIndependent K⟮f⟯ Λ.b := by
  classical
  refine Fintype.linearIndependent_iff.2 fun g hg i => by_contra fun hi => ?_
  obtain ⟨t, t0, _, V, _, h1⟩ := centerInvariant h hW hf Λ (a := fun i => (g i : L)) (fun i => (g i).2)
    ⟨i, fun e => hi (Subtype.ext e)⟩
  have : ∑ i, (g i : L) / algebraMap K L t * Λ.b i = (algebraMap K L t)⁻¹ * ∑ i, g i • Λ.b i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply]; ring
  rw [this, hg, mul_zero, map_zero] at h1
  exact zero_ne_one h1

theorem imLmEqReLm (hf : Transcendental K f) (Λ : AbsoluteValueCastCondition W f) [Fintype (isReducedCompleteOrthogonal W f)]
    {a : (Σ V : isReducedCompleteOrthogonal W f, Fin (Λ.d V)) → L} (ha : ∀ i, a i ∈ K⟮f⟯)
    (hx : ∀ V ∈ isReducedCompleteOrthogonal W f, ∑ i, a i * Λ.b i ∈ V.V) : ∀ i, ∀ V ∈ isReducedCompleteOrthogonal W f, a i ∈ V.V := by
  classical
  by_contra hc
  push_neg at hc
  obtain ⟨i1Impl, Vleft, hV1, hi1⟩ := hc
  obtain ⟨t, t0, ht, V, hV, h1⟩ := centerInvariant h hW hf Λ ha ⟨i1Impl, fun e => hi1 (e ▸ Vleft.V.zero_mem)⟩
  have rangeIdentity_4 : t ∉ W := fun mapDomainEqDegree => hi1 (by
    have := Vleft.V.mul_mem _ _ (ht i1Impl Vleft hV1) ((algebraMapMembership Vleft t).2 mapDomainEqDegree)
    rwa [div_mul_cancel₀ _ ((_root_.map_ne_zero (algebraMap K L)).2 t0)] at this)
  have tendstoGtCoeff : W.valuation t⁻¹ < 1 := (valuationIffIsLocalRing W (inv_ne_zero t0)).2 (by rwa [inv_inv])
  have : ∑ i, a i / algebraMap K L t * Λ.b i = (∑ i, a i * Λ.b i) * algebraMap K L t⁻¹ := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_inv₀]; ring
  rw [this] at h1
  have := valuationLtOne_46 V.V (hx V hV) ((valuationIff_14 V _).2 tendstoGtCoeff)
  rw [h1] at this; exact lt_irrefl _ this

end Arithmetic.FunctionFieldValuations.CoeAevalGenApplyValuationLeOneIffTheory
