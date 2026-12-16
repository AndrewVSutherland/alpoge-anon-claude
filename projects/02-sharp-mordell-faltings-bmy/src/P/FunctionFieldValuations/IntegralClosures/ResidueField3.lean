import P.FunctionFieldValuations.IntegralClosures.Count

noncomputable section
namespace Arithmetic.FunctionFieldValuations.ResidueFieldIsLocalRingTheory
open AlgebraicFunctionFields.V Module IsLocalRing
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

abbrev coreInProof_2 (c : SubringResidueFieldUnitData W f) : Type := (V : ↥(isReducedCompleteOrthogonal W f)) → ↥(pImpl (c.E V.1))

theorem bIdentity_36 {V : OrderEmbOfFinCondition L W} (b : AnalyticOnNhdSubfieldCondition L W) (e : b.1 = V) : ∃ P, b = ⟨V, P⟩ := by
  subst e
  exact ⟨b.2, rfl⟩

theorem finitePlaceLeOne (c : SubringResidueFieldUnitData W f) {b : AnalyticOnNhdSubfieldCondition L W} (hb : b.1 ∈ isReducedCompleteOrthogonal W f) {z : b.1.AlgebraicClosureMvPolynomialCarrier}
    (hz : z ∈ pImpl (c.E b.1)) : b.2.1 (z / b.1.polynomialIdentity (c.t (b.detLog f))) ≤ 1 := by
  have t0 : b.1.polynomialIdentity (c.t (b.detLog f)) ≠ 0 := b.1.polynomialIdentityIffValuation_2.2 (c.unit b hb)
  have hz' : b.2.1 z ≤ WithZero.exp (c.E b.1 b.2) := withZeroIff.1 hz b.2
  rw [c.closed b hb, valuationSubringInProof.valuationIdentity, neg_neg, WithZero.exp_log ((map_ne_zero _).2 t0)] at hz'
  rw [map_div₀]
  exact div_le_one_of_le₀ hz' zero_le

theorem depEqConstantCoeff {V : OrderEmbOfFinCondition L W} (P : valuationSubringInProof (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier) : P.ev 0 = 0 := P.optionEquivLeftEqAeval (by simp)

variable [IsAlgClosed (ResidueField W)] [∀ V : OrderEmbOfFinCondition L W, submoduleInProof_4 (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier]

theorem mvPolynomialIdentity_11 {V : OrderEmbOfFinCondition L W} (P : valuationSubringInProof (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier) {z : V.AlgebraicClosureMvPolynomialCarrier} (hz : P.1 z ≤ 1)
    (a : ResidueField W) : P.ev (algebraMap _ _ a * z) = a * P.ev z := by
  rw [P.searchProcedureMvPolynomial (algebraMapLeOne P a) hz, P.optionEquivLeftEqAeval (a := a) (by simp)]

theorem polynomialIdentityIdentity_67 (c : SubringResidueFieldUnitData W f) {b : AnalyticOnNhdSubfieldCondition L W} (hb : b.1 ∈ isReducedCompleteOrthogonal W f) (z z' : ↥(pImpl (c.E b.1))) :
    b.2.ev (((z + z' : ↥(pImpl (c.E b.1))) : b.1.AlgebraicClosureMvPolynomialCarrier) / b.1.polynomialIdentity (c.t (b.detLog f))) =
      b.2.ev ((z : b.1.AlgebraicClosureMvPolynomialCarrier) / b.1.polynomialIdentity (c.t (b.detLog f))) + b.2.ev ((z' : b.1.AlgebraicClosureMvPolynomialCarrier) / b.1.polynomialIdentity (c.t (b.detLog f))) := by
  rw [Submodule.coe_add, add_div]
  exact b.2.addIdentity_16 (finitePlaceLeOne c hb z.2) (finitePlaceLeOne c hb z'.2)

theorem polynomialIdentityIdentity_84 (c : SubringResidueFieldUnitData W f) {b : AnalyticOnNhdSubfieldCondition L W} (hb : b.1 ∈ isReducedCompleteOrthogonal W f) (a : ResidueField W)
    (z : ↥(pImpl (c.E b.1))) : b.2.ev (((a • z : ↥(pImpl (c.E b.1))) : b.1.AlgebraicClosureMvPolynomialCarrier) / b.1.polynomialIdentity (c.t (b.detLog f))) =
      a * b.2.ev ((z : b.1.AlgebraicClosureMvPolynomialCarrier) / b.1.polynomialIdentity (c.t (b.detLog f))) := by
  rw [Submodule.coe_smul, Algebra.smul_def, mul_div_assoc]
  exact mvPolynomialIdentity_11 _ (finitePlaceLeOne c hb z.2) a

def polynomialAlgebraicNumbers (c : SubringResidueFieldUnitData W f) {b : AnalyticOnNhdSubfieldCondition L W} (hb : b.1 ∈ isReducedCompleteOrthogonal W f) :
    ↥(pImpl (c.E b.1)) →ₗ[ResidueField W] ResidueField W where
  toFun z := b.2.ev ((z : b.1.AlgebraicClosureMvPolynomialCarrier) / b.1.polynomialIdentity (c.t (b.detLog f)))
  map_add' z z' := polynomialIdentityIdentity_67 c hb z z'
  map_smul' a z := polynomialIdentityIdentity_84 c hb a z

def residueFieldInProof_2 (c : SubringResidueFieldUnitData W f) (N : Finset (AnalyticOnNhdSubfieldCondition L W)) (hN : ∀ b ∈ N, b.1 ∈ isReducedCompleteOrthogonal W f) :
    coreInProof_2 c →ₗ[ResidueField W] (↥N → ResidueField W) :=
  LinearMap.pi fun b : ↥N => (polynomialAlgebraicNumbers c (hN _ b.2)).comp (LinearMap.proj (⟨b.1.1, hN _ b.2⟩ : ↥(isReducedCompleteOrthogonal W f)))

theorem residueFieldEqPolynomialIdentity (c : SubringResidueFieldUnitData W f) (N : Finset (AnalyticOnNhdSubfieldCondition L W)) (hN : ∀ b ∈ N, b.1 ∈ isReducedCompleteOrthogonal W f) (y : coreInProof_2 c)
    (b : ↥N) : residueFieldInProof_2 c N hN y b = b.1.2.ev ((y ⟨b.1.1, hN _ b.2⟩ : b.1.1.AlgebraicClosureMvPolynomialCarrier) / b.1.1.polynomialIdentity (c.t (b.1.detLog f))) :=
  rfl

variable [CharZero (ResidueField W)]

theorem vMemLinearMap (hJImpl : ExpSymSubmoduleValuationSubringData) (c : SubringResidueFieldUnitData W f) (N : Finset (AnalyticOnNhdSubfieldCondition L W)) (hN : ∀ b ∈ N, b.1 ∈ isReducedCompleteOrthogonal W f)
    (V : OrderEmbOfFinCondition L W) (hV : V ∈ isReducedCompleteOrthogonal W f)
    (hd : 2 * V.g - 1 + ((N.filter fun b => b.1 = V).card : ℤ) ≤ (c.E V).degree)
    (v : ↥N → ResidueField W) (hvImpl : ∀ b : ↥N, b.1.1 ≠ V → v b = 0) :
    v ∈ LinearMap.range (residueFieldInProof_2 c N hN) := by
  let cardOnePoint : Finset (valuationSubringInProof (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier) := N.preimage (fun P => (⟨V, P⟩ : AnalyticOnNhdSubfieldCondition L W))
    (fun _ _ _ _ e => eq_of_heq (Sigma.mk.inj_iff.1 e).2)
  have hNV : ∀ P, P ∈ cardOnePoint ↔ (⟨V, P⟩ : AnalyticOnNhdSubfieldCondition L W) ∈ N := fun P => Finset.mem_preimage
  let a : valuationSubringInProof (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier → ResidueField W := fun P =>
    if hP : P ∈ cardOnePoint then v ⟨⟨V, P⟩, (hNV P).1 hP⟩ else 0
  let tt : valuationSubringInProof (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier → V.AlgebraicClosureMvPolynomialCarrier := fun P => V.polynomialIdentity (c.t (AnalyticOnNhdSubfieldCondition.detLog ⟨V, P⟩ f))
  let α : valuationSubringInProof (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier → V.AlgebraicClosureMvPolynomialCarrier := fun P => if P ∈ cardOnePoint then algebraMap _ _ (a P) * tt P else 0
  let E' : Dv (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier := c.E V - ∑ P ∈ cardOnePoint, mvPolynomialEqAeval P
  have hptImpl : ∀ P ∈ cardOnePoint, c.E V P - 1 ≥ E' P := by
    intro P hP
    have : (mvPolynomialEqAeval P) P ≤ (∑ P' ∈ cardOnePoint, mvPolynomialEqAeval P') P := by
      rw [Finsupp.finsetSum_apply]
      exact Finset.single_le_sum (f := fun P' => (mvPolynomialEqAeval P') P)
        (fun P' _ => Finsupp.single_nonneg.2 zero_le_one P) hP
    rw [Finsupp.single_eq_same] at this
    simp only [E', Finsupp.sub_apply]
    omega
  have hSubLeSelfIdentity : E' ≤ c.E V := sub_le_self _ (Finset.sum_nonneg fun P _ => Finsupp.single_nonneg.2 zero_le_one)
  have hcard : cardOnePoint.card ≤ (N.filter fun b => b.1 = V).card :=
    Finset.card_le_card_of_injOn (fun P => (⟨V, P⟩ : AnalyticOnNhdSubfieldCondition L W))
      (fun P hP => Finset.mem_filter.2 ⟨(hNV P).1 hP, rfl⟩) (fun _ _ _ _ e => eq_of_heq (Sigma.mk.inj_iff.1 e).2)
  have hdegImpl : 2 * (genusImpl (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier : ℤ) - 1 ≤ E'.degree := by
    simp only [E', map_sub, map_sum, Finsupp.degree_single, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : V.g = genusImpl (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier := rfl
    omega
  have ht0Impl : ∀ P, tt P ≠ 0 := fun P => V.polynomialIdentityIffValuation_2.2 (c.unit ⟨V, P⟩ hV)
  have hclImpl : ∀ P, c.E V P = -P.valuationIdentity (tt P) := fun P => c.closed ⟨V, P⟩ hV
  have hα : α ∈ AdImpl (c.E V) := by
    intro P
    by_cases hP : P ∈ cardOnePoint
    · simp only [α, hP, ite_true]
      rw [hclImpl P, valuationSubringInProof.valuationIdentity, neg_neg, WithZero.exp_log ((map_ne_zero _).2 (ht0Impl P)), map_mul]
      exact mul_le_of_le_one_left' (algebraMapLeOne P _)
    · simp only [α, hP, ite_false, map_zero]
      exact zero_le
  obtain ⟨x, hx, hxE⟩ := (hJImpl (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier).2 (c.E V) E' hSubLeSelfIdentity hdegImpl α hα
  refine ⟨Pi.single ⟨V, hV⟩ ⟨x, hx⟩, funext ?_⟩
  rintro ⟨b0Impl, hb⟩
  rw [residueFieldEqPolynomialIdentity]
  by_cases e : b0Impl.1 = V
  · obtain ⟨P, rfl⟩ := bIdentity_36 b0Impl e
    have hP : P ∈ cardOnePoint := (hNV P).2 hb
    change P.ev (((Pi.single (M := fun V : ↥(isReducedCompleteOrthogonal W f) => ↥(pImpl (c.E V.1))) ⟨V, hV⟩ ⟨x, hx⟩ ⟨V, hV⟩ :
      ↥(pImpl (c.E V))) : V.AlgebraicClosureMvPolynomialCarrier) / tt P) = v ⟨⟨V, P⟩, hb⟩
    rw [Pi.single_eq_same]
    change P.ev (x / tt P) = v ⟨⟨V, P⟩, hb⟩
    have hva : a P = v ⟨⟨V, P⟩, hb⟩ := dite_eq_left hP
    rw [← hva]
    apply valuationSubringInProof.optionEquivLeftEqAeval
    have h1 : P.1 (α P - x) ≤ WithZero.exp (E' P) := hxE P
    simp only [α, hP, ite_true] at h1
    set z := algebraMap (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier (a P) * tt P - x with hz
    have e2 : x / tt P - algebraMap (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier (a P) = -(z / tt P) := by
      rw [hz]
      field_simp [ht0Impl P]
      ring
    rw [e2, Valuation.map_neg]
    by_cases z0 : z = 0
    · rw [z0, zero_div, map_zero]
      exact zero_lt_one
    · rw [P.subtypeIdentity z0, WithZero.exp_le_exp] at h1
      have h2 := hptImpl P hP
      rw [hclImpl P] at h2
      rw [← valuationSubringInProof.valuationIdentityPos _ (div_ne_zero z0 (ht0Impl P)), div_eq_mul_inv, valuationSubringInProof.orderIdentity_2 _ z0 (inv_ne_zero (ht0Impl P)),
        ← zpow_neg_one, valuationSubringInProof.valuationIdentityIdentity]
      linarith
  · rw [hvImpl ⟨b0Impl, hb⟩ e, Pi.single_eq_of_ne (fun h => e (congrArg Subtype.val h))]
    simp only [ZeroMemClass.coe_zero, zero_div]
    exact depEqConstantCoeff _

theorem vMemLinearMap_2 (hJImpl : ExpSymSubmoduleValuationSubringData) (c : SubringResidueFieldUnitData W f) (N : Finset (AnalyticOnNhdSubfieldCondition L W)) (hN : ∀ b ∈ N, b.1 ∈ isReducedCompleteOrthogonal W f)
    [Fintype ↥(isReducedCompleteOrthogonal W f)] (G : Set (OrderEmbOfFinCondition L W))
    (hG : ∀ V ∈ isReducedCompleteOrthogonal W f, V ∈ G → 2 * V.g - 1 + ((N.filter fun b => b.1 = V).card : ℤ) ≤ (c.E V).degree)
    (v : ↥N → ResidueField W) (hvImpl : ∀ b : ↥N, b.1.1 ∉ G → v b = 0) :
    v ∈ LinearMap.range (residueFieldInProof_2 c N hN) := by
  have e : v = ∑ V : ↥(isReducedCompleteOrthogonal W f), fun b : ↥N => if b.1.1 = V.1 then v b else 0 := by
    funext b
    rw [Finset.sum_apply, Finset.sum_eq_single (⟨b.1.1, hN _ b.2⟩ : ↥(isReducedCompleteOrthogonal W f))]
    · simp
    · intro V _ hNeInProof
      have : ¬ b.1.1 = V.1 := fun e => hNeInProof (Subtype.ext e.symm)
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [e]
  refine Submodule.sum_mem _ fun V _ => ?_
  by_cases hPolynomialNodeIdentity : V.1 ∈ G
  · exact vMemLinearMap hJImpl c N hN V.1 V.2 (hG _ V.2 hPolynomialNodeIdentity) _ (fun b hb => by simp [hb])
  · have : (fun b : ↥N => if b.1.1 = V.1 then v b else 0) = 0 := by
      funext b
      split_ifs with hb
      · exact hvImpl b (hb ▸ hPolynomialNodeIdentity)
      · rfl
    rw [this]
    exact Submodule.zero_mem _

end Arithmetic.FunctionFieldValuations.ResidueFieldIsLocalRingTheory
