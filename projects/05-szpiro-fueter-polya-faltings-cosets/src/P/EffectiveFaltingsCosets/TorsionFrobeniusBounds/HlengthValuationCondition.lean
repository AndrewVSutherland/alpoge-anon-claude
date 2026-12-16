module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.ArithmeticActionMemH
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.ArithmeticActionGt
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.UMembership
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.FinrankLeG
public import P.EffectiveFaltingsCosets.FiniteRankCosets.PolynomialMembership

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Module MvPolynomial Arithmetic.V.EffectiveForm

namespace PointConditionGCondition

theorem polynomialCondition_11 {Φ : Polynomial ℤ} (h : PolynomialCondition_3 Φ) {c : ℕ} (hc : c ≠ 0) :
    PolynomialCondition_3 (c • Φ) := by
  intro j hj
  obtain ⟨a, b, r, hr, hab⟩ := h j hj
  refine ⟨a, (c : Polynomial ℤ) * b, c * r, mul_ne_zero (by exact_mod_cast hc) hr, ?_⟩
  rw [nsmul_eq_mul, Polynomial.C_mul, ← hab, Polynomial.C_eq_natCast]
  ring

theorem polynomialNatDegreeSmulLe {Φ : Polynomial ℤ} {e e' c : ℕ} (h : ValuationCoeffTaylorData e Φ) (he : e ≤ e')
    (hc : c * e ≤ e') :
    ValuationCoeffTaylorData e' (c • Φ) := by
  refine ⟨(Polynomial.natDegree_smul_le _ _).trans (h.1.trans he), fun i => ?_⟩
  rw [Polynomial.coeff_smul, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
  exact (Nat.mul_le_mul_left _ (h.2 i)).trans hc

end PointConditionGCondition

theorem hlengthValuationCondition : PointConditionGCondition := by
  intro isOfFinAddOrderInProof_5 hlength shiftInProof_6 G G' hJImpl hT hSubMemIdeal hTS hAevalNeZero_5 hPW hLogBound_47 schemeInProof_21 S g θ hA Ω _ _ _ _ _ _ P o ξ T Ψ F hFiniteDimensionalIdentity_6
      coreInProof_96
  classical
  have hG : ValuationCondition G := hJImpl.1
  have hL : Lift G G' := hJImpl.lift
  have hΛ : ∀ b, S.ω.Λ b = ∅ := hA.2.1
  have hS : S.GenCardCondition g θ := hA.1
  obtain ⟨V₁, hV₁, hMaxContactCoverDataIdentity⟩ := hAevalNeZero_5 S g θ hA
  obtain ⟨o', b', T', hδ⟩ := Ψ.sizeIdentity_3
  obtain ⟨subringIdentityColIdentity, e, he, hMulNeMulNeZero_4⟩ := LogForms.Point.existsPointSmul S.homogeneous (0 : S.G.Point S.E)
  obtain ⟨n, f, V₂, hn, hng, hV₂, hFixingSubgroup_9, hfe, hf⟩ := schemeInProof_21 S g θ hA Ω
      (P - Ψ.Q) o' b' T' Ψ.H hδ Ψ.hSupportMatrixEqH subringIdentityColIdentity e he hMulNeMulNeZero_4
  set constInProof_2 := G g + G g with constInProof_20
  obtain ⟨p, O, hp, hgp, resInProof_17, hpvImpl, hVdisj, hPl⟩ := hPW constInProof_2 S.k S.E (V₁ ∪ V₂) (hV₁.mvPolynomialNeAeval_2 hV₂)
  have hgood : S.MvPolynomialSubtypeCondition O := hMaxContactCoverDataIdentity O fun t ht => hVdisj t (Finset.mem_union_left _ ht)
  have hHVdisjIdentity : ∀ t ∈ V₂, t ∈ O := fun t ht => hVdisj t (Finset.mem_union_right _ ht)
  set g₃ := G constInProof_2 ^ 2 with hmonoInProof_3
  have hByIdentity_409 : g ≤ g₃ := by
    have h1 := hG.valuationStrictBound_2 g
    have h2 := hG.valuationStrictBound_2 constInProof_2
    have h3 : G constInProof_2 ≤ G constInProof_2 ^ 2 := Nat.le_self_pow two_ne_zero _
    omega
  have hPowEqPowLePowLeft_41 : p ^ 2 ≤ g₃ := Nat.pow_le_pow_left resInProof_17 2
  obtain ⟨V₃, hV₃, hMonoInProof_10⟩ := hTS S g₃ θ (hA.mono hByIdentity_409)
  set V : Finset S.E := Ψ.V ∪ (V₁ ∪ V₂) ∪ V₃ with hVdef
  set gVImpl := g + constInProof_2 + G g₃ with constInProof_21
  have hV : CardExceptionalCondition gVImpl V := (Ψ.constants.1.mvPolynomialNeAeval_2 (hV₁.mvPolynomialNeAeval_2 hV₂)).mvPolynomialNeAeval_2 hV₃
  obtain ⟨hFixingSubgroup_11, hNatDegreeIdentity_7⟩ := PointConditionGCondition.finiteDimensionalLeCard (k := S.k) hV
  have := hFiniteDimensionalIdentity_6
  let F₁ : IntermediateField S.k S.E := F ⊔ IntermediateField.adjoin S.k (V : Set S.E)
  obtain ⟨hIntermediateFieldAdjoin_6, hIntermediateFieldAdjoin_5⟩ := PointConditionGCondition.finiteDimensionalLeFinrank_6 F (IntermediateField.adjoin S.k
      (V : Set S.E))
  obtain ⟨⟨σ, hHcount, q, hq2Impl, hqp, hIdealIdentity_15⟩, hcountImpl⟩ := hPl F₁ hIntermediateFieldAdjoin_6
  set d := finrank ℚ S.k * finrank S.k F₁ with vecMulVecInProof_2
  obtain ⟨Φ₀, hMonoInProof_14, hMonoInProof_13, pointIsOfFinAddOrder⟩ := hSubMemIdeal S (g + p ^ d) θ (hA.mono
      (Nat.le_add_right _ _)) O hgood q σ hq2Impl
    (hqp.trans (Nat.le_add_left _ _)) hIdealIdentity_15
  have hFixingSubgroupIdentity : F₁.fixingSubgroup ≤ F.fixingSubgroup :=
      IntermediateField.fixingSubgroup_le le_sup_left
  have hFixingSubgroup : ∀ τ ∈ F₁.fixingSubgroup, ∀ t ∈ V, τ t = t := by
    intro τ hτ t ht
    have h := (mem_fixingSubgroup_iff _).1 hτ t
      ((le_sup_right : IntermediateField.adjoin S.k (V : Set S.E) ≤ F₁)
        (IntermediateField.subset_adjoin S.k _ (Finset.mem_coe.2 ht)))
    rwa [AlgEquiv.smul_def] at h
  have hFixingSubgroup_3 : ∀ τ ∈ F₁.fixingSubgroup, ∀ t ∈ Ψ.V, τ t = t := fun τ hτ t ht =>
    hFixingSubgroup τ hτ t (Finset.mem_union_left _ (Finset.mem_union_left _ ht))
  have hp2 : ∀ τ ∈ F₁.fixingSubgroup, ∀ u : S.G.Point S.E, p ^ 2 • u = 0 → S.arithmeticActionImpl τ u = u := by
    intro τ hτ u hu
    refine PointConditionCondition_5.arithmeticActionIdentity_94 S F₁ (fun y c hy hc l => ?_) hτ
    exact (le_sup_right : IntermediateField.adjoin S.k (V : Set S.E) ≤ F₁)
      (IntermediateField.subset_adjoin S.k _ (Finset.mem_coe.2 (Finset.mem_union_right _
        (hMonoInProof_10 (p ^ 2) u y c (pow_ne_zero 2 hp.ne_zero) hPowEqPowLePowLeft_41 hu hy hc l))))
  set A : Set (S.G.Point S.E) := {z | ∃ w, z.SrcCompatAevalIffTgtData w ∧ CharZeroIntermediateFieldCondition (G' g) ξ T w ∧
    ∃ m : ℕ, m ≠ 0 ∧ ∀ τ ∈ F.fixingSubgroup, S.arithmeticActionImpl τ (m • z) = m • z} with hAEqAdd
  have hArithmeticActionEqBy : ∀ τ ∈ F.fixingSubgroup, (∀ t ∈ Ψ.V, τ t = t) → ∀ z ∈ A, S.arithmeticActionImpl τ z ∈ A := by
    rintro τ hτ hCls_4 z ⟨w, hw, hgen, m, hm, mulRightInProof⟩
    obtain ⟨h1, h2⟩ := PointConditionGCondition.arithmeticActionGt_6 S Ψ.sized (fun x =>
        (Ψ.ofBasisInProof τ hCls_4 x).1) hw hgen
    refine ⟨_, h1, h2, m, hm, fun τ' hτ' => ?_⟩
    rw [← map_nsmul, mulRightInProof τ hτ]
    exact mulRightInProof τ' hτ'
  have hIsOfFinAddOrderEqBy : ∀ τ ∈ F.fixingSubgroup, ∀ z ∈ A, IsOfFinAddOrder (S.arithmeticActionImpl τ z - z) := by
    rintro τ hτ z ⟨-, -, -, m, hm, mulRightInProof⟩
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, Nat.pos_of_ne_zero hm, by
      rw [smul_sub, ← map_nsmul, mulRightInProof τ hτ, sub_self]⟩
  have hlev : G^[6] (G g₃) ≤ G' g := by
    have h1 : constInProof_2 ≤ G^[2] g := hG.add_memInProof (i := 1) le_rfl le_rfl
    have h2 : G g₃ ≤ G^[5] g := hG.powBoundInProof_4 (hG.derivIdealSheafIterate_pow_le (i := 3) (hG.powBoundInProof_4 h1)
      ((hG.powBoundInProof_7 g).trans' (by norm_num) |>.trans (hG.powLeSize (by norm_num) le_rfl)))
    exact hL.le (hG.powBoundInProof_32 6 h2) (by norm_num)
  have hsep : ∀ x ∈ A, ∀ x' ∈ A, ∀ u : S.G.Point S.E, p • u = 0 → x' - x - u ∈ Ψ.H → u ∈ Ψ.H := by
    rintro x ⟨w, hw, hgen, -⟩ x' ⟨w', hw', hgen', -⟩ u hpu hxu
    have hSizedIdentity_3 := PointConditionGCondition.xMemSupportMatrix S Ψ.sized hw' hgen'
    have hloc : x + u ∈ S.supportMatrix P := by
      have h := (S.supportMatrixIff P _).1 (Ψ.le (neg_mem hxu)) x' hSizedIdentity_3
      convert h using 1
      abel
    obtain ⟨bbImpl, -, hbbImpl⟩ := (LogForms.Point.repInProof u).interiorInProof
    have hc := (LogForms.Point.repInProof u).smul (inv_ne_zero hbbImpl)
    have hcb : ((u.1.rep bbImpl)⁻¹ • u.1.rep) bbImpl = 1 := by
      rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hbbImpl]
    have hpg : p ≤ g₃ := (Nat.le_self_pow two_ne_zero p).trans hPowEqPowLePowLeft_41
    have hcVImpl := hMonoInProof_10 p u _ bbImpl hp.ne_zero hpg hpu hc hcb
    have hstab := PointConditionGCondition.uMembership_13 S hG hT hLogBound_47 hS
      (hByIdentity_409.trans (hG.valuationStrictBound_2 g₃).le) Ψ.sized hw (hgen.mono hlev) hc (fun l => hV₃.2 _ (hcVImpl l)) hloc
    obtain ⟨hn0Impl, hIndex_8, hIndex_9⟩ := Ψ.index
    have hcop : Nat.Coprime p Ψ.n := by
      have := hG.valuationStrictBound_2 g
      exact (Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt hn0Impl (by omega))
    obtain ⟨a, c, hac⟩ := Nat.isCoprime_iff_coprime.2 hcop
    have key : u = a • (p • u) + c • (Ψ.n • u) := by
      conv_lhs => rw [← one_smul ℤ u, ← hac]
      rw [add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul]
    rw [key, hpu, smul_zero, zero_add]
    exact Ψ.H.zsmul_mem (hIndex_9 u hstab) c
  set I : Set (S.E ≃ₐ[S.k] S.E) := {τ | τ ∈ F₁.fixingSubgroup ∧ RootExplicitBoundsCondition O 1 τ} with hIdef
  have hinImpl : ∀ τ ∈ I, ∀ z ∈ A, S.arithmeticActionImpl τ z - z ∈ Ψ.H := by
    rintro τ ⟨fixingSubgroupInProof_4, hnposInProof⟩
    exact PointConditionGCondition.arithmeticActionMemH S isOfFinAddOrderInProof_5 hlength shiftInProof_6 hΛ hgood hp hpvImpl
        Ψ.divisibleImpl hnposInProof
      (fun b => (Ψ.ofBasisInProof τ (hFixingSubgroup_3 τ fixingSubgroupInProof_4) b).2) (hp2 τ fixingSubgroupInProof_4) (hArithmeticActionEqBy τ (hFixingSubgroupIdentity fixingSubgroupInProof_4) (hFixingSubgroup_3 τ fixingSubgroupInProof_4))
      (hIsOfFinAddOrderEqBy τ (hFixingSubgroupIdentity fixingSubgroupInProof_4)) hsep
  have hsetImpl : {γ | O.valuation (p : S.E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a, (∀ τ ∈ I,
      τ a = a) ∧ O.valuation a = γ} =
      {γ | O.valuation (p : S.E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a, (∀ τ ∈ F₁.fixingSubgroup,
          RootExplicitBoundsCondition O 1 τ → τ a = a) ∧
        O.valuation a = γ} := by
    ext γ
    constructor
    · rintro ⟨h1, h2, a, ha, h3⟩
      exact ⟨h1, h2, a, fun τ hτ hnposInProof => ha τ ⟨hτ, hnposInProof⟩, h3⟩
    · rintro ⟨h1, h2, a, ha, h3⟩
      exact ⟨h1, h2, a, fun τ hτ => ha τ hτ.1 hτ.2, h3⟩
  have valuationCondition_94 : ValuationCondition_17 O p I := by
    unfold ValuationCondition_17
    rw [hsetImpl]
    exact Set.finite_of_encard_le_coe hcountImpl
  have hKle : valuationCondition_94.toFinset.card ≤ d + 1 :=
    PointConditionGCondition.toFinsetLeN valuationCondition_94 (by rw [hsetImpl]; exact hcountImpl)
  have hOMembership_5 : ∀ l, e l ∈ O := fun l => hHVdisjIdentity _ (hFixingSubgroup_9 l).1
  let C : LiftCondition_5.EtaleCoordinates S O :=
    { o := subringIdentityColIdentity, e, mvPolynomialInProof_35 := he, pointInProof_5 := hMulNeMulNeZero_4, integral := hOMembership_5, add :=
        (hlength S O hgood).1 subringIdentityColIdentity e he hMulNeMulNeZero_4 hOMembership_5 }
  let R : LiftCondition_5.ValuationSubringEtaleCoordinatesMv S O :=
    ⟨C, n, f, Ψ.H, ⊤, hn, hfe, fun l α => hHVdisjIdentity _ ((hFixingSubgroup_9 l).2 α), le_top, fun p' _ => hf p'⟩
  have hnp : n < p := by have := hG.valuationStrictBound_2 g; omega
  have hunit : O.valuation (R.n : S.E) = 1 :=
    PointConditionCondition_5.valuationIdentity_21 O hp hpvImpl (Nat.not_dvd_of_pos_of_lt
        (Nat.pos_of_ne_zero hn) hnp)
  have hI : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l := by
    rintro τ ⟨hτ, -⟩
    have hMemUnionLeftIdentity_13 : ∀ t ∈ V₂, t ∈ V := fun t ht => Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_union_right _ ht))
    exact ⟨fun l m => hFixingSubgroup τ hτ _ (hMemUnionLeftIdentity_13 _ ((hFixingSubgroup_9 l).2 m)), fun l => hFixingSubgroup τ hτ _ (hMemUnionLeftIdentity_13 _
        (hFixingSubgroup_9 l).1)⟩
  have hFinrankEqMulLeMul : finrank S.k F₁ ≤ g * gVImpl ^ gVImpl := hIntermediateFieldAdjoin_5.trans (Nat.mul_le_mul coreInProof_96 hNatDegreeIdentity_7)
  have hdle : d ≤ g * (g * gVImpl ^ gVImpl) :=
    Nat.mul_le_mul (PointConditionGCondition.finrankLeG hS) hFinrankEqMulLeMul
  have b1Impl : constInProof_2 ≤ G^[2] g := hG.add_memInProof (i := 1) le_rfl le_rfl
  have b2Impl : G constInProof_2 ≤ G^[3] g := hG.powBoundInProof_4 b1Impl
  have b3Impl : g₃ ≤ G^[4] g := hG.derivIdealSheafIterate_pow_le (i := 3) b2Impl
    ((hG.powBoundInProof_7 g).trans' (by norm_num) |>.trans (hG.powLeSize (by norm_num) le_rfl))
  have b4Impl : G g₃ ≤ G^[5] g := hG.powBoundInProof_4 b3Impl
  have pointSubmoduleLePow : g + constInProof_2 ≤ G^[5] g := hG.up (hG.add_memInProof (i := 2) (hG.bLePow 2 g) b1Impl) (by norm_num)
  have phiInProof : gVImpl ≤ G^[6] g := hG.add_memInProof pointSubmoduleLePow b4Impl
  have phiInProof_2 : gVImpl ^ gVImpl ≤ G^[7] g := hG.derivIdealSheafIterate_pow_le phiInProof phiInProof
  have aclInProof : g * gVImpl ^ gVImpl ≤ G^[8] g := hG.mulLeMax (hG.up (hG.bLePow 7 g) le_rfl) phiInProof_2
  have reindexFromBlocks : d ≤ G^[9] g := hdle.trans (hG.mulLeMax (hG.bLePow 8 g) aclInProof)
  have hMulEqMulLeMul_2 : p ^ d ≤ G^[10] g := hG.derivIdealSheafIterate_pow_le (hG.up (resInProof_17.trans b2Impl) (by norm_num)) reindexFromBlocks
  have artinLSeriesFilter_4 : G (g + p ^ d) ≤ G^[12] g := hG.powBoundInProof_4 (hG.add_memInProof (hG.bLePow 10 g) hMulEqMulLeMul_2)
  have valueEqZero_94 : p ^ valuationCondition_94.toFinset.card ≤ G^[11] g := by
    have h1 : 1 ≤ G^[9] g := by have := hG.addLeMax 9 g; omega
    exact (Nat.pow_le_pow_right hp.pos hKle).trans
      (hG.derivIdealSheafIterate_pow_le (i := 10) (hG.up (resInProof_17.trans b2Impl) (by norm_num)) (hG.add_memInProof reindexFromBlocks h1))
  have matrixInProof_154 : n * p ^ valuationCondition_94.toFinset.card ≤ G^[12] g :=
    hG.mulLeMax (hG.up (show n ≤ G^[1] g from hng) (by norm_num)) (hG.up valueEqZero_94 (by norm_num))
  refine ⟨V, σ, (R.n * p ^ valuationCondition_94.toFinset.card) • Φ₀, hV.mono (hL.le phiInProof (by norm_num)),
    fun t ht => Finset.mem_union_left _ (Finset.mem_union_left _ ht), hFixingSubgroupIdentity hHcount, hFixingSubgroup σ hHcount, ?_,
        ?_, ?_⟩
  · exact PointConditionGCondition.polynomialCondition_11 hMonoInProof_14 (mul_ne_zero hn
      (pow_ne_zero _ hp.ne_zero))
  · exact PointConditionGCondition.polynomialNatDegreeSmulLe hMonoInProof_13 (hL.le artinLSeriesFilter_4 (by norm_num)) (hL.le
      (hG.mulLeMax matrixInProof_154 artinLSeriesFilter_4) (by norm_num))
  · intro x w m hxw hgen hm hfix τ hFixingSubgroupEqIntermediateField hCls_4
    have hx : x ∈ A := ⟨w, hxw, hgen, m, hm, hfix⟩
    have hMemUnionLeftIdentity_12 : ∀ t ∈ Ψ.V, τ t = t := fun t ht => hCls_4 t (Finset.mem_union_left _
        (Finset.mem_union_left _ ht))
    exact PointConditionGCondition.polynomialMembership S isOfFinAddOrderInProof_5 hlength hgood hp hpvImpl R rfl hunit I hI valuationCondition_94 σ Φ₀
        pointIsOfFinAddOrder
      (hArithmeticActionEqBy σ (hFixingSubgroupIdentity hHcount) (hFixingSubgroup_3 σ hHcount)) hinImpl hx (hArithmeticActionEqBy τ hFixingSubgroupEqIntermediateField hMemUnionLeftIdentity_12 x hx) (hIsOfFinAddOrderEqBy τ hFixingSubgroupEqIntermediateField x hx)

end Corollaries.LogCotangent
