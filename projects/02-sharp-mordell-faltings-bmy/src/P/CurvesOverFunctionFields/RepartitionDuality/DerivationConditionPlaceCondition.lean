import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct
import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition

namespace Arithmetic.FunctionFieldCurves

open scoped Classical TensorProduct

namespace BaseChangeEqLtensorProductLeftAlgTheory

variable {k F k' F' : Type} [Field k] [Field F] [Field k'] [Field F'] [Algebra k F]
  [Algebra k' F'] [Algebra F F']

private noncomputable def fixCut_2
    (h : ∀ P : PlaceImpl k F, ∃! P' : PlaceImpl k' F', P'.R.comap (algebraMap F F') = P.R)
    (P : PlaceImpl k F) : PlaceImpl k' F' :=
  (h P).exists.choose

variable (h : ∀ P : PlaceImpl k F, ∃! P' : PlaceImpl k' F', P'.R.comap (algebraMap F F') = P.R)

private theorem fixCutIdentity (P : PlaceImpl k F) :
    (fixCut_2 h P).R.comap (algebraMap F F') = P.R :=
  (h P).exists.choose_spec

private theorem fixCutIdentity_3 {P : PlaceImpl k F} {P' : PlaceImpl k' F'}
    (hP : P'.R.comap (algebraMap F F') = P.R) : P' = fixCut_2 h P :=
  (h P).unique hP (fixCutIdentity h P)

private theorem injectiveFixCut [IrreducibleSubmoduleCondition k F] : Function.Injective (fixCut_2 h) := by
  intro P Q hPQ
  apply PlaceImpl.pEqQ
  rw [← fixCutIdentity h P, ← fixCutIdentity h Q, hPQ]

private noncomputable def mapDomainFixCut (E : EqnLocallyOpensToBaseData k F) : EqnLocallyOpensToBaseData k' F' :=
  E.mapDomain (fixCut_2 h)

private theorem fixCutIdentity_2 [IrreducibleSubmoduleCondition k F] (E : EqnLocallyOpensToBaseData k F) (P : PlaceImpl k F) :
    mapDomainFixCut h E (fixCut_2 h P) = E P :=
  Finsupp.mapDomain_apply_of_injective (injectiveFixCut h) E P

private theorem valueEqZero_1211 (E : EqnLocallyOpensToBaseData k F) {P' : PlaceImpl k' F'}
    (hP' : ∀ P : PlaceImpl k F, P'.R.comap (algebraMap F F') ≠ P.R) : mapDomainFixCut h E P' = 0 := by
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨P, rfl⟩
  exact hP' P (fixCutIdentity h P)

private theorem placeComapEq [IrreducibleSubmoduleCondition k F] (E : EqnLocallyOpensToBaseData k F) (E' : EqnLocallyOpensToBaseData k' F')
    (h1 : ∀ (P : PlaceImpl k F) (P' : PlaceImpl k' F'), P'.R.comap (algebraMap F F') = P.R → E' P' = E P)
    (h2 : ∀ P' : PlaceImpl k' F', (∀ P : PlaceImpl k F, P'.R.comap (algebraMap F F') ≠ P.R) →
      E' P' = 0) :
    E' = mapDomainFixCut h E := by
  ext P'
  by_cases hex : ∃ P : PlaceImpl k F, P'.R.comap (algebraMap F F') = P.R
  · obtain ⟨P, hP⟩ := hex
    rw [h1 P P' hP, fixCutIdentity_3 h hP, fixCutIdentity_2]
  · simp only [not_exists] at hex
    rw [h2 P' hex, valueEqZero_1211 h E hex]

private theorem unfoldFinsuppEq (E : EqnLocallyOpensToBaseData k F) : (mapDomainFixCut h E).asIdealEqP = E.asIdealEqP := by
  unfold mapDomainFixCut EqnLocallyOpensToBaseData.asIdealEqP
  exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

private theorem finsuppIdentity_132 (E : EqnLocallyOpensToBaseData k F) (P : PlaceImpl k F) (n : ℤ) :
    mapDomainFixCut h (E + Finsupp.single P n) = mapDomainFixCut h E + Finsupp.single (fixCut_2 h P) n := by
  unfold mapDomainFixCut
  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single]

private theorem finsuppEqMul (P : PlaceImpl k F) (n : ℤ) :
    EqnLocallyOpensToBaseData.asIdealEqP (Finsupp.single P n : EqnLocallyOpensToBaseData k F) = n := by
  unfold EqnLocallyOpensToBaseData.asIdealEqP
  exact Finsupp.sum_single_index rfl

private theorem degreeNonneg {D : EqnLocallyOpensToBaseData k F} (hD : 0 ≤ D) : 0 ≤ D.asIdealEqP :=
  Finsupp.sum_nonneg fun P _ => hD P

variable [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
  [IrreducibleSubmoduleCondition k F] [IrreducibleSubmoduleCondition k' F']

private theorem valuationIdentityEqAsIdeal_2 (hPl : StmtConditionPlaceCondition) (hR : PlaceCondition_3) (hc : IntermediateFieldAdjoinCondition_13 k F k' F')
    {P : PlaceImpl k F} {P' : PlaceImpl k' F'} (hP : P'.R.comap (algebraMap F F') = P.R) (f : F) :
    P'.valuationIdentity (algebraMap F F' f) = P.valuationIdentity f := by
  rcases (hPl k F k' F' ‹_› ‹_› hc).1 P' with ⟨Q, hQ, hordImpl⟩ | hreg
  · have hQP : Q = P := PlaceImpl.pEqQ (hQ.symm.trans hP)
    subst hQP
    exact hordImpl f
  · exfalso
    apply P.ne_top
    rw [eq_top_iff]
    intro a _
    rw [← hP, ValuationSubring.mem_comap]
    exact (hR k' F' P' _).2 (hreg a)

private theorem algebraMapIff_33 (hPl : StmtConditionPlaceCondition) (hR : PlaceCondition_3) (hc : IntermediateFieldAdjoinCondition_13 k F k' F')
    {P : PlaceImpl k F} {P' : PlaceImpl k' F'} (hP : P'.R.comap (algebraMap F F') = P.R) (n : ℤ)
    (f : F) : P'.oneLeFinrank n (algebraMap F F' f) ↔ P.oneLeFinrank n f := by
  unfold PlaceImpl.oneLeFinrank
  rw [valuationIdentityEqAsIdeal_2 hPl hR hc hP f, map_eq_zero_iff _ (algebraMap F F').injective]

private theorem algebraMapInProof_92 (hPl : StmtConditionPlaceCondition) (hc : IntermediateFieldAdjoinCondition_13 k F k' F')
    {P' : PlaceImpl k' F'} (hP' : ∀ P : PlaceImpl k F, P'.R.comap (algebraMap F F') ≠ P.R) (f : F) :
    P'.oneLeFinrank 0 (algebraMap F F' f) := by
  rcases (hPl k F k' F' ‹_› ‹_› hc).1 P' with ⟨Q, hQ, _⟩ | hreg
  · exact absurd hQ (hP' Q)
  · exact hreg f

private theorem algebraMapIff_29 (hPl : StmtConditionPlaceCondition) (hR : PlaceCondition_3) (hc : IntermediateFieldAdjoinCondition_13 k F k' F')
    (hI : PlaceCondition_2) (E : EqnLocallyOpensToBaseData k F) (f : F) :
    algebraMap F F' f ∈ pImpl k' (mapDomainFixCut h E) ↔ f ∈ pImpl k E := by
  rw [hI k' F', hI k F]
  constructor
  · intro hf P
    have hP := hf (fixCut_2 h P)
    rwa [fixCutIdentity_2, algebraMapIff_33 hPl hR hc (fixCutIdentity h P)] at hP
  · intro hf P'
    by_cases hex : ∃ P : PlaceImpl k F, P'.R.comap (algebraMap F F') = P.R
    · obtain ⟨P, hP⟩ := hex
      rw [fixCutIdentity_3 h hP, fixCutIdentity_2,
        algebraMapIff_33 hPl hR hc (fixCutIdentity h P)]
      exact hf P
    · simp only [not_exists] at hex
      rw [valueEqZero_1211 h E hex, neg_zero]
      exact algebraMapInProof_92 hPl hc hex f


private theorem finrankLeMax (hPl : StmtConditionPlaceCondition) (hR : PlaceCondition_3) (hc : IntermediateFieldAdjoinCondition_13 k F k' F')
    (hI : PlaceCondition_2) (onePointData : FiniteDimensionalCondition) (E : EqnLocallyOpensToBaseData k F) :
    Module.finrank k (pImpl k E) ≤ Module.finrank k' (pImpl k' (mapDomainFixCut h E)) := by
  have := onePointData k F E
  have := onePointData k' F' (mapDomainFixCut h E)
  let φ : k' ⊗[k] F →ₐ[k'] F' :=
    Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId k' F') (IsScalarTower.toAlgHom k F F')
  have hφ : Function.Injective φ := by
    have heq : ∀ x, φ x = Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k k' F')
        (IsScalarTower.toAlgHom k F F') x := by
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul a b => simp [φ]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    intro x y hxy
    apply hc.2
    rw [← heq, ← heq, hxy]
  let ψ : k' ⊗[k] pImpl k E →ₗ[k'] F' := φ.toLinearMap ∘ₗ (pImpl k E).subtype.baseChange k'
  have hψ : Function.Injective ψ := by
    apply hφ.comp
    rw [LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  have hrange : ∀ x, ψ x ∈ pImpl k' (mapDomainFixCut h E) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      have hb : algebraMap F F' b ∈ pImpl k' (mapDomainFixCut h E) :=
        (algebraMapIff_29 h hPl hR hc hI E b).2 b.2
      have hab := (pImpl k' (mapDomainFixCut h E)).smul_mem a hb
      simpa [ψ, φ, Algebra.smul_def] using hab
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  have hle := LinearMap.finrank_le_finrank_of_injective
    (f := LinearMap.codRestrict (pImpl k' (mapDomainFixCut h E)) ψ hrange)
    (fun x y hxy => hψ (congrArg Subtype.val hxy))
  rwa [Module.finrank_baseChange] at hle

private theorem finrankBound_113 (hPl : StmtConditionPlaceCondition) (hR : PlaceCondition_3)
    (hc : IntermediateFieldAdjoinCondition_13 k F k' F') (hI : PlaceCondition_2) (onePointData : FiniteDimensionalCondition) (hS : FinrankCondition_8) (E : EqnLocallyOpensToBaseData k F)
    (P : PlaceImpl k F) :
    (Module.finrank k (pImpl k (E + Finsupp.single P 1)) : ℤ) - Module.finrank k (pImpl k E) ≤
      (Module.finrank k' (pImpl k' (mapDomainFixCut h (E + Finsupp.single P 1))) : ℤ) -
        Module.finrank k' (pImpl k' (mapDomainFixCut h E)) := by
  have := onePointData k F (E + Finsupp.single P 1)
  have := onePointData k' F' (mapDomainFixCut h (E + Finsupp.single P 1))
  have hle : E ≤ E + Finsupp.single P 1 :=
    le_add_of_nonneg_right (Finsupp.single_nonneg.2 zero_le_one)
  have hle' : mapDomainFixCut h E ≤ mapDomainFixCut h (E + Finsupp.single P 1) := by
    rw [finsuppIdentity_132]
    exact le_add_of_nonneg_right (Finsupp.single_nonneg.2 zero_le_one)
  have hstepImpl := hS k F E _ hle
  rw [add_sub_cancel_left, finsuppEqMul] at hstepImpl
  have hSubmoduleIdentity_8 := Submodule.finrank_mono (withZeroExpLeExpLe hI hle')
  by_cases hlt : pImpl k E < pImpl k (E + Finsupp.single P 1)
  · obtain ⟨f, hf, hfE⟩ := SetLike.exists_of_lt hlt
    have hlt' : pImpl k' (mapDomainFixCut h E) < pImpl k' (mapDomainFixCut h (E + Finsupp.single P 1)) :=
      SetLike.lt_iff_le_and_exists.2 ⟨withZeroExpLeExpLe hI hle', algebraMap F F' f,
        (algebraMapIff_29 h hPl hR hc hI _ f).2 hf,
        fun hf' => hfE ((algebraMapIff_29 h hPl hR hc hI _ f).1 hf')⟩
    have := Submodule.finrank_lt_finrank_of_lt hlt'
    omega
  · have heq : pImpl k E = pImpl k (E + Finsupp.single P 1) :=
      eq_of_le_of_not_lt (withZeroExpLeExpLe hI hle) hlt
    rw [← heq]
    omega

private theorem genusLePow (hPl : StmtConditionPlaceCondition) (hR : PlaceCondition_3) (hc : IntermediateFieldAdjoinCondition_13 k F k' F')
    (hD : StmtConditionDerivationCondition) (hK : FramePlaceCondition_2) (hO : DerivationCondition_4) (hM : PlaceValuationIdentityCondition_2) (hC : PlaceValuationIdentityCondition_3)
    (hP : PlaceValuationIdentityCondition_5)
    (hE : FrameCondition_3) (hX : PlaceDerivationCondition) (hdegImpl : FrameGenusCondition_3) :
    genusImpl k F ≤ genusImpl k' F' := by
  have h := (hPl k F k' F' ‹_› ‹_› hc).2
  obtain ⟨x, hxt, -⟩ := (‹IrreducibleSubmoduleCondition k F›).heightOneSpectrumEqAsIdeal
  have hxc : ∀ c : k, x ≠ algebraMap k F c := fun c hx =>
    hxt (by rw [hx]; exact isAlgebraic_algebraMap c)
  obtain ⟨D, hDx⟩ := hE k F x hxc
  obtain ⟨D', hD'⟩ := (hD k F k' F' ‹_› ‹_› hc).1 D
  let Φ : Frame k F := ⟨x, D, hDx⟩
  let Φ' : Frame k' F' := ⟨algebraMap F F' x, D', by rw [hD', hDx, map_one]⟩
  have hK1 : ∀ P : PlaceImpl k F, Φ'.K (fixCut_2 h P) = Φ.K P := by
    intro P
    obtain ⟨z, hz⟩ := hP k F P
    have hz' : (fixCut_2 h P).valuationIdentity (algebraMap F F' z) = 1 := by
      rw [valuationIdentityEqAsIdeal_2 hPl hR hc (fixCutIdentity h P)]
      exact hz
    rw [hK k' F' Φ' _ _ hz', hK k F Φ P z hz]
    change -((fixCut_2 h P).valuationIdentity (D' (algebraMap F F' z))) = -(P.valuationIdentity (D z))
    rw [hD', valuationIdentityEqAsIdeal_2 hPl hR hc (fixCutIdentity h P)]
  have hK2 : ∀ P' : PlaceImpl k' F', (∀ P : PlaceImpl k F, P'.R.comap (algebraMap F F') ≠ P.R) →
      0 ≤ Φ'.K P' := by
    intro P' hP'
    obtain ⟨t, ht⟩ := hP k' F' P'
    have htc : ∀ c : k', t ≠ algebraMap k' F' c := by
      intro c htc
      by_cases hc0 : c = 0
      · rw [htc, hc0, map_zero, PlaceImpl.valuationEqWithZero] at ht
        exact absurd ht (by norm_num)
      · rw [htc, hC k' F' P' c hc0] at ht
        exact absurd ht (by norm_num)
    obtain ⟨Dt, hDt⟩ := hE k' F' t htc
    have hx1 : D' t * Dt (algebraMap F F' x) = 1 := by
      have h1 := congrArg (fun δ : Derivation k' F' F' => δ (algebraMap F F' x))
        (hO k' F' Dt D' t hDt)
      simp only [Derivation.smul_apply, smul_eq_mul] at h1
      rw [← h1]
      exact Φ'.hD
    have hreg : Dt (algebraMap F F' x) ∈ P'.R := by
      have hX' := (hX k' F' P' t (Dt.restrictScalars ℤ) 0 ht (by intro c; simp)).1
      have hallImpl := hX'.2 (by simp [hDt])
      exact hallImpl _ ((hR k' F' P' _).2 (algebraMapInProof_92 hPl hc hP' x))
    have hNeInProof : Dt (algebraMap F F' x) ≠ 0 := right_ne_zero_of_mul_eq_one hx1
    have hordImpl := hM k' F' P' _ _ (left_ne_zero_of_mul_eq_one hx1) hNeInProof
    rw [hx1, PlaceImpl.valuationIdentityIffExp P' hM] at hordImpl
    rcases (hR k' F' P' _).1 hreg with h0 | h0
    · exact absurd h0 hNeInProof
    rw [hK k' F' Φ' P' t ht]
    change 0 ≤ -P'.valuationIdentity (D' t)
    omega
  have hdiff : 0 ≤ Φ'.K - mapDomainFixCut h Φ.K := by
    intro P'
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Pi.sub_apply, sub_nonneg]
    by_cases hex : ∃ P : PlaceImpl k F, P'.R.comap (algebraMap F F') = P.R
    · obtain ⟨P, hP⟩ := hex
      rw [fixCutIdentity_3 h hP, fixCutIdentity_2, hK1]
    · simp only [not_exists] at hex
      rw [valueEqZero_1211 h _ hex]
      exact hK2 P' hex
  have hNatDegreeEqNatDegreeMul := degreeNonneg hdiff
  rw [EqnLocallyOpensToBaseData.aevalLeTotalDegree, unfoldFinsuppEq, hdegImpl k F Φ, hdegImpl k' F' Φ'] at hNatDegreeEqNatDegreeMul
  omega

end BaseChangeEqLtensorProductLeftAlgTheory

open BaseChangeEqLtensorProductLeftAlgTheory in
theorem derivationConditionPlaceCondition : StmtConditionDerivationCondition → FramePlaceCondition_2 → DerivationCondition_4 → PlaceCondition_3 → PlaceValuationIdentityCondition_2 → PlaceCondition → PlaceValuationIdentityCondition_3 → PlaceValuationIdentityCondition_5 → PlaceAlgebraMapCondition → InfinitePlaceCondition → FrameSupportCondition → PlaceValuationIdentityCondition_9 → PlaceDerivationCondition → PlaceValuationIdentityCondition_7 → PlaceConditionFinrankCondition_2 := by
  intro hD hK hO hR hM _ hC hP _ haveILimUnder _ _ hX _ hPl hI onePointData _ hdegImpl hderivLift hS hE k F k' F'
    _ _ _ _ _ _ _ _ _ _ _ hF hF' hc E E' h1 h2
  have h := (hPl k F k' F' hF hF' hc).2
  rw [placeComapEq h E E' h1 h2]
  have hg := genusLePow hPl hR hc hD hK hO hM hC hP hE hX hdegImpl
  have : Nonempty (PlaceImpl k F) := (haveILimUnder k F).nonempty
  obtain ⟨P₀⟩ := this
  have hupImpl : ∀ n : ℕ,
      (Module.finrank k' (pImpl k' (mapDomainFixCut h E)) : ℤ) - Module.finrank k (pImpl k E) ≤
        (Module.finrank k' (pImpl k' (mapDomainFixCut h (E + Finsupp.single P₀ (n : ℤ)))) : ℤ) -
          Module.finrank k (pImpl k (E + Finsupp.single P₀ (n : ℤ))) := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero, Finsupp.single_zero, add_zero]
    | succ n ih =>
      have hsplit : E + Finsupp.single P₀ ((n + 1 : ℕ) : ℤ) =
          (E + Finsupp.single P₀ (n : ℤ)) + Finsupp.single P₀ 1 := by
        rw [add_assoc, ← Finsupp.single_add]
        push_cast
        rfl
      have hstepImpl := finrankBound_113 h hPl hR hc hI onePointData hS
        (E + Finsupp.single P₀ (n : ℤ)) P₀
      rw [hsplit]
      omega
  set n : ℕ := 2 * genusImpl k F + 2 * genusImpl k' F' + E.asIdealEqP.natAbs with hn
  set B := E + Finsupp.single P₀ (n : ℤ) with hB
  have hNatDegreeEqNatDegreeMulLe : B.asIdealEqP = E.asIdealEqP + n := by rw [hB, EqnLocallyOpensToBaseData.mLeAdd, finsuppEqMul]
  have expInProof_151 : 2 * (genusImpl k F : ℤ) - 2 < B.asIdealEqP := by omega
  have hCompletionConditionIdentity : 2 * (genusImpl k' F' : ℤ) - 2 < (mapDomainFixCut h B).asIdealEqP := by
    rw [unfoldFinsuppEq]
    omega
  have hB1 := hderivLift k F B expInProof_151
  have hB2 := hderivLift k' F' (mapDomainFixCut h B) hCompletionConditionIdentity
  rw [unfoldFinsuppEq] at hB2
  have hE0 := finrankLeMax h hPl hR hc hI onePointData E
  have hAddBound_21 := hupImpl n
  rw [← hB] at hAddBound_21
  omega

end Arithmetic.FunctionFieldCurves
