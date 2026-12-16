import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

section Helpers

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem valuationIdentityEqZero_29 (P : PlaceImpl k F) : P.valuationIdentity 0 = 0 := by
  have hsetImpl : {n : ℕ | ∃ h : (0 : F) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ :=
    Set.eq_univ_of_forall fun n => ⟨P.R.zero_mem, Submodule.zero_mem _⟩
  have hnot : ¬ BddAbove (Set.univ : Set ℕ) := not_bddAbove_univ
  unfold PlaceImpl.valuationIdentity PlaceImpl.sSupIsLocalRing
  rw [hsetImpl, Nat.sSup_of_not_bddAbove hnot]
  simp

private theorem coeffIdentity_58 (P : PlaceImpl k F) (z f : F) (i : ℤ) :
    (P.powerSeriesExpand z f).coeff i = P.aevalEqZero_4 z i f := by
  have h : (Function.support fun i => P.aevalEqZero_4 z i f).IsPWO := by
    refine (BddBelow.isWF ⟨P.valuationIdentity f, ?_⟩).isPWO
    intro i hi
    by_contra hlt
    exact hi (by simp [PlaceImpl.aevalEqZero_4, lt_of_not_ge hlt])
  simp [PlaceImpl.powerSeriesExpand, h]

private theorem orderEqValuationIdentity [IrreducibleSubmoduleCondition k F] (hmul : PlaceValuationIdentityCondition_2) (hconst : PlaceValuationIdentityCondition_3) (P : PlaceImpl k F)
    (z : F) (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.powerSeriesExpand z f) {f : F} (hf : f ≠ 0) :
    (φ f).order = P.valuationIdentity f := by
  have low : ∀ g : F, g ≠ 0 → P.valuationIdentity g ≤ (φ g).order := by
    intro g hg
    have hNeInProof : φ g ≠ 0 := (map_ne_zero φ).mpr hg
    by_contra hlt
    push Not at hlt
    have hc : (φ g).coeff (φ g).order ≠ 0 := mt HahnSeries.coeff_order_eq_zero.mp hNeInProof
    have hcoefImpl : ∀ i, (φ g).coeff i = P.aevalEqZero_4 z i g := fun i => by rw [hφ g, coeffIdentity_58]
    rw [hcoefImpl] at hc
    exact hc (by simp [PlaceImpl.aevalEqZero_4, hlt])
  have hsum : P.valuationIdentity f + P.valuationIdentity f⁻¹ = 0 := by
    rw [← hmul k F P f f⁻¹ hf (inv_ne_zero hf), mul_inv_cancel₀ hf, ← map_one (algebraMap k F)]
    exact hconst k F P 1 one_ne_zero
  have horder : (φ f).order + (φ f⁻¹).order = 0 := by
    rw [← HahnSeries.order_mul ((map_ne_zero φ).mpr hf) ((map_ne_zero φ).mpr (inv_ne_zero hf)),
      ← map_mul, mul_inv_cancel₀ hf, map_one, HahnSeries.order_one]
  have h1 := low f hf
  have h2 := low f⁻¹ (inv_ne_zero hf)
  omega

private def derivationInProof_85 {E : Type} [Field E] [Algebra k E] (A : Derivation ℤ E E)
    (h : ∀ c : k, A (algebraMap k E c) = 0) : Derivation k E E where
  toFun := A
  map_add' := A.map_add
  map_smul' c e := by
    simp only [RingHom.id_apply, Algebra.smul_def, A.leibniz, h, Algebra.algebraMap_self,
      mul_zero, add_zero]
  map_one_eq_zero' := A.map_one_eq_zero
  leibniz' := A.leibniz

end Helpers

section Local

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E] [FiniteDimensional F E] [IrreducibleSubmoduleCondition k F] [IrreducibleSubmoduleCondition k E]

private theorem addIdentity_1131 (hmul : PlaceValuationIdentityCondition_2) (hconst : PlaceValuationIdentityCondition_3) (hmem : PlaceCondition_3)
    (hconstInProof_5 : PlaceValuationIdentityCondition_5) (isDedekindDomainHeightOneSpectrum_8 : FiniteDimensionalPlaceCondition) (hconstInProof_4 : FramePlaceCondition_2) (hexpImpl : PlaceValuationIdentityCondition_7)
    (hderImpl : PlaceDerivationCondition) (frameInProof_104 : Frame k F) (frameInProof_103 : Frame k E)
    (hD : ∀ f : F, frameInProof_103.D (algebraMap F E f) = algebraMap F E (frameInProof_104.D f)) (Q : PlaceImpl k E) :
    frameInProof_103.K Q = (Q.hasDerivAtEqEta F : ℤ) * frameInProof_104.K (Q.finitePlaceEqFinrank F) + Q.hasDerivAtEqEta F - 1 := by
  have : CharZero k := IrreducibleSubmoduleCondition.charZeroInProof (F := F)
  obtain ⟨t, ht⟩ := hconstInProof_5 k F (Q.finitePlaceEqFinrank F)
  obtain ⟨w, hw⟩ := hconstInProof_5 k E Q
  have ht0Impl : t ≠ 0 := by
    rintro rfl
    rw [valuationIdentityEqZero_29] at ht
    exact zero_ne_one ht
  have hte : Q.valuationIdentity (algebraMap F E t) = Q.hasDerivAtEqEta F := by rw [isDedekindDomainHeightOneSpectrum_8 k F E Q t ht0Impl, ht, mul_one]
  have hpos : 0 < (Q.hasDerivAtEqEta F : ℤ) := by
    have hsum : (Q.finitePlaceEqFinrank F).valuationIdentity t + (Q.finitePlaceEqFinrank F).valuationIdentity t⁻¹ = 0 := by
      rw [← hmul k F _ t t⁻¹ ht0Impl (inv_ne_zero ht0Impl), mul_inv_cancel₀ ht0Impl,
        ← map_one (algebraMap k F)]
      exact hconst k F _ 1 one_ne_zero
    have hinv : Q.valuationIdentity (algebraMap F E t⁻¹) = -(Q.hasDerivAtEqEta F : ℤ) := by
      rw [isDedekindDomainHeightOneSpectrum_8 k F E Q t⁻¹ (inv_ne_zero ht0Impl)]
      have h1 : (Q.finitePlaceEqFinrank F).valuationIdentity t⁻¹ = -1 := by linarith
      rw [h1]
      ring
    have hByIdentity_808 : t⁻¹ ∉ (Q.finitePlaceEqFinrank F).R := by
      rw [hmem k F _ t⁻¹]
      rintro (h | h)
      · exact inv_ne_zero ht0Impl h
      · linarith
    have hByIdentity_142 : ¬ Q.oneLeFinrank 0 (algebraMap F E t⁻¹) := by
      rw [← hmem k E Q]
      exact fun h => hByIdentity_808 (ValuationSubring.mem_comap.mpr h)
    simp only [PlaceImpl.oneLeFinrank, not_or, not_le] at hByIdentity_142
    linarith [hByIdentity_142.2]
  obtain ⟨φ, hφ, -⟩ := hexpImpl k E Q w hw
  have hcoefImpl : ∀ f i, (φ f).coeff i = Q.aevalEqZero_4 w i f := fun f i => by rw [hφ, coeffIdentity_58]
  have hb : ∀ c : k, (frameInProof_103.D.restrictScalars ℤ) (algebraMap k E c) =
      algebraMap k E ((0 : Derivation ℤ k k) c) := by
    intro c
    simp
  have hform : ∀ (f : E) (i : ℤ), Q.aevalEqZero_4 w i (frameInProof_103.D f) =
      ∑ j ∈ Finset.Icc (Q.valuationIdentity (frameInProof_103.D w)) (i + 1 - Q.valuationIdentity f),
        Q.aevalEqZero_4 w j (frameInProof_103.D w) * ((i - j + 1 : ℤ) : k) * Q.aevalEqZero_4 w (i - j + 1) f := by
    intro f i
    have h := (hderImpl k E Q w (frameInProof_103.D.restrictScalars ℤ) 0 hw hb).2 f i
    simpa only [Derivation.restrictScalars_apply, Derivation.zero_apply, zero_add] using h
  have hDw : frameInProof_103.D w ≠ 0 := by
    intro h0
    have hallImpl : ∀ i, (φ (frameInProof_103.D frameInProof_103.x)).coeff i = 0 := by
      intro i
      rw [hcoefImpl, hform, h0]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← hcoefImpl, map_zero, HahnSeries.coeff_zero, zero_mul, zero_mul]
    have h1 : φ (frameInProof_103.D frameInProof_103.x) = 0 := HahnSeries.ext (funext hallImpl)
    rw [frameInProof_103.hD, map_one] at h1
    exact one_ne_zero h1
  have hlead : ∀ f : E, f ≠ 0 → Q.aevalEqZero_4 w (Q.valuationIdentity f) f ≠ 0 := by
    intro f hf
    rw [← hcoefImpl, ← orderEqValuationIdentity hmul hconst Q w φ hφ hf]
    exact mt HahnSeries.coeff_order_eq_zero.mp ((map_ne_zero φ).mpr hf)
  have hAlgebraMapNeMapNeZero_13 : algebraMap F E t ≠ 0 := (map_ne_zero _).mpr ht0Impl
  have hlowImpl : ∀ i < Q.valuationIdentity (frameInProof_103.D w) + Q.hasDerivAtEqEta F - 1, Q.aevalEqZero_4 w i (frameInProof_103.D (algebraMap F E t)) = 0 := by
    intro i hi
    rw [hform, hte, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  have hat : Q.aevalEqZero_4 w (Q.valuationIdentity (frameInProof_103.D w) + Q.hasDerivAtEqEta F - 1) (frameInProof_103.D (algebraMap F E t)) ≠ 0 := by
    rw [hform, hte, show Q.valuationIdentity (frameInProof_103.D w) + (Q.hasDerivAtEqEta F : ℤ) - 1 + 1 - Q.hasDerivAtEqEta F = Q.valuationIdentity (frameInProof_103.D w) by ring,
      Finset.Icc_self, Finset.sum_singleton,
      show Q.valuationIdentity (frameInProof_103.D w) + (Q.hasDerivAtEqEta F : ℤ) - 1 - Q.valuationIdentity (frameInProof_103.D w) + 1 = Q.hasDerivAtEqEta F by ring]
    refine mul_ne_zero (mul_ne_zero (hlead _ hDw) ?_) ?_
    · have hNeInProof : Q.hasDerivAtEqEta F ≠ 0 := by omega
      exact_mod_cast hNeInProof
    · rw [← hte]
      exact hlead _ hAlgebraMapNeMapNeZero_13
  have hT0Impl : frameInProof_103.D (algebraMap F E t) ≠ 0 := by
    intro h0
    rw [h0, ← hcoefImpl, map_zero, HahnSeries.coeff_zero] at hat
    exact hat rfl
  have hordT : Q.valuationIdentity (frameInProof_103.D (algebraMap F E t)) = Q.valuationIdentity (frameInProof_103.D w) + Q.hasDerivAtEqEta F - 1 := by
    rw [← orderEqValuationIdentity hmul hconst Q w φ hφ hT0Impl]
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rwa [hcoefImpl])) ?_
    by_contra hlt
    push Not at hlt
    exact mt HahnSeries.coeff_order_eq_zero.mp ((map_ne_zero φ).mpr hT0Impl)
      (by rw [hcoefImpl]; exact hlowImpl _ hlt)
  have hSumNonnegIdentity_2 : frameInProof_104.D t ≠ 0 := fun h => hT0Impl (by rw [hD, h, map_zero])
  have hValuationIdentityIdentity_39 : Q.valuationIdentity (frameInProof_103.D (algebraMap F E t)) = Q.hasDerivAtEqEta F * (Q.finitePlaceEqFinrank F).valuationIdentity (frameInProof_104.D t) := by
    rw [hD]
    exact isDedekindDomainHeightOneSpectrum_8 k F E Q _ hSumNonnegIdentity_2
  rw [hconstInProof_4 k E frameInProof_103 Q w hw, hconstInProof_4 k F frameInProof_104 _ t ht]
  linear_combination hordT - hValuationIdentityIdentity_39

end Local

theorem hframeFIdentity : FrameConditionPlaceCondition_4 := by
  intro hsum isDedekindDomainHeightOneSpectrum_8 hAlgebraMapIdentity_33 hconstInProof_4 hframe fIdentity _ hExpEqBy_37 hExpEqBy_39 hmul _ hconst hmem hconstInProof_5 _ k F E
    _ _ _ _ _ _ _ _ _ _
  have : CharZero k := IrreducibleSubmoduleCondition.charZeroInProof (F := F)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨x, hx, -⟩ := IrreducibleSubmoduleCondition.heightOneSpectrumEqAsIdeal (k := k) (F := F)
  have hxc : ∀ c : k, x ≠ algebraMap k F c := fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, hDx⟩ := hframe k F x hxc
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
  obtain ⟨A, hA, -⟩ := fIdentity F E (D.restrictScalars ℤ)
  have hCoefEqSumNonneg : ∀ c : k, A (algebraMap k E c) = 0 := by
    intro c
    rw [IsScalarTower.algebraMap_apply k F E, hA]
    simp
  let frameInProof_104 : Frame k F := ⟨x, D, hDx⟩
  let frameInProof_103 : Frame k E := ⟨algebraMap F E x, derivationInProof_85 A hCoefEqSumNonneg, by
    change A (algebraMap F E x) = 1
    rw [hA, Derivation.restrictScalars_apply, hDx, map_one]⟩
  have hD : ∀ f : F, frameInProof_103.D (algebraMap F E f) = algebraMap F E (frameInProof_104.D f) := fun f => hA f
  have hloc : ∀ Q : PlaceImpl k E, frameInProof_103.K Q = (Q.hasDerivAtEqEta F : ℤ) * frameInProof_104.K (Q.finitePlaceEqFinrank F) + Q.hasDerivAtEqEta F - 1 :=
    addIdentity_1131 hmul hconst hmem hconstInProof_5 isDedekindDomainHeightOneSpectrum_8 hconstInProof_4 hExpEqBy_39 hExpEqBy_37 frameInProof_104 frameInProof_103 hD
  choose T hT hFactorialIdentity_2 using fun P : PlaceImpl k F => hsum k F E P
  have hU : ∀ Q : PlaceImpl k E, Q ∉ frameInProof_104.K.support.biUnion T → frameInProof_104.K (Q.finitePlaceEqFinrank F) = 0 := by
    intro Q hQ
    by_contra h
    exact hQ (Finset.mem_biUnion.mpr ⟨_, Finsupp.mem_support_iff.mpr h, (hT _ Q).mp rfl⟩)
  refine ⟨frameInProof_103.K.support ∪ frameInProof_104.K.support.biUnion T, fun Q hQ => ?_, ?_⟩
  · rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff] at hQ
    have h := hloc Q
    rw [hQ.1, hU Q hQ.2] at h
    omega
  · have hSupportIdentity_2 : frameInProof_103.K.asIdealEqP = ∑ Q ∈ frameInProof_103.K.support ∪ frameInProof_104.K.support.biUnion T, frameInProof_103.K Q :=
      Finsupp.sum_of_support_subset _ Finset.subset_union_left _ (fun _ _ => rfl)
    have hNatDegreeIdentity_3 : frameInProof_104.K.asIdealEqP = ∑ P ∈ frameInProof_104.K.support, frameInProof_104.K P := rfl
    rw [Finset.sum_congr rfl (fun Q _ => hloc Q)] at hSupportIdentity_2
    simp only [add_sub_assoc] at hSupportIdentity_2
    rw [Finset.sum_add_distrib] at hSupportIdentity_2
    have hdisj : Set.PairwiseDisjoint (frameInProof_104.K.support : Set (PlaceImpl k F)) T := by
      intro P _ P' _ hNeInProof
      exact Finset.disjoint_left.mpr fun Q h1 h2 =>
        hNeInProof (((hT P Q).mpr h1).symm.trans ((hT P' Q).mpr h2))
    have hmainImpl : ∑ Q ∈ frameInProof_103.K.support ∪ frameInProof_104.K.support.biUnion T,
        (Q.hasDerivAtEqEta F : ℤ) * frameInProof_104.K (Q.finitePlaceEqFinrank F) = Module.finrank F E * frameInProof_104.K.asIdealEqP := by
      rw [← Finset.sum_subset Finset.subset_union_right
        (fun Q _ hQ => by rw [hU Q hQ, mul_zero]), Finset.sum_biUnion hdisj, hNatDegreeIdentity_3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Finset.sum_congr rfl (fun Q hQ => by rw [(hT P Q).mpr hQ] :
          ∀ Q ∈ T P, (Q.hasDerivAtEqEta F : ℤ) * frameInProof_104.K (Q.finitePlaceEqFinrank F) = (Q.hasDerivAtEqEta F : ℤ) * frameInProof_104.K P),
        ← Finset.sum_mul, ← Nat.cast_sum, hFactorialIdentity_2 P]
    linear_combination -hAlgebraMapIdentity_33 k E frameInProof_103 + hSupportIdentity_2 + hmainImpl + (Module.finrank F E : ℤ) * hAlgebraMapIdentity_33 k F frameInProof_104

end Arithmetic.FunctionFieldCurves
