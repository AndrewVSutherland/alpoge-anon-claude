import P.PointedCurveHeights.ExpansionRingsOfCurves.DimensionBounded

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace lamMemInsertOfMem

variable {M : ModelInProof} {Γ : ModelValuationSubringFieldAdjoinData M}

theorem xMembership_16 {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K} (hA : ValuationSubringAbsoluteValueData Γ Q A) {x : M.K}
    (hx : x ∈ A) : x ∈ Γ.V :=
  hA.le hx

theorem qMembership {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K} (hA : ValuationSubringAbsoluteValueData Γ Q A) (x : Γ.V)
    (hx : x.1 ∈ A) : Γ.ρ x ∈ Q := by
  have : Γ.ρ x ∈ (Q : Set Γ.L) := by rw [← hA.image]; exact ⟨x, hx, rfl⟩
  exact this

theorem valuationLtOne_210 {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K} {W : ValuationSubring M.K}
    (hA : ValuationSubringAbsoluteValueData Γ Q A) (hW : DominatesImpl W (A : Set M.K)) (x : Γ.V) (hx : x.1 ∈ A)
    (hq : Q.valuation (Γ.ρ x) < 1) : W.valuation x.1 < 1 := by
  rcases lt_or_eq_of_le ((W.valuation_le_one_iff x.1).2 (hW.1 hx)) with h | h
  · exact h
  · exfalso
    have hx0 : x.1 ≠ 0 := by rintro h0; rw [h0, map_zero] at h; exact zero_ne_one h
    have hinv : x.1⁻¹ ∈ A := hW.2 x.1 hx h
    have hxV : x.1⁻¹ ∈ Γ.V := xMembership_16 hA hinv
    have h1 : Γ.ρ x * Γ.ρ ⟨x.1⁻¹, hxV⟩ = 1 := by
      rw [← map_mul]
      have : x * ⟨x.1⁻¹, hxV⟩ = 1 := Subtype.ext (by simp [hx0])
      rw [this, map_one]
    have hmem : Γ.ρ ⟨x.1⁻¹, hxV⟩ ∈ Q := qMembership hA ⟨x.1⁻¹, hxV⟩ hinv
    have h2 := (Q.valuation_le_one_iff _).2 hmem
    have h3 := congrArg Q.valuation h1
    rw [map_mul, map_one] at h3
    have : Q.valuation (Γ.ρ x) * Q.valuation (Γ.ρ ⟨x.1⁻¹, hxV⟩) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' h2) hq
    rw [h3] at this
    exact lt_irrefl _ this

theorem valuationLtOne_157 {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K} {W : ValuationSubring M.K}
    (hA : ValuationSubringAbsoluteValueData Γ Q A) (hW : DominatesImpl W (A : Set M.K)) (x : Γ.V) (hx : x.1 ∈ A)
    (hw : W.valuation x.1 < 1) : Q.valuation (Γ.ρ x) < 1 := by
  have hmem : Γ.ρ x ∈ Q := qMembership hA x hx
  rcases lt_or_eq_of_le ((Q.valuation_le_one_iff _).2 hmem) with h | h
  · exact h
  · exfalso
    have hx0 : x.1 ≠ 0 := by
      intro h0
      have : x = 0 := Subtype.ext h0
      rw [this, map_zero, map_zero] at h; exact zero_ne_one h
    have hinv := hA.unit x hx h
    have hW1Impl : W.valuation x.1⁻¹ ≤ 1 := (W.valuation_le_one_iff _).2 (hW.1 hinv)
    have h3 : W.valuation x.1 * W.valuation x.1⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
    have : W.valuation x.1 * W.valuation x.1⁻¹ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' hW1Impl) hw
    rw [h3] at this
    exact lt_irrefl _ this

theorem germIff (coeffEqSign : IndependentGeneratorDimensionData) {Q : ValuationSubring Γ.L} {A A' : Subalgebra M.O M.K}
    (hA : ValuationSubringAbsoluteValueData Γ Q A) (hA' : ValuationSubringAbsoluteValueData Γ Q A') : A = A' := by
  obtain ⟨-, submoduleInProof_24, -, hPolynomialGtAlgebraMap⟩ := coeffEqSign.dimensionInProof_18 M.K Γ.L Γ.V Γ.ρ Q Γ.gEqInl
  have dom : ∀ A : Subalgebra M.O M.K, ValuationSubringAbsoluteValueData Γ Q A → DominatesImpl submoduleInProof_24 (A : Set M.K) := by
    intro A hA
    refine ⟨fun x hx => ?_, fun x hx h => ?_⟩
    · exact (hPolynomialGtAlgebraMap ⟨x, xMembership_16 hA hx⟩).1.2 (qMembership hA ⟨x, xMembership_16 hA hx⟩ hx)
    · exact hA.unit ⟨x, xMembership_16 hA hx⟩ hx ((hPolynomialGtAlgebraMap ⟨x, xMembership_16 hA hx⟩).2.1 h)
  exact (coeffEqSign.dimensionInProof_22 M Γ Γ Q Q A A' hA hA').1 submoduleInProof_24 (dom A hA) (dom A' hA')

end lamMemInsertOfMem

theorem lamMemInsertOfMem : ModelConditionCondition_79 := by
  classical
  intro coeffEqSign inclInProof_2 hIndepGt hEqInProof_38 M Γ P₀ T B hO y hy
  have initInProof_2 : lamInProof M.valuationConditionIff T := fun c hc => by
    obtain ⟨J, hJImpl, hu⟩ := hO.powDvdIdeal c hc
    exact ⟨J, fun f hf P hP => hJImpl f hf P (Set.mem_insert_of_mem _ hP), hu⟩
  have hOverBound : ∀ P ∈ T, Over M.F P ∧ P ≠ ⊤ := fun P hP =>
    hO.place P (Set.mem_insert_of_mem _ hP)
  have hneInProof : ∀ P ∈ T, P ≠ P₀ := fun P hP h => hO.off (h ▸ hP)
  obtain ⟨e, heB, hEqnEqBy, heVImpl⟩ :
      ∃ e ∈ B, (∀ P ∈ T, P.valuation e < 1) ∧ Γ.V.valuation e = 1 := by
    set D := Algebra.adjoin M.F (B : Set M.K) with denInProof_12
    have hD := hO.specIdentity
    have := hD.fraction
    have polynomialInProof_117 : ∀ P : ValuationSubring M.K, P ≠ P₀ → Over M.F P → ∀ x ∈ D, x ∈ P := by
      intro P hP hF x hx
      let S : Subalgebra M.F M.K := { P.toSubring with algebraMap_mem' := hF }
      have hle : D ≤ S := Algebra.adjoin_le (fun f hf => ((hO.mem f).1 hf).2 P hP hF)
      exact hle hx
    have hd : ∀ P ∈ T, ∃ d ∈ D, d ≠ 0 ∧ P.valuation d < 1 := by
      intro P hP
      obtain ⟨hF, hNeInProof⟩ := hOverBound P hP
      obtain ⟨x, hx⟩ : ∃ x, x ∉ P := by
        by_contra hc; exact hNeInProof (eq_top_iff.2 fun x _ => not_not.1 fun h => hc ⟨x, h⟩)
      obtain ⟨d1, d2, hd2Impl, hxd⟩ := IsFractionRing.div_surjective (A := D) x
      have e1 : algebraMap D M.K d1 = (d1 : M.K) := rfl
      have e2 : algebraMap D M.K d2 = (d2 : M.K) := rfl
      rw [e1, e2] at hxd
      have hNonZeroDivisorsDistinct : (d2 : M.K) ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hd2Impl (Subtype.ext h0)
      refine ⟨d2, d2.2, hNonZeroDivisorsDistinct, ?_⟩
      by_contra hgeImpl
      have h1 : P.valuation (d2 : M.K) = 1 :=
        le_antisymm ((P.valuation_le_one_iff _).2 (polynomialInProof_117 P (hneInProof P hP) hF _ d2.2)) (not_lt.1 hgeImpl)
      have h2 : P.valuation (d1 : M.K) ≤ 1 :=
        (P.valuation_le_one_iff _).2 (polynomialInProof_117 P (hneInProof P hP) hF _ d1.2)
      have h3 : (d1 : M.K) = x * d2 := by rw [← hxd]; field_simp
      rw [h3, map_mul, h1, mul_one] at h2
      exact hx ((P.valuation_le_one_iff _).1 h2)
    choose! d hDBound hd0Impl hRangeNotMem using hd
    have hT := hO.finite
    set e0 := ∏ P ∈ hT.toFinset, d P with he0
    have hSubalgebraIdentity_28 : e0 ∈ D := Subalgebra.prod_mem _ fun P hP => hDBound P (hT.mem_toFinset.1 hP)
    have hE0NeProdNeZeroIff : e0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun P hP => hd0Impl P (hT.mem_toFinset.1 hP)
    have hValuationEqBy_50 : ∀ P ∈ T, P.valuation e0 < 1 := by
      intro P hP
      rw [he0, map_prod, ← Finset.mul_prod_erase _ _ (hT.mem_toFinset.2 hP)]
      refine lt_of_le_of_lt (mul_le_of_le_one_right' (Finset.prod_le_one fun P' hP' => ?_))
        (hRangeNotMem P hP)
      exact (P.valuation_le_one_iff _).2 (polynomialInProof_117 P (hneInProof P hP) (hOverBound P hP).1 _
        (hDBound P' (hT.mem_toFinset.1 (Finset.mem_of_mem_erase hP'))))
    obtain ⟨-, -, hgen, -⟩ := coeffEqSign.filterCondition_3 M Γ
    obtain ⟨a, ha⟩ := hgen e0
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero] at ha
      exact hE0NeProdNeZeroIff ((Valuation.zero_iff _).1 ha)
    have hvalImpl : Γ.V.valuation (algebraMap M.F M.K a⁻¹ * e0) = 1 := by
      rw [map_mul, ha, map_inv₀, map_inv₀, inv_mul_cancel₀]
      rw [Ne, Valuation.zero_iff, map_eq_zero]
      exact ha0
    refine ⟨algebraMap M.F M.K a⁻¹ * e0, ?_, fun P hP => ?_, hvalImpl⟩
    · refine (hO.mem _).2 ⟨(Γ.V.valuation_le_one_iff _).1 hvalImpl.le, fun P hP hF => ?_⟩
      exact mul_mem (hF a⁻¹) (polynomialInProof_117 P hP hF e0 hSubalgebraIdentity_28)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((P.valuation_le_one_iff _).2
        ((hOverBound P hP).1 a⁻¹))) (hValuationEqBy_50 P hP)
  have hValuationLeOneIffIdentity_8 : e ∈ Γ.V := (Γ.V.valuation_le_one_iff e).1 heVImpl.le
  set eVImpl : Γ.V := ⟨e, hValuationLeOneIffIdentity_8⟩ with tgtInProof_3
  have hErrEqMulLeMulOfNonnegRight : Γ.ρ eVImpl ≠ 0 := by
    obtain ⟨h0, -⟩ := coeffEqSign.dimensionInProof_18 M.K Γ.L Γ.V Γ.ρ ⊤ Γ.gEqInl
    intro h; have := (h0 eVImpl).1 h; rw [show eVImpl.1 = e from rfl, heVImpl] at this
    exact lt_irrefl _ this
  obtain ⟨B', hMatrixIdentity_7, hB'⟩ := hO.fibre
  have hAddIdentity_17 : IsDedekindDomain B'.toSubring := hB'.isDedekindDomainInProof
  have hIsFractionRingEqHB : IsFractionRing B'.toSubring Γ.L := hB'.fraction
  have hToSubringIff_2 : ∀ z, z ∈ B'.toSubring ↔ ∃ g : Γ.V, g.1 ∈ B ∧ Γ.ρ g = z := by
    intro z
    change z ∈ (B' : Set Γ.L) ↔ _
    rw [hMatrixIdentity_7]; rfl
  have hToSubringIdentity_5 : Γ.ρ eVImpl ∈ B'.toSubring := (hToSubringIff_2 _).2 ⟨eVImpl, heB, rfl⟩
  let R : ValuationSubring Γ.L → Γ.V → Prop := fun Q a => ∃ P ∈ T, ∃ A : Subalgebra M.O M.K,
    ValuationSubringAbsoluteValueData Γ Q A ∧ a.1 ∈ A ∧ (A : Set M.K) ⊆ P ∧ P.valuation (y - a.1) < 1
  let tgt : ValuationSubring Γ.L → Γ.L := fun Q =>
    if hQ : ∃ a, R Q a then Γ.ρ hQ.choose else 0
  have hTargetEqMapSource : ∀ Q, tgt Q ∈ Q := by
    intro Q
    by_cases hQ : ∃ a, R Q a
    · have e1 : tgt Q = Γ.ρ hQ.choose := dite_eq_left hQ
      obtain ⟨P, -, A, hA, ha, -⟩ := hQ.choose_spec
      rw [e1]; exact lamMemInsertOfMem.qMembership hA _ ha
    · have e1 : tgt Q = 0 := dite_eq_right hQ
      rw [e1]; exact Q.zero_mem
  have hfin := ((coeffEqSign.dimensionInProof_5 Γ.L B'.toSubring hAddIdentity_17 hIsFractionRingEqHB).2.1 (Γ.ρ eVImpl)⁻¹)
  obtain ⟨f, hf1, hf2⟩ := coeffEqSign.evalEqZero_47 Γ.L B'.toSubring hAddIdentity_17 hIsFractionRingEqHB hfin.toFinset tgt (Γ.ρ eVImpl)⁻¹
    (fun Q hQ => ((hfin.mem_toFinset).1 hQ).1)
  have hToSubringEqBy_2 : f ∈ B'.toSubring := by
    refine (coeffEqSign.dimensionInProof_5 Γ.L B'.toSubring hAddIdentity_17 hIsFractionRingEqHB).1 B'.toSubring le_rfl f (fun Q hQ => ?_)
    by_cases hS : Q ∈ hfin.toFinset
    · have h1 := hf1 Q hS
      have h2 : Γ.ρ eVImpl ∈ Q := hQ hToSubringIdentity_5
      have : f = Γ.ρ eVImpl * ((Γ.ρ eVImpl)⁻¹ * (f - tgt Q)) + tgt Q := by
        field_simp
        ring
      rw [this]
      exact add_mem (mul_mem h2 h1) (hTargetEqMapSource Q)
    · exact hf2 Q hS hQ
  obtain ⟨g, hgB, hgf⟩ := (hToSubringIff_2 f).1 hToSubringEqBy_2
  refine ⟨g.1, hgB, fun P hP W hWP hWcImpl => ?_⟩
  have hValuationIdentity_123 : ∀ z, P.valuation z < 1 → W.valuation z < 1 := fun z hz =>
    (W.mem_nonunits_iff).1
      (ValuationSubring.nonunits_le_nonunits.2 hWP ((P.mem_nonunits_iff).2 hz))
  obtain ⟨Q, A, hA, hAMembership⟩ := inclInProof_2 M Γ W hWcImpl
  obtain ⟨-, hTgt_16⟩ := hEqInProof_38 M Γ P₀ T B hO P hP W hWP hWcImpl
  obtain ⟨hBA, hyA⟩ := hTgt_16 Q A hA hAMembership
  obtain ⟨a, haAImpl, ha⟩ := (hyA y).1 (hy P hP W hWP hWcImpl)
  have setInProof_2 : (A : Set M.K) ⊆ P := fun x hx => hWP (hAMembership.1 hx)
  have hex : ∃ a, R Q a := ⟨⟨a, lamMemInsertOfMem.xMembership_16 hA haAImpl⟩, P, hP, A, hA, haAImpl, setInProof_2, ha⟩
  obtain ⟨P', hP', A', hA', hHPHA, hHPHA_2, ha'⟩ := hex.choose_spec
  have hIntegrableGtMul_2 : A' = A := lamMemInsertOfMem.germIff coeffEqSign hA' hA
  subst hIntegrableGtMul_2
  have logHeightInProof_11 : P' = P := (hIndepGt M Γ Q A' T hA initInProof_2 hOverBound P hP setInProof_2).1 P' hP' hHPHA_2
  subst logHeightInProof_11
  set a' := hex.choose with updateInProof_22
  have hQMembership : tgt Q = Γ.ρ a' := dite_eq_left hex
  have hValuationIdentity_113 : Q.valuation (Γ.ρ eVImpl) < 1 :=
    lamMemInsertOfMem.valuationLtOne_157 hA hAMembership eVImpl (hBA heB) (hValuationIdentity_123 e (hEqnEqBy P' hP'))
  have hAddLeS : Q ∈ hfin.toFinset := by
    rw [hfin.mem_toFinset]
    refine ⟨fun z hz => ?_, fun hinImpl => ?_⟩
    · obtain ⟨g', hCardEqBy_92, rfl⟩ := (hToSubringIff_2 z).1 hz
      exact lamMemInsertOfMem.qMembership hA g' (hBA hCardEqBy_92)
    · have h3 : Q.valuation (Γ.ρ eVImpl) * Q.valuation (Γ.ρ eVImpl)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hErrEqMulLeMulOfNonnegRight, map_one]
      have : Q.valuation (Γ.ρ eVImpl) * Q.valuation (Γ.ρ eVImpl)⁻¹ < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_right' ((Q.valuation_le_one_iff _).2 hinImpl)) hValuationIdentity_113
      rw [h3] at this
      exact lt_irrefl _ this
  have h1 := hf1 Q hAddLeS
  rw [hQMembership] at h1
  have hfaImpl : Q.valuation (Γ.ρ (a' - g)) < 1 := by
    have : Γ.ρ (a' - g) = -(Γ.ρ eVImpl * ((Γ.ρ eVImpl)⁻¹ * (f - Γ.ρ a'))) := by
      rw [map_sub, hgf]; field_simp; ring
    rw [this, Valuation.map_neg, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((Q.valuation_le_one_iff _).2 h1)) hValuationIdentity_113
  have hAevalEqBy : (a' - g).1 ∈ A' := by
    have : (a' - g).1 = a'.1 - g.1 := rfl
    rw [this]; exact A'.sub_mem hHPHA (hBA hgB)
  have hW1Impl := lamMemInsertOfMem.valuationLtOne_210 hA hAMembership (a' - g) hAevalEqBy hfaImpl
  have hW2Impl := hValuationIdentity_123 _ ha'
  have : y - g.1 = (y - a'.1) + (a' - g).1 := by
    have : (a' - g).1 = a'.1 - g.1 := rfl
    rw [this]; ring
  rw [this]
  exact Valuation.map_add_lt _ hW2Impl hW1Impl

end Arithmetic.SmoothCurve
