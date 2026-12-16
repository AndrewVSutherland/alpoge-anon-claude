import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace DifferentiableOnIccCondition

open IsLocalRing

theorem valueEqZero_23 (M : ModelInProof) (Γ : ModelValuationSubringFieldAdjoinData M) :
    Γ.ρ '' {f | f.1 ∈ (algebraMap M.F M.K).range} ⊆ (algebraMap M.AlgebraicClosureMvPolynomialCarrier Γ.L).range := by
  rintro _ ⟨f, ⟨a, ha⟩, rfl⟩
  have hO : ∀ b : M.O, algebraMap M.F M.K (algebraMap M.O M.F b) = algebraMap M.O M.K b :=
    fun b => (IsScalarTower.algebraMap_apply M.O M.F M.K b).symm
  have hred : ∀ (b : M.O) (f : Γ.V), f.1 = algebraMap M.O M.K b →
      Γ.ρ f = algebraMap M.AlgebraicClosureMvPolynomialCarrier Γ.L (residue M.O b) := by
    intro b f hf
    rw [← Γ.const b]
    exact congrArg Γ.ρ (Subtype.ext hf)
  by_cases ha0 : a = 0
  · exact ⟨residue M.O 0, (hred 0 f (by rw [← ha, ha0, map_zero, map_zero])).symm⟩
  have hV : ValuationRing M.O := inferInstance
  rcases ValuationRing.isInteger_or_isInteger M.O a with ⟨b, hb⟩ | ⟨b, hb⟩
  · exact ⟨residue M.O b, (hred b f (by rw [← ha, ← hb, hO])).symm⟩
  · by_cases hu : IsUnit b
    · refine ⟨residue M.O ↑hu.unit⁻¹, (hred _ f ?_).symm⟩
      rw [← ha, ← hO]
      congr 1
      rw [map_units_inv, IsUnit.unit_spec, hb, inv_inv]
    · exfalso
      have hm : residue M.O b = 0 := (residue_eq_zero_iff b).2 hu
      let f' : Γ.V := ⟨algebraMap M.O M.K b, Γ.base b⟩
      have h1 : f * f' = 1 := by
        apply Subtype.ext
        change f.1 * algebraMap M.O M.K b = 1
        rw [← ha, ← hO, hb, ← map_mul, mul_inv_cancel₀ ha0, map_one]
      have h2 := congrArg Γ.ρ h1
      rw [map_mul, map_one, hred b f' rfl, hm, map_zero, mul_zero] at h2
      exact zero_ne_one h2

end DifferentiableOnIccCondition

theorem hpreimageSubHclosure : DegreeLeModelConditionCondition := by
  intro _ hFG numInProof_6 hdInProof hDL germInProof_18 hpreimageSub hpreimageSubHclosure_2 hclosureImpl logMax_19 M Γ g hg
  have hHclosureIdentity := hclosureImpl M Γ
  obtain ⟨g', hg'⟩ : ∃ g', AlgebraMapRangeCondition M.AlgebraicClosureMvPolynomialCarrier Γ.L g' :=
    ⟨_, ((hFG M.AlgebraicClosureMvPolynomialCarrier Γ.L).1 _).2 ⟨hHclosureIdentity, rfl⟩⟩
  have hle := logMax_19 M Γ g g' hg hg'
  have hResidue_4 : TranscendentalFiniteDimensional M.AlgebraicClosureMvPolynomialCarrier Γ.L := hHclosureIdentity.1
  have hFunctionIdentity : TranscendentalFiniteDimensional M.F M.K := M.function.1
  have hnr : ∀ {k L : Type} [Field k] [Field L] [Algebra k L] (x : L), Transcendental k x →
      x ∉ (algebraMap k L).range := fun x hx ⟨c, hc⟩ => hx (hc ▸ isAlgebraic_algebraMap c)
  obtain ⟨⟨ψ, hψ⟩, hToNatIdentity⟩ := hg
  obtain ⟨hAddEqSubmodule, hResidue_9, hMvPolynomial_5⟩ := hToNatIdentity ψ hψ
  obtain ⟨Z⟩ := hpreimageSub M Γ ψ hAddEqSubmodule
  obtain ⟨hsum, valuationWithZero_4⟩ := hpreimageSubHclosure_2 M Γ ψ Z hAddEqSubmodule
  have := hResidue_9
  have hn : 0 < Module.finrank (IntermediateField.adjoin M.F {ψ}) M.K := Module.finrank_pos
  set n := Module.finrank (IntermediateField.adjoin M.F {ψ}) M.K with denInProof_13
  have hS : Z.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro h
    rw [h, Finset.sum_empty] at hsum
    omega
  obtain ⟨e, y, he, hytImpl, distInProof_13, hyeq⟩ := numInProof_6 M.AlgebraicClosureMvPolynomialCarrier Γ.L hResidue_4 hHclosureIdentity _ _ Z.divisor hS
  rw [hsum] at distInProof_13
  obtain ⟨submoduleMatrix, hN1⟩ := Filter.eventually_atTop.1 hMvPolynomial_5
  obtain ⟨-, -, complexInProof_25⟩ := hg'.2 y (hnr y hytImpl)
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.1 complexInProof_25
  set d := Module.finrank (IntermediateField.adjoin M.AlgebraicClosureMvPolynomialCarrier {y}) Γ.L with hSubEqD
  set m := submoduleMatrix + N2 + 1 with hm
  have hm0 : 0 < m := by omega
  have hA := hN1 (e * m) (by nlinarith)
  have hB := hN2 m (by omega)
  obtain ⟨hFiniteDimensionalEqBy_3, -, -⟩ := hdInProof M.F M.K hFunctionIdentity ψ (e * m) hAddEqSubmodule
  obtain ⟨hFiber, hPowEqBy_114, -⟩ := hdInProof M.AlgebraicClosureMvPolynomialCarrier Γ.L hResidue_4 y m hytImpl
  obtain ⟨E', hResidue_7, hResidue_6⟩ := germInProof_18 M Γ _ hFiniteDimensionalEqBy_3
  have hSubLeSelfIdentity : E' ≤ submoduleInProof_58 M.AlgebraicClosureMvPolynomialCarrier y m := by
    intro x hx
    have hx' : x ∈ (E' : Set Γ.L) := hx
    rw [hResidue_7] at hx'
    obtain ⟨f, hf, rfl⟩ := hx'
    rw [hyeq]
    exact valuationWithZero_4 (e * m) f hf
  have hAB := Submodule.finrank_mono hSubLeSelfIdentity
  have hd : m * d ≤ e * m * n := by
    calc m * d ≤ m * (e * n) := Nat.mul_le_mul_left _ distInProof_13
      _ = e * m * n := by ring
  have hgg : g = g' := by omega
  have hdd : m * d = e * m * n := by omega
  refine ⟨hgg ▸ hg', ?_⟩
  have hEqImpl : E' = submoduleInProof_58 M.AlgebraicClosureMvPolynomialCarrier y m := Submodule.eq_of_le_of_finrank_eq hSubLeSelfIdentity (by omega)
  have hymImpl : y ^ m ∈ submoduleInProof_58 M.AlgebraicClosureMvPolynomialCarrier y m := by
    refine Submodule.subset_span ⟨?_, ?_⟩
    · have hmem : y ^ m ∈ Algebra.adjoin M.AlgebraicClosureMvPolynomialCarrier {y} :=
        Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton y)) m
      exact isIntegral_algebraMap (R := Algebra.adjoin M.AlgebraicClosureMvPolynomialCarrier {y}) (A := Γ.L)
        (x := ⟨y ^ m, hmem⟩)
    · rw [div_self (pow_ne_zero _ hytImpl.ne_zero)]
      exact isIntegral_one
  rw [← hEqImpl] at hymImpl
  have hPowIdentity_162 : y ^ m ∈ (E' : Set Γ.L) := hymImpl
  rw [hResidue_7] at hPowIdentity_162
  obtain ⟨φ, hAdjoinEqBy, hφ⟩ := hPowIdentity_162
  have hφt : Transcendental M.AlgebraicClosureMvPolynomialCarrier (Γ.ρ φ) := hφ ▸ hytImpl.pow hm0
  obtain ⟨hOneIdentity_17, hfd⟩ := hDL M.F M.K M.AlgebraicClosureMvPolynomialCarrier Γ.L Γ.V Γ.ρ φ Γ.gEqInl (DifferentiableOnIccCondition.valueEqZero_23 M Γ) hφt
  obtain ⟨-, hResidue_10, -⟩ := hToNatIdentity φ.1 (hnr _ hOneIdentity_17)
  have h1 := (hfd hResidue_10).2
  have h2 := (hdInProof M.F M.K hFunctionIdentity ψ (e * m) hAddEqSubmodule).2.2 φ.1 hAdjoinEqBy hOneIdentity_17
  have h3 := hPowEqBy_114 hm0
  rw [← hφ] at h3
  rw [← denInProof_13] at h2
  exact ⟨φ, hφt, le_antisymm h1 (h2.trans (h3.trans hdd).ge)⟩

end Arithmetic.SmoothCurve
