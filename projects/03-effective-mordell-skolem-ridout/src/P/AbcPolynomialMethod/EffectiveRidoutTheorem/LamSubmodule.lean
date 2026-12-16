module
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.ExistsLift
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.ElimInr
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.DepLam

@[expose] public section

noncomputable section
namespace Arithmetic.Roth
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem lamSubmodule_4 : PrimeMvPolynomialCondition_34 := by
  intro p _ n d k t R F A E lam s M τ _ hd hF hA naturalInProof_42 isIntegralInProof_181 hlam _ _ hMdImpl _ h0 h1 h2
  classical
  obtain ⟨Q, hQ, hOneLeMul_3⟩ := existsLiftSupport p n d t R F A E hF hA isIntegralInProof_181
  obtain ⟨hMulEqMulComm, elimInProof_170⟩ := Submodule.mem_inf.1 hQ
  set Qh := ∑ a ∈ Q.support.filter (fun a => 1 ≤ asIdealEqP p arithmeticRoth_65 a), monomial a (Q.coeff a) with multinomialInProof_2
  set DiffNegOneZsmulTheory := ∑ a ∈ Q.support.filter (fun a => ¬ 1 ≤ asIdealEqP p arithmeticRoth_65 a), monomial a (Q.coeff a) with hQl
  have hsplit : Q = Qh + DiffNegOneZsmulTheory := by
    rw [multinomialInProof_2, hQl, Finset.sum_filter_add_sum_filter_not]
    exact Q.as_sum
  have hmonImpl : ∀ (ω : Option (Fin 3) → ℝ) (P : ℝ → Prop) (a : ProjectiveVarietiesCondition (fun _ : Option (Fin 3) => n))
      (c : ResidueGeometry.PrimeFieldClosure p), P (asIdealEqP p ω a) →
      ∀ b ∈ (monomial a c : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : Option (Fin 3) => n)).support, P (asIdealEqP p ω b) := by
    intro ω P a c h b hb
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    exact h
  have hValuationIdentity_16 : Qh ∈ submoduleDep_2 p (fun _ : Option (Fin 3) => n) (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_45 d) E := by
    rw [multinomialInProof_2]
    exact Submodule.sum_mem _ fun a ha =>
      depIffSupport_2.2 (hmonImpl _ (· = E) a _ (depIffSupport_2.1 hMulEqMulComm a (Finset.mem_filter.1 ha).1))
  have hMulEqOne_3 : Qh ∈ submoduleDep_3 p (fun _ : Option (Fin 3) => n) (ResidueGeometry.PrimeFieldClosure p) arithmeticRoth_65 1 := by
    rw [multinomialInProof_2]
    exact Submodule.sum_mem _ fun a ha => depIffSupport_3.2 (hmonImpl _ (1 ≤ ·) a _ (Finset.mem_filter.1 ha).2)
  have hLENeZero : DiffNegOneZsmulTheory ∈ submoduleDep_2 p (fun _ : Option (Fin 3) => n) (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_45 d) E := by
    rw [hQl]
    exact Submodule.sum_mem _ fun a ha =>
      depIffSupport_2.2 (hmonImpl _ (· = E) a _ (depIffSupport_2.1 hMulEqMulComm a (Finset.mem_filter.1 ha).1))
  have hlt : DiffNegOneZsmulTheory ∈ submoduleDep_3 p (fun _ : Option (Fin 3) => n) (ResidueGeometry.PrimeFieldClosure p) arithmeticRoth_55 t := by
    rw [hQl]
    exact Submodule.sum_mem _ fun a ha =>
      depIffSupport_3.2 (hmonImpl _ ((t : ℝ) ≤ ·) a _ (depIffSupport_3.1 elimInProof_170 a (Finset.mem_filter.1 ha).1))
  have hlg : DiffNegOneZsmulTheory ∈ submoduleDep_6 p (fun _ : Option (Fin 3) => n) (ResidueGeometry.PrimeFieldClosure p) arithmeticRoth_65 1 := by
    rw [hQl]
    exact Submodule.sum_mem _ fun a ha =>
      depIffSupport_4.2 (hmonImpl _ (· < 1) a _ (not_le.1 (Finset.mem_filter.1 ha).2))
  have hlowImpl := lamSubmodule_5 p n d t R F DiffNegOneZsmulTheory E lam s M τ hd hF hlam hMdImpl h0 h1 h2
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hLENeZero, hlt⟩, hlg⟩)
  have hAddBound_17 := submoduleMemInf_4 p n d k R F Qh E hd hF naturalInProof_42 (Submodule.mem_inf.2 ⟨hValuationIdentity_16, hMulEqOne_3⟩)
  obtain ⟨hLogEqLogLeSelf, realInProof_36⟩ := Submodule.mem_inf.1 hlowImpl
  obtain ⟨hl1Impl, hl2Impl⟩ := Submodule.mem_inf.1 hLogEqLogLeSelf
  refine ⟨subfieldInProof_50 p n R F DiffNegOneZsmulTheory, Submodule.mem_inf.2 ⟨Submodule.mem_inf.2
    ⟨depIffSupport.2 fun a ha => (depIffSupport.1 hl1Impl a ha).trans naturalInProof_42, hl2Impl⟩, realInProof_36⟩, ?_⟩
  have e : subfieldInProof_27 p n R A - subfieldInProof_50 p n R F DiffNegOneZsmulTheory = subfieldInProof_50 p n R F Qh := by
    rw [← hOneLeMul_3, hsplit, map_add]
    ring
  rw [e]
  exact hAddBound_17

end Arithmetic.Roth
