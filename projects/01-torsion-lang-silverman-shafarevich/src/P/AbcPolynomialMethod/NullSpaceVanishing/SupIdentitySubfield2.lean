import P.AbcPolynomialMethod.NullSpaceVanishing.NumberFieldCardCondition
import P.AbcPolynomialMethod.NullSpaceVanishing.Subfield
import P.AbcPolynomialMethod.NullSpaceVanishing.SupIdentitySubfield

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple.RuleSystem.Over
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

open Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2.CardPrimeCondition_8 in
theorem transLeSubgroup [CardNatAbsCondition] : CardPrimeCondition_8 := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N hρ i B A DA hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (subgroupInProof ι κ Unit s)) l, 0 ≤ valuationLtOne_2 T l := fun T l => by unfold valuationLtOne_2; split_ifs <;> norm_num
  rw [← subfieldEqSupIdentity (s := s) p ρ B, mulEqSupport_2 _ _ A (fun a => intermediateFieldInProof_2 k s * N < asIdealEqP p (valuationLtOne_2 (univFilter_23 κ)) a)]
  set G := ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ => n) (subfieldInProof_53 κ n p) (monomial B 1) with hG
  set σ := ev (ResidueGeometry.PrimeFieldClosure p) (depInProof_58 κ n) (subfieldSubgroup_2 (n := n) s p ρ) with hσ
  set y := valuesInProof (s := s) (k := k) n z ρ pl with hy
  have hdegImpl : ∀ a ∈ G.support, asIdealEqP p (valuationLtOne_2 (Finset.univ : Finset (Bool × κ))) a = asIdealEqP p 1 B := fun a ha => by
    have e1 : asIdealEqP p (1 : κ → ℝ) B = asIdealEqP p (valuationLtOne_2 (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [valuationLtOne_2]
    rw [e1, finsuppIdentity_12 (p := p) (dep := depInProof_58 κ n) (n := n) (fun _ => le_rfl) _ a,
      finsuppIdentity_12 (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B, finsuppIdentity_37 p B a ha]
  have hOT : ∀ S : Finset (ProjectiveVarietiesCondition (depInProof_58 κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ submoduleDep_5 p (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := subfieldSubfieldSubgroup (s := s) p hn hk ρ hρ a
      rw [hdegImpl a (hS ha)] at h1
      have h2 := mulMemDep (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact depIffSupport_4.2 fun b hb => (depIffSupport.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => intermediateFieldInProof_2 k s * N < asIdealEqP p (valuationLtOne_2 (univFilter_23 κ)) a),
      G.coeff a • σ (monomial a 1) * A ∈
        submoduleDep_4 (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) (y (.inl ()))
          (valuationLtOne_2 (subgroupInProof_29 (ι := ι) (φ := Unit) (s := s) κ)) (intermediateFieldInProof_2 k s * N) := by
    have h0 : y (.inl ()) = 0 := funext fun l => Function.iterate_fixed (map_zero _) _
    rw [h0, depIdentity_9]
    refine Submodule.sum_mem _ fun a ha => ?_
    have ha2Impl := (Finset.mem_filter.1 ha).2
    have h1 := subfieldSubfieldSubgroup_2 (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ submoduleDep_7 p (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p)
        (valuationLtOne_2 (subgroupInProof_29 (ι := ι) (φ := Unit) (s := s) κ)) (intermediateFieldInProof_2 k s * N) :=
      depIffSupport_5.2 fun b hb => ha2Impl.trans_le (depIffSupport_3.1 h1 b hb)
    have h3 := mulMemDep_6 h2 (depIffSupport_3.2 fun b _ => degreeNonneg (hω _) b : A ∈ submoduleDep_3 p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have hspecInProof : ∀ g : ι → Fin (traceEnd ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ intermediateFieldInProof_2 k s * N < asIdealEqP p (valuationLtOne_2 (univFilter_23 κ)) a),
        G.coeff a • σ (monomial a 1) * A ∈
        submoduleDep_4 (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) (y (.inr (.inr (i, g))))
          (valuationLtOne_2 (subgroupInProof_10 (ι := ι) (φ := Unit) κ i)) (2 * intermediateFieldInProof_2 k s * N) := by
    intro g
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨ha1Impl, ha2Impl⟩ := Finset.mem_filter.1 ha
    have hsplit : asIdealEqP p (valuationLtOne_2 (Finset.univ : Finset (Bool × κ))) a =
        asIdealEqP p (valuationLtOne_2 (univFilter_23 κ)) a + asIdealEqP p (valuationLtOne_2 (univFilter_24 κ)) a := by
      rw [← addIdentity_111]; congr 1; funext toAffinePoint
      rcases toAffinePoint with ⟨b, c⟩; cases b <;> simp [valuationLtOne_2, univFilter_23, univFilter_24]
    have hE : 2 * intermediateFieldInProof_2 k s * N < asIdealEqP p (valuationLtOne_2 (univFilter_24 κ)) a := by
      have := hdegImpl a ha1Impl; push Not at ha2Impl; linarith
    have h1 := subgroupSubfield_2 (p := p) (s := s) hn z ρ pl i g a
    have h2 : σ (monomial a 1) ∈ submoduleDep_4 (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) (y (.inr (.inr (i, g))))
        (valuationLtOne_2 (subgroupInProof_10 (ι := ι) (φ := Unit) κ i)) (2 * intermediateFieldInProof_2 k s * N) :=
      Submodule.mem_comap.2 (depIffSupport_5.2 fun b hb => hE.trans_le (depIffSupport_3.1 h1 b hb))
    have h3 := mulMemDep_5 (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold DepSubmoduleDepCondition
  refine ⟨add_mem (hOT _ (Finset.filter_subset _ _)) (hOT _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ submoduleDep_8 p (subgroupInProof_11 ι κ Unit n s) N y (singleIdentityLeD κ n i) ⊔ submoduleDep_8 p (subgroupInProof_11 ι κ Unit n s) N y (natAddZeta κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, hOT _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, hOT _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold singleIdentityLeD
  refine qMemSubmoduleDep_7 p _ N y _ _ (hspecInProof _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact hspecInProof _

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SupportMonomialSubsetWeightTheory (qMemDep_2 valueNonneg_21) in
theorem supIdentitySubfield [CardNatAbsCondition] : CardPrimeCondition_7 := by
  intro _h ι κ _ _ n s k _ _ hn _ _ p _ z ρ pl N i C A ElimCardValuationSubringCondition DA _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have hZModIdentity_7 : supIdentity (κ := κ) (φ := Unit) (s := s) p (m + 1) C =
      ∑ J ∈ (isRelPrimeBind p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) C).support,
        subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
          ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) := by
    rw [← RenameXSupportMonomialSubsetTheory.inlGt_2 (κ := κ) (φ := Unit) (m := m) (s := s) (p := p) C,
      ← RenameXSupportMonomialSubsetTheory.pointSubmodule_3 (ι := ι) (κ := κ) (φ := Unit) (m := m) (p := p) i,
      aevalIdentity_10 _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [RenameXSupportMonomialSubsetTheory.pointSubmoduleGt]
  have hdegImpl : ∀ J : ProjectiveVarietiesCondition (fun _ : ι => m + 1),
      subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
        ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) ∈
        submoduleDep p _ _ 1 ElimCardValuationSubringCondition := by
    intro J
    have hB := RenameXSupportMonomialSubsetTheory.depMembership_18 (MvPolynomialEvalCondition_2.CardPrimeCondition_7.addBound_177 (ι := ι) (κ := κ) (s := s)) zero_le_one
      (RenameXSupportMonomialSubsetTheory.depUniv (p := p) i) (depMembership J hC)
    have hH := RenameXSupportMonomialSubsetTheory.monomialMemDep_2 (MvPolynomialEvalCondition_2.CardPrimeCondition_7.addBound_177 (ι := ι) (κ := κ) (s := s))
      (RenameXSupportMonomialSubsetTheory.depInProof_42 (p := p) Finset.univ i) J 1
    rw [RenameXSupportMonomialSubsetTheory.pointSubmoduleGt, ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SupportMonomialSubsetWeightTheory.univEqOne] at hB
    rw [ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SupportMonomialSubsetWeightTheory.univEqOne] at hH
    exact qMemDep_2 (fun _ => le_rfl) (by simp only [Int.cast_one, one_mul, sub_add_cancel, le_refl])
      (mulMemDep hB hH)
  have hoff : ∀ J : ProjectiveVarietiesCondition (fun _ : ι => m + 1), asIdealEqP p 1 J ≤ 2 * intermediateFieldInProof_2 k s * N → ∀ i' : Fin s, i' < i →
      subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
        ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) ∈
        submoduleDep p _ _ (valuationLtOne_2 (subgroupInProof_10 κ i')) (2 * intermediateFieldInProof_2 k s * N) := by
    intro J hJImpl i' hi'
    have hB := RenameXSupportMonomialSubsetTheory.depMembership_18 (MvPolynomialEvalCondition_2.CardPrimeCondition_7.addBound_177 (ι := ι) (κ := κ) (s := s)) le_rfl
      (RenameXSupportMonomialSubsetTheory.depPointSubmodule (p := p) hi') (depMembership J hC)
    have hH := RenameXSupportMonomialSubsetTheory.monomialMemDep_2 (MvPolynomialEvalCondition_2.CardPrimeCondition_7.addBound_177 (ι := ι) (κ := κ) (s := s))
      (RenameXSupportMonomialSubsetTheory.depInProof_42 (p := p) (subgroupInProof_10 κ i') i) J 1
    rw [RenameXSupportMonomialSubsetTheory.pointSubmoduleGt] at hB
    exact qMemDep_2 (fun _ => le_rfl)
      (by simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]; exact hJImpl) (mulMemDep hB hH)
  refine ⟨(isRelPrimeBind p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) C).support.filter (fun J => asIdealEqP p 1 J ≤ 2 * intermediateFieldInProof_2 k s * N),
    fun J hJImpl => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 hJImpl).2
    exact ⟨hJ', hdegImpl J, hoff J hJ'⟩
  ·
    have hsplit : supIdentity (κ := κ) (φ := Unit) (s := s) p (m + 1) C * A -
        ∑ J ∈ (isRelPrimeBind p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) C).support.filter
            (fun J => asIdealEqP p 1 J ≤ 2 * intermediateFieldInProof_2 k s * N),
          subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
            ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A =
        ∑ J ∈ (isRelPrimeBind p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) C).support.filter
            (fun J => ¬ asIdealEqP p 1 J ≤ 2 * intermediateFieldInProof_2 k s * N),
          subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
            ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A := by
      rw [hZModIdentity_7, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
        (isRelPrimeBind p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) C).support (fun J => asIdealEqP p 1 J ≤ 2 * intermediateFieldInProof_2 k s * N)]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    have hOT : ∑ J ∈ (isRelPrimeBind p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) C).support.filter
            (fun J => ¬ asIdealEqP p 1 J ≤ 2 * intermediateFieldInProof_2 k s * N),
          subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
            ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A ∈
        submoduleDep_5 p (subgroupInProof_11 ι κ Unit (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) N :=
      Submodule.sum_mem _ fun J _ => depIffSupport_4.2 fun a ha => (depIffSupport.1 (mulMemDep (hdegImpl J) hA) a ha).trans_lt hN
    have hptImpl : ∀ g : ι → Fin (traceEnd ι (m + 1) s k + 1),
        ∑ J ∈ (isRelPrimeBind p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) C).support.filter
            (fun J => ¬ asIdealEqP p 1 J ≤ 2 * intermediateFieldInProof_2 k s * N),
          subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
            ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A ∈
        submoduleDep_4 (subgroupInProof_11 ι κ Unit (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) (valuesInProof (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))))
          (valuationLtOne_2 (subgroupInProof_10 κ i)) (2 * intermediateFieldInProof_2 k s * N) := by
      intro g
      refine Submodule.sum_mem _ fun J hJImpl => ?_
      have hJ' : 2 * intermediateFieldInProof_2 k s * N < asIdealEqP p 1 J := not_le.1 (Finset.mem_filter.1 hJImpl).2
      have hI := RenameXSupportMonomialSubsetTheory.monomialMemDep (MvPolynomialEvalCondition_2.CardPrimeCondition_7.addBound_177 (ι := ι) (κ := κ) (s := s))
        (MvPolynomialEvalCondition_2.CardPrimeCondition_7.depInl (p := p) i _ (MvPolynomialEvalCondition_2.CardPrimeCondition_7.valuesInProof_2 (m + 1) z ρ pl i g)) hJ'
      have := mulMemDep_5 (valueNonneg_21 _) hI (subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) * A)
      convert this using 1
      ring
    refine ⟨hOT, ?_⟩
    unfold singleIdentityLeD
    refine MvPolynomialEvalCondition_2.CardPrimeCondition_7.qMemSubmoduleDep_7 _ _ (hptImpl _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact hptImpl _

end Arithmetic.ConstantTuple.RuleSystem.Over
