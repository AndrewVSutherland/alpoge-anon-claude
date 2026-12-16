import P.AbcPolynomialMethod.NullSpaceVanishing.ArithmeticAllDegreesFormCondition
import P.AbcPolynomialMethod.NullSpaceVanishing.DepHJ

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial ConstantTuple
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

namespace CardPrimeCondition_7

theorem qMemSubmoduleDep_7 {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → WittVectorSubfieldCarrier p} {q : submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N} (x₀ : submoduleInProof_6 (IhCases ι V)) (l : List (submoduleInProof_6 (IhCases ι V)))
    (h0 : q ∈ submoduleDep_8 p dep N y x₀) (hl : ∀ w ∈ l, q ∈ submoduleDep_8 p dep N y w) : q ∈ submoduleDep_8 p dep N y (submoduleInProof_6.submoduleInProof_45 x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show q ∈ submoduleDep_8 p dep N y a ⊓ submoduleDep_8 p dep N y (submoduleInProof_6.submoduleInProof_45 x₀ l)
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..), ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩

variable {ι κ : Type} {m s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem addBound_177 : ∀ t : subgroupInProof ι κ Unit s, subgroupInProof_11 ι κ Unit (m + 1) s t ≤ m + 1 := by
  intro t
  unfold subgroupInProof_11
  split <;> omega

theorem depInl [Fintype ι] [Fintype κ] (i : Fin s) (y : Pt p (subgroupInProof ι κ Unit s) (ResidueGeometry.PrimeFieldClosure p))
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) = y (.inl l)) (l : ι) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_10 (subgroupInProof_11 ι κ Unit (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) (m + 1) (subgroupInProof_10 κ i) y) (-1) m
      (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i l) := by
  have hm := depMembership_9 (dep := subgroupInProof_11 ι κ Unit (m + 1) s) (K := ResidueGeometry.PrimeFieldClosure p) (n := m + 1) (subgroupInProof_10 κ i)
    y (.inl l : subgroupInProof ι κ Unit s) (show m < subgroupInProof_11 ι κ Unit (m + 1) s (.inl l) from Nat.lt_succ_self m)
  have hc := depMembership_9 (dep := subgroupInProof_11 ι κ Unit (m + 1) s) (K := ResidueGeometry.PrimeFieldClosure p) (n := m + 1) (subgroupInProof_10 κ i)
    y (.inr (.inr (.inr (.inl (i, l)))) : subgroupInProof ι κ Unit s)
    (show m < subgroupInProof_11 ι κ Unit (m + 1) s (.inr (.inr (.inr (.inl (i, l))))) from Nat.lt_succ_self m)
  simp only [RenameXSupportMonomialSubsetTheory.inlMembership_3, RenameXSupportMonomialSubsetTheory.inrMembership_4, ↓reduceIte] at hm hc
  have e1 : -(p : ℤ) ^ (m + 1 - subgroupInProof_11 ι κ Unit (m + 1) s (.inl l)) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  have e2 : -(p : ℤ) ^ (m + 1 - subgroupInProof_11 ι κ Unit (m + 1) s (.inr (.inr (.inr (.inl (i, l)))))) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  rw [e1] at hm
  rw [e2] at hc
  have key : totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i l =
      (aevalIdentity p (subgroupInProof_11 ι κ Unit (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) (.inl l) -
          Pt.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit (m + 1) s)) y (.inl l)) -
        (aevalIdentity p (subgroupInProof_11 ι κ Unit (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) (.inr (.inr (.inr (.inl (i, l))))) -
          Pt.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit (m + 1) s)) y
            (.inr (.inr (.inr (.inl (i, l)))))) := by
    simp only [totalDegreeLeAeval, subgroupSubfield, Pt.map, hy]
    abel
  rw [key]
  exact RenameXSupportMonomialSubsetTheory.subEqAddNeg_2 hm hc

theorem valuesInProof_2 [Fintype ι] [Fintype κ] (n : ℕ) (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (i : Fin s)
    (g : ι → Fin (traceEnd ι n s k + 1)) (l : ι) :
    valuesInProof (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) =
      valuesInProof (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) (.inl l) := by
  simp [valuesInProof, Pt.valuationBound_3, elimTraceEnd_2, subgroupInProof_11]

end CardPrimeCondition_7

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SupportMonomialSubsetWeightTheory (qMemDep_2 valueNonneg_21) in
theorem supIdentitySubfield : CardPrimeCondition_7 := by
  intro _h ι κ _ _ n s k _ _ hn _ _ p _ z ρ pl N _ _ i C A ElimCardValuationSubringCondition DA _ hC hA hN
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
    have hB := RenameXSupportMonomialSubsetTheory.depMembership_18 (CardPrimeCondition_7.addBound_177 (ι := ι) (κ := κ) (s := s)) zero_le_one
      (RenameXSupportMonomialSubsetTheory.depUniv (p := p) i) (depMembership J hC)
    have hH := RenameXSupportMonomialSubsetTheory.monomialMemDep_2 (CardPrimeCondition_7.addBound_177 (ι := ι) (κ := κ) (s := s))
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
    have hB := RenameXSupportMonomialSubsetTheory.depMembership_18 (CardPrimeCondition_7.addBound_177 (ι := ι) (κ := κ) (s := s)) le_rfl
      (RenameXSupportMonomialSubsetTheory.depPointSubmodule (p := p) hi') (depMembership J hC)
    have hH := RenameXSupportMonomialSubsetTheory.monomialMemDep_2 (CardPrimeCondition_7.addBound_177 (ι := ι) (κ := κ) (s := s))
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
      have hI := RenameXSupportMonomialSubsetTheory.monomialMemDep (CardPrimeCondition_7.addBound_177 (ι := ι) (κ := κ) (s := s))
        (CardPrimeCondition_7.depInl (p := p) i _ (CardPrimeCondition_7.valuesInProof_2 (m + 1) z ρ pl i g)) hJ'
      have := mulMemDep_5 (valueNonneg_21 _) hI (subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) * A)
      convert this using 1
      ring
    refine ⟨hOT, ?_⟩
    unfold singleIdentityLeD
    refine CardPrimeCondition_7.qMemSubmoduleDep_7 _ _ (hptImpl _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact hptImpl g

end Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
