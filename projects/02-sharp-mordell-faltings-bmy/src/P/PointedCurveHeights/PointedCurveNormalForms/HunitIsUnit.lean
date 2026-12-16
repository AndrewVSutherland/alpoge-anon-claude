import P.PointedCurveHeights.PointedCurveNormalForms.ExtensionsNormalForm
import P.PointedCurveHeights.PointedCurveNormalForms.Preimage
import P.PointedCurveHeights.PointedCurveNormalForms.AdjoinIdentity
import P.PointedCurveHeights.PointedCurveNormalForms.AddMembership
import P.PointedCurveHeights.PointedCurveNormalForms.IdealIff
import P.PointedCurveHeights.PointedCurveNormalForms.SubsetAdjoin
import P.PointedCurveHeights.PointedCurveNormalForms.HahnSeriesBaseChange

noncomputable section

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl.NormalForms

open CoeffNsmulSingleZeroMulEqSmulTheory



private theorem mvPolynomialMemA_2 {S T : Type} [CommRing S] [CommRing T] [Algebra S T] (A : Subalgebra S T)
    {y z : T} (hy : y ∈ A) (hz : z ∈ A) (Q : MvPolynomial (Fin 2) S) : MvPolynomial.aeval ![y, z] Q ∈ A := by
  have h : MvPolynomial.aeval ![y, z] Q ∈ Algebra.adjoin S (Set.range ![y, z]) := by
    rw [← MvPolynomial.aeval_range]
    exact ⟨Q, rfl⟩
  refine Algebra.adjoin_le ?_ h
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hy
  · exact hz

private theorem mvPolynomialIdentity_281 {L T : Type} [Field L] [CommRing T] [Algebra L T] (A : Subalgebra L T)
    (χ : A →ₐ[L] L) {y z : T} (hy : y ∈ A) (hz : z ∈ A) (Q : MvPolynomial (Fin 2) L) :
    χ ⟨MvPolynomial.aeval ![y, z] Q, mvPolynomialMemA_2 A hy hz Q⟩ =
      MvPolynomial.eval ![χ ⟨y, hy⟩, χ ⟨z, hz⟩] Q := by
  have h1 : (⟨MvPolynomial.aeval ![y, z] Q, mvPolynomialMemA_2 A hy hz Q⟩ : A) =
      MvPolynomial.aeval ![(⟨y, hy⟩ : A), ⟨z, hz⟩] Q := by
    apply Subtype.ext
    change MvPolynomial.aeval ![y, z] Q = A.val (MvPolynomial.aeval ![(⟨y, hy⟩ : A), ⟨z, hz⟩] Q)
    have hvImpl : (fun i => A.val (![(⟨y, hy⟩ : A), ⟨z, hz⟩] i)) = ![y, z] := by
      funext i
      fin_cases i <;> rfl
    rw [MvPolynomial.comp_aeval_apply, hvImpl]
  have hvImpl : (fun i => χ (![(⟨y, hy⟩ : A), ⟨z, hz⟩] i)) = ![χ ⟨y, hy⟩, χ ⟨z, hz⟩] := by
    funext i
    fin_cases i <;> rfl
  rw [h1, MvPolynomial.comp_aeval_apply, hvImpl]
  rfl

theorem hunitIsUnit_3 : ArithmeticGenusCondition_29 := by
  intro hS hSR hAnalyticAtLeMax R _ _ g C hg finsuppSingle_53 hC
  set N := (4 * g + 2) ^ 4 with hXIdentity_2
  have hunit : ∀ k : ℕ, 0 < k → k ≤ N → IsUnit (k : R) := by
    intro k hk hkN
    obtain ⟨c, hc⟩ := Nat.dvd_factorial hk hkN
    have h : IsUnit ((small g : ℕ) : R) := finsuppSingle_53
    rw [small, hc, Nat.cast_mul] at h
    exact isUnit_of_mul_isUnit_left h
  have hCoeffLeN : 4 * g + 1 ≤ N := by
    have : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
    omega
  have hu : IsUnit ((4 * g + 1 : ℕ) : R) := hunit _ (by omega) hCoeffLeN
  have hcop : (4 * g + 1).Coprime (4 * g) := by
    rw [Nat.coprime_comm, Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  have hrel : ∀ (t : Fin (4 * g + 1) → Fin (N + 1)) (u : Fin (4 * g) → Fin (N + 1)),
      ∃ F, MvPolynomialAevalCondition_4 (4 * g + 1) (4 * g) (arithmeticGenus_2 C t) (addMembership_3 C u) F := fun t u =>
    (hS.relation R (4 * g + 1) (4 * g) _ _ (by omega) (by omega) hcop (coeffCondition_18 hC t)
      (coeffConditionAddMembership hC u)).2.2.2 g C inferInstance hC (addMemFMembershipMem t) (addMembershipMembership u)
  choose F hF using hrel
  set D : (Fin (4 * g + 1) → Fin (N + 1)) × (Fin (4 * g) → Fin (N + 1)) → R⸨X⸩ := fun l =>
    (↑hu.unit⁻¹ : R) • MvPolynomial.aeval ![arithmeticGenus_2 C l.1, addMembership_3 C l.2] (MvPolynomial.pderiv 1 (F l.1 l.2))
    with denInProof_12
  have hD : ∀ l, D l ∈ C.ring := fun l =>
    aMembership_4 _ _ (mvPolynomialMemA_2 _ (addMemFMembershipMem l.1) (addMembershipMembership l.2) _)
  have hm := coeffConditionUnit (by omega) hu (coeffCondition_18 hC 0) (coeffConditionAddMembership hC 0) (hF 0 0)
  obtain ⟨r, δ, hδ⟩ := FinsuppWeightTheory.idealIff_4 hC D hD (0, 0) hm
  refine ⟨r, δ, fun L _ _ ρ => ?_⟩
  have hC' := BaseChange.isAdmissibleInProof_2 ρ hC
  have hNlt : ∀ i j : Fin (N + 1), ((i : ℕ) : L) = ((j : ℕ) : L) → i = j := by
    have key : ∀ i j : Fin (N + 1), (i : ℕ) < j → ((i : ℕ) : L) ≠ ((j : ℕ) : L) := by
      intro i j hij heq
      have h2 : IsUnit (ρ ((j - i : ℕ) : R)) := (hunit _ (by omega) (by omega)).map ρ
      rw [map_natCast, Nat.cast_sub hij.le, heq, sub_self] at h2
      exact not_isUnit_zero h2
    intro i j hij
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · exact absurd hij (key i j h)
    · exact Fin.ext h
    · exact absurd hij.symm (key j i h)
  have : Algebra.FiniteType L (C.map ρ).ring := by
    refine (Subalgebra.fg_iff_finiteType (C.map ρ).ring).1 ⟨((Set.finite_Iic (4 * g + 1)).image (C.map ρ).f).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset, ← FinsumInductionImageSubsetRangeTheory.adjoinIdentity_4 hC']
  have hF' : ∀ t u, MvPolynomialAevalCondition_4 (4 * g + 1) (4 * g) (arithmeticGenus_2 (C.map ρ) t) (addMembership_3 (C.map ρ) u)
      (MvPolynomial.map ρ (F t u)) := fun t u => by
    rw [← baseChangeMapAddEq, ← addMembershipIdentity]
    exact mvPolynomialInProof_220 ρ (hF t u)
  rw [hδ L ρ, AlgebraMapBijectiveOfIsIntegralTheory.idealIff_6 (L := L),
    HSRCoeffSingleOfNeTheory.isIntegrallyClosedIffMvPolynomial hSR hAnalyticAtLeMax hC' hg hNlt hCoeffLeN _ hF']
  refine forall_congr' fun χ => ?_
  have hUnitIdentity : ∀ l, (D l).map ρ = ρ (↑hu.unit⁻¹ : R) • MvPolynomial.aeval
      ![arithmeticGenus_2 (C.map ρ) l.1, addMembership_3 (C.map ρ) l.2] (MvPolynomial.pderiv 1 (MvPolynomial.map ρ (F l.1 l.2))) := by
    intro l
    rw [denInProof_12, BaseChange.submoduleSystemIdentity_3, mvPolynomialIdentity_107, baseChangeMapAddEq, addMembershipIdentity, MvPolynomial.pderiv_map]
  have key : ∀ l, χ ⟨(D l).map ρ, BaseChange.adjoinInductionMemMem ρ (hD l)⟩ = ρ (↑hu.unit⁻¹ : R) *
      MvPolynomial.eval ![χ ⟨arithmeticGenus_2 (C.map ρ) l.1, addMemFMembershipMem l.1⟩, χ ⟨addMembership_3 (C.map ρ) l.2, addMembershipMembership l.2⟩]
        (MvPolynomial.pderiv 1 (MvPolynomial.map ρ (F l.1 l.2))) := by
    intro l
    have hmem := mvPolynomialMemA_2 (C.map ρ).ring (addMemFMembershipMem l.1) (addMembershipMembership l.2)
      (MvPolynomial.pderiv 1 (MvPolynomial.map ρ (F l.1 l.2)))
    have h1 : (⟨(D l).map ρ, BaseChange.adjoinInductionMemMem ρ (hD l)⟩ : (C.map ρ).ring) =
        algebraMap L (C.map ρ).ring (ρ (↑hu.unit⁻¹ : R)) * ⟨_, hmem⟩ := by
      apply Subtype.ext
      change (D l).map ρ = (algebraMap L (C.map ρ).ring (ρ (↑hu.unit⁻¹ : R)) * ⟨_, hmem⟩ : (C.map ρ).ring).1
      rw [hUnitIdentity l, algebraMapIdentity_7]
      rfl
    rw [h1, map_mul, AlgHom.commutes, mvPolynomialIdentity_281]
    rfl
  have hNeInProof : ρ (↑hu.unit⁻¹ : R) ≠ 0 := ((Units.isUnit _).map ρ).ne_zero
  simp only [key, ne_eq, mul_eq_zero, hNeInProof, false_or, Prod.exists]

end Arithmetic.MilnorWood.GenusImpl.NormalForms
