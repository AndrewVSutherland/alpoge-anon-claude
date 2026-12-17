import P.AbcPolynomialMethod.WittExtensionAxioms.ArithmeticAllDegreesFormCondition

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFactTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.WittCellGeometry Arithmetic.AllDegreesForm RadialMetricAction

theorem depElimInr_2 : ArithmeticAllDegreesFormCondition_84 := by
  intro depInProof_137 submoduleZMod_29 hClosedBallCons hRootInProof_3 submoduleZModDep p _ _ W n ζ ξ κ l ι _ _ dep E s hp hDepPos_3 hC hE
  have hj : ∀ β : WittCoordinatePolynomials.elimInr dep, fIff dep β < n := fun β => lt_of_lt_of_le β.2 (hDepPos_3 β.1.1)
  obtain ⟨b, hb⟩ := hC.action (fIff dep) hj E hE
  let d : CardSubMembershipCondition ζ κ (fIff dep) E := ⟨hC.exact, hj, hE, b⟩
  choose c₁ hc₁ using fun β : WittCoordinatePolynomials.elimInr dep => depInProof_137 p (b.X β) (b.logLeNatAbs β) hp
  let mapDomainEqDegree : (ι → WittVectorSubfieldCarrier p) → ι → WittVectorSubfieldCarrier p := fun y i => (WittVector.frobenius)^[dep i - 1] (y i)
  choose c₂ hc₂ using fun q : WittCoordinatePolynomials.elimInr dep × s => hb q.1 (mapDomainEqDegree q.2.1 q.1.1.1)
  obtain ⟨C, sizesInProof_6⟩ := (Set.finite_range (Sum.elim c₁ c₂)).bddAbove
  have hK₁ : ∀ β, c₁ β ≤ ⌈C⌉₊ := fun β => (sizesInProof_6 ⟨Sum.inl β, rfl⟩).trans (Nat.le_ceil C)
  have hK₂ : ∀ q, c₂ q ≤ ⌈C⌉₊ := fun q => (sizesInProof_6 ⟨Sum.inr q, rfl⟩).trans (Nat.le_ceil C)
  refine ⟨d, Fintype.card (WittCoordinatePolynomials.elimInr dep) * ⌈C⌉₊, ?_⟩
  filter_upwards [eventually_all.2 hc₁, eventually_all.2 hc₂] with D hPowBound_73 hPowBound_75
  choose u hu using hPowBound_73
  let u' : ∀ β, PrimeZModWittVectorStabData (d.prodIdentity_5 β) D (⌈C⌉₊ : ℕ) := fun β => (u β).mono (hK₁ β)
  obtain ⟨w, hw⟩ := submoduleZMod_29 p W n ζ κ (fIff dep) E d D ⌈C⌉₊ u'
  refine ⟨w, fun y hy x hx T a => ?_⟩
  have hsplit := hRootInProof_3 p W n ζ ξ κ dep E (mapDomainEqDegree y) hj hC.matrixNeZero hE (hClosedBallCons p dep (mapDomainEqDegree y))
  have hpD : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have ht : ∀ β, LocSubmoduleCondition_2 ((u' β).U (x β)).1 (d.prodIdentity_5 β 0).up
      (ξ E (matrixInProof_177 β (mapDomainEqDegree y β.1.1)) (Pi.single ((), ⟨β.1.2, hj β⟩) 1)) ((⌈C⌉₊ : ℕ) / (p : ℝ) ^ D) := by
    intro β
    have hn := (subgroupSubIff.1 (hPowBound_75 ⟨β, y, hy⟩ (x β) (hx β))).1
    rw [← hu β (x β)] at hn
    exact hn.mono (div_le_div_of_nonneg_right (hK₂ _) hpD.le)
  have algebraMapInProof_147 := submoduleZModDep p W n ζ κ (fIff dep) E d D _ u' x _ (matrixFinrankIdentity ξ E (mapDomainEqDegree y)) _ hsplit.1 hsplit.2 ht T
  have hcard : (T.card : ℝ) * ((⌈C⌉₊ : ℕ) / (p : ℝ) ^ D) ≤
      ((Fintype.card (WittCoordinatePolynomials.elimInr dep) * ⌈C⌉₊ : ℕ) : ℝ) / (p : ℝ) ^ D := by
    rw [Nat.cast_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ T)) (by positivity)
  have key := algebraMapInProof_147.mono hcard a
  rw [hw x]
  simp only [subInProof_29, mul_one]
  exact key

end Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFactTheory_2
