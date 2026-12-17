import P.AbcPolynomialMethod.WittExtensionAxioms.ArithmeticAllDegreesFormCondition
import P.AbcPolynomialMethod.GradedOperatorSlices.FinsuppSingle
import P.AbcPolynomialMethod.GradedOperatorSlices.MaxIdentity

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFactTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.WittCellGeometry Arithmetic.AllDegreesForm RadialMetricAction
open FiniteMassSubmoduleSystem SubmoduleSystem ArithmeticProofFramework.ResidueGeometry

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ} {ζ : Ultralimits.BotStepLinesCases W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → MixedSampleSpace → ZMod (p ^ n)}

omit [Fintype σ] in
private theorem insertEqSingle {β : σ} {T : Finset σ} (h : β ∉ T) : aevalIdentity_3 (insert β T) = Pi.single β 1 + aevalIdentity_3 T := by
  ext β' : 1
  by_cases e : β' = β
  · simp [aevalIdentity_3, e, h]
  · simp [aevalIdentity_3, e]

private theorem insertIdentity_4 (d : CardSubMembershipCondition ζ κ j E) (z : σ → ℤ) {β : σ} {T : Finset σ} (h : β ∉ T) :
    fractionRingSubring ζ j E z (aevalIdentity_3 (insert β T)) 0 = (d.prodIdentity_5 β (z β)).up ⊞₂ fractionRingSubring ζ j E z (aevalIdentity_3 T) 0 := by
  rw [← d.singleEqProdIdentity_2, ← d.addIdentity_143, insertEqSingle h, add_zero]

private theorem inductionOnEmptyEq_2 (d : CardSubMembershipCondition ζ κ j E) {z z' : σ → ℤ} {T : Finset σ} (h : ∀ β ∈ T, z β = z' β) :
    fractionRingSubring ζ j E z (aevalIdentity_3 T) 0 = fractionRingSubring ζ j E z' (aevalIdentity_3 T) 0 := by
  induction T using Finset.induction_on with
  | empty => exact (d.aevalEqU z fun _ => le_rfl).trans (d.aevalEqU z' fun _ => le_rfl).symm
  | insert β T hβ ih =>
    rw [insertIdentity_4 d z hβ, insertIdentity_4 d z' hβ, h β (Finset.mem_insert_self β T),
      ih fun β' hβ' => h β' (Finset.mem_insert_of_mem hβ')]

private theorem prodIdentity_115 (d : CardSubMembershipCondition ζ κ j E) (β β' : σ) (h : β ≠ β') (w w') :
    (d.prodIdentity_5 β w).DifferentiableOnIccCondition (d.prodIdentity_5 β' w').up ∧ (d.prodIdentity_5 β w).DifferentiableOnIccCondition (d.prodIdentity_5 β' w').totalDegreeIffEval := d.prodIdentity_15 h w w'

section Product
variable {d : CardSubMembershipCondition ζ κ j E} {D : ℕ} {c : ℝ} (u : ∀ β, PrimeZModWittVectorStabData (d.prodIdentity_5 β) D c)

private def overInProof_22 (ξ : WittCoordinatePolynomials.Pt p σ (intermediateFieldAlgebraicClosure p)) : (mvPolynomialMatrix W.M)ˣ :=
  valInvMulIdentity (prodIdentity_115 d) (fun β => (u β).U (ξ β)) fun β => (u β).over (ξ β)

private theorem overIdentity_7 (ξ : WittCoordinatePolynomials.Pt p σ (intermediateFieldAlgebraicClosure p)) :
    (overInProof_22 u ξ).1 = univToList fun β => ((u β).U (ξ β)).1 := rfl

private theorem overIdentity_9 (ξ : WittCoordinatePolynomials.Pt p σ (intermediateFieldAlgebraicClosure p)) :
    (overInProof_22 u ξ)⁻¹.1 = univToList fun β => ((u β).U (ξ β))⁻¹.1 := rfl

private theorem overEqOne_2 : overInProof_22 u 0 = 1 :=
  Units.ext (by simp only [overIdentity_7, Pi.zero_apply, PrimeZModWittVectorStabData.U_zero]; exact oneIdentity_48)

private theorem cellOverGt {f : σ → WittVector p (intermediateFieldAlgebraicClosure p) → mvPolynomialMatrix W.M} {co : ∀ β, (Fin (j β + 1) →₀ ℕ) → mvPolynomialMatrix W.M}
    (hf : ∀ β ξ, Over (d.prodIdentity_5 β) (f β ξ)) (grImpl : ∀ β, IsLocalRingIdealCondition (d.prodIdentity_5 β 0) D (f β) (co β)) :
    d.aMemIntermediateField.SubalgebraEndSupportCondition D fun ξ => univToList fun β => f β (ξ β) := fun k k' => by
  have cell := d.aMemIntermediateField.maxIdentity_11 d.cellIff_2.hCellEqProdIdentity d.cellIff_2.hCellEqProdIdentity_2 D
  have pr : ∀ (k : σ → ℤ) β, Over (d.prodIdentity_5 β) ((d.prodIdentity_5 β 0).degreeOfEqMinpoly p D (k β)) := fun _ _ => .instMulIdentityCard 0 _
  obtain ⟨x, wt, val⟩ := prodMemAddSubmonoid (fun β => (grImpl β).mulMemAddSubmonoid (k' β) (k β)) Finset.univ.toList
  refine ⟨x, fun I hI β => ?_, fun ξ => ?_⟩
  · rw [wt I hI, Finset.sum_map_toList, Finset.univ_sum_single]
  · rw [cell, cell, mulIdentity_210 (prodIdentity_115 d) (pr k') fun β => hf β _,
      mulIdentity_210 (prodIdentity_115 d) (fun β => (pr k' β).mul (hf β _)) (pr k)]
    exact val ξ

private theorem stabOver_2 {S : W.M.Sub Unit} (h : ∀ β w, (d.prodIdentity_5 β w).MeasurableSetCellCondition S)
    (ξ : WittCoordinatePolynomials.Pt p σ (intermediateFieldAlgebraicClosure p)) : Stab (overInProof_22 u ξ).1 S :=
  stabProd (fun β => (u β).stabInProof_10 _ (h β)) _

private theorem commuteOver_2 (ξ : WittCoordinatePolynomials.Pt p σ (intermediateFieldAlgebraicClosure p)) {F : Set (σ → ℝ)} (hF : MeasurableSet F) :
    Commute (overInProof_22 u ξ).1 (d.aMemIntermediateField.e (morGt ⁻¹' F)) :=
  d.aMemIntermediateField.commuteInProof_16 (measurableMorGt hF) (stabOver_2 u (fun β w => d.prodIdentityCell β w hF) ξ)
    (stabOver_2 u (fun β w => d.prodIdentityCell β w hF.compl) ξ)

private theorem cellIdentity_17 (ξ : WittCoordinatePolynomials.Pt p σ (intermediateFieldAlgebraicClosure p)) (β : σ) (a : ℝ) :
    (d.C.cell {ω | a ≤ (ω β).2}).subInProof_3 (overInProof_22 u ξ).1 = d.C.cell {ω | a ≤ (ω β).2} := by
  rw [d.cellIff_2.hCellEqStep, ← d.singleIdentity_38 0]
  exact aEqB_4 (stabOver_2 u (fun β' w => d.lamInProof_4 β' w 0 rfl a) ξ) (appIdentitySubalgebraEnd _ _).ge

variable (hc : 0 ≤ c)
include hc

private theorem overCard_2 (ξ ε : WittCoordinatePolynomials.Pt p σ (intermediateFieldAlgebraicClosure p)) (β : σ) :
    LocSubmoduleCondition_2 ((overInProof_22 u ε)⁻¹ * (overInProof_22 u ξ)⁻¹ * overInProof_22 u (ξ + ε)).1 (d.prodIdentity_5 β 0).up (d.prodIdentity_5 β 0).up
      (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have inv : ∀ (ξ : WittCoordinatePolynomials.Pt p σ (intermediateFieldAlgebraicClosure p)) β, Over (d.prodIdentity_5 β) ((u β).U (ξ β))⁻¹.1 :=
    fun ξ β => ((u β).over _).fderivIdentity
  rw [Units.val_mul, Units.val_mul, overIdentity_9, overIdentity_9, overIdentity_7,
    mulIdentity_210 (prodIdentity_115 d) (inv ε) (inv ξ),
    mulIdentity_210 (prodIdentity_115 d) (fun β => (inv ε β).mul (inv ξ β)) fun β => (u β).over _, ← Finset.card_univ,
    ← Finset.length_toList]
  refine prodInProof_3 (fun β' => ?_) _
  by_cases h : β' = β
  · subst h
    exact (subgroupSubIff.1 ((u β').castGtDistinct (ξ β') (ε β'))).1
  · have comapBoundZeroLeOneLe := fun a w => (d.prodIdentity_15 h w 0).1 a
    refine (LocSubmoduleCondition_2.subZeroSubmoduleSystem fun a => ?_).mono (by positivity)
    exact (((u β').stabInProof_3 _ (comapBoundZeroLeOneLe a)).mul ((u β').stabInProof_3 _ (comapBoundZeroLeOneLe a))).mul ((u β').stabInProof_10 _ (comapBoundZeroLeOneLe a))

private theorem offIteEqRight {z z' : σ → ℤ} {β : σ} (h₀ : z β = 0) (off : ∀ β', β' ≠ β → z' β' = z β')
    (T : Finset σ) : LocSubmoduleCondition_2 ((u β).U (z' β)).1 (fractionRingSubring ζ j E z (aevalIdentity_3 T) 0) (fractionRingSubring ζ j E z' (aevalIdentity_3 T) 0) (c / (p : ℝ) ^ D) := by
  have sumMemSubmodule_2 : ∀ T : Finset σ, β ∉ T → LocSubmoduleCondition_2 ((u β).U (z' β)).1 (fractionRingSubring ζ j E z (aevalIdentity_3 T) 0) (fractionRingSubring ζ j E z' (aevalIdentity_3 T) 0) 0 :=
    fun T hT => by
    rw [inductionOnEmptyEq_2 d (z := z') (z' := z) fun β' hβ' => off β' fun e => hT (e ▸ hβ')]
    exact .subZeroSubmoduleSystem fun a => (u β).stabInProof_10 _ fun w => d.lamInProof_4 β w z (ite_eq_right hT) a
  by_cases hβ : β ∈ T
  · rw [← Finset.insert_erase hβ, insertIdentity_4 d z (T.notMem_erase β), insertIdentity_4 d z' (T.notMem_erase β), h₀,
      Int.cast_zero]
    simpa only [add_zero] using (subgroupSubIff.1 ((u β).pt (z' β))).1.box (sumMemSubmodule_2 _ (T.notMem_erase β))
  · exact (sumMemSubmodule_2 T hβ).mono (by positivity)

private theorem prodGt_25 (z : σ → ℤ) (T : Finset σ) {l : List σ} (hl : l.Nodup) :
    LocSubmoduleCondition_2 (l.map fun β => ((u β).U (z β)).1).prod (fractionRingSubring ζ j E 0 (aevalIdentity_3 T) 0)
      (fractionRingSubring ζ j E (fun β => if β ∈ l then z β else 0) (aevalIdentity_3 T) 0) (l.length * (c / (p : ℝ) ^ D)) := by
  induction l with
  | nil => simpa [Pi.zero_def] using LocSubmoduleCondition_2.subZeroSubmoduleSystem fun a => Stab.ackMembership ((fractionRingSubring ζ j E 0 (aevalIdentity_3 T) 0).step a)
  | cons β l ih =>
    obtain ⟨hβ, hl⟩ := List.nodup_cons.1 hl
    have step := offIteEqRight u hc (z := fun β => if β ∈ l then z β else 0)
      (z' := fun β' => if β' ∈ β :: l then z β' else 0) (ite_eq_right hβ) (fun β' h => by simp [h]) T
    rw [ite_eq_left List.mem_cons_self] at step
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact (step.mul (ih hl)).mono (add_comm _ _).le

private theorem overCard (z : σ → ℤ) (T : Finset σ) :
    LocSubmoduleCondition_2 (overInProof_22 u (WittCoordinatePolynomials.wittVector_2 p (intermediateFieldAlgebraicClosure p) z)).1 (fractionRingSubring ζ j E 0 (aevalIdentity_3 T) 0)
      (fractionRingSubring ζ j E z (aevalIdentity_3 T) 0) (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have all := prodGt_25 u hc z T Finset.univ.nodup_toList
  simp only [Finset.mem_toList, Finset.mem_univ, ite_true, Finset.length_toList, Finset.card_univ] at all
  exact all

end Product

theorem castNonnegConst : PrimeNeZeroCondition_77 := by
  intro p _ _ W n ζ κ σ _ _ j E d D c u
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have const : ((Fintype.card σ * c : ℕ) : ℝ) / (p : ℝ) ^ D = Fintype.card σ * ((c : ℝ) / (p : ℝ) ^ D) := by
    rw [Nat.cast_mul, mul_div_assoc]
  refine ⟨{ U := overInProof_22 u
            zero := overEqOne_2 u
            poly := cellOverGt (fun β => (u β).over) fun β => (u β).submoduleIdentity
            hGt_5 := cellOverGt (fun β ξ => ((u β).over ξ).fderivIdentity) fun β => (u β).hGt_6
            measurableSetCommute := fun ξ _ => commuteOver_2 u ξ
            hCellIdentity_3 := cellIdentity_17 u
            castGtDistinct := fun ξ ε β a => ?_
            pt := fun z T a => const ▸ overCard u hc z T a }, fun ξ => overIdentity_7 u ξ⟩
  rw [const]
  exact (congrArg _ (d.cellIff_2.hCellEqProdIdentity β a)).trans_le
    ((overCard_2 u hc ξ ε β a).trans_eq (d.cellIff_2.hCellEqProdIdentity β _).symm)

end Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFactTheory_2
