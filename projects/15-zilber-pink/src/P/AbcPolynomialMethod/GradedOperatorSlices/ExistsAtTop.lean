module

public import P.AbcPolynomialMethod.GeneralPosition.AMemIntermediateField
public import P.AbcPolynomialMethod.GradedOperatorSlices.MvPolynomialEqZero
public import P.AbcPolynomialMethod.WittExtensionAxioms.ExistsAtTop
import P.AbcPolynomialMethod.GradedOperatorSlices.FinsuppSingle
import P.AbcPolynomialMethod.GradedOperatorSlices.MaxIdentity

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open FiniteMassSubmoduleSystem SubmoduleSystem
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ} {ζ : Ultralimits.BotStepLinesCases W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → MixedSampleSpace → ZMod (p ^ n)}

omit [Fintype σ] in
private theorem insertEqSingle {β : σ} {T : Finset σ} (h : β ∉ T) :
    aevalIdentity_3 (insert β T) = Pi.single β 1 + aevalIdentity_3 T := by
  funext x
  by_cases e : x = β <;> simp [aevalIdentity_3, e, h]
namespace CardSubMembershipCondition
variable (d : CardSubMembershipCondition ζ κ j E)

private theorem insertIdentity_4 (z : σ → ℤ) {β : σ} {T : Finset σ} (h : β ∉ T) :
    fractionRingSubring ζ j E z (aevalIdentity_3 (insert β T)) 0 = (d.prodIdentity_5 β (z β)).up ⊞₂ fractionRingSubring ζ j E z (aevalIdentity_3 T) 0 := by
  rw [insertEqSingle h, ← d.singleEqProdIdentity_2 z β, ← d.addIdentity_143, add_zero]
include d in
private theorem inductionOnEmptyEq_2 {z z' : σ → ℤ} {T : Finset σ} (h : ∀ β ∈ T, z β = z' β) :
    fractionRingSubring ζ j E z (aevalIdentity_3 T) 0 = fractionRingSubring ζ j E z' (aevalIdentity_3 T) 0 := by
  induction T using Finset.induction_on with
  | empty =>
    rw [d.aevalEqU z, d.aevalEqU z'] <;> intro <;> simp [aevalIdentity_3]
  | @insert β T hβ ih =>
    rw [d.insertIdentity_4 z hβ, d.insertIdentity_4 z' hβ, h β (Finset.mem_insert_self β T),
      ih fun γ hγ => h γ (Finset.mem_insert_of_mem hγ)]
private theorem mvPolynomialIffMatrix (β β' : σ) (h : β ≠ β') (w w') :
    (d.prodIdentity_5 β w).DifferentiableOnIccCondition (d.prodIdentity_5 β' w').up ∧ (d.prodIdentity_5 β w).DifferentiableOnIccCondition (d.prodIdentity_5 β' w').totalDegreeIffEval :=
  d.prodIdentity_15 h w w'
variable {d} {D : ℕ} {c : ℝ} (u : ∀ β, PrimeZModWittVectorStabData (d.prodIdentity_5 β) D c)

private def overInProof_8 (ξ : PrimePowerModules.WittCoordinatePolynomials.Pt p σ (intermediateFieldAlgebraicClosure p)) : (mvPolynomialMatrix W.M)ˣ :=
  valInvMulIdentity d.mvPolynomialIffMatrix (fun β => (u β).U (ξ β)) fun β => (u β).over (ξ β)

private theorem overIdentity_5 (ξ : PrimePowerModules.WittCoordinatePolynomials.Pt p σ (intermediateFieldAlgebraicClosure p)) :
    (overInProof_8 u ξ).1 = univToList fun β => ((u β).U (ξ β)).1 := rfl
private theorem overIdentity_4 (ξ : PrimePowerModules.WittCoordinatePolynomials.Pt p σ (intermediateFieldAlgebraicClosure p)) :
    (overInProof_8 u ξ)⁻¹.1 = univToList fun β => ((u β).U (ξ β))⁻¹.1 := rfl
private theorem overEqOne : overInProof_8 u 0 = 1 :=
  Units.ext (by simp [overIdentity_5, PrimeZModWittVectorStabData.U_zero, oneIdentity_48])
private theorem cellOverGt {f : σ → WittVector p (intermediateFieldAlgebraicClosure p) → mvPolynomialMatrix W.M}
    {co : ∀ β, (Fin (j β + 1) →₀ ℕ) → mvPolynomialMatrix W.M}
    (hf : ∀ β ξ, Over (d.prodIdentity_5 β) (f β ξ)) (grImpl : ∀ β, IsLocalRingIdealCondition (d.prodIdentity_5 β 0) D (f β) (co β)) :
    d.aMemIntermediateField.SubalgebraEndSupportCondition D fun ξ => univToList fun β => f β (ξ β) := by
  intro k k'
  obtain ⟨co, hw, hF⟩ := prodMemAddSubmonoid
    (fun β => (grImpl β).mulMemAddSubmonoid (k' β) (k β)) Finset.univ.toList
  refine ⟨co, fun I hI β => ?_, fun ξ => ?_⟩
  · rw [hw I hI β, Finset.sum_map_toList]
    simp [Finset.univ_sum_single]
  have pMemIdeal : ∀ β (i : ℤ), Over (d.prodIdentity_5 β) ((d.prodIdentity_5 β 0).degreeOfEqMinpoly p D i) := fun _ _ => Over.instMulIdentityCard 0 _
  have el := d.aMemIntermediateField.maxIdentity_11 d.cellIff_2.hCellEqProdIdentity d.cellIff_2.hCellEqProdIdentity_2 D
  rw [el, el,
    mulIdentity_210 d.mvPolynomialIffMatrix (fun β => pMemIdeal β (k' β)) (fun β => hf β (ξ β)),
    mulIdentity_210 d.mvPolynomialIffMatrix (fun β => (pMemIdeal β (k' β)).mul (hf β (ξ β))) (fun β => pMemIdeal β (k β))]
  exact hF ξ
private theorem stabOver {S : W.M.Sub Unit} (h : ∀ β w, (d.prodIdentity_5 β w).MeasurableSetCellCondition S)
    (ξ : PrimePowerModules.WittCoordinatePolynomials.Pt p σ (intermediateFieldAlgebraicClosure p)) : Stab (overInProof_8 u ξ).1 S :=
  stabProd (fun β => (u β).stabInProof_10 (ξ β) (h β)) _
private theorem commuteOver (ξ : PrimePowerModules.WittCoordinatePolynomials.Pt p σ (intermediateFieldAlgebraicClosure p)) {F : Set (σ → ℝ)}
    (hF : MeasurableSet F) : Commute (overInProof_8 u ξ).1 (d.aMemIntermediateField.e (morGt ⁻¹' F)) :=
  d.aMemIntermediateField.commuteInProof_16 (measurableMorGt hF) (stabOver u (fun β w => d.prodIdentityCell β w hF) ξ)
    (stabOver u (fun β w => d.prodIdentityCell β w hF.compl) ξ)
private theorem cellIdentity_14 (ξ : PrimePowerModules.WittCoordinatePolynomials.Pt p σ (intermediateFieldAlgebraicClosure p)) (β : σ) (a : ℝ) :
    (d.C.cell {ω | a ≤ (ω β).2}).subInProof_3 (overInProof_8 u ξ).1 = d.C.cell {ω | a ≤ (ω β).2} := by
  have k : ∀ β' w, (d.prodIdentity_5 β' w).DifferentiableOnIccCondition (d.uEqToLex β).up := fun β' w =>
    d.singleIdentity_38 0 β ▸ d.lamInProof_4 β' w 0 (s := 0) rfl
  rw [d.cellIff_2.hCellEqStep]
  exact congrArg (·.step a) (subgroupSubEqX (u := overInProof_8 u ξ) (x := (d.uEqToLex β).up) fun a' =>
    stabOver u (fun β' w => k β' w a') ξ)
variable (hc : 0 ≤ c)
include hc

private theorem overProdIdentity (ξ ε : PrimePowerModules.WittCoordinatePolynomials.Pt p σ (intermediateFieldAlgebraicClosure p)) (β : σ) :
    LocSubmoduleCondition_2 ((overInProof_8 u ε)⁻¹ * (overInProof_8 u ξ)⁻¹ * overInProof_8 u (ξ + ε)).1 (d.prodIdentity_5 β 0).up (d.prodIdentity_5 β 0).up
      (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have pMemIdeal := fun β ξ => (u β).over ξ
  rw [Units.val_mul, Units.val_mul, overIdentity_4, overIdentity_4, overIdentity_5,
    mulIdentity_210 d.mvPolynomialIffMatrix (fun β => (pMemIdeal β _).fderivIdentity) (fun β => (pMemIdeal β _).fderivIdentity),
    mulIdentity_210 d.mvPolynomialIffMatrix (fun β => ((pMemIdeal β _).fderivIdentity).mul (pMemIdeal β _).fderivIdentity) (fun β => pMemIdeal β _)]
  refine (prodInProof_3 (c := c / (p : ℝ) ^ D) (fun β' => ?_) Finset.univ.toList).mono (by simp)
  by_cases hb : β' = β
  · subst hb
    exact (subgroupSubIff.1 ((u β').castGtDistinct (ξ β') (ε β'))).1
  refine (LocSubmoduleCondition_2.subZeroSubmoduleSystem fun a => ?_).mono (div_nonneg hc (by positivity))
  have s := ((u β').adjoinLeSubmodule _ fun z => (d.mvPolynomialIffMatrix β' β hb z 0).1 a).1
  exact ((s _).2.mul (s _).2).mul (s _).1
private theorem offIteEqRight {z z' : σ → ℤ} {β : σ} (h₀ : z β = 0)
    (off : ∀ β', β' ≠ β → z' β' = z β') (T : Finset σ) :
    LocSubmoduleCondition_2 ((u β).U (z' β)).1 (fractionRingSubring ζ j E z (aevalIdentity_3 T) 0) (fractionRingSubring ζ j E z' (aevalIdentity_3 T) 0)
      (c / (p : ℝ) ^ D) := by
  have fix := fun T (hT : β ∉ T) => LocSubmoduleCondition_2.subZeroSubmoduleSystem fun a =>
    (u β).stabInProof_10 (z' β) fun w => d.lamInProof_4 β w z (s := aevalIdentity_3 T) (t := 0) (if_neg hT) a
  by_cases hT : β ∈ T
  · rw [← Finset.insert_erase hT, d.insertIdentity_4 z (Finset.notMem_erase β T),
      d.insertIdentity_4 z' (Finset.notMem_erase β T),
      inductionOnEmptyEq_2 d (T := T.erase β) fun γ hγ => off γ (Finset.ne_of_mem_erase hγ), h₀, Int.cast_zero]
    exact ((subgroupSubIff.1 ((u β).pt (z' β))).1.box (fix _ (Finset.notMem_erase β T))).mono
      (add_zero _).le
  rw [← inductionOnEmptyEq_2 d fun γ hγ => (off γ fun e => hT (e ▸ hγ)).symm]
  exact (fix T hT).mono (div_nonneg hc (by positivity))
private theorem prodGt_25 (z : σ → ℤ) (T : Finset σ) {l : List σ} (hl : l.Nodup) :
    LocSubmoduleCondition_2 (l.map fun β => ((u β).U (z β)).1).prod (fractionRingSubring ζ j E 0 (aevalIdentity_3 T) 0)
      (fractionRingSubring ζ j E (fun β => if β ∈ l then z β else 0) (aevalIdentity_3 T) 0) (l.length * (c / (p : ℝ) ^ D)) := by
  induction l with
  | nil =>
    rw [show (fun β : σ => if β ∈ ([] : List σ) then z β else 0) = 0 by funext; simp]
    simpa using LocSubmoduleCondition_2.subZeroSubmoduleSystem fun a => Stab.ackMembership ((fractionRingSubring ζ j E 0 (aevalIdentity_3 T) 0).step a)
  | cons β l ih =>
    obtain ⟨hβ, hl⟩ := List.nodup_cons.1 hl
    have := (offIteEqRight u hc (z := fun γ => if γ ∈ l then z γ else 0)
      (z' := fun γ => if γ ∈ β :: l then z γ else 0) (if_neg hβ)
      (fun γ hγ => by simp [hγ]) T).mul (ih hl)
    simpa [add_one_mul, add_comm] using this
private theorem overWittVector (z : σ → ℤ) (T : Finset σ) :
    LocSubmoduleCondition_2 (overInProof_8 u (PrimePowerModules.WittCoordinatePolynomials.wittVector_2 p (intermediateFieldAlgebraicClosure p) z)).1 (fractionRingSubring ζ j E 0 (aevalIdentity_3 T) 0)
      (fractionRingSubring ζ j E z (aevalIdentity_3 T) 0) (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have := prodGt_25 u hc z T (Finset.nodup_toList Finset.univ)
  simp at this
  exact this
end CardSubMembershipCondition

theorem CardSubMembershipCondition.existsAtTop (d : CardSubMembershipCondition ζ κ j E) (hp : p ≠ 2) :
    ∃ c : ℕ, ∀ᶠ D in atTop, Nonempty (SubalgebraEndPolyMeasurableSetCell d.aMemIntermediateField D c) := by
  choose c hc using fun β => existsAtTop_2 hp (d.b.X β) (d.b.logLeNatAbs β)
  obtain ⟨C, hC⟩ := Finite.exists_le fun β => ⌈c β⌉₊
  refine ⟨Fintype.card σ * C, ?_⟩
  filter_upwards [Filter.eventually_all.2 hc] with D hD
  let u β : PrimeZModWittVectorStabData (d.prodIdentity_5 β) D C := (hD β).some.mono ((Nat.le_ceil _).trans (Nat.cast_le.2 (hC β)))
  exact ⟨{
    U := CardSubMembershipCondition.overInProof_8 u
    zero := CardSubMembershipCondition.overEqOne u
    poly := CardSubMembershipCondition.cellOverGt (fun β => (u β).over)
      fun β => (u β).submoduleIdentity
    hGt_5 := CardSubMembershipCondition.cellOverGt (fun β ξ => ((u β).over ξ).fderivIdentity) fun β => (u β).hGt_6
    measurableSetCommute := fun ξ _ hF => CardSubMembershipCondition.commuteOver u ξ hF
    hCellIdentity_3 := CardSubMembershipCondition.cellIdentity_14 u
    castGtDistinct := fun ξ ε β a => by
      rw [show d.aMemIntermediateField.C = d.C from rfl, d.cellIff_2.hCellEqProdIdentity, d.cellIff_2.hCellEqProdIdentity]
      exact (CardSubMembershipCondition.overProdIdentity u C.cast_nonneg ξ ε β).mono (by rw [Nat.cast_mul, mul_div_assoc]) a
    pt := fun z T a => (CardSubMembershipCondition.overWittVector u C.cast_nonneg z T).mono
      (by rw [Nat.cast_mul, mul_div_assoc]) a }⟩
end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
