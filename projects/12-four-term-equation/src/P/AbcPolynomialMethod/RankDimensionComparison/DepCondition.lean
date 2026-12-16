import P.AbcPolynomialMethod.RankDimensionComparison.ComputableComparisonConstant

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits
open Arithmetic.G
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 matrixInProof_7 UltrafilterTendstoAtTopRepData finrankInProof)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (CardSubMembershipCondition SubringGenEvalCanData IdealIndRenameBindData distLeAdd PrimeDepDepData fIff aevalEqZero_3 aevalIdentity_3 atTopInProof_4 depSurj subalgebraMvPolynomial_2)

theorem addLePow_80 {ρ a : ℝ} (σ : ℝ) (h : max 2 (|ρ + a| + 2) ≤ σ) : ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  have h₂ : 2 ≤ σ := (le_max_left _ _).trans h
  have h₃ : ρ + a + 2 ≤ σ := by linarith [le_abs_self (ρ + a), (le_max_right _ _).trans h]
  have h₄ : σ ^ 2 ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith

section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ζ : Ultralimits.BotStepLinesCases W n} {κ : ℝ}
  {E : matrixInProof_2 dep → ResidueGeometry.MixedSampleSpace → ZMod (p ^ n)} (d : CardSubMembershipCondition ζ κ (fIff dep) E) {P : IdealIndRenameBindData}

theorem existsDep_2 (ok : P.SubringLamCondition (fIff dep) κ) (hCutEqMin : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : distLeAdd d.aMemIntermediateField P D), Nonempty (PrimeDepDepData p (dep := dep) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.existsAtTop hp
  obtain ⟨D, hD, hD'⟩ := (hc.and (atTopInProof_4 d.aMemIntermediateField ok c)).exists
  obtain ⟨m⟩ := hD' hD
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left ok.ε_pos).1 (lt_of_lt_of_le (by norm_num) ok.factorialBound)
  have hN : 0 < P.N := (mul_pos_iff_of_pos_left ok.ε_pos).1 (ok.variableChangeEq ▸ hΔ)
  exact ⟨D, m, depSurj (dep := dep) m.a.rep (fun I β => m.aevalEqRange hCutEqMin I β) (by linarith [ok.hMulBound_2])⟩

variable (ok : P.SubringLamCondition (fIff dep) κ) (hCutEqMin : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : distLeAdd d.aMemIntermediateField P D}
  (h : PrimeDepDepData p (dep := dep) m.a.T D P.N)

theorem arithmeticGtZMod (hB : DepPrimeNeZeroDepData) (hDepPos_3 : ∀ l, 0 < dep l ∧ dep l ≤ n) {s : UltrafilterTendstoAtTopRepData} {σ : ℝ}
    (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N) {k : ℕ} {V : Type} (y : V → ι → ℤ)
    (a : IhCases ι V) (ha : a.SubringLamCondition k) :
    (Arithmetic.G.depInProof_50 d ok hCutEqMin h).Pair ((UltrafilterTendstoAtTopRepData.S dep s (pointInProof (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (prodGt_2 ζ E σ))
      (Arithmetic.submoduleSubfield_11 p dep P.N y a) := by
  cases a with
  | t z T θ =>
    obtain ⟨l, hl⟩ := ha.1
    refine .inl ⟨fun l => (((y z l : ℤ) : ZMod (p ^ n)).val : ℤ), T, θ * P.N,
      ⟨⟨(l, 0), (hDepPos_3 l).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩, hB.depIdentity_7 d ⟨⟨(l, 0), (hDepPos_3 l).1⟩⟩ hA hN hΔ _ T θ, ?_⟩
    change PrimePowerModules.WittCoordinatePolynomials.natDegreeEqPolynomial p dep _ P.N _ = PrimePowerModules.WittCoordinatePolynomials.natDegreeEqPolynomial p dep _ P.N _
    rw [hB.depIdentity_15 (n := n) (fun l => (hDepPos_3 l).2)]
  | c ω γ =>
    obtain ⟨l, hl⟩ := ha.2.1
    exact .inr ⟨ω, γ * P.N, ha.1, ⟨⟨(l, 0), (hDepPos_3 l).1⟩, hl⟩, hB.valAlgebraMap d ⟨⟨(l, 0), (hDepPos_3 l).1⟩⟩ hA hN hΔ ω γ, rfl⟩
end Prime

theorem depCondition_3 : DepCondition_14 := by
  intro hB ι _ _ dep n k hNeInProof hDepPos_3 algebraMapInProof_179 C ε hε hC hzeroDep_2 hSubMemPow comapAlgebraMap_12 hFinrankEqBy_2 A ρ v₀ σ₀ hA hvImpl par
  have hne' : Nonempty (FamElimInrDepNilData dep) := ⟨⟨(hNeInProof.some, 0), (hDepPos_3 hNeInProof.some).1⟩⟩
  set b : ℝ := (Fintype.card (PrimePowerModules.WittCoordinatePolynomials.elimInr dep) : ℝ) with hb
  have hAddIdentity_148 : 100 * (b + 1) * ε ≤ 1 := comapAlgebraMap_12
  intro p _ _ W ζ σ E V y ex valuationIdentity_2 hσ hp
  obtain ⟨P, InrGtCondition, EmptyCarrier, subringInProof_36, hEmptyCarrierSubring, ok, integralIdentity⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := addLePow_80 (ρ := ρ) (a := ε * (ε / A)) σ ((le_max_right _ _).trans hσ)
  have hMulIdentity_53 : P.Δ = ε * P.N := hEmptyCarrierSubring ▸ ok.variableChangeEq
  have hCutEqMin : P.R + P.Δ + 3 ≤ p := by
    rw [subringInProof_36, hMulIdentity_53, EmptyCarrier, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  have ex' : PrimePowerModules.ValuationSubringMvPolynomial ζ (σ ^ 2) := ex
  have lt : ∀ β : PrimePowerModules.WittCoordinatePolynomials.elimInr dep, fIff dep β < n := fun β => lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2
  obtain ⟨fromBlocksIdentity⟩ := ex'.blocks (fIff dep) E lt valuationIdentity_2
  let d : CardSubMembershipCondition ζ (σ ^ 2) (fIff dep) E := ⟨ex', lt, valuationIdentity_2, fromBlocksIdentity⟩
  obtain ⟨D, m, ⟨h⟩⟩ := existsDep_2 d ok hCutEqMin hp2
  let S := Arithmetic.G.depInProof_50 d ok hCutEqMin h
  have analyticAtInProof : relDep ⟨A, ε, hA, hε⟩ ζ E σ = S.X.analyticAtInProof S.P :=
    congrArg₂ RealValuedLattice.rel (hB.depInProof_25 d hne' InrGtCondition) (hB.depInProof_24 d hne' InrGtCondition EmptyCarrier hMulIdentity_53)
  refine ⟨?_, fun x x' hx hx' hw => ?_⟩
  · have isOpenMemTarget := (abs_le.1 S.analyticAtLeCard).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [hEmptyCarrierSubring]; nlinarith
    have pos : 0 ≤ P.r * volume.real (PrimePowerModules.WittCellGeometry.coeffCondition (PrimePowerModules.WittCoordinatePolynomials.elimInr dep) P.N) := hvImpl.le.trans integralIdentity
    rw [analyticAtInProof]
    change -(10 * b * P.ε * (P.r * volume.real (PrimePowerModules.WittCellGeometry.coeffCondition _ P.N))) ≤
      S.X.analyticAtInProof S.P - P.r * volume.real (PrimePowerModules.WittCellGeometry.coeffCondition _ P.N) at isOpenMemTarget
    nlinarith
  · have pr := arithmeticGtZMod d ok hCutEqMin h hB hDepPos_3 (s := ⟨A, ε, hA, hε⟩) InrGtCondition EmptyCarrier hMulIdentity_53 (k := k) y
    have key := hzeroDep_2 S ((le_of_eq hEmptyCarrierSubring).trans hSubMemPow) (IhCases ι V)
      (fun a => (UltrafilterTendstoAtTopRepData.S dep ⟨A, ε, hA, hε⟩ (pointInProof (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (prodGt_2 ζ E σ))
      (Arithmetic.submoduleSubfield_11 p dep P.N y) x x'
      (hx.mono fun a ha => pr a ha) (hx'.mono fun a ha => pr a ha)
    have hPosIdentity_4 : UltrafilterTendstoAtTopRepData.N ⟨A, ε, hA, hε⟩ * σ = P.N := EmptyCarrier.symm
    simp only [subInProof_4, PrimePowerModules.submoduleInProof_6.evalIdentity_8]
    rw [hPosIdentity_4, analyticAtInProof]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.analyticAtPos.le)
    change C * _ * P.ε ≤ 1 / (k : ℝ)
    rw [hEmptyCarrierSubring]
    have hw' : ((subalgebraMvPolynomial_2 x : ℝ) + subalgebraMvPolynomial_2 x') ≤ k := by exact_mod_cast hw
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' hC) hε.le).trans hFinrankEqBy_2

end Arithmetic.E.ConstantFamily
