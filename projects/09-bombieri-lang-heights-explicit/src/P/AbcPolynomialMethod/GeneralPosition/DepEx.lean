import P.AbcPolynomialMethod.GeneralPosition.ValConditionCondition
import P.AbcPolynomialMethod.GeneralPosition.MulPosIffOfPosLeft

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 matrixInProof_7 UltrafilterTendstoAtTopRepData finrankInProof)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (CardSubMembershipCondition SubringGenEvalCanData IdealIndRenameBindData distLeAdd PrimeDepDepData fIff aevalEqZero_3 aevalIdentity_3 forAllDataGtPair volumeIdentity atTopInProof_4 depSurj subalgebraMvPolynomial_2 atomSupEq
  oneBound_17)

structure DepPrimeNeZeroDepData : Prop where
  depInProof_25 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ζ : Ultralimits.BotStepLinesCases W n} {κ : ℝ} {E : matrixInProof_2 dep → ResidueGeometry.MixedSampleSpace → ZMod (p ^ n)}
    (d : CardSubMembershipCondition ζ κ (fIff dep) E) {σ : ℝ} {s : UltrafilterTendstoAtTopRepData} {P : IdealIndRenameBindData}, Nonempty (FamElimInrDepNilData dep) → P.A = s.A * σ →
      (UltrafilterTendstoAtTopRepData.M dep s (V := ι → ZMod (p ^ n))).eval (prodGt_2 ζ E σ) = d.aMemIntermediateField.M P
  depInProof_24 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ζ : Ultralimits.BotStepLinesCases W n} {κ : ℝ} {E : matrixInProof_2 dep → ResidueGeometry.MixedSampleSpace → ZMod (p ^ n)}
    (d : CardSubMembershipCondition ζ κ (fIff dep) E) {σ : ℝ} {s : UltrafilterTendstoAtTopRepData} {P : IdealIndRenameBindData}, Nonempty (FamElimInrDepNilData dep) → P.A = s.A * σ → P.N = s.N * σ →
      P.Δ = s.ε * P.N →
      (UltrafilterTendstoAtTopRepData.idealMvPowerSeries dep s (V := ι → ZMod (p ^ n))).eval (prodGt_2 ζ E σ) = d.aMemIntermediateField.idealMvPowerSeries P
  depIdentity_7 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ζ : Ultralimits.BotStepLinesCases W n} {κ : ℝ} {E : matrixInProof_2 dep → ResidueGeometry.MixedSampleSpace → ZMod (p ^ n)}
    (d : CardSubMembershipCondition ζ κ (fIff dep) E) {σ : ℝ} {s : UltrafilterTendstoAtTopRepData} {P : IdealIndRenameBindData}, Nonempty (FamElimInrDepNilData dep) → P.A = s.A * σ → P.N = s.N * σ →
      P.Δ = s.ε * P.N →
    ∀ (z : ι → ZMod (p ^ n)) (T : Finset ι) (θ : ℝ),
      (UltrafilterTendstoAtTopRepData.S dep s (.t z T θ)).eval (prodGt_2 ζ E σ) =
        d.aMemIntermediateField.M P ⊓ d.aMemIntermediateField.Y (fun β => ((z β.1.1).val : ℤ)) (aevalIdentity_3 (aevalEqZero_3 dep T)) 0
          ((aevalEqZero_3 dep T).card * P.A - θ * P.N) ⊔ d.aMemIntermediateField.idealMvPowerSeries P
  valAlgebraMap : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ζ : Ultralimits.BotStepLinesCases W n} {κ : ℝ} {E : matrixInProof_2 dep → ResidueGeometry.MixedSampleSpace → ZMod (p ^ n)}
    (d : CardSubMembershipCondition ζ κ (fIff dep) E) {σ : ℝ} {s : UltrafilterTendstoAtTopRepData} {P : IdealIndRenameBindData}, Nonempty (FamElimInrDepNilData dep) → P.A = s.A * σ → P.N = s.N * σ →
      P.Δ = s.ε * P.N →
    ∀ (ω : ι → ℝ≥0) (γ : ℝ),
      (UltrafilterTendstoAtTopRepData.S dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (prodGt_2 ζ E σ) =
        d.aMemIntermediateField.M P ⊓ d.aMemIntermediateField.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.aMemIntermediateField.idealMvPowerSeries P
  depIdentity_15 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] {n : ℕ},
    (∀ l, dep l ≤ n) → ∀ (y : ι → ℤ) (w : ι → ℝ) (θ : ℝ),
      PrimePowerModules.WittCoordinatePolynomials.submoduleDep_4 dep (ResidueGeometry.PrimeFieldClosure p) (PrimePowerModules.WittCoordinatePolynomials.wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) y) w θ =
        PrimePowerModules.WittCoordinatePolynomials.submoduleDep_4 dep (ResidueGeometry.PrimeFieldClosure p)
          (PrimePowerModules.WittCoordinatePolynomials.wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) fun l => (((y l : ZMod (p ^ n))).val : ℤ)) w θ

private theorem largeImpl {ρ a : ℝ} : ∃ σ₁ : ℝ, ∀ σ, σ₁ ≤ σ → ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  refine ⟨max 2 (|ρ + a| + 2), fun σ h => ?_⟩
  have h₂ : 2 ≤ σ := (le_max_left _ _).trans h
  have h₃ : ρ + a + 2 ≤ σ := by linarith [le_abs_self (ρ + a), (le_max_right _ _).trans h]
  have h₄ : σ ^ 2 ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith

section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ζ : Ultralimits.BotStepLinesCases W n} {κ : ℝ}
  {E : matrixInProof_2 dep → ResidueGeometry.MixedSampleSpace → ZMod (p ^ n)} (d : CardSubMembershipCondition ζ κ (fIff dep) E) {P : IdealIndRenameBindData}

private theorem equivFinIdentity (ok : P.SubringLamCondition (fIff dep) κ) (hCutEqMin : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : distLeAdd d.aMemIntermediateField P D), Nonempty (PrimeDepDepData p (dep := dep) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.existsAtTop hp
  obtain ⟨D, hD, hD'⟩ := (hc.and (atTopInProof_4 d.aMemIntermediateField ok c)).exists
  obtain ⟨m⟩ := hD' hD
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left ok.ε_pos).1 (lt_of_lt_of_le (by norm_num) ok.factorialBound)
  have hN : 0 < P.N := (mul_pos_iff_of_pos_left ok.ε_pos).1 (ok.variableChangeEq ▸ hΔ)
  exact ⟨D, m, depSurj (dep := dep) m.a.rep (fun I β => m.aevalEqRange hCutEqMin I β) (by linarith [ok.hMulBound_2])⟩

variable (ok : P.SubringLamCondition (fIff dep) κ) (hCutEqMin : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : distLeAdd d.aMemIntermediateField P D}
  (h : PrimeDepDepData p (dep := dep) m.a.T D P.N)
abbrev depInProof_50 : SubringGenEvalCanData dep := ⟨p, W.M, κ, d.aMemIntermediateField, P, ok, D, m, hCutEqMin, h⟩

private theorem depGtZMod (hB : DepPrimeNeZeroDepData) (hDepPos_3 : ∀ l, 0 < dep l ∧ dep l ≤ n) {s : UltrafilterTendstoAtTopRepData} {σ : ℝ}
    (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N) {k : ℕ} {V : Type} (y : V → ι → ℤ)
    (a : IhCases ι V) (ha : a.SubringLamCondition k) :
    (depInProof_50 d ok hCutEqMin h).Pair ((UltrafilterTendstoAtTopRepData.S dep s (pointInProof (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (prodGt_2 ζ E σ))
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

theorem depHne (hB : DepPrimeNeZeroDepData) : DepSubmoduleCondition PrimePowerModules.matrixInProof_219 := by
  intro ι _ _ dep n k V 𝒲 η _hne hDepPos_3 hok hη
  have hne' : Nonempty (FamElimInrDepNilData dep) := ⟨⟨(_hne.some, 0), (hDepPos_3 _hne.some).1⟩⟩
  obtain ⟨C, ε₀, hC, hε₀, H⟩ := forAllDataGtPair dep
  set kw : ℝ := (𝒲.map fun q => ((subalgebraMvPolynomial_2 q.1 : ℝ) + subalgebraMvPolynomial_2 q.2)).sum with complexInProof_8
  have hk₀ : ∀ x ∈ 𝒲.map fun q => ((subalgebraMvPolynomial_2 q.1 : ℝ) + subalgebraMvPolynomial_2 q.2), 0 ≤ x := by
    intro x hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    positivity
  have hAddLeB : ∀ q ∈ 𝒲, ((subalgebraMvPolynomial_2 q.1 : ℝ) + subalgebraMvPolynomial_2 q.2) ≤ kw := fun q hq =>
    List.single_le_sum hk₀ _ (List.mem_map_of_mem hq)
  have hk₁ : 0 ≤ kw := List.sum_nonneg hk₀
  set b : ℝ := (Fintype.card (PrimePowerModules.WittCoordinatePolynomials.elimInr dep) : ℝ) with hb
  have hb₀ : 0 ≤ b := Nat.cast_nonneg _
  set ε := min ε₀ (min (1 / (100 * (b + 1))) (η / (C * kw + 1))) with hε
  have εpos : 0 < ε := by positivity
  have comapAlgebraMap_12 : 100 * (b + 1) * ε ≤ 1 := by
    have : ε ≤ 1 / (100 * (b + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have hMulEqBy_88 : C * kw * ε ≤ η := by
    have : ε ≤ η / (C * kw + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨A, ρ, v₀, σ₀, hA, hvImpl, par⟩ := volumeIdentity (fIff dep) εpos comapAlgebraMap_12
  obtain ⟨σ₁, hPowIdentity_12⟩ := largeImpl (ρ := ρ) (a := ε * (ε / A))
  refine ⟨⟨A, ε, hA, εpos⟩, v₀ / 2, max σ₀ σ₁, by positivity, ?_⟩
  intro p _ _ W ζ σ E y ex valuationIdentity_2 hσ hp
  obtain ⟨P, InrGtCondition, EmptyCarrier, subringInProof_36, hEmptyCarrierSubring, ok, integralIdentity⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := hPowIdentity_12 σ ((le_max_right _ _).trans hσ)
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
  obtain ⟨D, m, ⟨h⟩⟩ := equivFinIdentity d ok hCutEqMin hp2
  let S := depInProof_50 d ok hCutEqMin h
  have analyticAtInProof : relDep ⟨A, ε, hA, εpos⟩ ζ E σ = S.X.analyticAtInProof S.P :=
    congrArg₂ RealValuedLattice.rel (hB.depInProof_25 d hne' InrGtCondition) (hB.depInProof_24 d hne' InrGtCondition EmptyCarrier hMulIdentity_53)
  refine ⟨?_, fun q hq => ?_⟩
  · have isOpenMemTarget := (abs_le.1 S.analyticAtLeCard).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [hEmptyCarrierSubring]; nlinarith
    have pos : 0 ≤ P.r * volume.real (PrimePowerModules.WittCellGeometry.coeffCondition (PrimePowerModules.WittCoordinatePolynomials.elimInr dep) P.N) := hvImpl.le.trans integralIdentity
    rw [analyticAtInProof]
    change -(10 * b * P.ε * (P.r * volume.real (PrimePowerModules.WittCellGeometry.coeffCondition _ P.N))) ≤
      S.X.analyticAtInProof S.P - P.r * volume.real (PrimePowerModules.WittCellGeometry.coeffCondition _ P.N) at isOpenMemTarget
    nlinarith
  · have pr := depGtZMod d ok hCutEqMin h hB hDepPos_3 (s := ⟨A, ε, hA, εpos⟩) InrGtCondition EmptyCarrier hMulIdentity_53 (k := k) y
    have key := H S (hEmptyCarrierSubring.le.trans (min_le_left _ _)) (IhCases ι V)
      (fun a => (UltrafilterTendstoAtTopRepData.S dep ⟨A, ε, hA, εpos⟩ (pointInProof (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (prodGt_2 ζ E σ))
      (Arithmetic.submoduleSubfield_11 p dep P.N y) q.1 q.2
      ((hok q hq).1.mono fun a ha => pr a ha) ((hok q hq).2.mono fun a ha => pr a ha)
    have hPosIdentity_4 : UltrafilterTendstoAtTopRepData.N ⟨A, ε, hA, εpos⟩ * σ = P.N := EmptyCarrier.symm
    simp only [subInProof_4, PrimePowerModules.submoduleInProof_6.evalIdentity_8]
    rw [hPosIdentity_4, analyticAtInProof]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.analyticAtPos.le)
    change C * _ * P.ε ≤ η
    rw [hEmptyCarrierSubring]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hAddLeB q hq) hC) εpos.le).trans hMulEqBy_88

end Arithmetic.G
