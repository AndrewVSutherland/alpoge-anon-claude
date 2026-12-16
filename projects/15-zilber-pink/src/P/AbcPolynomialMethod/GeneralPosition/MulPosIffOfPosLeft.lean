module

public import P.AbcPolynomialMethod.GeneralPosition.Matrix
public import P.AbcPolynomialMethod.VanishingRuleSystems.PrimeSubmodule
public import P.AbcPolynomialMethod.VanishingRuleSystems.SubringGenEvalCanDataPair
public import P.AbcPolynomialMethod.GradedOperatorSlices.ExistsAtTop
public import P.AbcPolynomialMethod.GeneralPosition.ElimInrSubmodule

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open WittCellGeometry

private theorem mulVecLinInProof_3 {α β : Type} {q : β → Prop} {f : α → β} {x : submoduleInProof_6 α}
    (h : x.ForAllDataInProof fun a => q (f a)) :
    (x.map f).ForAllDataInProof q :=
  submoduleInProof_6.ForAllDataInProof.accCard (q := fun a => q (f a)) (g := fun a => .atom (f a)) (fun _ ha => ha) h
private theorem mulPosIffOfPosLeft {V V' : Type} (f : V → V') {a : IhCases V} (h : a.SubringLamCondition) : (a.map f).SubringLamCondition := by
  cases a <;> exact h
private theorem largeImpl {ρ a : ℝ} :
    ∃ σ₁ : ℝ, ∀ σ, σ₁ ≤ σ → ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  refine ⟨|ρ| + |a| + 3, fun σ hσ => ?_⟩
  have h3 : 3 ≤ σ := by linarith [abs_nonneg ρ, abs_nonneg a]
  have sq := mul_le_mul_of_nonneg_right hσ (by linarith : (0 : ℝ) ≤ σ)
  have expIdentity : σ * σ ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith [le_abs_self ρ, le_abs_self a]
section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ}
  {ζ : Ultralimits.BotStepLinesCases W n} {σ : ℝ}
  {E : matrixInProof_2 n → ResidueGeometry.MixedSampleSpace → ZMod (p ^ n)}
  (d : CardSubMembershipCondition ζ (σ ^ 2) (fIff (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n)) (elimInrSubmodule E)) {P : IdealIndRenameBindData}

private theorem equivFinIdentity (ok : P.SubringLamCondition (fIff (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n)) (σ ^ 2))
    (hCutEqMin : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : distLeAdd d.aMemIntermediateField P D),
      Nonempty (PrimeDepDepData p (dep := PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.existsAtTop hp
  obtain ⟨D, hD, hw⟩ := ((atTopInProof_4 d.aMemIntermediateField ok c).and hc).exists
  obtain ⟨m⟩ := hD hw
  have hΔ : 0 < P.Δ := pos_of_mul_pos_right (by linarith [ok.factorialBound]) ok.ε_pos.le
  have hN : 0 < P.N := pos_of_mul_pos_right (by rw [← ok.variableChangeEq]; exact hΔ) ok.ε_pos.le
  exact ⟨D, m, depSurj m.a.rep (fun I β hI => m.aevalEqRange hCutEqMin I β hI) (by linarith [ok.hMulBound_2])⟩
variable (ok : P.SubringLamCondition (fIff (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n)) (σ ^ 2)) (hCutEqMin : P.R + P.Δ + 3 ≤ p)
  {D : ℕ} {m : distLeAdd d.aMemIntermediateField P D}
  (h : PrimeDepDepData p (dep := PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n) m.a.T D P.N)
abbrev WittCellGeometry.mulPosIffOfPosLeft_2 : SubringGenEvalCanData (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n) :=
  ⟨p, W.M, σ ^ 2, d.aMemIntermediateField, P, ok, D, m, hCutEqMin, h⟩

private theorem evalEqZero (hn : 0 < n) {s : UltrafilterTendstoAtTopRepData} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ)
    (hΔ : P.Δ = s.ε * P.N)
    (a : IhCases (Pt (ZMod (p ^ n)))) (ha : a.SubringLamCondition) :
    (mulPosIffOfPosLeft_2 d ok hCutEqMin h).Pair ((s.S n a).eval (prodGt_2 ζ E σ)) (submoduleSubfield_11 p (ResidueGeometry.PrimeFieldClosure p) n P.N a) := by
  cases a with
  | t z T θ =>
    obtain ⟨hT, -⟩ := ha
    exact Or.inl ⟨fun l => ((z l).val : ℤ), T, θ * P.N, memFilterMemUniv hn hT,
      depIdentity_7 d hA hN hΔ z T θ, rfl⟩
  | c ω γ =>
    obtain ⟨h1, ⟨l, hl⟩, -⟩ := ha
    obtain ⟨β, rfl⟩ := subLeRexp hn l
    exact Or.inr ⟨ω, γ * P.N, h1, ⟨β, hl⟩, valAlgebraMap d hA hN hΔ ω γ, rfl⟩
end Prime

theorem sumMemMap : SubmoduleForAllDataCondition_2 matrixInProof_219 primeSubmodule_2 := by
  intro n V 𝒲 η hn hok hη
  obtain ⟨C, ε₀, hC, hε₀, H⟩ := forAllDataGtPair (WittCoordinatePolynomials.depInProof_17 n)
  obtain ⟨K, hK, hExpEqExpLeExp_2⟩ : ∃ K : ℝ, 0 ≤ C * K ∧ ∀ q ∈ 𝒲, (subalgebraMvPolynomial_2 q.1 : ℝ) + subalgebraMvPolynomial_2 q.2 ≤ K :=
    ⟨Nat.cast (𝒲.map fun q => subalgebraMvPolynomial_2 q.1 + subalgebraMvPolynomial_2 q.2).sum, mul_nonneg hC (Nat.cast_nonneg _),
      fun q hq => by
        rw [← Nat.cast_add, Nat.cast_le]
        exact List.le_sum_of_mem (List.mem_map_of_mem hq)⟩
  set b : ℝ := Nat.cast (Fintype.card (WittCoordinatePolynomials.elimInr (WittCoordinatePolynomials.depInProof_17 n)))
  have hb : 0 ≤ b := Nat.cast_nonneg _
  set ε := min ε₀ (min (1 / (100 * (b + 1))) (η / (C * K + 1)))
  have hε : 0 < ε := lt_min hε₀ (lt_min (div_pos one_pos (by linarith)) (div_pos hη (by linarith)))
  have hε₁ : 100 * (b + 1) * ε ≤ 1 :=
    (le_div_iff₀' (by linarith)).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hε₂ : ε * (C * K + 1) ≤ η :=
    (le_div_iff₀ (by linarith)).1 ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨A, ρ, v₀, σ₀, hA, hv₀, hparImpl⟩ := volumeIdentity (fIff (WittCoordinatePolynomials.depInProof_17 n)) hε hε₁
  obtain ⟨σ₁, hPowIdentity_12⟩ := largeImpl (ρ := ρ) (a := ε * (ε / A))
  let s : UltrafilterTendstoAtTopRepData := ⟨A, ε, hA, hε⟩
  refine ⟨s, v₀ / 2, max σ₀ σ₁, half_pos hv₀, ?_⟩
  intro p _ _ W ζ σ E y hX hU hσ hp3
  obtain ⟨P, absoluteValueInProof_13, hPN, hPR, hPε, ok, hvImpl⟩ := hparImpl σ ((le_max_left _ _).trans hσ)
  have hl := hPowIdentity_12 σ ((le_max_right _ _).trans hσ)
  have hN : P.N = s.N * σ := hPN
  have hΔ : P.Δ = s.ε * P.N := by rw [ok.variableChangeEq, hPε]
  have hCutEqMin : P.R + P.Δ + 3 ≤ p := by
    have e : ε * (ε / A * σ) = ε * (ε / A) * σ := by ring
    rw [ok.variableChangeEq, hPR, hPε, hPN, e]
    linarith [hl.1]
  have hp2 : p ≠ 2 := by
    have : (2 : ℝ) < p := hl.2.trans_le hp3
    rintro rfl
    norm_num at this
  have hX' : ValuationSubringMvPolynomial ζ (σ ^ 2) := hX
  have d : CardSubMembershipCondition ζ (σ ^ 2) (fIff (WittCoordinatePolynomials.depInProof_17 n)) (elimInrSubmodule E) :=
    ⟨hX', fIffLtN hn, elimInrFIffGt hU, (hX'.blocks _ _ (fIffLtN hn) (elimInrFIffGt hU)).some⟩
  obtain ⟨D, m, ⟨hd⟩⟩ := equivFinIdentity d ok hCutEqMin hp2
  let S := mulPosIffOfPosLeft_2 d ok hCutEqMin hd
  have hAlgebraMapNeZero : RealValuedLattice.rel ((s.M n).eval (prodGt_2 ζ E σ)) ((s.idealMvPowerSeries n).eval (prodGt_2 ζ E σ)) = S.X.analyticAtInProof S.P := by
    rw [depInProof_25 (s := s) d absoluteValueInProof_13, depInProof_24 d absoluteValueInProof_13 hN hΔ] <;> rfl
  have hv0Impl : v₀ / 2 ≤ S.X.analyticAtInProof S.P := by
    have h := (abs_le.1 S.analyticAtLeCard).1
    have hv' : v₀ ≤ S.P.r * volume.real (coeffCondition _ S.P.N) := hvImpl
    rw [show S.P.ε = ε from hPε] at h
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : 10 * b * ε ≤ 1 / 2) (hv₀.le.trans hv')]
  have hW : ∀ x : submoduleInProof_6 (IhCases V), x.ForAllDataInProof IhCases.SubringLamCondition → (x.map (IhCases.map y)).ForAllDataInProof fun a =>
      S.Pair ((s.S n a).eval (prodGt_2 ζ E σ)) (submoduleSubfield_11 p (ResidueGeometry.PrimeFieldClosure p) n P.N a) :=
    fun x hx => mulVecLinInProof_3 (hx.mono fun a ha =>
      evalEqZero (s := s) d ok hCutEqMin hd hn absoluteValueInProof_13 hN hΔ _ (mulPosIffOfPosLeft y ha))
  dsimp only
  rw [hAlgebraMapNeZero, ← hN]
  refine ⟨hv0Impl, fun q hq => ?_⟩
  have hw := hExpEqExpLeExp_2 q hq
  rw [← atomSupEq (IhCases.map y) q.1, ← atomSupEq (IhCases.map y) q.2] at hw
  rw [submoduleInProof_6.evalIdentity_8, submoduleInProof_6.evalIdentity_8]
  refine (H S (hPε.trans_le (min_le_left _ _)) _ _ _ _ _ (hW _ (hok q hq).1)
    (hW _ (hok q hq).2)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  rw [show S.P.ε = ε from hPε]
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hC) hε.le]
end ArithmeticProofFramework.PrimePowerModules
