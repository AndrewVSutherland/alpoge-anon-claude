module

public import P.Framework.PointHyperplaneModels.CellDecompositions.SubgroupZMod
import P.Framework.PointHyperplaneModels.CellDecompositions.AtTopMeasureCondition
import P.Framework.PointHyperplaneModels.CellDecompositions.ComputableSizedCondition
import P.Framework.PointHyperplaneModels.ModelConstruction.TEqZero

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingPosTheory
open RadialMetricAction IsCompleteCAT0
open BinaryForms
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N}
open PointHyperplaneModel PerfectRingInftyTheory PerfectRingInfiniteTheory
variable {ι : Type} (𝒢 : ι → PointHyperplaneModel a) {X : PointHyperplaneModel a}
structure SubalgebraEndTopIntIdemData {η ε : ℝ} (Φ : ZModTailDistSigData X η) (Φ' : ZModTailDistSigData X ε) (D : FiniteMassSubmoduleSystem.LaxHom M M) : Prop where
  H₀ : Φ'.H₀ = D.mapFiltration Φ.H₀
  fix : ∀ x, (∀ i, (𝒢 i).IsBalancedAt 0 x) → D.mapFiltration x = x
  intermediateFieldAlgebraicNumbers : ∀ δ, Φ.DerivationIntermediateFieldCondition δ → Φ'.DerivationIntermediateFieldCondition δ
variable {𝒢}
namespace SubalgebraEndTopIntIdemData
variable {η η' ε : ℝ} {Φ : ZModTailDistSigData X η} {Φ₁ : ZModTailDistSigData X η'} {Φ' : ZModTailDistSigData X ε} {D D' : FiniteMassSubmoduleSystem.LaxHom M M}
theorem reflImpl (Φ : ZModTailDistSigData X η) : SubalgebraEndTopIntIdemData 𝒢 Φ Φ (SubAppZModLeComapData.reflImpl a).valueNonnegPolynomialLe.toLaxHom :=
  ⟨rfl, fun _ _ => rfl, fun _ => id⟩
theorem trans (h : SubalgebraEndTopIntIdemData 𝒢 Φ Φ₁ D) (h' : SubalgebraEndTopIntIdemData 𝒢 Φ₁ Φ' D') : SubalgebraEndTopIntIdemData 𝒢 Φ Φ' (D'.comp D) where
  H₀ := by rw [h'.H₀, h.H₀]; rfl
  fix x hx := by rw [FiniteMassSubmoduleSystem.LaxHom.subAppEq, h.fix x hx, h'.fix x hx]
  intermediateFieldAlgebraicNumbers δ hs := h'.intermediateFieldAlgebraicNumbers δ (h.intermediateFieldAlgebraicNumbers δ hs)
variable (h : SubalgebraEndTopIntIdemData 𝒢 Φ Φ' D)
include h
theorem matrixNonpos {x : M.F} (hx : ∀ i, (𝒢 i).IsBalancedAt 0 x) (y : M.F) : conePairing y x ≤ conePairing (D.mapFiltration y) x := by
  simpa only [h.fix x hx] using matrixBound_10 D y x
theorem distLeMul_8 {x x' : M.F} (hx : ∀ i, (𝒢 i).IsBalancedAt 0 x ∧ (𝒢 i).IsBalancedAt 0 x') :
    polynomialMvPolynomial_2 x x' Φ'.H₀ ≤ polynomialMvPolynomial_2 x x' Φ.H₀ := by
  rw [polynomialMvPolynomial_2, polynomialMvPolynomial_2, h.H₀]
  linarith [h.matrixNonpos (fun i => (hx i).1) Φ.H₀, h.matrixNonpos (fun i => (hx i).2) Φ.H₀]
theorem sig (hc : ∀ i, Compatible X (𝒢 i)) (hV : polynomialMvPolynomial_2 X.V X.V' Φ.H₀ ≤ 0) :
    Φ'.sig = D.mapFiltration Φ.sig := by
  have fVImpl : D.mapFiltration X.V' = X.V' := h.fix _ fun i => (topStep (hc i)).2
  have h₁ := h.matrixNonpos (fun i => (topStep (hc i)).1) Φ.H₀
  have h₂ := X.zeroNeOneSub.matrixNonpos (D.mapFiltration Φ.H₀)
  rw [ZModTailDistSigData.sig, ZModTailDistSigData.sig, h.H₀, antisymmMatrixBoundEq D, matrixEq, fVImpl]
  rw [matrixEq, fVImpl, matrixIdentity_2, matrixIdentity_2]
  rw [polynomialMvPolynomial_2] at hV
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
end SubalgebraEndTopIntIdemData
variable [IsAlgClosed K] (hM : M.mass = 1) (hc : ∀ i, Compatible X (𝒢 i))
include hM hc
theorem existsCutSmall (i : ι) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) : ∃ η > 0, ∀ Φ : ZModTailDistSigData X η,
    ∃ (Φ' : ZModTailDistSigData X ε) (D : FiniteMassSubmoduleSystem.LaxHom M M),
      SubalgebraEndTopIntIdemData 𝒢 Φ Φ' D ∧ polynomialMvPolynomial_2 ((𝒢 i).f 0) ((𝒢 i).h 0) Φ'.H₀ ≤ δ := by
  obtain ⟨η, hη, cut⟩ := ZModTailDistSigData.pderivEqAeval hM X hε
  have hB : 0 < radius X.onePointInfty_3 + η + 1 := by linarith [valueNonneg X.onePointInfty_3]
  have lim := (L2Filtration.tendstoGtDist_2 ((𝒢 i).f 0)).add ((tendsto_pow_atTop_atTop_of_one_lt
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).const_div_atTop (2 : ℝ))
  rw [add_zero] at lim
  obtain ⟨n, hn⟩ := (lim.eventually (eventually_le_nhds (div_pos (half_pos hδ) hB))).exists
  have valuationBound_2 := supportMonomialTop hM (𝒢 i) n (θ := 0) (by simp) n
  generalize supportMonomial_3 p (𝒢 i).antipodal n 0 n = c at valuationBound_2
  refine ⟨η, hη, fun Φ => ?_⟩
  obtain ⟨Φ', hH, hs⟩ := cut Φ _ valuationBound_2.inv fun k hk => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
    exacts [⟨valuationBound_2.comapBound _ (hc i).1, valuationBound_2.comapBound _ (hc i).2.1⟩,
      ⟨valuationBound_2.comapBound _ (hc i).2.2.1, valuationBound_2.comapBound _ (hc i).2.2.2⟩]
  have e₀ : Φ'.H₀ = _ := hH (e p 0)
  refine ⟨Φ', _, ⟨e₀, fun x hx => yIdentity_11 _ (valuationBound_2.comapBound x (hx i)), hs⟩, ?_⟩
  have key := mul_le_mul hn (show radius Φ.H₀ ≤ radius X.onePointInfty_3 + η + 1 by linarith [addBound_189 Φ])
    (valueNonneg _) (div_pos (half_pos hδ) hB).le
  rw [div_mul_cancel₀ _ hB.ne'] at key
  rw [e₀]
  refine (valuationBound_2.distLeMul_8 (y := c.valueNonnegPolynomialLe.mapFiltration Φ.H₀) fun _ => c.topIntSub _).trans ?_
  rw [matrixIdentityLipschitzWithEq]
  linarith
theorem existsSubalgebraEndSubmoduleSystem (h : ∀ i k, Compatible (𝒢 i) (𝒢 k)) {δ : ℝ} (hδ : 0 < δ) (s : Finset ι) {ε : ℝ}
    (hε : 0 < ε) : ∃ η > 0, ∀ Φ : ZModTailDistSigData X η, ∃ (Φ' : ZModTailDistSigData X ε) (D : FiniteMassSubmoduleSystem.LaxHom M M), SubalgebraEndTopIntIdemData 𝒢 Φ Φ' D ∧
      ∀ i ∈ s, polynomialMvPolynomial_2 ((𝒢 i).f 0) ((𝒢 i).h 0) Φ'.H₀ ≤ δ := by
  classical
  induction s using Finset.induction_on generalizing ε with
  | empty => exact ⟨ε, hε, fun Φ => ⟨Φ, _, SubalgebraEndTopIntIdemData.reflImpl Φ, by simp⟩⟩
  | @insert i s _ ih =>
    obtain ⟨η₁, hη₁, one⟩ := existsCutSmall hM hc i hε hδ
    obtain ⟨η, hη, finrankBound_7⟩ := ih hη₁
    refine ⟨η, hη, fun Φ => ?_⟩
    obtain ⟨Φ₁, D, hD, hs⟩ := finrankBound_7 Φ
    obtain ⟨Φ', D', hD', hi⟩ := one Φ₁
    refine ⟨Φ', _, hD.trans hD', (Finset.forall_mem_insert _ _ _).2 ⟨hi, fun k hk => ?_⟩⟩
    exact (hD'.distLeMul_8 fun m => ⟨(h k m).1, (h k m).2.1⟩).trans (hs k hk)
end ArithmeticProofFramework.ResidueGeometry.PerfectRingPosTheory
