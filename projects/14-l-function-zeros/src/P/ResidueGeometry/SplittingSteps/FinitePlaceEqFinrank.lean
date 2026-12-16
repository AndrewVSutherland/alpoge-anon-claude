module

public import P.ResidueGeometry.ResidueFamilies.CompletionIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.SubmoduleMatrix

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
open RadialMetricAction

variable {K : Type} [Field K] [Infinite K]

section Sums
variable {M : FiniteMassSubmoduleSystem.{0} K} {hM : M.mass = 1} {L : SubBoundedLatticeHomData M hM} {u : ℕ → L2Filtration L.S} {R D : ℝ}

theorem negNonposTransLt {S : Type*} [CompleteRankLattice S] : StepCondition (0 : L2Filtration S) 0 :=
  ⟨by simp [L2Filtration.stepEqBot], fun _ ha => by simp [L2Filtration.stepEqBot, not_le.2 ha]⟩

theorem evalIdentityEqZero (L : SubBoundedLatticeHomData M hM) (s : K) : L.evalIdentity_14 s 0 = 0 := by
  simpa only [zero_smul'] using L.evalIdentityIdentity_8 s 0 0

theorem valueEqZero_279 (L : SubBoundedLatticeHomData M hM) : L.stepSub_2 0 = 0 := by
  simpa only [zero_smul', ENNReal.coe_zero, zero_mul] using L.mulIdentity_109 0 0

theorem stepConditionNeStepSub (hR : 0 ≤ R)
    (hu : ∀ l, StepCondition (u l) R ∧ L.stepSub_2 (u l) ≠ ∞ ∧ (L.stepSub_2 (u l)).toReal ≤ D) (k : ℕ) :
    StepCondition (succBoxMem u k) (k * R) ∧ L.stepSub_2 (succBoxMem u k) ≠ ∞ ∧
      (L.stepSub_2 (succBoxMem u k)).toReal ≤ k * D := by
  induction k with
  | zero => simpa [succBoxMem, valueEqZero_279] using negNonposTransLt
  | succ k ih =>
    obtain ⟨r, f, d⟩ := hu k
    have le : (k : ℝ) * R ≤ (k + 1 : ℕ) * R := by gcongr; simp
    have sum := toRealDistinct (ih.1.mono le)
      (r.mono (show R ≤ (k + 1 : ℕ) * R by push_cast; nlinarith)) ih.2.1 f
    simp only [succBoxMem]
    refine ⟨by simpa [add_mul] using ih.1.box r, sum.1, ?_⟩
    push_cast; linarith [sum.2, ih.2.2]

variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {π ε : ℝ}

theorem distLeMul_55 (hν : UnivFilterCondition ν π) (hπ : 0 ≤ π) (hR : 0 ≤ R)
    (hu : ∀ l, StepCondition (u l) R ∧ L.stepSub_2 (u l) ≠ ∞ ∧ (L.stepSub_2 (u l)).toReal ≤ D) {N : ℕ} (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * D ≤ ε ^ 2) {k : ℕ} (hk : k ≤ N) :
    mulExpect (fun i => dist (L.evalIdentity_14 (ν i) (succBoxMem u k)) (succBoxMem (fun l => L.evalIdentity_14 (ν i) (u l)) k)) ≤
      k * ε := by
  induction k with
  | zero => simp [succBoxMem, evalIdentityEqZero, cIdentity_9]
  | succ k ih =>
    obtain ⟨r, f, d⟩ := hu k
    obtain ⟨r', f', d'⟩ := stepConditionNeStepSub hR hu k
    have hN : (k + 1 : ℝ) ≤ N := by exact_mod_cast hk
    have hD : 0 ≤ D := ENNReal.toReal_nonneg.trans d
    have s : (L.stepSub_2 (succBoxMem u k)).toReal + (L.stepSub_2 (u k)).toReal ≤ N * D := by nlinarith
    have one := distBound_147 (R := N * R) hν (by positivity) (r'.mono (by nlinarith))
      (r.mono (by nlinarith)) f' f hε₀ <| by
        nlinarith [mul_le_mul_of_nonneg_left s (by positivity : (0 : ℝ) ≤ 4 * π * N * R)]
    refine (addBound_106 le_rfl (fun _ => dist_nonneg) fun i => ?_).trans
      ((add_le_add (ih (by omega)) (add_le_add le_rfl one)).trans (by push_cast; linarith))
    have := distBound (L.evalIdentity_14 (ν i) (succBoxMem u k)) (L.evalIdentity_14 (ν i) (u k))
      (succBoxMem (fun l => L.evalIdentity_14 (ν i) (u l)) k) (L.evalIdentity_14 (ν i) (u k))
    rw [dist_self, add_zero] at this
    simp only [succBoxMem]
    linarith [dist_triangle (L.evalIdentity_14 (ν i) (succBoxMem u k ⊞₂ u k))
      (L.evalIdentity_14 (ν i) (succBoxMem u k) ⊞₂ L.evalIdentity_14 (ν i) (u k))
      (succBoxMem (fun l => L.evalIdentity_14 (ν i) (u l)) k ⊞₂ L.evalIdentity_14 (ν i) (u k))]

theorem stepSubDistinct_2 (hν : UnivFilterCondition ν π) (hπ : 0 ≤ π) (hR : 0 ≤ R)
    (hu : ∀ l, StepCondition (u l) R ∧ L.stepSub_2 (u l) ≠ ∞ ∧ (L.stepSub_2 (u l)).toReal ≤ D) {N : ℕ} (hN : 0 < N)
    (hε₀ : 0 ≤ ε) (hε : 4 * π * N ^ 2 * R * D ≤ ε ^ 2) :
    L.stepSub_2 (spanToList u N) ≠ ∞ ∧ (L.stepSub_2 (spanToList u N)).toReal ≤ D ∧
    mulExpect (fun i => dist (L.evalIdentity_14 (ν i) (spanToList u N)) (spanToList (fun l => L.evalIdentity_14 (ν i) (u l)) N)) ≤ ε := by
  obtain ⟨-, f, d⟩ := stepConditionNeStepSub hR hu N
  have zMod_10 := distLeMul_55 hν hπ hR hu hε₀ hε le_rfl
  have pos : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [spanToList, SubBoundedLatticeHomData.evalIdentityIdentity_8, SubBoundedLatticeHomData.mulIdentity_109, dist_smul_eq_mul, mulIdentity_335 (NNReal.coe_nonneg _)]
  refine ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top f, ?_, ?_⟩
  · rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_le_iff₀ pos]
  · rwa [NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ pos]

end Sums

variable {W : GaussianGeometry K}

theorem subEqApp (L : SubBoundedLatticeHomData W.M W.mass) (g : mixedRenamingGroup) : ∃ Ψ : L2Filtration L.S → L2Filtration L.S,
    (∀ ζ s, L.evalIdentity_14 s (Ψ ζ) = g • L.evalIdentity_14 s ζ) ∧ (∀ ζ, L.stepSub_2 (Ψ ζ) ≤ L.stepSub_2 ζ) ∧
    (∀ ζ R, StepCondition ζ R → StepCondition (Ψ ζ) R) ∧
    ∀ {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → W.M.F) (ζ ζ' : L2Filtration L.S),
      0 ≤ ϑ → L.StepSubSubalgebraEndCondition ν ϑ z ζ → L.StepSubSubalgebraEndCondition ν ϑ (fun i => g • z i) ζ' → ζ' = Ψ ζ := by
  obtain ⟨Ψ, -, ev, dg, range, min⟩ := L.appSub_2 (W.act.hom g) (W.act.hom g⁻¹) (W.rank_act g)
    (W.rank_act g⁻¹) fun A => by rw [← W.act.mul, inv_mul_cancel, W.act.one]
  exact ⟨Ψ, ev, dg, range, min⟩

variable [W.IsDense] {Γ Δ : Type} {E : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ}

omit [Infinite K] in
theorem distLePow_45 {arithmeticRoth : ℕ → MixedSampleSpace → Γ} {g : ℕ → mixedRenamingGroup} (h : SubmoduleKeepLocDisjointUnionRight Z arithmeticRoth g) (hi : Indep (arithmeticRoth 0) Z)
    {x z : W.M.F} (hN : IsPolarToInvariants x) (hx : IsFixedByStabilizer (arithmeticRoth 0) x) (hz : IsFixedByStabilizer Z z) {N : ℕ} (hN₀ : 0 < N) :
    dist (spanToList (fun l => g l • (x ⊞₂ z)) N) z ^ 2 ≤ radius (x ⊞₂ z) ^ 2 / N := by
  have fix : IsFixedByStabilizer (pairVariables Z (arithmeticRoth 0)) (x ⊞₂ z) := submoduleMatrixGt (hx.mono fun _ _ e => congrArg Prod.snd e)
      (hz.mono fun _ _ e => congrArg Prod.fst e)
  have isOpenMemTarget := (distLeTendsto h fix).1 N hN₀
  rwa [projectionToBaseCongrMatrixEq hi (fun _ _ e => e) hN hx hz, vIdentity_5 hz] at isOpenMemTarget

theorem finitePlaceEqFinrank [Fintype Γ] (L : SubBoundedLatticeHomData W.M W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K}
    {ϑ π R A τ κ ε : ℝ} {x pointSubmodule z : ι → W.M.F} {ξ : L2Filtration L.S} (hν : UnivFilterCondition ν π) (hπ : 0 ≤ π)
    (hValuePos_4 : 0 ≤ ϑ) (hR : 0 ≤ R) (hE : IsUniformLocal E) (hi : Indep E Z)
    (hx : ∀ i, IsPolarToInvariants (x i) ∧ IsFixedByStabilizer E (x i) ∧ dist (pointSubmodule i) (x i) ≤ τ) (hz : ∀ i, IsFixedByStabilizer Z (z i))
    (hA : ∀ i, radius (pointSubmodule i ⊞₂ z i) ≤ A) (h : L.StepSubSubalgebraEndCondition ν ϑ (fun i => pointSubmodule i ⊞₂ z i) ξ) (hξ : StepCondition ξ R)
    {N : ℕ} (hN : 0 < N) (hInfinitePlaceNonneg : 0 ≤ κ) (hκ : (A + τ) ^ 2 / N ≤ κ ^ 2) (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * (L.stepSub_2 ξ).toReal ≤ ε ^ 2) : ∃ ζ, L.stepSub_2 ζ ≠ ∞ ∧
      L.subalgebraEnd_2 ν ϑ z ζ ≤ L.subalgebraEnd_2 ν ϑ (fun i => pointSubmodule i ⊞₂ z i) ξ + A * (τ + κ + ε) + (τ + κ + ε) ^ 2 / 2 := by
  obtain ⟨arithmeticRoth, g, rfl, hArithmeticRothAddGt⟩ := addGt_11 hE hi
  choose Ψ ev dg range _ using fun l => subEqApp L (g l)
  have hτ : 0 ≤ τ := dist_nonneg.trans (hx (Classical.arbitrary ι)).2.2
  obtain ⟨fin, deg, fib⟩ := stepSubDistinct_2 (u := fun l => Ψ l ξ) hν hπ hR (fun l => ⟨range l ξ R hξ,
    ne_top_of_le_ne_top h.1 (dg l ξ), ENNReal.toReal_mono h.1 (dg l ξ)⟩) hN hε₀ hε
  simp only [ev, dist_comm (L.evalIdentity_14 _ _)] at fib
  refine ⟨_, fin, ?_⟩
  have completionIdentity : completionIdentity L ν z (spanToList (fun l => Ψ l ξ) N) ≤
      completionIdentity L ν (fun i => pointSubmodule i ⊞₂ z i) ξ + (τ + κ + ε) := by
    refine (addBound_106 (by positivity) (fun _ => dist_nonneg) fun i => ?_).trans
      (add_le_add le_rfl (add_le_add le_rfl fib))
    obtain ⟨n, f, d⟩ := hx i
    have move : dist (x i ⊞₂ z i) (pointSubmodule i ⊞₂ z i) ≤ τ := by
      simpa [dist_comm] using (distBound (x i) (z i) (pointSubmodule i) (z i)).trans
          (by simpa [dist_comm] using d)
    have existsMatrixDiagonal := distLePow_45 hArithmeticRothAddGt hi n f (hz i) hN
    have filterLeB : radius (x i ⊞₂ z i) ≤ A + τ := by
      linarith [distBound_65 (x i ⊞₂ z i) (pointSubmodule i ⊞₂ z i), hA i]
    have first : dist (spanToList (fun l => g l • (x i ⊞₂ z i)) N) (z i) ≤ κ := (abs_le_of_sq_le_sq'
      (existsMatrixDiagonal.trans <| (div_le_div_of_nonneg_right (pow_le_pow_left₀ (valueNonneg _) filterLeB 2)
        (Nat.cast_nonneg N)).trans hκ) hInfinitePlaceNonneg).2
    have second := distBound_113 (fun l => g l • (x i ⊞₂ z i)) (fun l => g l • L.evalIdentity_14 (ν i) ξ) N
      (δ := τ + dist (pointSubmodule i ⊞₂ z i) (L.evalIdentity_14 (ν i) ξ)) (by positivity) fun l _ => by
        rw [_root_.dist_smul]; linarith [dist_triangle (x i ⊞₂ z i) (pointSubmodule i ⊞₂ z i) (L.evalIdentity_14 (ν i) ξ)]
    rw [dist_comm] at first
    linarith [dist_triangle4 (z i) (spanToList (fun l => g l • (x i ⊞₂ z i)) N)
      (spanToList (fun l => g l • L.evalIdentity_14 (ν i) ξ) N) (L.evalIdentity_14 (ν i) (spanToList (fun l => Ψ l ξ) N))]
  have G := (completionIdentityLeToReal h hValuePos_4 hA).1
  rw [subalgebraEndEqCompletionIdentity, subalgebraEndEqCompletionIdentity]
  nlinarith [pow_le_pow_left₀ (valueNonneg_81 _) completionIdentity 2, mul_le_mul_of_nonneg_left deg hValuePos_4,
    mul_le_mul_of_nonneg_right G (by positivity : 0 ≤ τ + κ + ε)]
end ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
