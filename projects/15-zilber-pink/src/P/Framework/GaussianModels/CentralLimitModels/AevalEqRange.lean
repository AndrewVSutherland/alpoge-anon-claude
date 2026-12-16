module
public import P.Framework.GaussianModels.CentralLimitModels.DetGtFromBlocks
public import P.Framework.GaussianModels.StepRankIntegrals.InrBoundLeSum

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.AntitoneIoiTheory

variable (Z : PowerInvariantGaussianModel) {ℓ : ℕ} (hℓ : ℓ.Prime) (R : ClosedSubUZeroData PartitionPath.IsFinitelySupportedFiltration (Z.Δ ℓ)) (hp : ValuationBoundCondition PartitionPath.IsFinitelySupportedFiltration (Z.Δ ℓ))
  {ρ κ : Type} [Fintype ρ] [Fintype κ]
include hℓ hp

theorem normIdentity_6 {x : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (β : ℝ) : R.T.IsPure (R.mvPolynomialEqLam x β) :=
  (R.normIdentity_6 aevalIffImpMap (Z.model.letIBGt hℓ).bGt hp hx β).1

theorem submoduleSystemBound_10 (v : Matrix ρ κ ℤ) {x : κ → PartitionPath MixedAlphabetIndex} (hx : ∀ i, (x i).IsFinitelySupportedFiltration) (b : κ → ℝ) :
    SubmoduleSystem.Sub.isUnitGtElim v (fun i => R.mvPolynomialEqLam (x i) (b i)) ∈ R.T.C ρ ∧
      SubmoduleSystem.Sub.isUnitGtElim v (fun i => R.mvPolynomialEqLam (x i) (b i)) ≤ R.T.o.pow ρ := by
  have hr := fun i => normIdentity_6 Z hℓ R hp (hx i) (b i)
  refine ⟨?_, supLeLe v fun i => by simpa only [SubmoduleSystem.Sub.nIdentity] using (hr i).2.1⟩
  exact Finset.sup_induction (R.T.bot_mem' ρ) (fun _ h _ h' => (R.T.C ρ).supClosed h h')
    fun i _ => R.T.map_mem_C _ _ (hr i).1

theorem inrBoundIdentity_12 [DecidableEq ρ] {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} (hs : s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration) :
    ∫ b, (R.T.localRank (R.T.inrBound (R.subInProof_19 s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) = Z.J s := by
  have hΔ := Z.model.letIBGt hℓ
  have hB := R.integrablePos aevalIffImpMap hΔ.bGt hp s hs
  have hscImpl : ∀ ξ, 0 < ξ → (s.evalIff ξ).IsAdmissible PartitionPath.IsFinitelySupportedFiltration := fun ξ hξ =>
    ⟨fun i => aevalIffImpMap.scale (hs.1 i) hξ, hs.2⟩
  have hm := fun r : ℝ => submoduleSystemBound_10 Z hℓ R hp s.v hs.1 fun i => r - s.β i
  apply le_antisymm
  ·
    refine le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone
      (fun n : ℕ => (hB.2 (n + 1) 1 (by positivity) one_pos).1) hB.1
      (.of_forall fun r n m hnm => sub_le_sub_right (monotoneOnGtIoi (hm r).1 (hm r).2
        (Nat.cast_add_one_pos n) (Nat.cast_add_one_pos m) (by simpa)) _)
      (.of_forall fun r => ((ClosedSubmoduleSystem.inrBoundBound (hm r).1 (hm r).2).2.2.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).sub_const _)) fun n =>
      aLeB_6 fun ξ hξ => (hB.2 _ ξ (by positivity) hξ).2.1.trans
        ((hΔ.le _ (hscImpl ξ hξ)).trans_eq (Z.model.scale s ξ hξ hs))
  ·
    obtain ⟨C, hC⟩ := matrixLeLam s.v
    refine aLeB_6 (C := C / Real.log ℓ) fun ξ hξ => ?_
    have h := logLeC_2 Z hℓ (hscImpl ξ hξ) hC
    rw [Z.model.scale s ξ hξ hs, ← le_div_iff₀' (Real.log_pos (by exact_mod_cast hℓ.one_lt))] at h
    linarith [(hB.2 1 ξ one_pos hξ).2.2]

variable (v : Matrix ρ κ ℤ) {x : κ → PartitionPath MixedAlphabetIndex} (hx : ∀ i, (x i).IsFinitelySupportedFiltration) (b : κ → ℝ)

omit hℓ hp in
variable (x) in
def inrBoundSubmoduleSystem (t : ℝ) : ℝ := R.T.localRank (R.T.inrBound (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.mvPolynomialEqLam (x i) (t + b i)))

omit hℓ hp in
variable (x) in
def stepInProof_6 (t : ℝ) : ℝ := FiniteMassSubmoduleSystem.rank (M := Z.M) (SubmoduleSystem.Sub.isUnitGtElim (intMatrixCast ℚ v) fun i => (Z.F (x i)).step (t + b i))

include hx
theorem antitoneInProof_11 : Antitone (inrBoundSubmoduleSystem Z R v x b) := fun t t' h => by
  have m := fun t : ℝ => submoduleSystemBound_10 Z hℓ R hp v hx fun i => t + b i
  exact inrBoundBound_3 (m t').1 (m t).1 (m t).2 (iSupMonoLe v fun i =>
    R.antitoneInProof_4 aevalIffImpMap (Z.model.letIBGt hℓ).bGt hp (hx i) (by linarith))

omit hℓ hp hx in
theorem antitoneStep : Antitone (stepInProof_6 Z v x b) := fun t t' h =>
  FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (iSupMonoLe _ fun i => (Z.F (x i)).anti (by linarith))

theorem subLeNorm_3 {ε : ℝ} (hε : 0 < ε) : inrBoundSubmoduleSystem Z R v x b (-ε) - inrBoundSubmoduleSystem Z R v x b 0 ≤
    ∑ i, (gaussianRealReal (x i).norm (b i - ε) - gaussianRealReal (x i).norm (b i)) := by
  have hr := fun i t => R.normIdentity_6 aevalIffImpMap (Z.model.letIBGt hℓ).bGt hp (hx i) t
  refine (inrBoundLeSum v (fun i => (hr i _).1) (fun i => (hr i _).1) fun i =>
    R.antitoneInProof_4 aevalIffImpMap (Z.model.letIBGt hℓ).bGt hp (hx i) (by linarith)).trans_eq
      (Finset.sum_congr rfl fun i _ => ?_)
  rw [(hr i _).2, (hr i _).2, neg_add_eq_sub, zero_add]

omit hℓ hp in
theorem stepLeNorm {ε : ℝ} (hε : 0 < ε) : stepInProof_6 Z v x b (-ε) - stepInProof_6 Z v x b 0 ≤
    ∑ i, (gaussianRealReal (x i).norm (b i - ε) - gaussianRealReal (x i).norm (b i)) := by
  refine (eNNRealToRealSum (M := Z.M) (intMatrixCast ℚ v) fun i => (Z.F (x i)).anti (by linarith)).trans_eq
    (Finset.sum_congr rfl fun i _ => ?_)
  simp only [Z.rep.stepEqNorm aevalIffImpMap Z.model (hx i), neg_add_eq_sub, zero_add]

section Cut
variable [DecidableEq ρ]

omit hℓ hp hx in
variable (x) in
def aevalEqRange (δ : ℝ) : FilteredColumnSystem MixedAlphabetIndex ρ (κ ⊕ ρ) :=
  ⟨Matrix.fromCols v 1, Sum.elim x fun _ => PartitionPath.zero, Sum.elim (fun i => -b i) fun _ => δ⟩

omit hℓ hp [Fintype ρ] [Fintype κ] in
theorem isAdmissibleInProof_10 (δ : ℝ) : (aevalEqRange v x b δ).IsAdmissible PartitionPath.IsFinitelySupportedFiltration :=
  ⟨fun | .inl i => hx i | .inr _ => aevalIffImpMap.zero,
    fun j => ⟨.inr j, fun j' => by simp [aevalEqRange, Matrix.one_apply]⟩⟩

theorem inrBoundEqCard_2 (δ t : ℝ) : R.T.localRank (R.T.inrBound (R.subInProof_19 (aevalEqRange v x b δ) t)) =
    if t ≤ δ then (Fintype.card ρ : ℝ) else inrBoundSubmoduleSystem Z R v x b t := by
  simp only [ClosedSubUZeroData.subInProof_19, aevalEqRange]
  rw [matrixEqInl_4 (V := R.mvPolynomialEqLam PartitionPath.zero (t - δ)) v fun _ => rfl,
    R.aevalIffEqBot_2 aevalIffImpMap (Z.model.letIBGt hℓ).bGt hp]
  by_cases h : t ≤ δ
  · simp [h, sup_eq_right.2 (submoduleSystemBound_10 Z hℓ R hp v hx _).2, inrBoundEqCard]
  · simp [h, show ¬t - δ ≤ 0 by linarith]
    rfl

omit hℓ hp hx in
theorem stepCardEqCard (δ t : ℝ) : stepCard (aevalEqRange v x b δ).v (fun i => Z.F ((aevalEqRange v x b δ).x i)) (aevalEqRange v x b δ).β t =
    (if t ≤ δ then (Fintype.card ρ : ℝ) else stepInProof_6 Z v x b t) - if t < 0 then (Fintype.card ρ : ℝ) else 0 := by
  simp only [stepCard, submoduleSystemIdentity_5, aevalEqRange, intMatrixCast, Matrix.fromCols_map,
    Matrix.map_one _ Int.cast_zero Int.cast_one]
  rw [matrixEqInl_4 (V := (Z.F PartitionPath.zero).step (t - δ)) _ fun _ => rfl, Z.rep.zero,
    L2Filtration.stepEqBot]
  by_cases h : t ≤ δ
  · simp [h, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, Z.rep.mass]
  · simp [h, show ¬t - δ ≤ 0 by linarith]
    rfl

theorem integralEqStep {s t : ℝ} (h : s ≤ t) :
    ∫ r in s..t, inrBoundSubmoduleSystem Z R v x b r = ∫ r in s..t, stepInProof_6 Z v x b r := by
  have hvImpl := isAdmissibleInProof_10 v hx b
  refine integralIdentity_11 (m := Fintype.card ρ)
    (e := fun r => if r < 0 then (Fintype.card ρ : ℝ) else 0)
    (antitoneInProof_11 Z hℓ R hp v hx b) (antitoneStep Z v b)
    (fun δ => ?_) (fun δ => ?_) (fun δ => ?_) h <;>
    simp only [← inrBoundEqCard_2 Z hℓ R hp v hx b, ← stepCardEqCard Z v b]
  · exact (R.integrablePos aevalIffImpMap (Z.model.letIBGt hℓ).bGt hp _ (hvImpl δ)).1
  · exact integrableInProof_2 Z.rep.mass (hvImpl δ).2 _ _
  · rw [inrBoundIdentity_12 Z hℓ R hp (hvImpl δ), ← Z.rep.deg _ (hvImpl δ), integratedColumnRank]
    simp only [Finite.of_fintype, ↓reduceDIte, stepCard]
    convert rfl
end Cut

theorem stepIdentity_46 : inrBoundSubmoduleSystem Z R v x b 0 = stepInProof_6 Z v x b 0 := by
  classical
  have hu : Tendsto (fun ε => ∑ i, (gaussianRealReal (x i).norm (b i - ε) - gaussianRealReal (x i).norm (b i)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ =>
      (tendstoGtSub (x i).norm (b i)).sub_const (gaussianRealReal (x i).norm (b i))
  have hf := antitoneInProof_11 Z hℓ R hp v hx b
  have hg := antitoneStep Z v (x := x) b
  exact le_antisymm (limConstAddLe hf hg (integralEqStep Z hℓ R hp v hx b) hu
      fun _ => stepLeNorm Z v hx b)
    (limConstAddLe hg hf (fun h => (integralEqStep Z hℓ R hp v hx b h).symm) hu
      fun _ => subLeNorm_3 Z hℓ R hp v hx b)

end ArithmeticProofFramework.AntitoneIoiTheory
