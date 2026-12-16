module

public import P.WittLinearExtension.TeichmullerWords.EvalEqZero
public import P.ResidueConePoints.ProfileLinks.ConeRevLeRange
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.ResidueConePoints.ProfileLinks.RangeLePow
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.Reindex
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.OnePointForallMemMap
public import P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.NodupConsNodupToListTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}

omit [W.IsDense] in
theorem submoduleMatrix_158 {Γ : Type} (Z : MixedSampleSpace → Γ) : IsFixedByStabilizer Z (0 : W.M.F) := by
  intro g _
  calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [RadialMetricAction.valueEqZero_3]
    _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
    _ = 0 := by rw [RadialMetricAction.valueEqZero_3]

omit [Fact p.Prime] [W.IsDense] in
theorem measurableCondition_67 {n : ℕ} {f : ℕ → ℝ → ℝ≥0} (hf : ZeroFreeHalfPlane.MeasurableCondition n f) (t : ℝ≥0) :
    ZeroFreeHalfPlane.MeasurableCondition n (t • f) := by
  obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := hf
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hmono m μ) (by positivity)
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

omit [Fact p.Prime] [W.IsDense] in
theorem hmonoHm {n r : ℕ} {ω c : ℕ → ℝ → ℝ≥0} (hω : ZeroFreeHalfPlane.MeasurableCondition n ω) (hc : ZeroFreeHalfPlane.MeasurableCondition n c) :
    MeasurableConditionCondition n (artinLSeries_21 r ω c) := by
  intro i
  obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := hω
  obtain ⟨hm', ⟨B', hB'⟩, hSubmoduleIdentity_8, hz'⟩ := hc
  refine ⟨fun m => ((hm m).const_smul _).add (hm' m), ⟨((r - (i : ℕ) : ℕ) : ℝ≥0) * B + B', fun m μ => ?_⟩,
    fun m μ => ?_, fun m hHmIdentity => ?_⟩
  · simp only [artinLSeries_21, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    exact add_le_add (mul_le_mul_of_nonneg_left (hB m μ) (by positivity)) (hB' m μ)
  · simp only [artinLSeries_21, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    exact add_le_add (mul_le_mul_of_nonneg_left (hmono m μ) (by positivity)) (hSubmoduleIdentity_8 m μ)
  · funext μ
    simp [artinLSeries_21, hz m hHmIdentity, hz' m hHmIdentity]

open Classical in
theorem onePointLeSum (S : PrimePowerFiltrationSystem D) (hW : ZeroFreeHalfPlane.IooCondition) {n r : ℕ} (hn : 1 ≤ n) (hp : 3 < p) (hrp : r < p)
    {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅] {Z : MixedSampleSpace → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) {a : ℝ≥0}
    (ha : 0 < a) (b c : 𝔅 → ℕ → ℝ → ℝ≥0) (hb : ∀ β, ZeroFreeHalfPlane.MeasurableCondition n (b β)) (hc : ∀ β, ZeroFreeHalfPlane.MeasurableCondition n (c β))
    (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ windowRange p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (K onePoint_31 : 𝔅 → FinSignTypeAttributeData r)
    (hK : ∀ β i j μ, K β i j μ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * b β j μ + c β j μ)
    (depInProof_136 : ∀ β i j μ, onePoint_31 β i j μ = c β j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * matrixZMod r i).toNNReal * b β j μ)
    (ν : OnePoint (ZMod p) → ℤ) (onePoint_30 : ν (OnePoint.some 1) = 1) (onePoint_34 : ν (OnePoint.some 2) = 2)
    (onePoint_35 : ν (OnePoint.some 3) = 3) (s : ℤ) :
    radius (fibZMod p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
            (fun v => boxSum Finset.univ fun β => coneAevalIdentity S n (a • K β) (fun ω => Z ω β) (ν v)) (OnePoint.some (s : ZMod p))) ^ 2 ≤ ∑ β, radius (coneAevalIdentity S n ((3 * a) • onePoint_31 β) (fun ω => Z ω β) s) ^ 2 := by
  set N : Finset (OnePoint (ZMod p)) := {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3} with hN
  have hcan : ∀ v : OnePoint (ZMod p), ∃ k : SpecAlgebraicClosureCarrier, k.idealInclusion p = v := by
    intro v
    cases v with
    | infty => exact ⟨none, rfl⟩
    | coe x => exact ⟨some (x.val : ℤ), by simp [SpecAlgebraicClosureCarrier.idealInclusion]⟩
  choose hPowDistinct_2 hValueNonneg_25 using hcan
  let ℓ : OnePoint (ZMod p) → SpecAlgebraicClosureCarrier := fun v => if v ∈ N then some (ν v) else hPowDistinct_2 v
  have hℓ : ∀ v, (ℓ v).idealInclusion p = v := by
    intro v
    by_cases hvImpl : v ∈ N
    · simp only [ℓ, if_pos hvImpl]
      rw [hN] at hvImpl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvImpl
      rcases hvImpl with rfl | rfl | rfl
      · simp [SpecAlgebraicClosureCarrier.idealInclusion, onePoint_30]
      · simp [SpecAlgebraicClosureCarrier.idealInclusion, onePoint_34]
      · simp [SpecAlgebraicClosureCarrier.idealInclusion, onePoint_35]
    · simp only [ℓ, if_neg hvImpl]
      exact hValueNonneg_25 v
  have hIhn : ∀ β, IsUniformLocal (fun ω => Z ω β) := ((iffCardSubmoduleIndep (E := fun β ω => Z ω β)).mp hZImpl).1
  have hNatCastApply : ∀ β, a • K β = artinLSeries_21 r (a • b β) (a • c β) := by
    intro β
    funext i j μ
    simp only [Pi.smul_apply, artinLSeries_21, Pi.add_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply, hK]
    ring
  have hAevalGt_2 : ∀ β, MeasurableConditionCondition n (a • K β) := fun β => by
    rw [hNatCastApply β]
    exact hmonoHm (measurableCondition_67 (hb β) a) (measurableCondition_67 (hc β) a)
  let lab : List 𝔅 → OnePoint (ZMod p) → W.M.F := fun l v =>
    (l.map fun β => coneAevalIdentity S n (a • K β) (fun ω => Z ω β) (ν v)).foldr (· ⊞₂ ·) 0
  have hfix : ∀ (l : List 𝔅) {Y : Type} (Z' : MixedSampleSpace → Y), (∀ β ∈ l, IsDeterminedBy (fun ω => Z ω β) Z') →
      ∀ v, IsFixedByStabilizer Z' (lab l v) := by
    intro l
    induction l with
    | nil => intro Y Z' _ v; exact submoduleMatrix_158 Z'
    | cons β l ih =>
      intro Y Z' hf v
      show IsFixedByStabilizer Z' (coneAevalIdentity S n (a • K β) (fun ω => Z ω β) (ν v) ⊞₂ lab l v)
      exact ShareDistSmulTheory.submoduleMatrixGt ((submoduleMatrix_22 S (hAevalGt_2 β) (hIhn β) (some (ν v))).mono (hf β (by simp)))
        (ih Z' (fun β' hβ' => hf β' (by simp [hβ'])) v)
  have key : ∀ l : List 𝔅, l.Nodup → radius (fibZMod p N (lab l) (OnePoint.some (s : ZMod p))) ^ 2 ≤
      (l.map fun β => radius (coneAevalIdentity S n ((3 * a) • onePoint_31 β) (fun ω => Z ω β) s) ^ 2).sum := by
    intro l hl
    induction l with
    | nil =>
      show radius (fibZMod p N (fun _ => (0 : W.M.F)) (OnePoint.some (s : ZMod p))) ^ 2 ≤ 0
      rw [OnePointMeasurableRealToNNRealTheory.valueEqZero_38]
      simp
    | cons β l ih =>
      rw [List.nodup_cons] at hl
      have hFalseIdentity_2 : ∀ t : {x // x ∈ l}, t.1 ≠ β := fun t ht => hl.1 (ht ▸ t.2)
      have hind := IsUniformLocal.indepGt_4 (E := fun β ω => Z ω β) hZImpl hFalseIdentity_2
      have hy : ∀ v ∈ N, IsFixedByStabilizer (fun ω (t : {x // x ∈ l}) => Z ω t.1) (lab l v) :=
        fun v _ => hfix l _ (fun β' hβ' ω ω' h => congrFun h ⟨β', hβ'⟩) v
      have hcongrImpl : fibZMod p N (lab (β :: l)) (OnePoint.some (s : ZMod p)) =
          fibZMod p N (fun v => coneRev S n (artinLSeries_21 r (a • b β) (a • c β)) (fun ω => Z ω β) (ℓ v) ⊞₂ lab l v)
            (OnePoint.some (s : ZMod p)) := by
        apply OnePointMeasurableRealToNNRealTheory.memMapInvFunEq
        intro v hvImpl
        simp only [ℓ, if_pos hvImpl]
        show coneAevalIdentity S n (a • K β) (fun ω => Z ω β) (ν v) ⊞₂ lab l v =
          coneAevalIdentity S n (artinLSeries_21 r (a • b β) (a • c β)) (fun ω => Z ω β) (ν v) ⊞₂ lab l v
        rw [hNatCastApply β]
      have h3 := coneRevLeRange S hW hn (hIhn β) hind N (fun _ => a • b β) (fun _ => a • c β)
        (fun _ => measurableCondition_67 (hb β) a) (fun _ => measurableCondition_67 (hc β) a) ℓ hℓ hy
        (OnePoint.some (s : ZMod p))
      have h4 := IntegralFinsetSumNatCastEqNatCastTheory.rangeLePow_15 S hp (hIhn β) ha (hb β) (hc β) (hb01 β) (hbs β) (onePoint_31 β)
        (depInProof_136 β) s
      rw [← hN] at h4
      rw [hcongrImpl]
      simp only [List.map_cons, List.sum_cons]
      linarith [ih hl.2]
  have hmainImpl := key Finset.univ.toList (Finset.nodup_toList _)
  rw [Finset.sum_map_toList] at hmainImpl
  exact hmainImpl

end ArtinLSeries.GaloisConjugateShifts.NodupConsNodupToListTheory
