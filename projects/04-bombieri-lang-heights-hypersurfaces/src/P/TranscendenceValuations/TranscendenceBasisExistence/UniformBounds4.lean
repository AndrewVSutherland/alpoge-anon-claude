import P.TranscendenceValuations.TranscendenceBasisExistence.ValuationIffUniformBoundsCondition
import P.TranscendenceValuations.ResidueMaps.TransitionMap
import P.TranscendenceValuations.TranscendenceBasisExistence.ExistsIsTranscendenceBasis
import P.TranscendenceValuations.TranscendenceBasisExistence.IsTranscendenceBasisEqTrdeg
set_option autoImplicit false
noncomputable section
namespace UniformBounds.CompEquivFiniteRangeTheory
open GT ValuationHeightToolkit UniformBoundedness.ReductionModP.J Set

theorem evalIdentity_448 {k K σ τ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (ε : τ ≃ σ) (D : σ → Derivation k K K) (w : τ → K) :
    evalInProof D (w ∘ ε.symm) = evalInProof (D ∘ ε) w := by
  unfold evalInProof
  rw [← Matrix.det_submatrix_equiv_self ε]
  congr 1
  ext a b
  simp

theorem uniformBounds_83 : UniformBounds.GeneralPositionBoundedDegree_2 := by
  intro vEqZero fn valuationLePow k K _ _ _ _ ac fg
  obtain ⟨N, ξ, hξ⟩ := rangeEqTop fg
  obtain ⟨n, y, hy⟩ := isTranscendenceBasisEmpty fg
  obtain ⟨D, hD, -⟩ := (vEqZero k K fg (Fin n) y hy).1
  choose m₀ hm using valuationLePow
  obtain ⟨m, le⟩ : ∃ m, ∀ d ≤ n, m₀ d ≤ m := ⟨(Finset.range (n + 1)).sup m₀, fun d h => Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le h))⟩
  obtain ⟨δ, δ0, c₀, r, μ, hμ⟩ := fn k K fg (Fin n) y D hD (Fin N) ξ
  refine ⟨Submodule.span k {(δ ^ (m + 2 * n * m + 1))⁻¹} * (Submodule.span k (insert 1 (range y)) ^ (c₀ * (m + 2 * n * m + 1)) * aevalIdentity_2 k μ),
    (Submodule.fg_span_singleton _).mul (((Submodule.fg_span ((finite_range y).insert 1)).pow _).mul (aevalIdentity_58 μ)), fun W gt => ?_⟩
  obtain ⟨fWImpl, d, z, D₀, -, -, hz, du, -⟩ := id gt
  obtain ⟨l, s, sub, hs⟩ := rangeInclusion_2 ξ hξ W
  have memSupMapAddMem := isTranscendenceBasisElim hz hs
  have e := isTranscendenceBasisEqTrdeg hy memSupMapAddMem
  obtain ⟨ε⟩ : Nonempty (Fin d ⊕ Fin l ≃ Fin n) := ⟨finSumFinEquiv.trans (finCongr e)⟩
  have pairIdentity : subringInProof_4 z D₀ := ⟨fWImpl, hz, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  have f1 : subringInProof_4 (y ∘ ε) (D ∘ ε) := ⟨fg, hy.comp_equiv ε, fun a b => (hD.dual (ε a) (ε b)).trans (by simp)⟩
  obtain ⟨⟨D', f2, -⟩, charZeroInProof_2⟩ := vEqZero k K fg _ _ memSupMapAddMem
  obtain ⟨J, J0Impl, ch⟩ : ∃ J : K, J ≠ 0 ∧ ∀ u, evalInProof (D ∘ ε) u = J * evalInProof D' u := ⟨_, (charZeroInProof_2 _ _ f1).1, (charZeroInProof_2 _ _ f1).2 D' f2⟩
  refine ⟨_, Submodule.span_le.2 ?_, totalDegreeEqAeval W (Regular D₀ m) (hm d m (le d (by omega)) k W z D₀ aMemIntermediateField gt hz du) (pow_ne_zero m J0Impl)⟩
  rintro _ ⟨g, hg, rfl⟩
  have G : TwoFamGenSymData D m (fun O => ht ξ O ^ (2 * n * m)) ((g : K) * J ^ m) := fun O o => by
    obtain ⟨a, ha, u, hu, eg⟩ : ∃ a : W, algebraMap W K a ∈ O ∧ ∃ u : Fin d → W, (∀ i, algebraMap W K (u i) ∈ O) ∧ g = a * evalInProof D₀ u ^ m := by
      rcases algebraMapInProof_160.isDiscreteValuationRingMembership O o.1 (algebraMap W K) with h | h
      · exact ⟨g, h g, z, fun i => h _, by rw [evalInProof, du, Matrix.det_one, one_pow, mul_one]⟩
      · obtain ⟨a, u, e⟩ := hg _ h fun c => o.2 c
        exact ⟨a, a.2, fun i => u i, fun i => (u i).2, e⟩
    have hb : ∀ j, O.valuation (s j) ≤ ht ξ O := fun j => (heightBound s O j).trans (logHeightBound_2 sub)
    choose v hvImpl c hc hd using fun j => CompEquivFiniteRangeTheory.fderivIdentity (k := k) O (s j) (oneBound_2 ξ O) (hb j)
    have b : evalInProof D' (Sum.elim (algebraMap W K ∘ u) v) = algebraMap W K (evalInProof D₀ u) * ∏ j, c j :=
      detEqFromCols (algebraMap W K) _ _ c (fun i j => (pairIdentity.algebraMapIdentity f2 (u j)).1 i) (fun i j => (pairIdentity.algebraMapIdentity f2 (u j)).2 i) fun i j =>
        (hd j (D' (.inr i))).trans (congrArg (c j * ·) ((f2.dual (.inr i) (.inr j)).trans (by simp)))
    have m1 : ∀ o, Sum.elim (algebraMap W K ∘ u) v o ∈ O := Sum.forall.2 ⟨hu, hvImpl⟩
    have e1 : (g : K) = algebraMap W K a * algebraMap W K (evalInProof D₀ u) ^ m := by
      rw [← map_pow, ← map_mul, ← eg]
      rfl
    refine ⟨Sum.elim (algebraMap W K ∘ u) v ∘ ε.symm, fun i => m1 _, ?_⟩
    rw [evalIdentity_448, ch, b, e1]
    exact evalMemMul O c (oneBound_2 ξ O) hc (by omega) ha _ J
  have := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self (R := k) (δ ^ (m + 2 * n * m + 1))⁻¹) (hμ m _ _ G)
  rwa [inv_mul_cancel_left₀ (pow_ne_zero _ δ0)] at this
end UniformBounds.CompEquivFiniteRangeTheory
