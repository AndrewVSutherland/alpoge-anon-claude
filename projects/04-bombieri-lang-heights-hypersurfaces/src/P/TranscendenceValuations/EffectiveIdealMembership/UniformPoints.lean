import P.TranscendenceValuations.EffectiveIdealMembership.UniformCmpCondition
import P.TranscendenceValuations.EffectiveIdealMembership.IdealMemAdjoin
set_option autoImplicit false

noncomputable section
namespace UniformPoints.AdjoinLeIffRestrictTotalDegreeTheory
open GT UniformBounds UniformBoundedness.ReductionModP.J
open IntermediateField (adjoin adjoin_le_iff subset_adjoin)
variable {k K : Type} [Field k] [Field K] [Algebra k K] {m : ℕ}

theorem gMembership_14 {n : ℕ} {D : Fin n → Derivation k K K} {g : K} (h : Regular D m g) : g ∈ ratFuncSubmodule D m := submoduleIff_5.2 fun O o => by
  obtain ⟨a, u, e⟩ := h O o.1 o.2
  refine ⟨fun i => u i, fun i => (u i).2, ?_⟩
  rw [one_mul, ← map_pow]
  exact (O.valuation_le_iff _ _).2 ⟨a, e.symm⟩

theorem subMembership (m0 : 0 < m) (h : subringInProof k K m) : GenElimCondition m k K := by
  obtain ⟨σ, _, _, z, D, isHomogeneousIdentity, g, g0Impl, hg⟩ := h
  have e := (Fintype.equivFin σ).symm
  have r : ∀ a, TwoFamGenSymData D m (fun _ => 1) a → Regular (D ∘ e) m a := fun a ha => idealMemAdjoin fun O o => by
    obtain ⟨u, hu, le⟩ := ha O o
    refine ⟨u ∘ e, fun i => hu _, ?_⟩
    rwa [show evalInProof (D ∘ e) (u ∘ e) = evalInProof D u from Matrix.det_submatrix_equiv_self e (Matrix.of fun a b => D a (u b))]
  refine ⟨_, z ∘ e, D ∘ e, m, g, (isTranscendenceBasis_equiv e).2 isHomogeneousIdentity.tb, Matrix.ext fun a b => (isHomogeneousIdentity.dual _ _).trans ?_, m0, le_rfl, g0Impl,
    r g fun O o => (hg O o).mono ((inv_le_one₀ (valuePos_14 z O)).2 (oneBound_2 z O)), fun i => ?_⟩
  · simp [Matrix.one_apply]
  · rw [mul_comm]
    exact r _ fun O o => (hg O o).smul ((mul_inv_le_iff₀ (valuePos_14 z O)).2 ((heightBound z O (e i)).trans_eq (one_mul _).symm))

theorem uniformPoints_73 (uniformBounds_3 : UniformBounds.SubringIsAlgebraicCondition) : UniformPoints.UniformBoundsGeneralPosition_3 := by
  intro bdd N
  choose m₀ hm using bdd
  obtain ⟨m, m0, mm⟩ : ∃ m > 0, ∀ n ≤ N, m₀ n ≤ m := ⟨∑ n ∈ Finset.range (N + 1), m₀ n + 1, Nat.succ_pos _, fun n h =>
    (Finset.single_le_sum (f := m₀) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le h))).trans (Nat.le_succ _)⟩
  refine ⟨m, fun k K _ _ _ _ _ t gt => subMembership m0 ?_⟩
  obtain ⟨fg, n, z, D, _, _, tb, zilberPinkConjectureEqToL, -⟩ := id gt
  have nN : n ≤ N := by
    rw [← tb.cardinalMk_eq_trdeg, Cardinal.mk_fin] at t
    exact_mod_cast t
  have gen : ∀ B : IntermediateField k K, (∀ g ∈ ratFuncSubmodule D m, ∀ g' ∈ ratFuncSubmodule D m, g / g' ∈ B) → ∀ x, x ∈ B := fun B hB x =>
    ((hm n m (mm n nN) k K z D UniformBounds.AdjoinLeIffRestrictTotalDegreeTheory.aMemIntermediateField gt tb zilberPinkConjectureEqToL).ge.trans (adjoin_le_iff.2 (by
      rintro _ ⟨g, g', r, r', rfl⟩
      exact hB g (gMembership_14 r) g' (gMembership_14 r')))) IntermediateField.mem_top
  refine (uniformBounds_3 k K fg (Fin n) z D ⟨fg, tb, fun a b => congrFun (congrFun zilberPinkConjectureEqToL a) b⟩ m).2.2.2.1.2 ⟨fun b => ?_,
    ⟨fun x => isAlgebraic_algebraMap (⟨x, gen _ (fun g r g' r' => subset_adjoin _ _ (Set.mem_setOf.2 ⟨g, r, g', r', rfl⟩)) x⟩ :
      adjoin k {a | ∃ g ∈ ratFuncSubmodule D m, ∃ g' ∈ ratFuncSubmodule D m, a = g / g'})⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | p
  · exact one_ne_zero ((Submodule.eq_bot_iff _).1 b 1 (gMembership_14 fun O _ _ => ⟨1, Fin.elim0, by simp⟩))
  · obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 (gen ⊥ (fun g r g' _ => by
      rw [(Submodule.eq_bot_iff _).1 b g r, zero_div]
      exact zero_mem _) (z ⟨0, p⟩))
    exact tb.1.transcendental ⟨0, p⟩ (by rw [← hc]; exact isAlgebraic_algebraMap c)
end UniformPoints.AdjoinLeIffRestrictTotalDegreeTheory
