import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.ComputableSearch.Den2
set_option autoImplicit false

open MvPolynomial SmoothHypersurfaces SmoothHypersurfaces.EffectiveFormImpl
open Filter hiding map
namespace ProjectiveVarieties.E
open IooHasDerivAtCondition

theorem IooHasDerivAtCondition.rangeEqIdeal (o : CramerGeneratesSolutionsGlobalData) (wd : MvPolynomialTotalDegreeCondition_9) (traceEqZero : AtTopCondition_5) {s N n d a b T : ℕ} (y : Fin T → ℂ) (G : Fin (s + 1) → AddSubmonoidSubmoduleCarrier N (Subfield.closure (Set.range y)))
    (hG : ∀ j, (G j).IsHomogeneous d) (hn : n + 1 ≤ N) (g : ArithmeticActionMvPolynomial n d a b (inrGt_2 G)) : ∃ k, EffectiveFormValCondition n a b k (toAffinePoint (algebraMap _ ℂ) G) y := by
  have totalDegreeIffEval := fun T f => den y (T := T) f
  generalize Subfield.closure (Set.range y) = K at G hG g totalDegreeIffEval
  obtain ⟨-, -, p3Impl, primrecGtPair, -⟩ := o.inrGt_2 s N d K G hG
  obtain ⟨α, hα⟩ := ne_zero_iff.1 g.ne
  have ge : gen G = gen (valueEqZero_11 d (inrGt_2 G)) := le_antisymm
    (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => Submodule.span_subset_span K _ _ ((Submodule.smul_mem_iff _ hα).1 (primrecGtPair α j))))
    (Ideal.span_le.2 (Set.range_subset_iff.2 fun β => Submodule.span_subset_span K _ _ (p3Impl β)))
  obtain ⟨⟨-, smImpl, caImpl⟩, sp, -⟩ := g.nice
  rw [← ge] at caImpl sp
  obtain ⟨T₁, e', γ, f₁, h₁⟩ := traceEqZero N n d a b K _ G hn ⟨hG, (o.smooth N _ K _ _ _ G 1 (ge.trans (o.move N K _ 1).1.symm)).2 smImpl, caImpl⟩
  obtain ⟨P, P', pp, on⟩ := linearIndependentMemSubmodule (S := {x | subringInProof_3 (gen G) (algebraMap K (AlgebraicClosure K)) x}) (sp _ _)
  obtain ⟨ψ⟩ : Nonempty (AlgebraicClosure K →ₐ[K] ℂ) := ⟨IsAlgClosed.lift⟩
  choose S dualInProof_2 hS using fun t : AlgebraicClosure K => optionEquivLeftEqZero ((Algebra.IsIntegral.isIntegral (R := K) t).map ψ)
  have fin : (T₁ ∪ ⋃ u : Fin N × Fin N, S (P u.1 u.2) ∪ S (P' u.1 u.2)).Finite := f₁.union (Set.finite_iUnion fun u => (dualInProof_2 _).union (dualInProof_2 _))
  obtain ⟨U, u0, hU⟩ := totalDegreeIffEval _ fin
  obtain ⟨k, ⟨⟨k1Impl, k2Impl⟩, k3, k4⟩, k5⟩ := (((h₁.and (eventually_ge_atTop e')).and ((wd _ U 0).2.1.and ((eventually_all_finite fin).2 fun t m =>
    (hU t m).elim fun Q q => (wd _ Q 0).2.1.mono fun k w => (⟨Q, w, q⟩ : EffectiveFormImpl.Val k y (aeval y U * t))))).and
      (eventually_all.2 fun u : Fin N × Fin N => (hS (P u.1 u.2)).and (hS (P' u.1 u.2)))).exists
  refine ⟨k, _, u0, ⟨U, k3, rfl⟩, ⟨e', k2Impl, _, k1Impl ℂ _ _ (Set.image_subset_iff.2 fun t m => k4 t (.inl m))⟩, P.map ψ, P'.map ψ,
    by rw [← Matrix.map_mul, pp, Matrix.map_one _ (map_zero ψ) (map_one ψ)], fun i => ⟨fun j => ?_, fun j => ⟨?_, ?_⟩⟩⟩
  · exact (eval_map _ _ _).trans ((comp_aeval_apply (P i) ψ (G j)).symm.trans ((congrArg ψ ((on i).2 _ (Ideal.subset_span ⟨j, rfl⟩))).trans (map_zero ψ)))
  · exact (k5 (i, j)).1.imp fun c h => ⟨fun l => (h.1 l).elim fun t m => m.2 ▸ k4 t (.inr (Set.mem_iUnion.2 ⟨(i, j), .inl m.1⟩)), h.2⟩
  · exact (k5 (i, j)).2.imp fun c h => ⟨fun l => (h.1 l).elim fun t m => m.2 ▸ k4 t (.inr (Set.mem_iUnion.2 ⟨(i, j), .inr m.1⟩)), h.2⟩

theorem IooHasDerivAtCondition.transitionMapImpl {N T d : ℕ} {J : Type} (y : Fin T → ℂ) (G : J → AddSubmonoidSubmoduleCarrier N ℂ) (im : ∀ j, subalgebraInProof (existsNeZeroInjective y) d (G j)) :
    ∃ G₀ : J → AddSubmonoidSubmoduleCarrier N (Subfield.closure (Set.range y)), toAffinePoint (algebraMap _ ℂ) G₀ = G := by
  have : ∀ j, G j ∈ Set.range (map (algebraMap (Subfield.closure (Set.range y)) ℂ)) := fun j => mem_range_map_iff_coeffs_subset.2 fun c m => by
    obtain ⟨α, -, q⟩ := mem_coeffs_iff.1 m
    have z := (im j).2 α
    rw [← q] at z
    refine ⟨⟨c, z.elim (fun z => ?_) fun z => Subfield.subset_closure z⟩, rfl⟩
    rw [z]
    exact zero_mem _
  choose G₀ h using this
  exact ⟨G₀, _root_.funext h⟩

theorem IooHasDerivAtCondition.aMemIntermediateField (o : CramerGeneratesSolutionsGlobalData) (wd : MvPolynomialTotalDegreeCondition_9) (gi : IsHomogeneousCondition_2) (traceEqZero : AtTopCondition_5) {s N n d a b T : ℕ} (y : Fin T → ℂ) (G : Fin (s + 1) → AddSubmonoidSubmoduleCarrier N ℂ)
    (ap : ∀ e, IsHomogeneousSubalgebraCondition n d a b e G) (im : ∀ j, subalgebraInProof (existsNeZeroInjective y) d (G j)) : ∃ k, EffectiveFormValCondition n a b k G y := by
  obtain ⟨⟨-, hn⟩, ho, -⟩ := ap 0
  have g := (gi s N n d a b G ho).2 ap
  obtain ⟨G₀, e⟩ := transitionMapImpl y G im
  have hG : ∀ j, (G₀ j).IsHomogeneous d := fun j => IsHomogeneous.of_map (algebraMap _ ℂ).injective (by
    have := ho j
    rw [← e] at this
    exact this)
  have p := (o.inrGt_2 s N d _ G₀ hG).2.2.2.2.2.2.1 ℂ (algebraMap _ ℂ)
  rw [e] at p
  rw [← p] at g
  rw [← e]
  exact rangeEqIdeal o wd traceEqZero y G₀ hG hn (((o.globalInProof s N n d a b _ (inrGt_2 G₀)).2 ℂ _).1 g)

theorem subalgebraCondition_5 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → IsHomogeneousCondition_2 → AtTopCondition_5 → SubMonotoneRelRelMapData SubalgebraCondition_7 := by
  intro o e gi traceEqZero D
  unfold SubalgebraCondition_7
  rcases Classical.em (∀ e, IsHomogeneousSubalgebraCondition D.n D.d D.a D.b e D.G) with ap | ap
  · rcases Classical.em (∀ j, subalgebraInProof (existsNeZeroInjective D.y) D.d (D.G j)) with im | im
    · obtain ⟨k, h⟩ := aMemIntermediateField o e.searchInProof_4 gi traceEqZero D.y D.G ap im
      exact ⟨k, fun _ _ _ => h⟩
    · exact ⟨0, fun _ _ q => absurd q im⟩
  · obtain ⟨k, h⟩ := not_forall.1 ap
    exact ⟨k, fun _ q => absurd (q k le_rfl) h⟩

end ProjectiveVarieties.E
