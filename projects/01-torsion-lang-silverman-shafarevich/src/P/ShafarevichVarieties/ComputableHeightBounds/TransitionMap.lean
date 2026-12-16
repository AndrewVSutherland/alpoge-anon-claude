import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.ComputableSearch.Gen

noncomputable section

open MvPolynomial IntermediateField SmoothHypersurfaces SmoothHypersurfaces.EffectiveFormImpl
open Filter hiding map

namespace ProjectiveVarieties.E

namespace NormedAddCommGroupNormedSpace_11
open SmoothHypersurfaces.EffectiveFormImpl.derivativeEqSubmodule

theorem transitionMapImpl (o : CramerGeneratesSolutionsGlobalData) (gi : IsHomogeneousCondition_2) (valuationLtIsAlgebraic : ValuationSubringCondition_7) (D : CardSubMembershipCondition) (h : ∀ e, IsHomogeneousSubalgebraCondition D.n D.d D.a D.b e D.G)
    (c : CoeffMatrixCondition (existsNeZeroInjective D.y) (D.N - (D.n + 1)) D.e (inrGt_2 D.G)) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Algebra K ℂ) (z : Fin D.T → K) (F : LieSubmoduleSubmoduleCondition_2 D.s D.N K),
      D.y = algebraMap K ℂ ∘ z ∧ adjoin ℚ (Set.range z) = ⊤ ∧ inrGt_2 D.G = map (algebraMap K ℂ) F ∧ ArithmeticActionMvPolynomial D.n D.d D.a D.b F ∧
        ∀ O : ValuationSubring K, Set.range z ⊆ O → MvPolynomialAlgebraicClosure (D.N - (D.n + 1)) D.d O F := by
  obtain ⟨K, _, _, _, z, e, top⟩ := SmoothHypersurfaces.EffectiveFormImpl.derivativeEqSubmodule.gen D.y
  have sub : ∀ O : ValuationSubring K, Set.range z ⊆ O → existsNeZeroInjective D.y ⊆ algebraMap K ℂ '' O := fun O l => by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨0, O.zero_mem, map_zero _⟩, ⟨z i, l ⟨i, rfl⟩, (congrFun e i).symm⟩]
  obtain ⟨F, hF⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap K ℂ) (x := inrGt_2 D.G)).2 fun a m => by
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 m
    exact Set.image_subset_range _ _ (sub ⊤ (fun _ _ => ValuationSubring.mem_top _) (c.1 α))
  have g := (gi _ _ _ _ _ _ D.G (h 0).2.1).2 h
  rw [← hF] at g c
  replace g := ((o.globalInProof _ _ _ _ _ _ K F).2 ℂ _).1 g
  exact ⟨K, _, ‹_›, _, z, F, e, top, hF.symm, g, fun O l =>
    ⟨F, 1, (valuationLtIsAlgebraic _ _ _ _ _ K ℂ _ F g.valueEqZero_17).2 O _ (sub O l) c, (o.aevalInProof _ _ _ _).1.symm⟩⟩

theorem atTopAlgebraMap (o : CramerGeneratesSolutionsGlobalData) (sz : SizedImpl) {s N p : ℕ} {K ι : Type} [Field K] [CharZero K] [Algebra K ℂ] [Fintype ι] {z : ι → K}
    (top : adjoin ℚ (Set.range z) = ⊤) {F : LieSubmoduleSubmoduleCondition_2 s N K} {τ : Fin p → K} {g : GL (Fin N) (AlgebraicClosure K)}
    {_ : Algebra ℚ (AlgebraicClosure K)} (ga : ∀ α, IsAlgebraic (adjoin ℚ (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
      ((aevalInProof g.val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α)) :
    ∀ᶠ b in atTop, MatrixAlgCondition b (map (algebraMap K ℂ) F) (algebraMap K ℂ ∘ z) (algebraMap K ℂ ∘ τ) := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : AlgebraicClosure K →+* ℂ, ψ.comp (algebraMap K _) = algebraMap K ℂ :=
    ⟨_, (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).comp_algebraMap⟩
  have e : aevalInProof (g.val.map ψ) (map (algebraMap K ℂ) F) = map ψ (aevalInProof g.val (map (algebraMap K _) F)) := by
    rw [((o.aevalInProof _ _ _ _).2.2.2.2.2.1 ℂ ψ).1, MvPolynomial.map_map, hψ]
  have a1 := eventually_all.2 fun i => eventually_all.2 fun j => ((sz _ ℂ (algebraMap K ℂ ∘ z) _).2 (vanishingIdealIff (K := K) ψ
    (fun a => (RingHom.congr_fun hψ a).symm ▸ zModIff (algebraMap K ℂ) (top.ge trivial)) (Algebra.IsAlgebraic.isAlgebraic (g.val i j)))).1
  have a2 := (eventually_all_finite (fin _)).2 (Set.forall_mem_range
    (p := fun c => ∀ᶠ b in atTop, AlgImpl b (algebraMap K ℂ ∘ τ) (ψ c)).2 fun α =>
      ((sz _ ℂ (algebraMap K ℂ ∘ τ) _).2 (vanishingIdealIff ψ (fun a => hψ ▸ zModIff ψ a.2) (ga α))).1)
  filter_upwards [a1, a2] with b u v
  exact ⟨g.val.map ψ, g⁻¹.val.map ψ, by rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero ψ) (map_one ψ)], u,
    fun α => by rw [e, coeff_map]; exact v _ ⟨α, rfl⟩⟩

end NormedAddCommGroupNormedSpace_11

theorem fibSwapMap : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → IsHomogeneousCondition_2 → ValuationSubringCondition_7 → ProjectiveVarietiesCondition_42 → SubMonotoneRelRelMapData InrGtCondition_2 := by
  intro o e gi valuationLtIsAlgebraic ⟨hm, cl, fib, traceEqZero⟩ D
  by_cases h : ∀ e, IsHomogeneousSubalgebraCondition D.n D.d D.a D.b e D.G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h
    exact ⟨k, fun _ _ g => (hk (g k le_rfl)).elim⟩
  by_cases c : (0 < D.a ∧ D.b = 0) ∧ CoeffMatrixCondition (existsNeZeroInjective D.y) (D.N - (D.n + 1)) D.e (inrGt_2 D.G)
  swap
  · exact ⟨0, fun _ a _ b => (c ⟨a, b⟩).elim⟩
  obtain ⟨K, _, _, _, z, F, eyImpl, top, iooCarrier, aMemIntermediateField, mod⟩ := NormedAddCommGroupNormedSpace_11.transitionMapImpl o gi valuationLtIsAlgebraic D h c.2
  rw [c.1.2] at aMemIntermediateField
  obtain ⟨c', θ, toSubmoduleInProof_2, tor⟩ := hm D.a c.1.1 D.N D.n D.d (CardZModCondition D.s D.N D.d)
  obtain ⟨𝒞, hC⟩ := cl _ _ _ _ _ _ θ tor
  obtain ⟨p, m, τ, f, g, algebraicIndependentElim, pairIdentity, ga, fr⟩ := fib _ _ _ _ _ _ c' θ 𝒞 toSubmoduleInProof_2 ℚ K F {Set.range z} ((hC K F).2 aMemIntermediateField) (Set.finite_singleton _)
    fun T q O _ l => mod O (Set.mem_singleton_iff.1 q ▸ l)
  obtain ⟨k, l, u, v⟩ := ((eventually_ge_atTop p).and ((traceEqZero _ K p m z τ f top algebraicIndependentElim pairIdentity fun O q => by
    simpa only [Set.mem_singleton_iff, exists_eq_left, Set.range_subset_iff, SetLike.mem_coe] using fr O q).and
      (NormedAddCommGroupNormedSpace_11.atTopAlgebraMap o e.sized top ga))).exists
  refine ⟨k, fun E _ _ _ => ⟨p, l, algebraMap K ℂ ∘ τ, ?_⟩⟩
  rw [eyImpl, iooCarrier]
  exact ⟨((e.transfer _ K ℂ _ E k p z).2 _).2 ⟨τ, rfl, u E⟩, v⟩

end ProjectiveVarieties.E
