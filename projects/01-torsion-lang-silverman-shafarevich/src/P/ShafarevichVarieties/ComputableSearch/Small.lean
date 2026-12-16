import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.ComputableSearch.Size
set_option autoImplicit false

namespace ProjectiveVarieties.E
open MvPolynomial SmoothHypersurfaces SmoothHypersurfaces.EffectiveFormImpl

theorem CanonicalFgSpanIffFgSpanFinsetTheory.small {s N d : ℕ} {K : Type} [Field K] {F : LieSubmoduleSubmoduleCondition_2 s N K} (m : SupportElimInrCondition d F) {α : elimInr s N →₀ ℕ} (n : F.coeff α ≠ 0)
    (q : elimInr s N) : α q ≤ d :=
  (Finset.single_le_sum (f := fun i => α (q.1, i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q.2)).trans_eq
    ((Finset.mem_filter.1 (m (mem_support_iff.2 n))).2 q.1)

attribute [local irreducible] elimInr_3 aevalInProof elimInrMonomial

theorem computableCondition_48 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → ComputableCondition_4 DetInrGtCondition → CoeffAevalCondition := by
  intro o e f
  obtain ⟨c1, h1, H1⟩ := f (fun _ _ => 0) (Computable.const 0)
  obtain ⟨c2, h2, H2⟩ := e.searchInProof_9
  have i0 : Computable fun σ : ℕ => σ := Computable.id
  have i1Impl : Computable fun σ : ℕ => σ + 1 := Computable.succ
  have i2Impl : Computable fun σ : ℕ => (σ + 1) ^ ((σ + 1) * σ) := ((e.searchInProof _ _).2 i1Impl ((e.searchInProof _ _).2 i1Impl i0).2.1).2.2.1
  have i3Impl : Computable fun σ : ℕ => σ + 2 * (σ + 1) ^ ((σ + 1) * σ) :=
    ((e.searchInProof _ _).2 i0 ((e.searchInProof _ _).2 (Computable.const 2) i2Impl).2.1).1
  obtain ⟨u, isUnitComap, hu⟩ : ∃ u : ℕ → ℕ, Computable u ∧ ∀ σ, σ + 2 * (σ + 1) ^ ((σ + 1) * σ) ≤ u σ := ⟨_, i3Impl, fun _ => le_rfl⟩
  have i4Impl : Computable fun σ : ℕ => c1 (u σ) + u σ := ((e.searchInProof _ _).2 (h1.comp isUnitComap) isUnitComap).1
  refine ⟨fun σ => c2 (c1 (u σ) + u σ), h2.comp i4Impl, ?_⟩
  intro σ s N n d a b K _ _ F l _ aMemIntermediateField g H H0 sz i j
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  have hAlgebraMapIdentity_38 := ((o.globalInProof s N n d a b K F).2 ℂ φ).2 aMemIntermediateField
  obtain ⟨G, hDLeG, hG⟩ := o.globalInProof_4 s N n d a b ℂ _ hAlgebraMapIdentity_38
  obtain ⟨T, y, locInProof_64, y1Impl, y2⟩ := CanonicalFgSpanIffFgSpanFinsetTheory.sumLePow_3 d (fun b α => _root_.cond b (F.coeff α) ((aevalInProof g.val F).coeff α)) (by
    rintro (_ | _) α m
    · exact CanonicalFgSpanIffFgSpanFinsetTheory.small (((o.aevalInProof s N K F).2.2.2.1 d aMemIntermediateField.valueEqZero_17).1 g.val) m
    · exact CanonicalFgSpanIffFgSpanFinsetTheory.small aMemIntermediateField.valueEqZero_17 m)
  have hSizeIdentity_10 := locInProof_64.trans (CanonicalFgSpanIffFgSpanFinsetTheory.size (σ := σ) (by omega) (by omega) (by omega))
  have hσ := hu σ
  have en : ∀ t : K, (t = 0 ∨ ∃ i, y i = t) → φ t ∈ existsNeZeroInjective (φ ∘ y) := fun t h =>
    h.imp (fun z => (congrArg φ z).trans (map_zero φ)) fun ⟨i, z⟩ => ⟨i, congrArg φ z⟩
  obtain ⟨k, prodEqZero, primrecGtEncode⟩ := H1 (u σ) ⟨s, N, n, d, a, b, 0, T, G, φ ∘ y, g.val.map φ⟩
    ⟨show s + N + n + d + a + b + 0 + T ≤ u σ by omega,
      fun j => ((hG _).1 (Submodule.subset_span ⟨j, rfl⟩)).2.totalDegree_le.trans (by omega)⟩
  have p1 : (g.val.map φ).det ≠ 0 := fun z => g.det_ne_zero ((map_eq_zero φ).1 ((φ.map_det g.val).trans z))
  have p2 : ∀ Y, instMulActionInProof Y (inrGt_2 G) = 0 → Y = 0 := fun Y z => by
    obtain ⟨I, t⟩ := hAlgebraMapIdentity_38.trans
    rw [← hDLeG] at z
    have w := Matrix.eq_zero_of_mulVec_eq_zero t (v := fun r => Y r.1 r.2) (_root_.funext fun q =>
      ((o.aevalInProof s N ℂ (map φ F)).2.2.2.2.2.2.1 Y I q).symm.trans (by rw [z]; rfl))
    exact Matrix.ext fun p q => congrFun w (p, q)
  have p3Impl : ∀ α, (inrGt_2 G).coeff α ∈ existsNeZeroInjective (φ ∘ y) := fun α => by
    rw [← hDLeG, coeff_map]
    exact en _ (y1Impl true α)
  have primrecGtPair : ∀ α, (aevalInProof (g.val.map φ) (inrGt_2 G)).coeff α ∈ existsNeZeroInjective (φ ∘ y) := fun α => by
    rw [← hDLeG, ← ((o.aevalInProof s N K F).2.2.2.2.2.1 ℂ φ).1, coeff_map]
    exact en _ (y1Impl false α)
  refine H2 _ k (by omega) T (by omega) K y _ H H0 (fun t => ?_)
    (((e.transfer _ K ℂ φ 0 k 0 y).1 (g.val i j)).1 (primrecGtEncode p1 p2 p3Impl primrecGtPair i j))
  obtain ⟨_ | _, α, z⟩ := y2 t
  · exact z ▸ (sz α).2
  · exact z ▸ (sz α).1

end ProjectiveVarieties.E
