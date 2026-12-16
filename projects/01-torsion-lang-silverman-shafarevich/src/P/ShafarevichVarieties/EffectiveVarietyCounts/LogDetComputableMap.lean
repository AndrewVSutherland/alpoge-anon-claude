import P.ShafarevichVarieties.EffectiveVarietyCounts.ValuationEqOne
import P.ShafarevichVarieties.FlatIntegralModels.TlMove
set_option autoImplicit false

namespace ProjectiveVarieties.C
open MvPolynomial hiding funext
open NumberField IsDedekindDomain SmoothHypersurfaces Module ProjectiveVarieties.B
open hDataConditionGt_2 in
theorem logDetComputableMap : ConductorGenConditionEffectiveData → NumberFieldHeightOneSpectrum_13 := by
  classical
  intro o
  have k := o.toCramerGeneratesSolutionsGlobalData.toInrGtFlowData.toSmoothHypersurfacesSatGenFlowData
  obtain ⟨logDet, continuousGtFderiv, fractionRingAlgebraMap⟩ := o.modelCondition_2
  obtain ⟨cf, c₁, g1⟩ := o.searchInProof_11
  have ad := fun f g a b => ((o.searchInProof f g).2 a b).1
  have cp := ad _ _ c₁ (ad _ _ continuousGtFderiv ((o.searchInProof _ _).2 (Computable.const 2) ((o.searchInProof _ _).2 (ad _ _ continuousGtFderiv (Computable.const 1)) Computable.id).2.2.1).2.1)
  obtain ⟨C, mvPolynomialBound, hC⟩ : ∃ C : ℕ → ℕ, Computable C ∧ ∀ σ, cf σ + (logDet σ + 2 * (logDet σ + 1) ^ σ) = C σ := ⟨_, cp, fun _ => rfl⟩
  refine ⟨C, mvPolynomialBound, fun σ N n d K _ _ S I hσ hI => ?_⟩
  obtain ⟨smImpl, cut, gt, red⟩ := hI
  obtain ⟨derivationInProof_6, fractionRingAlgebraMap⟩ := fractionRingAlgebraMap σ
  replace g1 := g1 σ N (le_self_add.trans hσ) K
  replace hC := hC σ
  generalize logDet σ = D at derivationInProof_6 fractionRingAlgebraMap hC
  generalize cf σ = c at g1 hC
  generalize C σ = c' at hC ⊢
  have finrankEqSubmodule := Nat.pow_le_pow_right D.succ_pos (le_self_add.trans hσ)
  obtain ⟨-, D1, -⟩ := SubgroupEqDivIffTheory.idealEqLog S
  obtain ⟨i1Impl, i2Impl⟩ := o.smoothHypersurfaces_5.2 K
  have m₀ : IdealMvPolynomialCutMoveData n d 0 0 I := ⟨cut, smImpl.integral, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one _ _, fun k _ φ x a b =>
    (smImpl.smooth k φ x a b).elim fun w h => ⟨w, 1, h.1, h.2, one_ne_zero, fun _ _ => by simp⟩⟩
  have m₁ := ((o.bGt N n K I).1 d 0 0 m₀).2.2 D ((le_add_self.trans hσ).trans derivationInProof_6)
  obtain ⟨q, F, hF⟩ := evalEqZero_3 I D
  have a := fun j => (hF _).1 (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨T, hT⟩ := subtypeEqIdeal k a (inrBoundIdentity_7 k o.adjoinEqTop_2 m₁ a fun f p => aevalEqSpan ((hF f).2 p)).2.1
  obtain ⟨S₀, h₀⟩ := SubgroupEqDivIffTheory.existsMvPolynomialAeval T
  have ch : ∀ v : HeightOneSpectrum (𝓞 K), ∃ g : GL (Fin N) K, (v ∉ S₀ → g = 1) ∧ (v ∉ S → P (N - (n + 1)) D (v.valuation K).valuationSubring (move g I)) := fun v => by
    by_cases m : v ∈ S₀ ∧ v ∉ S
    · obtain ⟨g, h⟩ := red v m.2
      have : IsDiscreteValuationRing (v.valuation K).valuationSubring := inferInstance
      obtain ⟨q, G, e⟩ := evalEqZero_3 ((move g I).comap (map (v.valuation K).valuationSubring.subtype)) D
      exact ⟨g, fun h => (h m.1).elim, fun _ => ⟨q, G, fun j => (e _).1 (Submodule.subset_span ⟨j, rfl⟩),
        (fractionRingAlgebraMap N n d 0 0 K _ _ hσ ((k.smoothHypersurfaces_4 N n 0 0 K I g).2 d m₀) h q G this e).1⟩⟩
    · exact ⟨1, fun _ => rfl, fun h => by rw [(k.move N K I 1).1]; exact hT _ (h₀ v fun s => m ⟨s, h⟩)⟩
  choose g oneMemPow powBoundInProof using ch
  obtain ⟨γ, t, t0, tendstoGtCoeff, ht⟩ := g1 S₀ g oneMemPow
  obtain ⟨G, hG⟩ := H3Impl.valuationEqOne_4 (D := D) (c := c') ((Nat.mul_le_mul_left 2 finrankEqSubmodule).trans (le_add_self.trans (le_add_self.trans hC.le))) (move γ I)
  have evalEqSuccAbove := ValuationSubring.mem_top (K := K)
  obtain ⟨G₀, rfl, e₀⟩ := hG ⊤
  have m₂ := (k.smoothHypersurfaces_4 N n 0 0 K I γ).2 D m₁
  obtain ⟨e, -, f, pr⟩ := inrBoundIdentity_7 k o.adjoinEqTop_2 m₂ (G := toAffinePoint (⊤ : ValuationSubring K).subtype G₀)
    (fun j => ((e₀ _).1 (Submodule.subset_span ⟨j, rfl⟩)).imp id fun h => h.map _) fun f h => by
      obtain ⟨f, rfl⟩ := map_surjective (⊤ : ValuationSubring K).subtype (fun x => ⟨⟨x, evalEqSuccAbove x⟩, rfl⟩) f
      rw [((k.gen N _ _ G₀).2.2.2 K _).1]
      exact Ideal.mem_map_of_mem _ (aevalEqSpan ((e₀ f).2 ⟨h.1, h.2.of_map (ValuationSubring.subtype_injective _)⟩))
  obtain ⟨R, _, _, x, integrableGt, aevalLeMul, ge⟩ := o.effectiveInProof_2 N n D K _ _ f (pr _)
  refine ⟨D, le_self_add.trans (le_add_self.trans hC.le), γ, t, _, t0, tendstoGtCoeff.trans ((o.searchInProof_2 c c' _ _ 0 _ _ finrank_pos D1).2.2.1 (le_self_add.trans hC.le) le_rfl le_rfl), e, m₂,
    ⟨f, R, _, _, x, integrableGt, aevalLeMul, ge, gt R _ (rangeIdentity_3 k e integrableGt)⟩, fun O u => ?_⟩
  obtain ⟨p1, p3Impl⟩ := SubgroupEqDivIffTheory.cardEqAlgebraMap _ u
  obtain ⟨G₁, b, e₁⟩ := hG O
  refine ⟨G₁, b, P.uNeFinrank k (D := D) (I := move γ I) ?_ fun f h => aevalEqSpan ((e₁ f).2 h)⟩
  obtain rfl | ⟨v, rfl⟩ := i1Impl O
  · exact (hT _ fun x _ => evalEqSuccAbove x).valuationStrictBound k fun _ _ => ⟨evalEqSuccAbove _, evalEqSuccAbove _⟩
  have mm := fun x => (Valuation.mem_valuationSubring_iff (v.valuation K) x).2
  rw [← mul_inv_cancel_left (g v) γ, ← (k.move N K I (g v)).2.2.1]
  refine (powBoundInProof v fun m => i2Impl S v m p3Impl).valuationStrictBound k fun i j => ⟨mm _ (ht v i j).1, ?_⟩
  rw [mul_inv_rev, inv_inv]
  exact SubgroupEqDivIffTheory.addIdentity_21 _ p1 (mm _ (ht v i j).2)
end ProjectiveVarieties.C
