import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.EffectiveSzpiroAndCount.Szpiro
import P.ShafarevichVarieties.EffectiveSzpiroAndCount.HomComputable
import P.ShafarevichVarieties.EffectiveSzpiroAndCount.GeneralLinearGroupScalar

set_option autoImplicit false
namespace ProjectiveVarieties.E
open MvPolynomial NumberField SmoothHypersurfaces SmoothHypersurfaces.EffectiveFormImpl

theorem dimIdeal.dim {N n d a b : ℕ} {K : Type} [Field K] {I : Ideal (MvPolynomial (Fin N) K)} (h : IdealMvPolynomialCutMoveData n d a b I) : n + 1 ≤ N := by
  obtain ⟨P, pp, hP, lin⟩ := h.integral K (RingHom.id K)
  obtain ⟨e, γ, -, c⟩ := h.canonical
  let ψ : MvPolynomial (Fin N) K →+* P.ResidueField := algebraMap _ _
  have ker : ∀ f, ψ f = 0 ↔ f ∈ P := fun f => Ideal.algebraMap_residueField_eq_zero
  obtain ⟨w, -, li, -⟩ := c P.ResidueField (ψ.comp C) (fun i => ψ (X i))
    (fun z => pp.ne_top ((Ideal.eq_top_iff_one _).2 ((hP 1).2 fun l => (X_ne_zero l (lin _ ((ker _).1 (congrFun z l)) (isHomogeneous_X K l))).elim))) fun f m => by
      have := Ideal.mem_map_of_mem (map (RingHom.id K)) m
      rw [map_id] at this
      rw [← map_mvPolynomial_eq_eval₂]
      exact (ker f).2 ((hP f).2 fun l => ⟨0, by rwa [pow_zero, one_mul]⟩)
  simpa using li.fintype_card_le_finrank

theorem monotoneInProof_50 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → HeightOneSpectrumGoodReduction → ∀ ok, (∀ b r, Monotone (ok b r)) → FinrankDiscrCondition ok → NumberFieldHeightOneSpectrum_21 ok := by
  intro o elimIdentity_3 ⟨cg, neBotIffMemIff, h₁⟩ ok finsuppAntidiagIffDegree ⟨cm, km, h₂⟩
  have B := o.toInrGtFlowData
  have existsCastSubmatrix := o.globalInProof
  have ad := fun {f g : ℕ → ℕ} (h : Computable f) (h' : Computable g) => ((elimIdentity_3.searchInProof f g).2 h h').1
  obtain ⟨τ, mulZeroInProof_2, hτ⟩ : ∃ τ : ℕ → ℕ, Computable τ ∧ ∀ σ, τ σ = (σ + 1) ^ σ + (σ + σ) :=
    ⟨_, ad ((elimIdentity_3.searchInProof _ _).2 Computable.succ Computable.id).2.2.1 (ad Computable.id Computable.id), fun _ => rfl⟩
  refine ⟨fun σ => cm (τ σ) + cm (τ σ) + (cg (τ σ) + cg (τ σ)) + 4, ad (ad (ad (km.comp mulZeroInProof_2) (km.comp mulZeroInProof_2)) (ad (neBotIffMemIff.comp mulZeroInProof_2) (neBotIffMemIff.comp mulZeroInProof_2))) (.const 4),
    fun σ N n d a b K _ _ S I hσ a0 k h ln grImpl => ?_⟩
  obtain ⟨P0, D1, logLeNatAbs⟩ := SubgroupEqDivIffTheory.idealEqLog S
  have hLNonneg := add_nonneg (add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.2 P0))) (Real.log_nonneg D1)
  rw [SmoothHypersurfaces.EffectiveCase.cond, ← logLeNatAbs]
  rcases o.stabInProof_4 N n d a b K I a0 h ln with z | ⟨s, hs, F, g0Impl, rfl⟩
  · refine ⟨1, {g | g ∈ I ∧ g.IsHomogeneous d}, by rw [(B.move N K I 1).1]; exact h.cut, fun f hf => ⟨hf.2, fun α => ?_⟩⟩
    obtain rfl : f = 0 := z.le hf.1
    exact Height.logHeight₁_zero.trans_le (mul_nonneg (by positivity) hLNonneg)
  have s1 : _ ≤ (σ + 1) ^ σ := (submonoidInProof_8.finrankLeNcard N d).trans ((Nat.pow_le_pow_left (show d + 1 ≤ σ + 1 by omega) N).trans (Nat.pow_le_pow_right σ.succ_pos (show N ≤ σ by omega)))
  have s2 := dimIdeal.dim h
  have s3Impl := hτ σ
  have le : s + N + n + d + a + b ≤ τ σ := by omega
  obtain ⟨u, g, t, t0, ht, fl⟩ := h₁ _ s N n d a b K F le a0 g0Impl S h grImpl
  obtain ⟨g1, e1⟩ := ((existsCastSubmatrix s N n d a b K F).1 g0Impl).1 g
  obtain ⟨g2, e2⟩ := ((existsCastSubmatrix s N n d a b K _).1 g1).2.1 u
  obtain ⟨g', hg⟩ := h₂ _ s N n d a b K _ le a0 g2 (finsuppAntidiagIffDegree _ _ (show σ ≤ τ σ by omega) k) _ (mul_pos t0 P0) fl
  obtain ⟨continuousLinearMapInProof, e3Impl⟩ := ((existsCastSubmatrix s N n d a b K _).1 g2).1 g'
  rw [e2, e1, (B.move N K _ g).2.2.1] at e3Impl
  obtain ⟨e, -, he⟩ := (B.valueEqZero_11 s N d).1
  refine ⟨g * g', Set.range (valueEqZero_11 d (aevalInProof g'.val (C (u : K) * aevalInProof g.val F))), fun f => by rw [← e3Impl]; exact Iff.rfl, ?_⟩
  rintro _ ⟨β, rfl⟩
  refine ⟨continuousLinearMapInProof.nice.1.1 β, fun α => ?_⟩
  have r1 : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  obtain ⟨H, H1, nb, H2⟩ := szpiro_3.ackBound elimIdentity_3.searchInProof_2 (cm (τ σ)) r1 D1 t0 one_pos P0 ht (Nat.cast_one.trans_le (D1.trans (elimIdentity_3.searchInProof_2 _ 0 _ 0 0 _ 0 r1 D1).1))
  rw [mul_one] at nb
  have := ((o.smoothHypersurfaces_3 K _).2.1 _ H1 ⟨(hg (e β α)).1, fun ι => ((hg (e β α)).2 ι).trans nb⟩).trans H2
  rwa [← he] at this
end ProjectiveVarieties.E
