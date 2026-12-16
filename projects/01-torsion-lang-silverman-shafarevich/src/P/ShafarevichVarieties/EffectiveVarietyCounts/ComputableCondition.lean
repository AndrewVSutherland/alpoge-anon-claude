import P.ShafarevichVarieties.EffectiveVarietyCounts.ComputableConditionCountPData
set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField Module SmoothHypersurfaces SmoothHypersurfaces.EffectiveFormImpl ProjectiveVarieties.E ProjectiveVarieties.B ProjectiveVarieties.C ProjectiveVarieties.K.GeneralPositionImpl

namespace ProjectiveVarieties.L

theorem computableCondition_36 : ConductorGenConditionEffectiveData → GenGeneralTypeCondition → GenIsPrimeCondition → PrimrecNumberFieldCondition → NumberFieldHeightCondition_8 → ValuationSubringCondition_6 → ComputableCondition_4 HFCondition → NumberFieldInrBoundCondition := by
  rintro o ⟨cm, pm, hm⟩ ir ⟨E, pE, ch, primrecGtUnpair_2, hh⟩ ⟨cbImpl, pb, hb⟩ ⟨r1, ce, valuationLtOne_3, r2⟩ arrGt
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((o.searchInProof _ _).2 a b).1
  obtain ⟨cf, pf, hf⟩ := arrGt (fun _ k => E k) (pE.to_comp.comp Computable.snd).to₂
  obtain ⟨e₀, p0, e0⟩ : ∃ e₀ : ℕ → ℕ, Computable e₀ ∧ ∀ σ, e₀ σ = ce (σ + σ + 1) :=
    ⟨_, valuationLtOne_3.comp (ad (ad .id .id) (.const 1)), fun _ => rfl⟩
  obtain ⟨s₁, p1, e1⟩ : ∃ s₁ : ℕ → ℕ, Computable s₁ ∧ ∀ σ, s₁ σ = σ + σ + cm σ + e₀ σ + e₀ σ :=
    ⟨_, ad (ad (ad (ad .id .id) pm) p0) p0, fun _ => rfl⟩
  obtain ⟨s₂, p2, e2⟩ : ∃ s₂ : ℕ → ℕ, Computable s₂ ∧ ∀ σ, s₂ σ = s₁ σ + cf (s₁ σ) + cf (s₁ σ) :=
    ⟨_, ad (ad p1 (pf.comp p1)) (pf.comp p1), fun _ => rfl⟩
  refine ⟨fun σ => cbImpl (s₂ σ) + ch (s₂ σ), ad (pb.comp p2) (primrecGtUnpair_2.comp p2), ?_⟩
  intro σ N n d s M K _ _ G hσ M0 finsuppAntidiagIffDegree gt go
  have nN := ((o.bGt N n K _).2 ((o.bGt N n K _).1 d 0 0 finsuppAntidiagIffDegree).1).2.2 inferInstance
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨e, le, y, rc, derivationGtGt⟩ := r2 (σ + σ + 1) N _ d (s + 1) M K G (by omega) M0 gt.1.1 go
  have submoduleArgProdGt := (r1 N _ e K ℂ _ φ G).1 _ rc
  rw [existsNeZeroInjective, Set.image_insert_eq, map_zero, ← Set.range_comp] at submoduleArgProdGt
  have fa := ((o.gen N K _ G).2.2.2 ℂ φ).2.2.2 n d 0 0 gt.1
  have modelInProof_6 := ((o.sat N K _).2.2.2.2.2.2 ℂ φ).2.2.2.2 n d 0 0 finsuppAntidiagIffDegree
  rw [IsAlgebraicAffineHeightCondition.inrBoundIdentity_9 o] at modelInProof_6
  have pr : (inrBound (gen (toAffinePoint φ G))).IsPrime := by
    obtain ⟨P, a, b, -⟩ := finsuppAntidiagIffDegree.integral ℂ φ
    rwa [← IsAlgebraicAffineHeightCondition.inrBoundIdentity_9 o, ← show P = inrBound _ from Ideal.ext b]
  have ga : IsHomogeneousEvalCondition_6 n d (cm σ) e (toAffinePoint φ G) := by
    obtain ⟨pairIdentity, R, _, _, x, g1, g2, continuousLinearMapInProof, subgroupInProof_2⟩ := gt
    obtain ⟨⟨R', _, _, j, valuationEqMatrix⟩, up⟩ := (o.effectiveInProof N d K R _ G x pairIdentity.1 g1).2.2.2 ℂ φ
    obtain ⟨a, -, b⟩ := up R' j continuousLinearMapInProof valuationEqMatrix
    obtain ⟨z, hz⟩ := IsAlgebraicAffineHeightCondition.trdegEqCardinal (valuationEqMatrix.2.2.trans g2)
    have := charZero_of_injective_algebraMap (algebraMap ℂ R').injective
    obtain ⟨D, hD⟩ := (o.smoothHypersurfaces ℂ R').2.1 n z hz.1
    refine (hm σ).2 N n d ℂ R' _ _ _ z D fa a ⟨(o.effectiveInProof N d ℂ R' _ _ _ fa.1 a).2.1, hz, hD⟩ (by omega) modelInProof_6 (b.2 subgroupInProof_2) e fun l => ?_
    obtain ⟨q, -, u⟩ := submoduleArgProdGt.2 l
    exact Ideal.mem_span_range_iff_exists_fun.2 ⟨q, u.symm⟩
  have a0 := e0 σ
  have a1 := e1 σ
  have a2 := e2 σ
  obtain ⟨k, prodEqZero, h⟩ := hf (s₁ σ) ⟨s, N, n, d, cm σ, 0, e, ce (σ + σ + 1), toAffinePoint φ G, φ ∘ y, 1⟩ ⟨show s + N + n + d + cm σ + 0 + e + ce (σ + σ + 1) ≤ s₁ σ by omega,
    fun j => (fa.1 j).totalDegree_le.trans (show d ≤ s₁ σ by omega)⟩
  obtain ⟨p, lp, τ, c1, c2⟩ := h ⟨(hm σ).1, nN⟩ fa.1 (fun e _ => (o.shafarevichVarietiesIffRoot N d ℂ _ _ fa.1 _).1 fa.2.1 e)
    ((ir N d ℂ _ _ fa.1 _ fa.2.1).1 pr k) ga submoduleArgProdGt
  obtain ⟨τ, rfl, c3Impl⟩ := ((o.transfer _ K ℂ φ _ k p y).2 τ).1 c1
  have l1 : (1 : ℝ) ≤ 1 + Real.log M + Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    linarith [Real.log_natCast_nonneg M, Real.log_intCast_nonneg (discr K)]
  have r1 : 1 ≤ 2 * finrank ℚ K := Nat.mul_pos two_pos finrank_pos
  exact IsAlgebraicAffineHeightCondition.up (Nat.pow_le_pow_right r1 (Nat.le_add_right _ _)) (le_of_eq (by rw [pow_add, mul_assoc]))
    (hb (s₂ σ) N n d k _ p K _ φ G y τ _ (by omega) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast r1)) l1)
      gt c2 (hh (s₂ σ) k p M _ K y τ (by omega) lp M0 c3Impl derivationGtGt))

end ProjectiveVarieties.L
