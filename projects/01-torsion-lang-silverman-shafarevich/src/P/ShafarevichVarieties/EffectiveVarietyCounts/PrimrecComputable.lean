import P.ShafarevichVarieties.EffectiveVarietyCounts.GaugeEffectiveData
set_option autoImplicit false

namespace ProjectiveVarieties.C
open MvPolynomial NumberField SmoothHypersurfaces ProjectiveVarieties.E ProjectiveVarieties.B

theorem IsAlgebraicAffineHeightCondition.trdegEqCardinal {k R : Type} [Field k] [Field R] [Algebra k R] {n : ℕ} (h : Algebra.trdeg k R = n) :
    ∃ y : Fin n → R, IsTranscendenceBasis k y := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k R
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 (hs.cardinalMk_eq_trdeg.trans h)
  exact ⟨_, hs.comp_equiv e.symm⟩

theorem IsAlgebraicAffineHeightCondition.up {N n c c' : ℕ} {B B' : ℝ} {K : Type} [Field K] [NumberField K] {I : Ideal (AddSubmonoidSubmoduleCarrier N K)} (l : c ≤ c') (l' : B ≤ B') :
    NumberFieldFinrankCondition_147 n c B I → NumberFieldFinrankCondition_147 n c' B' I := fun ⟨L, R, i1Impl, i2Impl, i3Impl, i4Impl, powBoundInProof_12, x, t, χ, a, b, d, e, f, g, h⟩ =>
  ⟨L, R, i1Impl, i2Impl, i3Impl, i4Impl, powBoundInProof_12, x, t, χ, a.trans l, b, d, e, f, g.trans l, fun α => (h α).trans l'⟩

theorem IsAlgebraicAffineHeightCondition.inrBoundIdentity_9 (o : ConductorGenConditionEffectiveData) {N : ℕ} {K L J : Type} [Field K] [Field L] [Fintype J] (φ : K →+* L) (G : J → AddSubmonoidSubmoduleCarrier N K) :
    inrBound ((inrBound (gen G)).map (map φ)) = inrBound (gen (toAffinePoint φ G)) := by
  let _ := φ.toAlgebra
  rw [((o.gen N K J G).2.2.2 L φ).1]
  exact (congrArg inrBound (o.field N K L (gen G)).2.1.symm).trans (o.sat N L _).2.1

theorem computableCondition_23 : ConductorGenConditionEffectiveData → GenGeneralTypeCondition → GenIsPrimeCondition → ProjectiveVarietiesCondition_21 → ComputableNumberFieldCondition_14 → NumberFieldFinrankCondition_84 → ValuationSubringCondition_6 → ComputableCondition_4 IsHomogeneousCondition_4 → NumberFieldFinrankCondition_85 := by
  rintro o ⟨cm, pm, hm⟩ ir addBound_2 ⟨E, pE, ch, primrecGtUnpair_2, hh⟩ ⟨cbImpl, pb, hb⟩ ⟨r1, ce, valuationLtOne_3, r2⟩ arrGt
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((o.searchInProof _ _).2 a b).1
  obtain ⟨cf, pf, hf⟩ := arrGt (fun σ k => E (σ + k + k))
    (pE.comp (Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd) Primrec.snd).to_comp)
  obtain ⟨g, subringInProof_22, lamBinEntropy, logLeNatAbs⟩ := o.effectiveInProof_5 ch primrecGtUnpair_2
  obtain ⟨e₀, p0, e0⟩ : ∃ e₀ : ℕ → ℕ, Computable e₀ ∧ ∀ σ, e₀ σ = ce (σ + σ + 1) :=
    ⟨_, valuationLtOne_3.comp (ad (ad .id .id) (.const 1)), fun _ => rfl⟩
  obtain ⟨s₁, p1, e1⟩ : ∃ s₁ : ℕ → ℕ, Computable s₁ ∧ ∀ σ, s₁ σ = σ + σ + cm σ + e₀ σ + e₀ σ :=
    ⟨_, ad (ad (ad (ad .id .id) pm) p0) p0, fun _ => rfl⟩
  obtain ⟨s₂, p2, e2⟩ : ∃ s₂ : ℕ → ℕ, Computable s₂ ∧ ∀ σ, s₂ σ = s₁ σ + cf (s₁ σ) + cf (s₁ σ) :=
    ⟨_, ad (ad p1 (pf.comp p1)) (pf.comp p1), fun _ => rfl⟩
  refine ⟨fun σ => cbImpl (s₂ σ) * (g (s₂ σ) + 1), ((o.searchInProof _ _).2 (pb.comp p2) (ad (subringInProof_22.comp p2) (.const 1))).2.1, ?_⟩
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
  obtain ⟨τ, rfl, c3Impl⟩ := (addBound_2 _ K ℂ φ _ k p y τ).1 c1
  have l1 : (1 : ℝ) ≤ 1 + Real.log M + Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    linarith [Real.log_natCast_nonneg M, Real.log_intCast_nonneg (discr K)]
  have hτ := hh (s₁ σ + k + k) k _ p M K y τ (by omega) M0 c3Impl derivationGtGt
  beta_reduce
  generalize 1 + Real.log M + Real.log |(discr K : ℝ)| = B at l1 hτ ⊢
  refine IsAlgebraicAffineHeightCondition.up (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (le_of_eq (by rw [Nat.cast_mul, mul_assoc]))
    (hb (s₂ σ) N n d k _ p K _ φ G y τ ((g (s₂ σ) + 1 : ℕ) * B) (by omega)
      (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (Nat.succ_pos _)) l1) gt c2 fun a => (hτ a).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (((logLeNatAbs (s₁ σ + k + k)).trans (lamBinEntropy (show s₁ σ + k + k ≤ s₂ σ by omega))).trans (Nat.le_succ _))) (zero_le_one.trans l1)))

end ProjectiveVarieties.C
