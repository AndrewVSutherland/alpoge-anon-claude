import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsPrimitiveRootCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FinFunctionFinEquivPiFinset
import P.EffectiveAbelianVarieties.ThetaCharacteristics.Submodule
import P.EffectiveAbelianVarieties.ThetaCharacteristics.CastRingHomToAddMonoidHom
import P.EffectiveAbelianVarieties.ThetaCharacteristics.DerivEqZero

set_option linter.unusedSectionVars false
open Module Matrix ThetaCharacteristics.K ChartsAndUniformization AlgebraicNumberSetting
noncomputable section
namespace ThetaConstants.K.frameInProof

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem intermediateFieldGt_11 (s : subringMvPolynomial Ω) (c : ℂ) : ratFuncSubmodule (fun t : ℚ => ex t) fun a => c * intermediateFieldInProof Ω (existsEncArr a) := by
  have t := intermediateFieldGt_2 s (r := 2) two_ne_zero
  have k : ∀ a : Fin 4 → ZmultiplesCarrier (Fin g),
      2 ^ Fintype.card (Fin g) * ∏ i, c * intermediateFieldInProof Ω (existsEncArr (a i - (2 : ℚ)⁻¹ • ∑ j, a j)) =
      ∑ b : toLexInProof (Fin g) 2, ex (subIsSymm (natDegreeEqEval b) (∑ j, a j) : ℚ) * ∏ i, c * intermediateFieldInProof Ω (existsEncArr (a i + natDegreeEqEval b)) := fun a => by
    have e : 2 • (2 : ℚ)⁻¹ • ∑ j, a j = ∑ j, a j := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
    have := ComplexTori.T.cardEqIntermediateField s (r := 2) (m := 4) two_ne_zero (fun _ => 1)
      (by simp) (fun _ => by simp) a ((2 : ℚ)⁻¹ • ∑ j, a j)
      (by simp only [ComplexTori.T.submoduleEqA_2, e])
    simp only [ComplexTori.T.submoduleEqA_2, e, Nat.cast_ofNat] at this
    simp only [Finset.prod_mul_distrib, Finset.prod_const, mul_left_comm _ (c ^ _),
      ← Finset.mul_sum, this]
  refine ⟨⟨t.add, t.one, fun a => congrArg _ (t.even a), fun a l h => ?_, 0, fun a => ?_⟩, k⟩
  · exact (congrArg _ (t.mapsToIdentity a l h)).trans (mul_left_comm _ _ _)
  · simpa only [Pi.zero_apply, zero_add, Nat.cast_ofNat] using k a

theorem elimConditionGtIntermediateField (s : subringMvPolynomial Ω) {c : ℂ} (h : c ≠ 0) : ElimCondition 2 fun a => c * intermediateFieldInProof Ω (existsEncArr a) := fun a => by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (s.valueNeZero_10 even_two two_ne_zero ((2 : ℝ)⁻¹ • existsEncArr a))
  refine ⟨natDegreeEqEval b, iffAddSubgroupMemZmultiplesIff.2 ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩, mul_ne_zero h ?_⟩
  · ext i <;> simp [natDegreeEqEval, normedFieldInProof] <;> ring
  · rw [ThetaCharacteristics.K.inlIdentity, algebraicIndependentEqZero, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero] at hb
    rw [addIdentity_259, normedFieldEq]
    exact right_ne_zero_of_mul hb

theorem continuousGtIntermediateField {U : Set ℂ} (hU : IsOpen U) {W : ℂ → Matrix (Fin g) (Fin g) ℂ}
    (hW : ∀ i j, Differentiable ℂ fun u => W u i j) (h : ∀ u ∈ U, subringMvPolynomial (W u)) {τ : ℂ} (hτ : τ ∈ U) :
    ∃ D : V (Fin g) → ℂ, Continuous D ∧ ∀ a, HasDerivAt (fun u => intermediateFieldInProof (W u) a) (D a) τ := by
  let Φ : ℂ × (Fin g → ℂ) × (Fin g → ℂ) → ℂ := fun z =>
    ex (z.2.1 ⬝ᵥ (W z.1 *ᵥ z.2.1 + z.2.2)) * aevalIdentity_4 (W z.1) (W z.1 *ᵥ z.2.1 + z.2.2)
  have o : IsOpen (U ×ˢ (Set.univ : Set ((Fin g → ℂ) × (Fin g → ℂ)))) := hU.prod isOpen_univ
  have w (i j) : DifferentiableOn ℂ (fun z : ℂ × (Fin g → ℂ) × (Fin g → ℂ) => W z.1 i j)
      (U ×ˢ Set.univ) := ((hW i j).comp differentiable_fst).differentiableOn
  have z1Impl : DifferentiableOn ℂ (fun z : ℂ × (Fin g → ℂ) × (Fin g → ℂ) => W z.1 *ᵥ z.2.1 + z.2.2)
      (U ×ˢ Set.univ) := differentiableOn_pi.2 fun i => by
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact (DifferentiableOn.fun_sum fun j _ => (w i j).fun_mul (by fun_prop)).fun_add (by fun_prop)
  have analyticAtGtPolynomial : AnalyticOnNhd ℂ Φ (U ×ˢ Set.univ) :=
    (analyticOnNhdInProof o (differentiableInProof.comp_differentiableOn
      (DifferentiableOn.fun_sum fun j _ => DifferentiableOn.fun_mul (by fun_prop)
        (differentiableOn_pi.1 z1Impl j)))).mul (analyticOnNhdGtAevalIdentity o w z1Impl fun z hz => h _ hz.1)
  exact ⟨fun a => fderiv ℂ Φ (τ, ofRealIdentity a.1, ofRealIdentity a.2) (1, 0), (CompOfRealCompContinuousTheory.continuousOnGtFderiv_3 analyticAtGtPolynomial).comp_continuous
    (f := fun a : V (Fin g) => (τ, ofRealIdentity a.1, ofRealIdentity a.2)) (by fun_prop) fun _ => ⟨hτ, trivial⟩,
    fun a => CompOfRealCompContinuousTheory.hasDerivAtGtFderiv_4 analyticAtGtPolynomial hτ (ofRealIdentity a.1, ofRealIdentity a.2)⟩

theorem injectiveFderiv_2 (d : 4 ∣ r) (z : r ≠ 0) {u : matrixInProof_9 g} (s : subringMvPolynomial (smImpl u)) :
    Function.Injective (fderiv ℂ (distBound_5 r) u) := by
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  let W : ℂ → Matrix (Fin g) (Fin g) ℂ := fun x => smImpl (u + x • t)
  have submoduleInProof_24 : W 0 = smImpl u := by simp [W]
  have weierstrassCurve_3 (i j) (x : ℂ) : HasDerivAt (fun x => W x i j) (t.2 s(i, j)) x := by
    simpa [W, smImpl] using ((hasDerivAt_id x).mul_const (t.2 s(i, j))).const_add (u.2 s(i, j))
  have hW (i j) : Differentiable ℂ fun x => W x i j := fun x => (weierstrassCurve_3 i j x).differentiableAt
  have o : IsOpen {x : ℂ | subringMvPolynomial (W x)} :=
    isOpenMatrix_3.1.preimage (f := fun x : ℂ => u + x • t) (by fun_prop)
  have m : (0 : ℂ) ∈ {x : ℂ | subringMvPolynomial (W x)} := show subringMvPolynomial (W 0) from submoduleInProof_24 ▸ s
  obtain ⟨D, c, hD⟩ := continuousGtIntermediateField o hW (fun _ => id) m
  have groupInProof_4 (a) : HasDerivAt (fun x : ℂ => Complex.exp (u.1 + x * t.1) * intermediateFieldInProof (W x) a)
      (Complex.exp u.1 * (t.1 * intermediateFieldInProof (smImpl u) a + D a)) 0 := by
    refine ((((hasDerivAt_id (0 : ℂ)).mul_const t.1).const_add u.1).cexp.fun_mul (hD a)).congr_deriv ?_
    simp only [id, zero_mul, add_zero, submoduleInProof_24]
    ring
  have l : HasDerivAt (fun x : ℂ => distBound_5 r (u + x • t)) 0 0 :=
    ht ▸ (analyticOnNhdDistBound u s).differentiableAt.hasFDerivAt.hasLineDerivAt t
  have k := derivEqZero_2 (θ := fun x a => Complex.exp (u.1 + x * t.1) * intermediateFieldInProof (W x) (existsEncArr a))
    (Filter.mem_of_superset (o.mem_nhds m) fun x hx => intermediateFieldGt_11 hx _)
    (elimConditionGtIntermediateField m (Complex.exp_ne_zero _)) (fun a => (groupInProof_4 _).differentiableAt) fun a ha => by
      obtain ⟨q, rfl⟩ := d
      obtain ⟨b, y, rfl⟩ := addIdentity_214 z (b := a) (by rw [mul_comm, mul_smul]; exact nsmul_mem ha _)
      have := (hasDerivAt_pi.1 l b).const_mul (ex ((y.1 ⬝ᵥ y.2 : ℤ) - sym (weierstrassPIdentity y) (existsEncArr (natDegreeEqEval b))))
      rw [Pi.zero_apply, mul_zero] at this
      refine (this.congr_of_eventuallyEq (Filter.mem_of_superset (o.mem_nhds m) fun x hx => ?_)).deriv
      simp only [Set.mem_ofPred_eq]
      rw [addIdentity_259, normedFieldIdentity, addEqSym_3 hx, mul_left_comm]
      rfl
  have e : (fun a => t.1 * intermediateFieldInProof (smImpl u) a + D a) = fun _ => 0 :=
    Continuous.ext_on (denseMembership_2 le_rfl) ((s.differentiableAtGtTop.continuousInProof.const_mul _).add c) continuous_const (by
      rintro _ ⟨a, ha, rfl⟩
      exact (mul_eq_zero.1 ((groupInProof_4 _).deriv.symm.trans (k a ha))).resolve_left (Complex.exp_ne_zero _))
  have t2 : t.2 = 0 := funext fun i => Sym2.inductionOn i fun i j => (weierstrassCurve_3 i j 0).deriv.symm.trans
    (derivEqZero_3 (c := -t.1) o (fun i j => (hW i j).differentiableOn) (fun _ => id) m
      (fun a _ => by rw [(hD a).deriv, submoduleInProof_24]; linear_combination congrFun e a) i j)
  obtain ⟨a, ha⟩ := Function.ne_iff.1 s.intermediateFieldNeZero_2
  have TwoNegCondition : W = fun _ => smImpl u := by
    funext x
    ext i j
    simp [W, smImpl, t2]
  have D0Impl : D a = 0 := by
    have := hD a
    rw [TwoNegCondition] at this
    exact this.unique (hasDerivAt_const _ _)
  have := congrFun e a
  rw [D0Impl, add_zero] at this
  exact Prod.ext ((mul_eq_zero.1 this).resolve_right ha) t2

end ThetaConstants.K.frameInProof

end
