import P.SiegelThetaBounds.ThetaCharacteristics.HomExtOfCompEq

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas.hcoordEach
open SiegelModularVarieties.IntegralClosureBounds MvPolynomial Filter Topology
open SiegelModularVarieties.GaloisOrbitLemmas.PbImpl

variable {σ L : Type} [Field L] [CharZero L] {T : σ → L}

theorem mvPolynomialInProof_379 (h : AlgebraicIndependent ℚ T) : IntegralClosureBounds.ArithmeticSubmoduleMatrixCondition (submoduleMatrix_5 T) (mvPolynomialInProof_87 T) :=
  subfieldClosure_3 h (mvPolynomialMemA _ (intermediateFieldSubsetAdjoinMem T) fun q => SubfieldClass.ratCast_mem _ q)
    fun i => Subfield.subset_closure ⟨X i, mvPolynomialIdentity_55 i⟩
theorem valuationEqOne_61 {F : Type} [Field F] [CharZero F] (φ : subringInProof_12 T →+* F) (q : ℚ) : val φ (q : L) = q := by
  have := mvPolynomialIdentity_244 φ (C q)
  rwa [mvPolynomialEqQ_2, mvPolynomialEqQ_2] at this
def mapDomainEqDegree {F : Type} [Field F] (φ : subringInProof_12 T →+* F) (g : L ≃ₐ[submoduleMatrix_5 T] L) : subringInProof_12 T →+* F :=
  φ.comp ((g : L →+* L).restrict (subringInProof_12 T) (subringInProof_12 T) fun _ hx => valuationSubringMemComapMem _ (commutesSubgroupEquivEq g) hx)
theorem mvPolynomialEqToRingHom {F : Type} [Field F] (φ : subringInProof_12 T →+* F) (g : L ≃ₐ[submoduleMatrix_5 T] L) {a : L} (h : a ∈ subringInProof_12 T) :
    val (mapDomainEqDegree φ g) a = val φ (g a) := by
  rw [valInProof _ h, valInProof _ (show g a ∈ subringInProof_12 T from valuationSubringMemComapMem (g : L →+* L) (commutesSubgroupEquivEq g) h)]; rfl

theorem existsIsAlgebraicFieldIntermediate (h0 : IntegralClosureBounds.submoduleField) [Fintype σ] [IsAlgClosed L] (hT : IsTranscendenceBasis ℚ T) {κ : Type} [Fintype κ]
    {ξ : κ → L} (hξ : ∀ k, ξ k ∈ subringInProof_12 T) (φ₀ φ₁ : subringInProof_12 T →+* ℂ) (h : ∀ i, val φ₁ (T i) = val φ₀ (T i)) :
    ∃ g : L ≃ₐ[submoduleMatrix_5 T] L, ∀ k, val φ₁ (g (ξ k)) = val φ₀ (ξ k) := by
  classical
  have := hT.isAlgebraic_field
  have := normalInProof (K := submoduleMatrix_5 T) (L := L)
  let E := IntermediateField.adjoin (submoduleMatrix_5 T) (Set.range ξ)
  have : FiniteDimensional (submoduleMatrix_5 T) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let x : κ → E := fun k => ⟨ξ k, IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩⟩
  let p : (E →ₐ[submoduleMatrix_5 T] L) → Subspace ℚ (κ → ℚ) := fun ι =>
    LinearMap.ker (Fintype.linearCombination ℚ fun k => val φ₁ (ι (x k)) - val φ₀ (ξ k))
  have sumLeIsNonarchimedean : ∀ (φ : subringInProof_12 T →+* ℂ) (c : κ → ℚ) (y : κ → L), (∀ k, y k ∈ subringInProof_12 T) →
      val φ (∑ k, (c k : L) * y k) = ∑ k, c k • val φ (y k) := fun φ c y hy => by
    rw [algebraMapEqSum φ _ fun k _ => mul_mem (subringMembership_4 T _) (hy k)]
    exact Finset.sum_congr rfl fun k _ => by rw [algebraMapInProof_2 φ (subringMembership_4 T _) (hy k), valuationEqOne_61, Rat.smul_def]
  obtain ⟨ι, hι⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := p) (Set.eq_univ_of_forall fun c => by
    set u := ∑ k, (c k : L) * ξ k with hu
    have powMemMem : u ∈ subringInProof_12 T := sum_mem fun k _ => mul_mem (subringMembership_4 T _) (hξ k)
    let P := (minpoly (submoduleMatrix_5 T) u).map (algebraMap (submoduleMatrix_5 T) L)
    have isAdicCompleteIdeal_2 : ∀ i, P.coeff i ∈ subringInProof_12 T := fun i => by
      rw [Polynomial.coeff_map]; exact rangeNonneg (subringInProof_12 T) (fun g => valuationSubringMemComapMem (g : L →+* L) (commutesSubgroupEquivEq g) powMemMem) i
    have subalgebraMatrixOfReal : ∀ i, val φ₁ (P.coeff i) = val φ₀ (P.coeff i) := fun i => by
      have := isAdicCompleteIdeal_2 i
      rw [Polynomial.coeff_map] at this ⊢
      obtain ⟨f, hf⟩ := (mvPolynomialInProof_379 hT.1).algebraMapIdentity_33 (mvPolynomialIff_7.1 this)
      rw [← hf, mvPolynomialIdentity_244, mvPolynomialIdentity_244, funext h]
    obtain ⟨a, -, aevalMemSubmodule, va⟩ := (h0 σ L T hT ℂ).2 φ₁ P (val φ₀ u)
      ((minpoly.monic (Algebra.IsIntegral.isIntegral u)).map _) isAdicCompleteIdeal_2 (by
        have e : P.eval u = 0 := by rw [Polynomial.eval_map_algebraMap, minpoly.aeval]
        have := congrArg (val φ₀) e
        rw [Polynomial.eval_eq_sum_range, algebraMapEqSum φ₀ _ fun i _ => mul_mem (isAdicCompleteIdeal_2 i) (pow_mem powMemMem i), valueEqZero_2] at this
        rw [← this]
        exact Finset.sum_congr rfl fun i _ => by rw [subalgebraMatrixOfReal, algebraMapInProof_2 φ₀ (isAdicCompleteIdeal_2 i) (pow_mem powMemMem i), valuationEqUnder φ₀ powMemMem])
    obtain ⟨g, rfl⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic (R := submoduleMatrix_5 T) u)
      (x := a) (by rwa [Polynomial.eval_map_algebraMap] at aevalMemSubmodule)
    refine Set.mem_iUnion.2 ⟨IntegralClosureBounds.submoduleInProof_2 E g, ?_⟩
    have e : g u = ∑ k, (c k : L) * g (ξ k) := by simp [hu]
    rw [e, sumLeIsNonarchimedean φ₁ c (fun k => g (ξ k)) fun k => valuationSubringMemComapMem (g : L →+* L) (commutesSubgroupEquivEq g) (hξ k), hu, sumLeIsNonarchimedean φ₀ c _ hξ, ← sub_eq_zero,
      ← Finset.sum_sub_distrib] at va
    simp only [← smul_sub] at va
    exact va)
  obtain ⟨g, hg⟩ := existsHaveINormal E ι
  refine ⟨g, fun k => ?_⟩
  have : (Pi.single k 1 : κ → ℚ) ∈ p ι := hι ▸ Submodule.mem_top
  rw [LinearMap.mem_ker, Fintype.linearCombination_apply_single, one_smul, sub_eq_zero, ← hg] at this
  exact this

theorem mvPolynomialGt_45 (f : MvPolynomial σ ℚ) : Continuous fun w : σ → ℂ => mvPolynomialInProof_87 w f := by
  induction f using MvPolynomial.induction_on with
  | C q => simpa using continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, mvPolynomialIdentity_55]; exact hp.mul (continuous_apply i)
theorem normLeRange_2 {p : Polynomial ℂ} (hp : p.Monic) {x : ℂ} (h : p.IsRoot x) :
    ‖x‖ ≤ ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ + 1 := by
  have := (h.norm_lt_cauchyBound hp.ne_zero).le
  rw [Polynomial.cauchyBound, hp.leadingCoeff, nnnorm_one, div_one] at this
  have b : (Finset.range p.natDegree).sup (fun i => ‖p.coeff i‖₊) ≤ ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖₊ :=
    Finset.sup_le fun i hi => Finset.single_le_sum (f := fun i => ‖p.coeff i‖₊) (fun _ _ => zero_le) hi
  simpa using NNReal.coe_le_coe.2 (this.trans (add_le_add_left b 1))

theorem idealMembership_2 (h0 : IntegralClosureBounds.submoduleField) : CharZeroIsAlgClosedCondition_5 := by
  intro σ κ _ _ L _ _ _ T hT ξ φ₀ hξ W hW
  choose φ hφ using (h0 σ L T hT ℂ).1
  refine Filter.mem_iff_ultrafilter.2 fun 𝒰 h𝒰 => ?_
  have valuationLePow : ∀ a : subringInProof_12 T, ∃ x, Tendsto (fun w => φ w a) 𝒰 (𝓝 x) := fun a => by
    obtain ⟨p, hp, e⟩ := mvPolynomialIff_7.1 a.2
    have c : Continuous fun w : σ → ℂ => ∑ i ∈ Finset.range p.natDegree, ‖mvPolynomialInProof_87 w (p.coeff i)‖ + 1 :=
      (continuous_finsetSum _ fun i _ => (mvPolynomialGt_45 _).norm).add continuous_const
    obtain ⟨x, -, hx⟩ := (isCompact_closedBall (0 : ℂ) (∑ i ∈ Finset.range p.natDegree,
      ‖mvPolynomialInProof_87 (fun i => val φ₀ (T i)) (p.coeff i)‖ + 1 + 1)).ultrafilter_le_nhds (𝒰.map fun w => φ w a)
      (le_principal_iff.2 ((((c.tendsto _).eventually_lt_const (lt_add_one _)).filter_mono h𝒰).mono fun w hw => by
        have r := evalEqZero_18 (φ w) a.2 e
        rw [funext (hφ w), evalIdentity_13, ← Polynomial.eval_map] at r
        have := normLeRange_2 (hp.map _) r
        simp only [hp.natDegree_map, Polynomial.coeff_map] at this
        exact mem_closedBall_zero_iff.2 (this.trans hw.le)))
    exact ⟨x, hx⟩
  choose f hf using valuationLePow
  let φ₁ : subringInProof_12 T →+* ℂ :=
    { toFun := f
      map_one' := tendsto_nhds_unique (hf 1) (by simpa using tendsto_const_nhds)
      map_zero' := tendsto_nhds_unique (hf 0) (by simpa using tendsto_const_nhds)
      map_mul' := fun a b => tendsto_nhds_unique (hf (a * b)) (by simpa using (hf a).mul (hf b))
      map_add' := fun a b => tendsto_nhds_unique (hf (a + b)) (by simpa using (hf a).add (hf b)) }
  have lim : ∀ a ∈ subringInProof_12 T, Tendsto (fun w => val (φ w) a) 𝒰 (𝓝 (val φ₁ a)) := fun a ha => by
    simp only [valInProof _ ha]; exact hf _
  obtain ⟨g, hg⟩ := existsIsAlgebraicFieldIntermediate h0 hT hξ φ₀ φ₁ fun i => tendsto_nhds_unique (lim _ (aMembershipSubringMembershipMem T i)) (by
    simp only [hφ]; exact ((continuous_apply i).tendsto _).mono_left h𝒰)
  have : Tendsto (fun w k => val (mapDomainEqDegree (φ w) g) (ξ k)) 𝒰 (𝓝 fun k => val φ₀ (ξ k)) := tendsto_pi_nhds.2 fun k => by
    simp only [mvPolynomialEqToRingHom _ g (hξ k), ← hg]
    exact lim _ (valuationSubringMemComapMem (g : L →+* L) (commutesSubgroupEquivEq g) (hξ k))
  exact mem_of_superset (this hW) fun w hw => ⟨_, fun i => by rw [mvPolynomialEqToRingHom _ g (aMembershipSubringMembershipMem T i), commutesSubgroupEquivEq, hφ], hw⟩

end SiegelModularVarieties.GaloisOrbitLemmas.hcoordEach
