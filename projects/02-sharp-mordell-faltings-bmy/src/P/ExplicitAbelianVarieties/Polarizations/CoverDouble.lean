import P.ExplicitAbelianVarieties.Polarizations.Cover
import P.ExplicitAbelianVarieties.Polarizations.MulIdentity

section

open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.DimCondition ExplicitBounds.RingAutContinuousTheory ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

section
open Matrix

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : intermediateFieldAlgebraicClosure_2} {e : algebraicClosureInProof →+* ℂ}
    {C : Type} [AddCommGroup C]
  {j : FinInProof (Fin g) →+ C} {σ : RingAut ℂ} {φ : subgroupRingAut_3 (e '' K) →* Module.End ℤ C}

private theorem inlIdentityIdentity_10 (h : PermEquivPermPhaseData.MatrixEndKerQuotientAddGroupData Ω j φ) (hσ : ∀ z ∈ K,
    σ (e z) = e z) :
    ∃ (H : Matrix (Fin g) (Fin g) ℂ) (B : LinearMap.BilinForm ℝ (FinInProof (Fin g)))
      (u : FinInProof (Fin g) → FactorialCarrier (Fin g) 4 → ℂ),
      H.IsHermitian ∧ (∀ a b, B a b = (starInProof_2 H (explicitBounds_3 Ω a) (explicitBounds_3 Ω b)).im) ∧
        Continuous u ∧
      (∀ l, j l = 0 → ∀ a, u (a + l) =
        Complex.exp (Real.pi * (starInProof_2 H (explicitBounds_3 Ω a) (explicitBounds_3 Ω l) + starInProof_2
          H (explicitBounds_3 Ω l) (explicitBounds_3 Ω l) / 2)) • u a) ∧
      (∀ a a', φ ⟨σ, PermEquivPermPhaseData.explicitBoundsMem hσ⟩ (j a) = j a' → ∃ c : ℂ,
        (fun b => σ (subalgebraOpens_2 4 Ω a b)) = c • u a') ∧ PermEquivPermPhaseData.ExpCondition_16 j φ B σ := by
  classical
  obtain ⟨P, hP⟩ := h.sg.existsToFunMapAdd
  obtain ⟨m, m0, hm⟩ := h.ker.2
  let Λ : AddSubgroup (Fin g → ℂ) := j.ker.map P.toLinearEquiv.toLinearMap.toAddMonoidHom
  have lt : DiscreteTopologySubmoduleCondition Λ := by
    refine ⟨discreteTopology_iff_isOpen_singleton_zero.2 ?_, eq_top_iff.2 fun z _ => ?_⟩
    · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
        (P.symm.continuous.comp (continuous_subtype_val (p := (· ∈ Λ)))) using 1
      ext ⟨_, a, ha, rfl⟩
      obtain ⟨l, rfl⟩ := aIdentity_32 (h.ker.1 ha)
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Function.comp_apply, mem_ball_zero_iff,
        Subtype.ext_iff]
      change P (explicitBounds_2 l) = 0 ↔ ‖P.symm (P (explicitBounds_2 l))‖ < 1
      rw [P.symm_apply_apply, map_eq_zero_iff P P.injective]
      refine ⟨fun e => by simp [e], fun e => ?_⟩
      have k : ∀ x : ℤ, ‖(x : ℝ)‖ < 1 → (x : ℝ) = 0 := fun x hx => by
        rw [Real.norm_eq_abs] at hx
        exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast hx)
      exact Prod.ext (funext fun i =>
        k _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e))
        (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e))
    · obtain ⟨a, rfl⟩ := P.surjective z
      rw [← (basisFunProd g).sum_repr a, map_sum]
      refine sum_mem fun i _ => ?_
      rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 m0 : (m : ℝ) ≠ 0) (basisFunProd g i), map_smul,
        map_smul,
        Nat.cast_smul_eq_nsmul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, hm _ (addSubgroupMembership_7 i), rfl⟩))
  let G : AddSubgroup ((Fin g → ℂ) × FinInProof (Fin g)) :=
    ((φ ⟨σ, PermEquivPermPhaseData.explicitBoundsMem hσ⟩).toAddMonoidHom.comp
      (j.comp (AddMonoidHom.snd _ _))).eqLocus
      (j.comp (P.symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.fst _ _)))
  have aevalEqZero {z a} :
    (z, a) ∈ G ↔ φ ⟨σ, PermEquivPermPhaseData.explicitBoundsMem hσ⟩ (j a) = j (P.symm z) := Iff.rfl
  have cg : PermEquivPermPhaseData.MatrixRingAutAddSubgroupQuotientData Ω σ Λ j.ker G := ⟨h.sg, lt, h.ker,
    fun z => (PermEquivPermPhaseData.memImp h hσ (P.symm z)).2.imp fun _ k => k.2,
    fun a => (PermEquivPermPhaseData.memImp h hσ a).1.elim fun a' k => ⟨P a', aevalEqZero.2 (by
      rw [P.symm_apply_apply, k.2])⟩,
    fun z => by
      rw [aevalEqZero, map_zero, map_zero]
      exact ⟨fun k => ⟨_, k.symm, P.apply_symm_apply z⟩, by
        rintro ⟨l, hl, rfl⟩
        exact (hl.symm.trans (congrArg j (P.symm_apply_apply l).symm))⟩,
    fun a => by rw [aevalEqZero, map_zero, map_zero,
      map_eq_zero_iff _ (PermEquivPermPhaseData.injectiveInProof_77 _)]; rfl,
    fun x => (h.differentiableAtGtTop ⟨σ, PermEquivPermPhaseData.explicitBoundsMem hσ⟩ x).imp fun q k =>
      k.mono fun z k => ⟨k.1, fun a c =>
      k.2 a _ c (hP ▸ P.apply_symm_apply z)⟩⟩
  obtain ⟨H, ϑ, aevalMemSubmodule_2, q1Impl, q2Impl, q3Impl⟩ := cg.mulIdentity_234
  let A : LinearMap.BilinForm ℝ (FinInProof (Fin g)) :=
    LinearMap.mk₂ ℝ (fun a b => (starInProof_2 H (P a) (P b)).im)
    (fun _ _ _ => by simp [starInProof_2, mulVec_add]) (fun _ _ _ => by
      simp [starInProof_2, mulVec_smul])
    (fun _ _ _ => by simp [starInProof_2]) fun _ _ _ => by simp [starInProof_2]
  have t0 : ϑ ≠ 0 := fun z => by
    obtain ⟨c, hc⟩ := q2Impl 0 0 G.zero_mem
    exact (subalgebraOpens_15 h.sg).ne 0 (funext fun b => by
      simpa [z] using congrFun hc b)
  have int : PermEquivPermPhaseData.ValuationSubringAlgebraMapCondition_3 j A :=
    fun a ha b hb => (AddSubgroupMatrixWIdentitySuccData.addIdentity_120 aevalMemSubmodule_2 lt t0).2.1 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  refine ⟨H, A, ϑ ∘ P, aevalMemSubmodule_2.wIdentity_2, fun a b => hP ▸ rfl, aevalMemSubmodule_2.diff.continuous.comp P.continuous,
    fun l hl a => (congrArg ϑ (map_add P a l)).trans (hP ▸ q1Impl (P l) ⟨l, hl, rfl⟩ (P a)),
    fun a a' k => q2Impl _ a (aevalEqZero.2 (by rw [P.symm_apply_apply, k])),
      PermEquivPermPhaseData.expCondition_2 hσ int fun n n0 => ?_⟩
  obtain ⟨U, d, hU⟩ := q3Impl n n0
  have p (x) : P ((P.symm.toLinearEquiv.toLinearMap ∘ₗ U) x) = U x := P.apply_symm_apply _
  exact ⟨P.symm.toLinearEquiv.toLinearMap ∘ₗ U, fun a ha =>
    ⟨⟨PermEquivPermPhaseData.explicitBoundsMem hσ, (hU a ha).1⟩, fun b hb =>
    ((hU a ha).2.2 b hb).trans (by rw [← p a, ← p b]; rfl)⟩⟩

private theorem wIdentityPair (h : PermEquivPermPhaseData.MatrixEndKerQuotientAddGroupData Ω j φ) (hσ : ∀ z ∈ K,
    σ (e z) = e z) {w : FinInProof (Fin g) → FactorialCarrier (Fin g) 4 → ℂ}
    (hw : Continuous w) (period : ∀ l, j l = 0 → ∀ a,
      w (a + 4 • l) = expInProof_3 (16 * explicitBounds a (4 • l)) • w a)
    (k : ∀ a a', φ ⟨σ, PermEquivPermPhaseData.explicitBoundsMem hσ⟩ (j a) = j a' → ∃ c : ℂ,
      (fun b => σ (subalgebraOpens_2 4 Ω (4 • a) b)) = c • w (4 • a')) :
    PermEquivPermPhaseData.ExpCondition_16 j φ (linearMapBilinForm g) σ := by
  obtain ⟨H, B, u, wIdentity_2, hB, hu, q₁, q₂, pair⟩ := inlIdentityIdentity_10 h hσ
  obtain ⟨P, hP⟩ := h.sg.existsToFunMapAdd
  obtain ⟨m, m₀, hm⟩ := h.ker.2
  have factor (a') : w a' ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ u a' = c • w a' := by
    obtain ⟨a', rfl⟩ : ∃ x, 4 • x = a' := ⟨_, aIdentity_8 four_ne_zero a'⟩
    obtain ⟨a, _, ha⟩ := (PermEquivPermPhaseData.memImp h hσ a').2
    obtain ⟨c, hc⟩ := k a a' ha
    obtain ⟨d, hd⟩ := q₂ (4 • a) (4 • a') (by rw [map_nsmul, map_nsmul, map_nsmul, ha])
    generalize 4 • a = a at hc hd
    have ne : (fun b => σ (subalgebraOpens_2 4 Ω a b)) ≠ 0 := fun z =>
      h.sg.subalgebraOpensNeZero (by decide) four_ne_zero a (funext fun b => by
        simpa using congrFun z b)
    have d₀ := left_ne_zero_of_smul (hd ▸ ne)
    exact ⟨right_ne_zero_of_smul (hc ▸ ne), d⁻¹ * c,
      mul_ne_zero (inv_ne_zero d₀) (left_ne_zero_of_smul (hc ▸ ne)),
      by rw [mul_smul, ← hc, hd, inv_smul_smul₀ d₀]⟩
  choose ne c c₀ hc using factor
  let β (l a : FinInProof (Fin g)) : ℂ :=
    Real.pi * (starInProof_2 H (explicitBounds_3 Ω a) (explicitBounds_3 Ω l) + starInProof_2 H
    (explicitBounds_3 Ω l) (explicitBounds_3 Ω l) / 2) -
    Real.pi * Complex.I * (16 * explicitBounds a l)
  have hβ (l) : Continuous (β l) := by
    simp only [β, explicitBounds, starInProof_2, ← hP]
    fun_prop
  have mult {l} (hl : j l = 0) (a) : c (a + 4 • l) = Complex.exp (β (4 • l) a) * c a := by
    have e := hc (a + 4 • l)
    rw [q₁ _ (by rw [map_nsmul, hl, smul_zero]), period l hl, hc, smul_smul, smul_smul] at e
    rw [Complex.exp_sub, div_mul_eq_mul_div, eq_div_iff (Complex.exp_ne_zero _)]
    exact (smul_left_injective ℂ (ne _) e).symm
  refine aIdentity_39 (A := B) (A' :=
    linearMapBilinForm g) (mul_ne_zero four_ne_zero m₀) (fun i i' => ?_) ▸ pair
  have key := subIdentity_73 (continuousInProof_13 hu hw ne hc) c₀ (hβ _) (hβ _)
    (mult (hm _ (addSubgroupMembership_7 i')))
    (mult (hm _ (addSubgroupMembership_7 i)))
  rw [mul_smul, mul_smul, hB]
  generalize 4 • m • basisFunProd g i = x at key
  generalize 4 • m • basisFunProd g i' = y at key
  have zero (a : FinInProof (Fin g)) :
    explicitBounds 0 a = 0 ∧ starInProof_2 H (explicitBounds_3 Ω 0) (explicitBounds_3 Ω a) = 0 :=
    ⟨by simp [explicitBounds], by simp [← hP, starInProof_2]⟩
  simp only [β, zero, dotProductCommEq (a := y) (b := x),
    starEqStarRingEnd wIdentity_2 (explicitBounds_3 Ω x) (explicitBounds_3 Ω y)] at key
  replace key := congrArg Complex.im key
  refine mul_left_cancel₀ Real.pi_ne_zero ?_
  change _ = Real.pi * (16 * explicitBounds x y)
  simp at key
  linarith

end

open Matrix

variable {K : intermediateFieldInProof_5} [NumberField K] {A B : OverSpecGrpData K} {e : AlgebraicClosureCarrier →+* ℂ}
    {g q k m m' : ℕ} {F : AlgebraicNumbersChartOpensComplex A e g}
  {F' : AlgebraicNumbersChartOpensComplex B e g} {Y : SubgroupRingAutCoverCoverData g q m (AdditiveOverSpecCarrier A (e.comp (algebraMap K AlgebraicClosureCarrier)))
    (subgroupRingAut_2 (e '' K))}
  {Y' : SubgroupRingAutCoverCoverData g q m' (AdditiveOverSpecCarrier B (e.comp (algebraMap K AlgebraicClosureCarrier))) (subgroupRingAut_2 (e '' K))}

theorem AlgebraicNumbersChartOpensComplex.IsThetaGenEvalIdentityActionData.lawInProof (h : F.IsThetaGenEvalIdentityActionData Y) {N T E χ}
    (map : ∀ a, Y.cover.map a = F.exp (N *ᵥ explicitBounds_3 Y.cover.Ω a))
      (form : F.IsFormImpl Y.cover.Ω N T E) (hχ : AlgebraicNumbersCondition_2 χ)
    (s : explicitBoundsDimCondition K) : ComplexCondition (F.law s) (χ s) E E := by
  obtain ⟨⟨N', hN', map'⟩, mor⟩ := h
  have t : IsAlgClosedValuationPrimesCondition.MatrixDimKerPullbackData (IsAlgClosedValuationPrimesCondition.grpProper A) Y.cover.Ω Y.cover.map :=
    ⟨F.dim_eq, Y.cover.pNeEval,
    ⟨fun a z => addSubgroupIff_4.2 (Y.cover.integral a z), q, Y.cover.ne_zero, fun l hl =>
      (addSubgroupIff_4.1 hl).elim fun l' k => k ▸ Y.cover.exponent l'⟩, _, F.parameter,
        F.exp, N',
    ⟨F.parameterExp.1, F.parameterExp.2, F.parameterExp.3, F.parameterExp.4⟩, hN', map'⟩
  obtain ⟨φ, ga, hKeyActionIdentity, key⟩ := actionIdentity t
  obtain ⟨σ, hσ⟩ := existsRingAut_3 e s.1
  have fix : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, s.2 z hz]
  choose L hL using fun b : FactorialCarrier (Fin g) 4 =>
    Y.evalIffGtMul.isOfFinOrderEqIntermediateField_3 (t := explicitBounds_4 b) fun y hy => by
    obtain ⟨l, rfl⟩ := Y.cover.integral y hy
    rw [valuationIntegerIdentity, smul_smul, explicitBoundsIdentity,
      subIdentity_5]
    generalize (valuationInteger b).1 ⬝ᵥ l.2 - (valuationInteger b).2 ⬝ᵥ l.1 = n
    exact ⟨4 * n, by push_cast; ring⟩
  have pair := wIdentityPair ga fix (w := fun a b => ∑ i, σ (L b i) * Y.ψ i (4 • a))
    (continuous_pi fun b => continuous_finsetSum _ fun i _ => continuous_const.mul
      ((Y.evalIffGtMul.isTheta i).1.continuousInProof.comp (continuous_nsmul 4)))
    (fun l hl a => funext fun b => by
      rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_left_comm, ← congrFun ((Y.evalIffGtMul.isTheta i).2 l hl) (4 • a), expDifferentiable,
        ← mul_assoc (expInProof_3 _), ← expIdentity_4,
        smul_add, smul_smul, mulIdentity_255, mulIdentity_189,
          mulIdentity_189, dotProductCommEq (a := l),
        expIdentity_9 (t := 0) 0 (by push_cast; ring), expEqOne, one_mul]
      rfl)
    fun a a' ha => by
      obtain ⟨c, hc⟩ :=
        Y.conjugate ⟨σ, PermEquivPermPhaseData.explicitBoundsMem fix⟩ a a'
        (.trans (AdditiveOverSpecCarrier.ext ((mor _ _).trans (hKeyActionIdentity _ _).symm)) ha)
      refine ⟨c, funext fun b => ?_⟩
      rw [subalgebraOpens_2, hL, Nat.cast_smul_eq_nsmul, smul_smul, smul_smul, dotProduct, map_sum,
        Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_mul, mul_left_comm]
        exact congrArg _ (hc i)
  refine lawInProof_2 fun n => (matrixLaw (T := T.toLinearMap) hχ hσ
    (fun x => (map _).trans (congrArg F.exp (form.linear x))) form.form (fun x y => ?_)
    (key σ ⟨s.1, s.2⟩ _ hσ pair) n).imp fun _ h => h.2
  rw [show (16 • E).map ((↑) : ℤ → ℝ) = (16 : ℝ) • E.map (↑) from ext fun a b =>
    Int.cast_mul 16 (E a b), smul_mulVec,
    dotProduct_smul, ← form.form]
  rfl

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.DimCondition ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix MvPolynomial SubgroupRingAutCoverCoverData

variable {K : intermediateFieldInProof_5} {e : AlgebraicClosureCarrier →+* ℂ} {g q k m m' d n n' : ℕ} {C C' : Type} [AddCommGroup C]
    [AddCommGroup C']
  {Y : SubgroupRingAutCoverCoverData g q m C (subgroupRingAut_2 (e '' K))} {Y' : SubgroupRingAutCoverCoverData g q m' C'
    (subgroupRingAut_2 (e '' K))} {c : SpacePtsConditionCondition g k m}
  {c' : SpacePtsConditionCondition g k m'}

theorem SpacePtsConditionCondition.DoubleCoverData.symm {S} (h : c.DoubleCoverData c' K q d S) :
    c'.DoubleCoverData c K q d (Prod.swap ⁻¹' S) := by
  obtain ⟨⟨p, hp, z₁, z₂⟩, double, intermediateFieldAlgebraicNumbers, forward, backward⟩ := h
  refine ⟨⟨p.swap, hp, z₂, z₁⟩, fun p hp => ?_, fun s p hp => ?_, backward, forward⟩
  · obtain ⟨p', hp', u, v⟩ := double _ hp
    exact ⟨p'.swap, hp', v, u⟩
  · obtain ⟨p', hp', u, v⟩ := intermediateFieldAlgebraicNumbers s _ hp
    exact ⟨p'.swap, hp', v, u⟩

private theorem mulIdentity_358 (l : ToLexDenseCarrier g k) :
    coverInProof l = ((16 * denseInProof_2 g k : ℕ) : ℝ)⁻¹ • explicitBounds_2 (valuationInteger l) := by
  rw [coverInProof, nNeValuation, smul_smul, Nat.cast_mul, mul_inv, Nat.cast_ofNat]

private theorem valueEqZero_469 {l : ToLexDenseCarrier g k} (h : valuationInteger l = 0) :
    coverInProof l = 0 := by
  rw [mulIdentity_358, h, valueEqZero_64, smul_zero]

private theorem coverIdentity_5 (k₀ : k ≠ 0) (hq : q ∣ k) {l l' : ToLexDenseCarrier g k}
    (h : ∃ t, valuationInteger l' = 2 • (valuationInteger l + (8 * k * denseInProof_2 g k) • t)) :
    Y.cover.map (coverInProof l') = 2 • Y.cover.map (coverInProof l) := by
  obtain ⟨t, h⟩ := h
  rw [coverIdentity_2 k₀ hq (x := 2 • valuationInteger l) (t := t) (by
    rw [h, smul_add, smul_smul]; congr 2; ring), ← map_nsmul,
    mulIdentity_358, smul_comm 2, show explicitBounds_2 (2 • valuationInteger l) = 2 • explicitBounds_2
      (valuationInteger l) from map_nsmul (mkInProof g) 2 _]

private theorem actionEqCover (t : Y.ValueCondition e c) {σ : subgroupRingAut_2 (e '' K)}
    {s : RingAut AlgebraicClosureCarrier}
    (hs : ∀ x, σ.1 (e x) = e (s x)) {l l' : ToLexDenseCarrier g k} (h : c.NullCondition s l l') :
    Y.action σ (Y.cover.map (coverInProof l)) = Y.cover.map (coverInProof l') :=
  actionIffValueIdentity.2 ((mulIff_7 (valueIdentityNeZero _)).2 fun i j => by
    simp only [t.valueIdentity, hs, ← map_mul, h i j])

private theorem isDense_2 {R : ℕ} (k₀ : k ≠ 0) (dvd : q * q * R.factorial ∣ k) {S : Set C}
    (h : ∀ l : ToLexDenseCarrier g k, (∃ t, valuationInteger l = q • t) → Y.cover.map (coverInProof l) ∈ S) :
      Y.IsDense R S := by
  intro r hr Q hQ zero a
  have hq : q ∣ k := (dvd_mul_of_dvd_left (dvd_mul_right q q) _).trans dvd
  have M₀ : denseInProof_2 g k ≠ 0 := by
    unfold denseInProof_2 denseInProof
    positivity
  have := NeZero.mk (mul_ne_zero (mul_ne_zero (by decide : 16 ≠ 0) k₀) M₀)
  obtain ⟨u, hu⟩ := dvd
  have hM : denseInProof_2 g k = q * (16 * q * R.factorial * (u * denseInProof g (16 * k))) := by
    rw [denseInProof_2]
    nth_rw 1 [hu]
    ring
  suffices (fun x => eval (Y.ψ · x) Q) = 0 from congrFun this (16 • a)
  by_contra F₀
  obtain ⟨l, hl⟩ := (WittVectorMvPolynomialCondition.eval (w := 1) (x := fun x i => Y.ψ i x)
    (fun i => (Y.evalIffGtMul.isTheta i).formInProof) hQ).valueNeZero_99 Y.cover.pNeEval
      (Even.mul_right (by decide) q)
    (right_ne_zero_of_mul (hM ▸ M₀)) (dvd_mul_right _ _) hr F₀
  obtain ⟨b, hb⟩ := valuationIntegerIdentity_2 (m := 16 * k * denseInProof_2 g k) (q • l)
  obtain ⟨l', hl'⟩ := hb 0
  have hb : valuationInteger b = q • l + (16 * k * denseInProof_2 g k) • (-l') := by
    rw [zero_add b, show valuationInteger (0 : ToLexDenseCarrier g k) = 0 by
      ext <;> simp [valuationInteger], zero_add, natCast_zsmul] at hl'
    rw [hl', smul_neg, add_neg_cancel_right]
  have := zero _ (coverIdentity_2 (Y := Y) k₀ hq hb ▸ h b (hq.elim fun v hvImpl =>
    ⟨l + (16 * v * denseInProof_2 g k) • (-l'), by
    rw [hb, smul_add, smul_smul]
    nth_rw 1 [hvImpl]
    congr 2
    ring⟩))
  refine hl (Eq.trans ?_ this)
  have q₀ : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Y.cover.ne_zero
  congr 2
  funext i
  rw [valueIdentity, show explicitBounds_2 (q • l) = q • explicitBounds_2 l from map_nsmul (mkInProof g) q l,
    ← Nat.cast_smul_eq_nsmul ℝ,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, nNeValuation, hM]
  congr 2
  push_cast
  field_simp

theorem SpacePtsConditionCondition.DoubleCoverData.coverGt {S} (h : c.DoubleCoverData c' K q d S) (v : c.IsAdmissibleImpl K n)
    (dvd : q * q * (denseInProof_5 g q d).factorial ∣ k) (t : Y.ValueCondition e c) (t' : Y'.ValueCondition e c') :
    Y.InrInlCondition_4 Y' d ((fun p => (Y.cover.map (coverInProof p.1),
      Y'.cover.map (coverInProof p.2))) '' S) := by
  have hq : q ∣ k := (dvd_mul_of_dvd_left (dvd_mul_right q q) _).trans dvd
  obtain ⟨⟨o, ho, z₁, z₂⟩, double, intermediateFieldAlgebraicNumbers, ⟨normLePow, G, ⟨i₀, G₀⟩, hG⟩, -⟩ := h
  refine ⟨⟨o, ho, by simp [valueEqZero_469, z₁, z₂]⟩, ?_, fun σ => ?_,
    isDense_2 v.ne_zero dvd fun l hl => ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨p', hp', u, w⟩ := double p hp
    exact ⟨p', hp', Prod.ext (coverIdentity_5 v.ne_zero hq u)
      (coverIdentity_5 v.ne_zero hq w)⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨s, hs⟩ := existsAlgebraicClosure e (K := K) (σ := σ.1) fun x hx => σ.2 _ ⟨x, hx, rfl⟩
    obtain ⟨p', hp', u, w⟩ := intermediateFieldAlgebraicNumbers ⟨s.1, s.2⟩ p hp
    exact ⟨p', hp', Prod.ext (actionEqCover t hs u).symm (actionEqCover t' hs w).symm⟩
  · obtain ⟨l', hl'⟩ := normLePow l hl
    exact ⟨_, ⟨_, hl', rfl⟩, rfl⟩
  choose Q hQ value using fun i => isHomogeneousEqSum_2 fun μ => e (G i μ)
  have table (l i) :
    eval (Y.valueIdentity (coverInProof l)) (Q i) = e (∑ μ, G i μ * ∏ t, c.value (μ t) l) := by
    simp only [value, t.valueIdentity, map_sum, map_mul, map_prod]
  refine ⟨Q, hQ, ⟨i₀, ?_⟩, ?_⟩
  · rw [← valueEqZero_469 z₁, table]
    simpa only [(v.zero _ z₁).1, map_ne_zero] using G₀
  rintro a a' ⟨p, hp, q⟩
  obtain ⟨κ, hκ⟩ := coverIffValueIdentity.1 (Prod.ext_iff.1 q).1.symm
  obtain ⟨κ', hκ'⟩ := coverIffValueIdentity.1 (Prod.ext_iff.1 q).2
  obtain ⟨u, hu⟩ := (mulIff_7 (x := fun i => eval (Y.valueIdentity (coverInProof p.1)) (Q i))
    (Y'.valueIdentityNeZero (coverInProof p.2))).2 fun i j => by
      simp only [table, t'.valueIdentity, ← map_mul, hG p hp i j]
  refine ⟨κ ^ d * (u * κ'), fun i => ?_⟩
  rw [show Y.valueIdentity a = _ from _root_.funext hκ, mvPolynomialIdentity_21 (hQ i), hu, hκ']
  ring

end ExplicitAbelianVarieties

end
