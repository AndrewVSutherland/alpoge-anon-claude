import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.Cover
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.SpaceNeZero
import P.EffectiveAbelianVarieties.RiemannForms.MulIdentity

namespace ExplicitAbelianVarieties

open private subIdentity_73 continuousInProof_13 from P.EffectiveAbelianVarieties.RiemannForms.MulIdentity
open private lawInProof_2 from P.EffectiveAbelianVarieties.RiemannForms.MulIdentityPeriodComplex

section
open Matrix AlgebraicNumberSetting ComplexTori ComplexTori.T ChartsAndUniformization ThetaCharacteristics.K subgroupInProof_3 subgroupInProof_3.J subgroupInProof_3.J.MatrixFrameConeData ThetaConstants ThetaConstants.repEqZero
open ExtBasisNsmulRightInjectiveTheory (powIdentity_2 subtypeMembership constantCoeffEqAdd aIdentity_46)

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : snocLast} {e : AlgebraicNumbers →+* ℂ} {C : Type} [AddCommGroup C]
  {j : V (Fin g) →+ C} {σ : RingAut ℂ} {φ : AlgebraicNumberSetting.submoduleMatrix_2 (e '' K) →* Module.End ℤ C}

private theorem inlIdentityIdentity_10 (h : ValuationMvPolynomialCondition Ω j φ) (hσ : ∀ z ∈ K, σ (e z) = e z) :
    ∃ (H : Matrix (Fin g) (Fin g) ℂ) (B : LinearMap.BilinForm ℝ (V (Fin g))) (u : V (Fin g) → toLexInProof (Fin g) 4 → ℂ),
      H.IsHermitian ∧ (∀ a b, B a b = (relIndexIdentity H (mapsToIdentity Ω a) (mapsToIdentity Ω b)).im) ∧ Continuous u ∧
      (∀ l, j l = 0 → ∀ a, u (a + l) =
        Complex.exp (Real.pi * (relIndexIdentity H (mapsToIdentity Ω a) (mapsToIdentity Ω l) + relIndexIdentity H (mapsToIdentity Ω l) (mapsToIdentity Ω l) / 2)) • u a) ∧
      (∀ a a', φ ⟨σ, rangeIdentity_2 hσ⟩ (j a) = j a' → ∃ c : ℂ, (fun b => σ (inlIdentity 4 Ω a b)) = c • u a') ∧ PrImpl j φ B σ := by
  classical
  obtain ⟨P, hP⟩ := h.sg.algebraMapEqAeval
  obtain ⟨m, m0, hm⟩ := h.ker.2
  let Λ : AddSubgroup (Fin g → ℂ) := j.ker.map P.toLinearEquiv.toLinearMap.toAddMonoidHom
  have lt : PeriodPairMatrixPrimData Λ := by
    refine ⟨discreteTopology_iff_isOpen_singleton_zero.2 ?_, eq_top_iff.2 fun z _ => ?_⟩
    · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
        (P.symm.continuous.comp (continuous_subtype_val (p := (· ∈ Λ)))) using 1
      ext ⟨_, a, ha, rfl⟩
      obtain ⟨l, rfl⟩ := StarDotProductStarTwoStepInductionTheory.addSubgroupIff_2 (h.ker.1 ha)
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Function.comp_apply, mem_ball_zero_iff,
        Subtype.ext_iff]
      change P (weierstrassPIdentity l) = 0 ↔ ‖P.symm (P (weierstrassPIdentity l))‖ < 1
      rw [P.symm_apply_apply, map_eq_zero_iff P P.injective]
      refine ⟨fun e => by simp [e], fun e => ?_⟩
      have k : ∀ x : ℤ, ‖(x : ℝ)‖ < 1 → (x : ℝ) = 0 := fun x hx => by
        rw [Real.norm_eq_abs] at hx
        exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast hx)
      exact Prod.ext (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e))
        (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e))
    · obtain ⟨a, rfl⟩ := P.surjective z
      rw [← (powIdentity_2 g).sum_repr a, map_sum]
      refine sum_mem fun i _ => ?_
      rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 m0 : (m : ℝ) ≠ 0) (powIdentity_2 g i), map_smul, map_smul,
        Nat.cast_smul_eq_nsmul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, hm _ (subtypeMembership i), rfl⟩))
  let G : AddSubgroup ((Fin g → ℂ) × V (Fin g)) :=
    ((φ ⟨σ, rangeIdentity_2 hσ⟩).toAddMonoidHom.comp (j.comp (AddMonoidHom.snd _ _))).eqLocus
      (j.comp (P.symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.fst _ _)))
  have aevalEqZero {z a} : (z, a) ∈ G ↔ φ ⟨σ, rangeIdentity_2 hσ⟩ (j a) = j (P.symm z) := Iff.rfl
  have cg : expSym Ω σ Λ j.ker G := ⟨h.sg, lt, h.ker,
    fun z => (memRangeIdentity h hσ (P.symm z)).2.imp fun _ k => k.2,
    fun a => (memRangeIdentity h hσ a).1.elim fun a' k => ⟨P a', aevalEqZero.2 (by rw [P.symm_apply_apply, k.2])⟩,
    fun z => by
      rw [aevalEqZero, map_zero, map_zero]
      exact ⟨fun k => ⟨_, k.symm, P.apply_symm_apply z⟩, by
        rintro ⟨l, hl, rfl⟩
        exact (hl.symm.trans (congrArg j (P.symm_apply_apply l).symm))⟩,
    fun a => by rw [aevalEqZero, map_zero, map_zero, map_eq_zero_iff _ (inj _)]; rfl,
    fun x => (h.differentiableAtGtTop ⟨σ, rangeIdentity_2 hσ⟩ x).imp fun q k => k.mono fun z k => ⟨k.1, fun a c =>
      k.2 a _ c (hP ▸ P.apply_symm_apply z)⟩⟩
  obtain ⟨H, ϑ, aevalMemSubmodule_2, q1Impl, q2Impl, q3Impl⟩ := cg.distBound_4
  let A : LinearMap.BilinForm ℝ (V (Fin g)) := LinearMap.mk₂ ℝ (fun a b => (relIndexIdentity H (P a) (P b)).im)
    (fun _ _ _ => by simp [relIndexIdentity, mulVec_add]) (fun _ _ _ => by simp [relIndexIdentity, mulVec_smul])
    (fun _ _ _ => by simp [relIndexIdentity]) fun _ _ _ => by simp [relIndexIdentity]
  have t0 : ϑ ≠ 0 := fun z => by
    obtain ⟨c, hc⟩ := q2Impl 0 0 G.zero_mem
    exact (inlIdentity_11 h.sg).ne 0 (funext fun b => by simpa [z] using congrFun hc b)
  have int : MatrixFrameConeData.Int j A := fun a ha b hb => (AddSubgroupMatrixWIdentityData.aIdentity aevalMemSubmodule_2 lt t0).2.1 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  refine ⟨H, A, ϑ ∘ P, aevalMemSubmodule_2.wIdentity_2, fun a b => hP ▸ rfl, aevalMemSubmodule_2.diff.continuous.comp P.continuous,
    fun l hl a => (congrArg ϑ (map_add P a l)).trans (hP ▸ q1Impl (P l) ⟨l, hl, rfl⟩ (P a)),
    fun a a' k => q2Impl _ a (aevalEqZero.2 (by rw [P.symm_apply_apply, k])), mapPowMapNsmul hσ int fun n n0 => ?_⟩
  obtain ⟨U, d, hU⟩ := q3Impl n n0
  have p (x) : P ((P.symm.toLinearEquiv.toLinearMap ∘ₗ U) x) = U x := P.apply_symm_apply _
  exact ⟨P.symm.toLinearEquiv.toLinearMap ∘ₗ U, fun a ha => ⟨⟨rangeIdentity_2 hσ, (hU a ha).1⟩, fun b hb =>
    ((hU a ha).2.2 b hb).trans (by rw [← p a, ← p b]; rfl)⟩⟩

private theorem wIdentityPair (h : ValuationMvPolynomialCondition Ω j φ) (hσ : ∀ z ∈ K, σ (e z) = e z) {w : V (Fin g) → toLexInProof (Fin g) 4 → ℂ}
    (hw : Continuous w) (period : ∀ l, j l = 0 → ∀ a, w (a + 4 • l) = ex (16 * sym a (4 • l)) • w a)
    (k : ∀ a a', φ ⟨σ, rangeIdentity_2 hσ⟩ (j a) = j a' → ∃ c : ℂ, (fun b => σ (inlIdentity 4 Ω (4 • a) b)) = c • w (4 • a')) :
    PrImpl j φ (constantCoeffEqAdd g) σ := by
  obtain ⟨H, B, u, wIdentity_2, hB, hu, q₁, q₂, pair⟩ := inlIdentityIdentity_10 h hσ
  obtain ⟨P, hP⟩ := h.sg.algebraMapEqAeval
  obtain ⟨m, m₀, hm⟩ := h.ker.2
  have factor (a') : w a' ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ u a' = c • w a' := by
    obtain ⟨a', rfl⟩ : ∃ x, 4 • x = a' := ⟨_, aIdentity_8 four_ne_zero a'⟩
    obtain ⟨a, _, ha⟩ := (memRangeIdentity h hσ a').2
    obtain ⟨c, hc⟩ := k a a' ha
    obtain ⟨d, hd⟩ := q₂ (4 • a) (4 • a') (by rw [map_nsmul, map_nsmul, map_nsmul, ha])
    generalize 4 • a = a at hc hd
    have ne : (fun b => σ (inlIdentity 4 Ω a b)) ≠ 0 := fun z =>
      h.sg.valueNeZero_10 (by decide) four_ne_zero a (funext fun b => by simpa using congrFun z b)
    have d₀ := left_ne_zero_of_smul (hd ▸ ne)
    exact ⟨right_ne_zero_of_smul (hc ▸ ne), d⁻¹ * c, mul_ne_zero (inv_ne_zero d₀) (left_ne_zero_of_smul (hc ▸ ne)),
      by rw [mul_smul, ← hc, hd, inv_smul_smul₀ d₀]⟩
  choose ne c c₀ hc using factor
  let β (l a : V (Fin g)) : ℂ := Real.pi * (relIndexIdentity H (mapsToIdentity Ω a) (mapsToIdentity Ω l) + relIndexIdentity H (mapsToIdentity Ω l) (mapsToIdentity Ω l) / 2) -
    Real.pi * Complex.I * (16 * sym a l)
  have hβ (l) : Continuous (β l) := by
    simp only [β, sym, relIndexIdentity, ← hP]
    fun_prop
  have mult {l} (hl : j l = 0) (a) : c (a + 4 • l) = Complex.exp (β (4 • l) a) * c a := by
    have e := hc (a + 4 • l)
    rw [q₁ _ (by rw [map_nsmul, hl, smul_zero]), period l hl, hc, smul_smul, smul_smul] at e
    rw [Complex.exp_sub, div_mul_eq_mul_div, eq_div_iff (Complex.exp_ne_zero _)]
    exact (smul_left_injective ℂ (ne _) e).symm
  refine aIdentity_46 (A := B) (A' := constantCoeffEqAdd g) (mul_ne_zero four_ne_zero m₀) (fun i i' => ?_) ▸ pair
  have key := subIdentity_73 (continuousInProof_13 hu hw ne hc) c₀ (hβ _) (hβ _) (mult (hm _ (subtypeMembership i')))
    (mult (hm _ (subtypeMembership i)))
  rw [mul_smul, mul_smul, hB]
  generalize 4 • m • powIdentity_2 g i = x at key
  generalize 4 • m • powIdentity_2 g i' = y at key
  have zero (a : V (Fin g)) : sym 0 a = 0 ∧ relIndexIdentity H (mapsToIdentity Ω 0) (mapsToIdentity Ω a) = 0 := ⟨by simp [sym], by simp [← hP, relIndexIdentity]⟩
  simp only [β, zero, SpanBoundArithmeticActionCondition.symIdentity_4 (a := y) (b := x), StarDotProductStarTwoStepInductionTheory.starRingEndIdentity wIdentity_2 (mapsToIdentity Ω x) (mapsToIdentity Ω y)] at key
  replace key := congrArg Complex.im key
  refine mul_left_cancel₀ Real.pi_ne_zero ?_
  change _ = Real.pi * (16 * sym x y)
  simp at key
  linarith

end

open ThetaCharacteristics.K Matrix GaloisIsCommMonObjOfIsProperOfTheory

variable {K : snocLast} [NumberField K] {A B : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {g q k m m' : ℕ} {F : AlgebraicNumbersChartOpensComplex A e g}
  {F' : AlgebraicNumbersChartOpensComplex B e g} {Y : SubgroupRingAutCoverCoverData g q m (Pt A (e.comp (algebraMap K AlgebraicNumbers))) (submoduleMatrix_2 (e '' K))}
  {Y' : SubgroupRingAutCoverCoverData g q m' (Pt B (e.comp (algebraMap K AlgebraicNumbers))) (submoduleMatrix_2 (e '' K))}

theorem AlgebraicNumbersChartOpensComplex.IsThetaGenEvalIdentityActionData.lawInProof (h : F.IsThetaGenEvalIdentityActionData Y) {N T E χ}
    (map : ∀ a, Y.cover.map a = F.exp (N *ᵥ mapsToIdentity Y.cover.Ω a)) (form : F.IsFormImpl Y.cover.Ω N T E) (hχ : AlgebraicNumbersCondition_2 χ)
    (s : DualCondition K) : ComplexCondition (F.law s) (χ s) E E := by
  obtain ⟨⟨N', hN', map'⟩, mor⟩ := h
  have t : ThetaConstants.repEqZero.subringInProof_7 (ThetaConstants.repEqZero.comapIffValuation A) Y.cover.Ω Y.cover.map := ⟨F.dim_eq, Y.cover.pNeEval,
    ⟨fun a z => ComplexTori.T.addSubgroupIff.2 (Y.cover.integral a z), q, Y.cover.ne_zero, fun l hl =>
      (ComplexTori.T.addSubgroupIff.1 hl).elim fun l' k => k ▸ Y.cover.exponent l'⟩, _, F.parameter, F.exp, N',
    ⟨F.parameterExp.1, F.parameterExp.2, F.parameterExp.3, F.parameterExp.4⟩, hN', map'⟩
  obtain ⟨φ, ga, hKeyActionIdentity, key⟩ := actionIdentity t
  obtain ⟨σ, hσ⟩ := ComplexTori.T.existsRingAut_2 e s.1
  have fix : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, s.2 z hz]
  choose L hL using fun b : toLexInProof (Fin g) 4 => Y.evalIffGtMul.isOfFinOrderEqIntermediateField_2 (t := mvPolynomialEqAeval b) fun y hy => by
    obtain ⟨l, rfl⟩ := Y.cover.integral y hy
    rw [SpanBoundArithmeticActionCondition.wittVectorIdentity, smul_smul, SpanBoundArithmeticActionCondition.symIdentity, SpanBoundArithmeticActionCondition.symEqSub]
    generalize (SpanBoundArithmeticActionCondition.up b).1 ⬝ᵥ l.2 - (SpanBoundArithmeticActionCondition.up b).2 ⬝ᵥ l.1 = n
    exact ⟨4 * n, by push_cast; ring⟩
  have pair := wIdentityPair ga fix (w := fun a b => ∑ i, σ (L b i) * Y.ψ i (4 • a))
    (continuous_pi fun b => continuous_finsetSum _ fun i _ => continuous_const.mul
      ((Y.evalIffGtMul.isTheta i).1.continuousInProof.comp (continuous_nsmul 4)))
    (fun l hl a => funext fun b => by
      rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_left_comm, ← congrFun ((Y.evalIffGtMul.isTheta i).2 l hl) (4 • a), algebraicIndependentEqZero, ← mul_assoc (ex _), ← SpanBoundArithmeticActionCondition.addEqMul,
        smul_add, smul_smul, symIdentity_23, symIdentity_18, symIdentity_18, SpanBoundArithmeticActionCondition.symIdentity_4 (a := l),
        SpanBoundArithmeticActionCondition.mulOneMulRightCancelEq (t := 0) 0 (by push_cast; ring), SpanBoundArithmeticActionCondition.oneIdentity, one_mul]
      rfl)
    fun a a' ha => by
      obtain ⟨c, hc⟩ := Y.conjugate ⟨σ, subgroupInProof_3.J.MatrixFrameConeData.rangeIdentity_2 fix⟩ a a' (.trans (Pt.ext ((mor _ _).trans (hKeyActionIdentity _ _).symm)) ha)
      refine ⟨c, funext fun b => ?_⟩
      rw [ThetaCharacteristics.K.inlIdentity, hL, Nat.cast_smul_eq_nsmul, smul_smul, smul_smul, dotProduct, map_sum, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_mul, mul_left_comm]
        exact congrArg _ (hc i)
  refine lawInProof_2 fun n => (matrixLaw (T := T.toLinearMap) hχ hσ
    (fun x => (map _).trans (congrArg F.exp (form.linear x))) form.form (fun x y => ?_)
    (key σ ⟨s.1, s.2⟩ _ hσ pair) n).imp fun _ h => h.2
  rw [show (16 • E).map ((↑) : ℤ → ℝ) = (16 : ℝ) • E.map (↑) from ext fun a b => Int.cast_mul 16 (E a b), smul_mulVec,
    dotProduct_smul, ← form.form]
  rfl

end ExplicitAbelianVarieties
