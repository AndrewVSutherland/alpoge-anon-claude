import P.ExplicitAbelianVarieties.Polarizations.LinearEquivSumArrowLequivProdArrow
import P.ExplicitAbelianVarieties.Polarizations.IffLinearIndependentSubmodule
import P.ExplicitAbelianVarieties.ThetaHeightBounds.Trace
import P.ExplicitAbelianVarieties.ThetaHeightBounds.ValuationIdentityLogHeight
import P.ExplicitAbelianVarieties.ThetaConstants.ReducedImOfRealMul

namespace ExplicitAbelianVarieties

open MvPolynomial Height ModelTranscendentalCondition IsLeftHeightTheory Module NumberField

section
variable {K : Type} [Field K] [NumberField K] {i : K →+* ℂ} {A M ι σ : Type} [Fintype ι] [Fintype σ]
    [DecidableEq σ] {p : A → ι → ℂ} {t : M → A}
  {x : M → ι → K} {f : σ → ι} {D k : ℕ}

omit [Fintype ι] in
private theorem evalRenameCommonGt (common : MvPolynomialIsHomogeneousCondition_12 p) {κ : Type} (φ : κ → ι) :
    MvPolynomialIsHomogeneousCondition_12 fun a => p a ∘ φ := fun τ _ H hH => by
  simpa only [eval_rename] using common τ (fun s => rename φ (H s)) fun s =>
    ⟨(hH s).1.imp fun _ h => h.rename_isHomogeneous, by simpa only [eval_rename] using (hH s).2⟩

omit [Fintype ι] in
private theorem evalNeLogHeight_2 [Finite ι] [Nonempty σ] (common : MvPolynomialIsHomogeneousCondition_12 p)
    (free : ∀ (Q : MvPolynomial σ ℂ) n, Q.IsHomogeneous n → (∀ a, eval (p a ∘ f) Q = 0) → Q = 0)
    (dependent : ∀ φ : Option σ → ι, ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous D ∧ ∀ a,
      eval (p a ∘ φ) Q = 0)
    (addSubgroupInProof_4 : ∀ m, IdealSpanCondition i (x m) (p (t m)))
    (dense : ∀ Q : MvPolynomial ι ℂ, Q.IsHomogeneous D → (∀ m, eval (p (t m)) Q = 0) → ∀ a,
      eval (p a) Q = 0)
    {μ : ℝ} (μ₀ : 0 ≤ μ) (low : ∀ m, logHeight (x m) ≤ μ) (b : ι) :
    ∃ v : (Fin D → Option σ) → K, (∀ a, eval (p a) (map i (kerEqIdeal f b v)) = 0) ∧
      (b ∉ Set.range f → ∃ a, eval (p a) (map i (pderiv b (kerEqIdeal f b v))) ≠ 0) ∧ (∃ m, v m = 1) ∧
      logHeight v ≤ (Fintype.card σ + 1) ^ D *
        ((Fintype.card σ + 1) ^ D * finrank ℚ K + D * μ) := by
  have := Fintype.ofFinite ι
  let φ : Option σ → ι := fun o => o.elim b f
  obtain ⟨Q, LatticeSubmoduleCondition, hQ, hvImpl⟩ := dependent φ
  obtain ⟨R, hR, hw, hs⟩ :=
    evalNeZero_9 (evalRenameCommonGt common φ) (Classical.arbitrary σ) free _ Q LatticeSubmoduleCondition
    hQ hvImpl
  obtain ⟨v, v1, v2, v3, gLePow⟩ := evalLeCard i (q := fun a => p a ∘ φ) (t := t)
    (x := fun m => x m ∘ φ) μ₀ (fun m => (addSubgroupInProof_4 m).imp fun c hc =>
      ⟨hc.1, congrArg (· ∘ φ) hc.2⟩)
    (fun m => (logHeight_comp_le _ _).trans (low m))
    (fun ρ hρ a => by
      simpa [kerEqIdeal, φ] using dense (kerEqIdeal f b ρ) (isHomogeneousInProof_4 b ρ)
        (fun m => by simpa [kerEqIdeal, φ] using hρ m) a) hR hw hs
  have e : map i (kerEqIdeal f b v) = rename φ (∑ m, C (i (v m)) * ∏ j, X (m j)) := by
    simp only [kerEqIdeal, φ, map_sum, map_mul, map_prod, map_C, map_X, rename_C, rename_X]
  refine ⟨v, fun a => ?_, fun hb => ?_, v3, by simpa using gLePow⟩
  · rw [e, eval_rename]
    exact v1 a
  · simp only [← pderiv_map, e, φ, evalIdentity_59 hb]
    exact v2

private theorem rangeIdentity_313 (common : MvPolynomialIsHomogeneousCondition_12 p)
    (free : ∀ (Q : MvPolynomial σ ℂ) n, Q.IsHomogeneous n → (∀ a, eval (p a ∘ f) Q = 0) → Q = 0)
    (addSubgroupInProof_4 : ∀ m, IdealSpanCondition i (x m) (p (t m)))
    (dense : ∀ j ≤ k + Fintype.card ι * D, ∀ Q : MvPolynomial ι ℂ, Q.IsHomogeneous j →
      (∀ m, eval (p (t m)) Q = 0) → ∀ a, eval (p a) Q = 0)
    {E : ι → MvPolynomial ι K} (hE : ∀ b, (E b).IsHomogeneous D)
    (h0 : ∀ b ∉ Set.range f, ∃ a, eval (p a) (map i (E b)) ≠ 0) (r : ℕ) :
    IsLeftHeightTheory.OverValuationCondition_2 r k f {y | ∃ m, y = x m ∧ ∀ b ∉ Set.range f, eval y (E b) ≠ 0} := by
  classical
  intro S hS h
  have key : ∀ (Q : MvPolynomial σ K) (j : ℕ), j ≤ k → Q.IsHomogeneous j →
      (∀ u ∈ (· ∘ f) '' {y | ∃ m, y = x m ∧ ∀ b ∉ Set.range f, eval y (E b) ≠ 0}, eval u Q = 0) →
        Q = 0 := by
    intro Q j hj hQ hz
    by_contra LatticeSubmoduleCondition
    let s : Finset ι := Finset.univ.filter (· ∉ Set.range f)
    have hG : (rename f Q * ∏ b ∈ s, E b).IsHomogeneous (j + ∑ _b ∈ s, D) :=
      hQ.rename_isHomogeneous.mul (IsHomogeneous.prod _ _ _ fun b _ => hE b)
    have hle : j + ∑ _b ∈ s, D ≤ k + Fintype.card ι * D := by
      rw [Finset.sum_const, smul_eq_mul]
      exact add_le_add hj (Nat.mul_le_mul_right D (Finset.card_le_univ s))
    have h1 := dense _ hle _ (hG.map i) fun m => ((addSubgroupInProof_4 m).evalEqZero_9 hG).2 (by
      rw [map_mul, map_prod, mul_eq_zero, eval_rename]
      refine or_iff_not_imp_right.2 fun hp => hz _ ⟨x m, ⟨m, rfl, fun b hb => ?_⟩, rfl⟩
      exact Finset.prod_ne_zero_iff.1 hp b (Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩))
    obtain ⟨a, ha⟩ := common (Option s)
      (fun o => map i (o.elim (rename f Q) fun b => E b)) fun o => by
        rcases o with _ | b
        · refine ⟨⟨j, hQ.rename_isHomogeneous.map _⟩, not_forall.1 fun hq => LatticeSubmoduleCondition ?_⟩
          refine map_injective _ i.injective ((free _ j (hQ.map _) fun a =>
            ?_).trans (map_zero _).symm)
          rw [← eval_rename, ← map_rename]
          exact hq a
        · exact ⟨⟨D, (hE b).map _⟩, h0 b (Finset.mem_filter.1 b.2).2⟩
    have h2 := h1 a
    rw [map_mul, map_mul, map_prod, map_prod] at h2
    exact mul_ne_zero (ha none) (Finset.prod_ne_zero_iff.2 fun b hb => ha (some ⟨b, hb⟩)) h2
  by_contra! hNeInProof
  choose! w hw using fun H hH => (h H hH).2
  refine Finset.prod_ne_zero_iff.2 (fun H hH => (h H hH).1) (MvPolynomial.funext fun y => ?_)
  rw [map_zero]
  refine IsWeightedHomogeneousSingleCondition.evalEqZero_24 (T := Set.univ) (fun Q j hj hQ hz u _ => by
    rw [key Q j hj hQ hz, map_zero])
    ⟨_, IsWeightedHomogeneous.prod S _ w hw⟩ ((totalDegree_finsetProd _ _).trans hS) (fun u hu =>
      ?_)
    (fun j l => y (j, l)) fun _ => trivial
  choose y' hy' hu using hu
  obtain ⟨H, hH, hz⟩ := hNeInProof y' hy'
  rw [map_prod]
  refine Finset.prod_eq_zero hH ?_
  simpa only [← hu, Function.comp_apply] using hz

end

theorem mulLeFinrank {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_3 e C) {K : Type}
    [Field K] [NumberField K]
    (i : K →+* ℂ) {A M ι : Type} [Fintype ι] {g n r D : ℕ}
    {p : A → ι → ℂ} (T : A → Matrix ι (Option (Fin g)) ℂ) (common : MvPolynomialIsHomogeneousCondition_12 p)
    (kernel : ∀ j (Q : MvPolynomial ι ℂ), Q.IsHomogeneous j → (∀ a, eval (p a) Q = 0) →
      ∀ a j, ∑ b, eval (p a) (pderiv b Q) * T a b j = 0) (rank : ∀ a, matrixGt (T a) ≠ 0)
    (dependent : ∀ f : Option (Option (Fin g)) → ι, ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.IsHomogeneous D ∧
      ∀ a, eval (p a ∘ f) Q = 0) (hι : Fintype.card ι ≤ n) (hD : D ≤ n) (hg : g ≤ n) {t : M →
        A} {x : M → ι → K}
    (addSubgroupInProof_4 : ∀ m, IdealSpanCondition i (x m) (p (t m)))
    (dense : ∀ j ≤ boundInProof e n r + n * n, ∀ Q : MvPolynomial ι ℂ, Q.IsHomogeneous j →
      (∀ m, eval (p (t m)) Q = 0) → ∀ a, eval (p a) Q = 0) {η μ : ℝ} (μ₀ : 0 ≤ μ) (low : ∀ m,
        logHeight (x m) ≤ μ)
    (completionIdentity : ∀ m π, IdealSpanCondition i π (matrixGt (T (t m))) → η + (g + 1) * logHeight (x m) ≤ logHeight π) :
    r * η ≤ formInProof_2 n * (μ + finrank ℚ K) +
      (∑ m ∈ Finset.range (boundInProof e n r),
        C m (finrank ℚ K) : ℕ) * (1 + Real.log |(discr K : ℝ)|) := by
  classical
  obtain ⟨f, free⟩ := qEqZero T common kernel fun a => Function.ne_iff.1 (rank a)
  choose ρ realInProof_37 impCastHomEq hPowEqOne_3 hLeTransIdentity_14 using evalNeLogHeight_2 common free dependent addSubgroupInProof_4
    (dense D (hD.trans ((Nat.le_mul_self n).trans (Nat.le_add_left _ _)))) μ₀ low
  have inj : Function.Injective f := fun l j o => X_injective (R := ℂ) (sub_eq_zero.1 (free _ 1
    ((isHomogeneous_X ℂ l).sub (isHomogeneous_X ℂ j)) fun a => by simp [o]))
  have hpowImpl : (g + 2) ^ D ≤ (n + 2) ^ n :=
    (Nat.pow_le_pow_left (by omega) D).trans (Nat.pow_le_pow_right (by omega) hD)
  have hZImpl : Fintype.card (ι × (Fin D → Option (Option (Fin g)))) ≤ n * (n + 2) ^ n := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_option,
      Fintype.card_fin,
      Fintype.card_fin]
    exact Nat.mul_le_mul hι hpowImpl
  have hRangeBase := Nat.mul_le_mul_left r hι
  have key := mulLeCard_3 (n := n * (n + 2) ^ n + r * n + r + n + 1) (r := r) (R := existsMvPolynomialAeval_3 D f)
    (z := fun s : _ × _ => ρ s.1 s.2) (η := η) h inj (by omega) (by
      omega) (fun b _ => isLeftInProof (by omega) b) μ₀
    (fun y hy => ?_) (rangeIdentity_313 (D := D - 1) common free addSubgroupInProof_4
      (fun j hj => dense j (hj.trans (Nat.add_le_add_left (Nat.mul_le_mul hι (by omega)) _)))
      (fun b => (isHomogeneousInProof_4 b (ρ b)).pderiv) impCastHomEq r)
  · have hz : logHeight (fun s : _ × _ => ρ s.1 s.2) ≤
        (n * ((n + 2) ^ n * ((n + 2) ^ n + n)) : ℕ) * (μ + finrank ℚ K) := by
      refine ((ModelTranscendentalCondition.logHeightBound_26 ρ hPowEqOne_3).trans (Finset.sum_le_sum fun b _ =>
        hLeTransIdentity_14 b)).trans ?_
      have h1 : ((Fintype.card (Option (Fin g)) : ℝ) + 1) ^ D ≤ (n + 2) ^ n := by
        rw [Fintype.card_option, Fintype.card_fin]
        exact_mod_cast hpowImpl
      have h2 : (D : ℝ) ≤ n := Nat.cast_le.2 hD
      have h3 : (Fintype.card ι : ℝ) ≤ n := Nat.cast_le.2 hι
      have h4 : (0 : ℝ) ≤ (n + 2) ^ n := by positivity
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      push_cast
      rw [mul_assoc, mul_assoc]
      gcongr
      nlinarith [mul_nonneg h4 μ₀, mul_le_mul_of_nonneg_right h2 μ₀, n.cast_nonneg (α := ℝ)]
    have h5 := mul_le_mul (add_le_add_left (Nat.cast_le (α := ℝ).2 hZImpl) 1) hz (logHeight_nonneg _)
      (by positivity)
    rw [boundInProof, formInProof_2]
    push_cast at key h5 ⊢
    linarith
  · obtain ⟨m, rfl, hs⟩ := hy
    simp only [pderivGt_3]
    have h1 (b) (hb : b ∉ Set.range f) :
        eval (x m) (kerEqIdeal f b (ρ b)) = 0 ∧ eval (x m) (pderiv b (kerEqIdeal f b (ρ b))) ≠ 0 :=
      ⟨((addSubgroupInProof_4 m).evalEqZero_9 (isHomogeneousInProof_4 b (ρ b))).1 (realInProof_37 b _), hs b hb⟩
    refine ⟨rangeValuationIdentityGt h1, low m, fun v hvImpl => ?_⟩
    rw [Fintype.card_option, Fintype.card_fin, Nat.cast_add_one]
    refine completionIdentity m _ ?_
    obtain ⟨κ, hκ, hp⟩ := addSubgroupInProof_4 m
    have h2 := submatrixIdentity_8 i hκ h1 hvImpl (T (t m)) fun b _ j => by
      rw [← hp, ← pderivGt_2]
      exact kernel D _ ((isHomogeneousInProof_4 b (ρ b)).map _) (realInProof_37 b) _ j
    exact ⟨_, fun o => rank (t m) (h2.trans (by rw [o, zero_smul])), h2⟩

end ExplicitAbelianVarieties

section

open ExplicitBounds ExplicitBounds.AbelianVarietyImpl ExplicitBounds.RingAutContinuousTheory ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Module

open Polynomial IntermediateField in
private theorem fLeFinrank (F : intermediateFieldAlgebraicClosure_2) [NumberField F] :
    ∃ (L : intermediateFieldAlgebraicClosure_2) (_ : NumberField L) (_ : IsGalois ℚ L), F ≤ L ∧
      finrank ℚ L ≤ (finrank ℚ F).factorial := by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ F
  have int : IsIntegral ℚ α := .of_finite ℚ α
  have sep := (minpoly.irreducible int).separable
  have := adjoin_rootSet_isSplittingField
    (IsAlgClosed.splits ((minpoly ℚ α).map (algebraMap ℚ algebraicClosureInProof)))
  have := IsSplittingField.finiteDimensional (adjoin ℚ ((minpoly ℚ α).rootSet algebraicClosureInProof))
    (minpoly ℚ α)
  have : Fact ((minpoly ℚ α).map (algebraMap ℚ algebraicClosureInProof)).Splits := ⟨IsAlgClosed.splits _⟩
  refine ⟨adjoin ℚ ((minpoly ℚ α).rootSet algebraicClosureInProof), {}, .of_separable_splitting_field sep, ?_,
    ?_⟩
  · refine (lift_top ℚ F).ge.trans ?_
    rw [← hα, lift_adjoin_simple, adjoin_simple_le_iff]
    exact subset_adjoin _ _ ((mem_rootSet_of_ne (minpoly.ne_zero int)).2
      (minpoly.aeval_algHom _ F.val α))
  · rw [(IsSplittingField.algEquiv _ (minpoly ℚ α)).toLinearEquiv.finrank_eq,
      ← Polynomial.Gal.card_of_separable sep]
    refine (Nat.card_le_card_of_injective _
      (Polynomial.Gal.galActionHom_injective _ algebraicClosureInProof)).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, card_rootSet_eq_natDegree sep this.1]
    exact Nat.factorial_le (minpoly.natDegree_le α)

variable {K : intermediateFieldAlgebraicClosure_2} [NumberField K] {A : IrredInlCondition K} {e : algebraicClosureInProof →+* ℂ} {g k N : ℕ}
    {Ω : Matrix (Fin g) (Fin g) ℂ}
  {j : FinInProof (Fin g) →+ IsAlgClosedValuationPrimesCondition.algebraMapAlgebraicClosure A e}

theorem valuationIdentityIdentity_32 (t : IsAlgClosedValuationPrimesCondition.MatrixDimKerPullbackData A Ω j) (k₀ : k ≠ 0) (exponent : ∀ l,
    j (k • explicitBounds_2 l) = 0) (N₀ : N ≠ 0) (h8Impl : 8 ∣ N) :
    ∃ (L : intermediateFieldAlgebraicClosure_2) (_ : NumberField L) (_ : IsGalois ℚ L), K ≤ L ∧
      finrank ℚ L ≤ (((4 * N ^ 2 * k) ^ (2 * g)).factorial * finrank ℚ K * 16).factorial ∧
      ∀ (σ : RingAut ℂ) (hσ : ∀ z ∈ K, σ (e z) = e z), (∀ z ∈ L, σ (e z) = e z) → ∀ a a',
        ExplicitBoundsCondition_3 a →
        IsAlgClosedValuationPrimesCondition.explicitBoundsAbelianVariety_2 A hσ (j a) = j a' → ∃ t : ℂ,
          σ ∘ valuationIdentity_4 N Ω ((N : ℝ) • a) = t • valuationIdentity_4 N Ω ((N : ℝ) • a') := by
  have s := t.sg
  obtain ⟨ε, hε⟩ := CompletionCondition.existsXIdentity e
  obtain ⟨_, _, X, π, factorialBoundIdentity, rfl, hπ⟩ := IsAlgClosedValuationPrimesCondition.existsNumberField_5 t hε
  have T₀ : 4 * N ^ 2 * k ≠ 0 := by positivity
  have fin := nsmulAddMonoidHomInProof_2 explicitBoundsAbelianVariety A T₀
  obtain ⟨L₁, _, le₁, logInProof_16, hSpecMapEqCover_2⟩ := BotLtDvdMulTheory.yIdentity_2
    (DistribMulAction.toAddMonoidEnd (algebraicClosureInProof_2 K) (AlgebraMapCarrier A))
      fin (explicitBoundsAbelianVariety _ A _ T₀).2.le (pIdentity_5 fin)
  obtain ⟨L₂, _, le₂, root, logSubmatrixDet, -⟩ :=
    BotLtDvdMulTheory.zIdentity_5 (K := L₁) (ζ := ε (1 / 8)) (N := 16) (by decide)
    (e.injective (by rw [map_pow, hε, map_one, ← zpow_natCast, ← expIdentity_17,
      expIdentity_9 (t      := 0) 1 (by push_cast; ring), expEqOne]))
  obtain ⟨L, _, _, hToNNRealIdentity, hYIdentityPowLePowRight⟩ := fLeFinrank L₂
  rw [t.dim] at logInProof_16
  refine ⟨L, ‹_›, ‹_›, le₁.trans (le₂.trans hToNNRealIdentity), hYIdentityPowLePowRight.trans (Nat.factorial_le
    (logSubmatrixDet.trans (Nat.mul_le_mul_right _ logInProof_16))), fun σ hσ hL a a' r p => ?_⟩
  obtain ⟨γ, hγ⟩ := existsAlgebraicClosure e hσ
  replace hL (z) (m : z ∈ L₂) : γ.1 z = z := e.injective ((hγ z).symm.trans (hL z (hToNNRealIdentity m)))
  have inj := injectiveInProof_10 A (i := algebraMap K algebraicClosureInProof) e rfl
  have act (Q : AlgebraMapCarrier A) :
    IsAlgClosedValuationPrimesCondition.explicitBoundsAbelianVariety_2 A hσ (AdditiveOverSpecCarrier_2.toFunAdditive A e rfl Q) = AdditiveOverSpecCarrier_2.toFunAdditive A e rfl (γ • Q) :=
    (IsAlgClosedValuationPrimesCondition.hIdentity_4 rfl _ _ (algebraMapIdentity_74 hσ) Q).trans
      (IsAlgClosedValuationPrimesCondition.hIdentity_4 (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm
  have fix {n : ℕ} (d : n ∣ 4 * N ^ 2 * k) (Q : AlgebraMapCarrier A) (h : n • Q = 0) : γ • Q = Q :=
    (hSpecMapEqCover_2 γ).1 (fun z m => hL z (le₂ m)) Q (d.elim fun c q => by rw [q, mul_nsmul, h, nsmul_zero])
  have zero (a) (h : a ∈ submoduleInProof_55 _) : π (k • a) = 0 :=
    inj ((addSubgroupIff_4.1 (addSubgroupIffSubmodule_4.2 h)).elim fun l q => by
    rw [map_nsmul, map_nsmul, hπ, q, ← map_nsmul, exponent, map_zero])
  obtain ⟨c, θ, minpolyIdentity, law⟩ := (factorialBoundIdentity.minpolyIdentityLinearMapGt k₀ zero).existsSubmoduleConditionSubmodule
  obtain ⟨a, rfl⟩ := xIdentity_11 r
  obtain ⟨n, n₀, q⟩ := mNeSubmodule a
  obtain ⟨U, ⟨-, u₁⟩, lamSubmodule⟩ :=
    law γ (factorialBoundIdentity.submoduleConditionGt_2 k₀ zero (hL _ root) (fix (Nat.mul_dvd_mul_right
    ((h8Impl.trans (dvd_pow_self N two_ne_zero)).mul_left 4) k))) (4 * N ^ 2 * n) (by positivity)
  replace lamSubmodule : ∀ a, (4 * N ^ 2 * n) • a ∈ submoduleInProof_55 _ → γ • π a = π (U a) :=
    fun a h => lamSubmodule a h ()
  have matrixInProof_21 := X.avImpl.matrixInProof_21 2 le_rfl
  have up {m n : ℕ} {a : ExplicitBoundsCarrier (Fin g)} (d : m ∣ n) (h : m • a ∈ submoduleInProof_55 _) :
    n • a ∈ submoduleInProof_55 _ :=
    d.elim fun c q => by rw [q, mul_nsmul]; exact nsmul_mem h c
  have one (a) (h : (4 * N ^ 2) • a ∈ submoduleInProof_55 _) : U a - a ∈ submoduleInProof_55 _ :=
    factorialBoundIdentity.ker.1 (by
    rw [AddMonoidHom.mem_ker, map_sub, ← lamSubmodule a (up (dvd_mul_right _ _) h),
      fix dvd_rfl _ (by rw [← map_nsmul, mul_nsmul, zero _ h]), sub_self])
  have c₀ : c ≠ 0 := (algebraicClosureNeZero minpolyIdentity 0).elim fun _ => left_ne_zero_of_mul
  have val (m a b) :
    subalgebraOpens_2 m X.Ω (explicitBounds_6 a) b = c * e (explicitBounds_24 m ε θ a b) := by
    rw [← expEqSubalgebraOpens, explicitBounds_24, explicitBounds_24, map_mul, minpolyIdentity.ex, minpolyIdentity.polynomialMvPolynomial,
      mul_left_comm]
  replace q := up (dvd_mul_left n (4 * N ^ 2)) q
  have key (b) :
    σ (subalgebraOpens_2 N X.Ω (explicitBounds_6 a) b) = σ c / c * subalgebraOpens_2 N X.Ω
    (explicitBounds_6 (U a)) b := by
    obtain ⟨y, y₁, y₂, y₃⟩ :=
      addIdentity_126 matrixInProof_21 N₀ (fun x h => one x (up ⟨2, by
        ring⟩ h)) (submoduleMembership_13 N₀ b)
    have rNeEval := up (n := 4 * N ^ 2 * n) ⟨4 * N * n, by ring⟩ (submoduleMembership_13 N₀ b)
    have matrixInProof_10 : (4 * N ^ 2 * n) • N • a ∈ submoduleInProof_55 _ := by rw [smul_comm]; exact nsmul_mem q N
    have valuationLtOne_3 := (expGt_2 s one_ne_zero).mapsToIdentity (N • U a + explicitBounds_9 b) y y₁
    beta_reduce at valuationLtOne_3
    rw [minpolyIdentity.polynomialMvPolynomial, minpolyIdentity.polynomialMvPolynomial, mul_left_comm, mul_right_inj' c₀, ← hε, ← map_mul, e.injective.eq_iff] at valuationLtOne_3
    rw [val, val, map_mul, hγ, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ c₀,
      explicitBounds_24, explicitBounds_24, map_mul γ.1,
      (u₁ _ rNeEval).2 _ matrixInProof_10, (u₁ _ (by rw [smul_add]; exact add_mem matrixInProof_10 rNeEval)).1, map_add, map_nsmul, y₂,
        ← add_assoc, valuationLtOne_3,
      ← mul_assoc, ← matrixInProof_21.add, ← mul_one (ε (explicitBounds_7 (explicitBounds_9 b) _)), ← y₃,
        ← matrixInProof_21.add]
    congr 4
    simp only [explicitBounds_7, Prod.fst_add, Prod.snd_add, add_dotProduct,
      dotProduct_comm (N • U a).1,
      dotProduct_comm (N • U a).2]
    ring
  obtain ⟨l, hl⟩ := addSubgroupIff_4.1 (t.ker.1 (show j (explicitBounds_6 (U a) - a') = 0 by
    rw [map_sub, ← p, ← hπ, ← hπ, act, lamSubmodule a q, sub_self]))
  rw [sub_eq_iff_eq_add'.1 hl, s.subalgebraOpensEqExp_2 (even_iff_two_dvd.2 (.trans (by
    decide) h8Impl))] at key
  refine ⟨σ c / c * expInProof_3 (N ^ 2 * explicitBounds a' (explicitBounds_2 l)), funext fun b => ?_⟩
  rw [Function.comp_apply, Pi.smul_apply, valuationIdentityIdentity_8 s, valuationIdentityIdentity_8 s,
    smul_eq_mul, mul_assoc]
  exact key b

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.DimCondition ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Module NumberField Height

variable {g k M : ℕ}

section
variable {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : UniformlyEncardCondition g k C Γ)

theorem UniformlyEncardCondition.algebraMapDistinct_5 {n : ℕ} (n₀ : n ≠ 0) :
    ∃ Y : UniformlyEncardCondition g (k * n) C Γ, Y.Ω = X.Ω ∧ Y.action = X.action ∧
    ∀ a, Y.map a = X.map ((n : ℝ)⁻¹ • a) := by
  have r₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
  have back (a : FinInProof (Fin g)) : n • (n : ℝ)⁻¹ • a = a := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ r₀]
  have down (a : FinInProof (Fin g)) (h : X.map ((n : ℝ)⁻¹ • a) = 0) : X.map a = 0 := by
    rw [← back a, map_nsmul, h, smul_zero]
  refine ⟨⟨X.Ω, X.map.comp (LinearMap.lsmul ℝ _ (n : ℝ)⁻¹).toAddMonoidHom, X.action, X.pNeEval,
    mul_ne_zero X.ne_zero n₀, fun y => ?_, fun a h => ?_, fun l => ?_, fun σ => ?_⟩, rfl, rfl,
      fun _ => rfl⟩
  · obtain ⟨a, rfl⟩ := X.surjective y
    exact ⟨(n : ℝ) • a, congrArg X.map (inv_smul_smul₀ r₀ a)⟩
  · obtain ⟨l, hl⟩ := X.integral _ h
    exact ⟨(n : ℤ) • l, by
      rw [explicitBoundsEq, ← hl, Int.cast_natCast]; exact (smul_inv_smul₀ r₀ a).symm⟩
  · refine (congrArg X.map ?_).trans (X.exponent l)
    change (n : ℝ)⁻¹ • (k * n) • explicitBounds_2 l = _
    rw [mul_smul, smul_comm, smul_comm _ n, back]
  · obtain ⟨F, differentiableAtGtTop, period, law⟩ := X.conjugate σ
    refine ⟨F, differentiableAtGtTop, fun l h => period l (down l h), fun m m₀ => ?_⟩
    obtain ⟨U, d, h⟩ := law m m₀
    refine ⟨U, d, fun a o => ⟨?_, (h a (down _ o)).2.1, fun b q =>
      (h a (down _ o)).2.2 b (down _ q)⟩⟩
    exact (h ((n : ℝ)⁻¹ • a) ((congrArg X.map (smul_comm _ _ _)).trans o)).1.trans
      (congrArg X.map (U.map_smul _ _))

theorem UniformlyEncardCondition.addSubgroupEqZero {u : (Fin g → ℂ) → C} (map : ∀ a, X.map a = u (explicitBounds_3 X.Ω a)) :
    (∀ z, u z = 0 → z ∈ addSubgroupInProof_3 X.Ω) ∧ ∀ z ∈ addSubgroupInProof_3 X.Ω, k • u z = 0 := by
  have powEqU (m : ComplexCarrier g → ℤ) :
      explicitBounds_3 X.Ω (explicitBounds_2 (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j =>
        (m j : ℂ) := by
    simp [fromCols_mulVec, explicitBounds_3]
    rfl
  refine ⟨fun z o => ?_, ?_⟩
  · obtain ⟨P, hP⟩ := X.pNeEval.existsToFunMapAdd
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, ((congrFun hP _).trans (powEqU (Sum.elim l.1 l.2))).symm⟩
  · rintro _ ⟨m, rfl⟩
    refine (congrArg (fun v => k • u v) (powEqU m)).symm.trans ?_
    rw [← map, ← map_nsmul, X.exponent]

private theorem UniformlyEncardCondition.evalIdentityIdentity_34 (M₀ : M ≠ 0) (d : 16 * k ∣ M) (κ : ℂ) :
    {z | ∃ b x, X.map (M • x) = 0 ∧ z = κ * X.evalIdentity_10 b x}.Finite := by
  have pos : 0 < 2 * M ^ 2 := by positivity
  have one : expInProof_3 (1 / M ^ 2) ^ (2 * M ^ 2) = 1 := by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [← zpow_natCast, ← expIdentity_17, expIdentity_9 (t := 0) 1 (by push_cast; field_simp; ring),
      expEqOne]
  refine (((Polynomial.nthRoots (2 * M ^ 2) (1 : ℂ)).toFinset.finite_toSet.image2
    (fun u r => κ * (u * intermediateFieldInProof_3 M X.Ω r)) Set.finite_univ).insert 0).subset ?_
  rintro _ ⟨b, x, hx, rfl⟩
  rcases X.evalIdentityIdentity_14 M₀ d b hx with v | ⟨n, r, v⟩
  · exact .inl (by rw [v, mul_zero])
  refine .inr ⟨expInProof_3 (1 / M ^ 2) ^ n, ?_, r, trivial, by rw [v]⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots pos, ← zpow_natCast,
    ← _root_.zpow_mul,
    mul_comm n, _root_.zpow_mul, zpow_natCast, one, _root_.one_zpow]

end

variable {K : intermediateFieldAlgebraicClosure_2} [NumberField K] {A : OverSpecGrpData K} {e : algebraicClosureInProof →+* ℂ}
    {F : AlgebraicNumbersChartOpensComplex A e g}
  {X : UniformlyEncardCondition g k (AdditiveOverSpecCarrier A (e.comp (algebraMap K algebraicClosureInProof))) (subgroupRingAut_2 (e '' K))}

omit [NumberField K] in
private theorem AlgebraicNumbersChartOpensComplex.ChartMvPolynomialChartAtSourceData.actionEqY_4 (c : F.ChartMvPolynomialChartAtSourceData X) {N : ℕ} (N₀ : N ≠ 0) :
    ∃ S : Finset algebraicClosureInProof,
    ∀ σ : subgroupRingAut_2 (e '' K), (∀ z ∈ S, σ.1 (e z) = e z) → ∀ y, N • y = 0 →
      X.action σ y = y := by
  obtain ⟨S, hS⟩ :=
    pIdentity_5 (s := {P | N • P = 0})
    (nsmulAddMonoidHomInProof_2 explicitBoundsAbelianVariety (IsAlgClosedValuationPrimesCondition.grpProper A) N₀)
  refine ⟨S, fun σ h y hy => ?_⟩
  obtain ⟨P, hP, rfl⟩ := F.distBound_37 N₀ hy
  obtain ⟨γ, hγ⟩ := existsRingAutAlgebraicNumbers e σ.1
  let s : explicitBoundsDimCondition K := ⟨γ, fun z m => e.injective ((hγ z).trans (σ.2 _ ⟨z, m, rfl⟩))⟩
  exact (c.actionIdentity_2 (γ := s) (fun z => (hγ z).symm) P).trans
    (congrArg _ (hS s (fun z m => e.injective ((hγ z).trans (h z m))) P hP))

theorem AlgebraicNumbersChartOpensComplex.ChartMvPolynomialChartAtSourceData.rangeGtIcc (c : F.ChartMvPolynomialChartAtSourceData X) (M₀ : M ≠ 0) (d : 16 * k ∣ M) :
    ∃ (B : ℕ) (κ ω : ℂ), κ ≠ 0 ∧ X.LowOrbitRangeActionData M B ω ∧ ∀ b, X.IsAlgebraicLowActionData M B (κ • X.evalIdentity_10 b) ∧
      ∀ σ : RingAut ℂ, σ ω = ω → ∀ x, X.map (M • x) = 0 →
        σ (κ * X.evalIdentity_10 b x) = κ * X.evalIdentity_10 b x := by
  obtain ⟨S, hS⟩ := c.actionEqY_4 (N := (16 * M) ^ 2) (by positivity)
  obtain ⟨N, hN, map⟩ := c.1
  obtain ⟨ker, exp⟩ := X.addSubgroupEqZero (u := fun z => F.exp (N *ᵥ z)) map
  obtain ⟨e', ε, _, _, Y, ρ, -, eq, -⟩ :=
    IsAlgClosedValuationPrimesCondition.inlInrDet_2 (A := IsAlgClosedValuationPrimesCondition.grpProper A) (u := F.exp) F.dim_eq
    ⟨F.parameterExp.1, F.parameterExp.2, F.parameterExp.3, F.parameterExp.4⟩ X.pNeEval hN X.ne_zero
    (fun z o => (ker z o).imp fun _ => Eq.symm) fun a => exp _ ⟨a, rfl⟩
  have minpolyIdentity := eq ▸ Y.minpolyIdentity
  have even : Even M := even_iff_two_dvd.2 (.trans (.mul_right (by decide) _) d)
  obtain ⟨b₀, n₀⟩ := Function.ne_iff.1 (intermediateFieldNeZero_4 X.pNeEval even M₀)
  have alg := fun b m x (m₀ : m ≠ 0) => X.isAlgebraicEvalIdentity M₀ d minpolyIdentity n₀ b (x := x) m₀
  have fin := X.evalIdentityIdentity_34 M₀ d (intermediateFieldInProof_3 M X.Ω b₀)⁻¹
  generalize hW :
    {z | ∃ b x, X.map (M • x) = 0 ∧ z = (intermediateFieldInProof_3 M X.Ω b₀)⁻¹ * X.evalIdentity_10 b x} = W at fin
  have : Finite (W ∪ e '' S : Set ℂ) := fin.union (S.finite_toSet.image e)
  let L := IntermediateField.adjoin ℚ (W ∪ e '' S)
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (h | ⟨z, -, rfl⟩)
    · obtain ⟨b, x, hx, rfl⟩ := hW.ge h
      exact (alg b M x M₀ hx).isIntegral
    · exact (((AlgebraicClosure.isAlgebraic ℚ).1 z).algHom e.toRatAlgHom).isIntegral)
  have : NumberField L := {}
  have mem {z} (h : z ∈ W ∪ e '' S) : z ∈ L := IntermediateField.subset_adjoin ℚ _ h
  have val {b x} (hx : X.map (M • x) = 0) : (intermediateFieldInProof_3 M X.Ω b₀)⁻¹ * X.evalIdentity_10 b x ∈ W :=
    hW.le ⟨b, x, hx, rfl⟩
  obtain ⟨ω, low, orbit, fix⟩ :=
    existsRangeRingAut (algebraMap L ℂ) (B := finrank ℚ L + (discr L).natAbs)
    le_self_add le_add_self
  generalize finrank ℚ L + (discr L).natAbs = B at low orbit
  obtain ⟨r, hr⟩ :=
    ((fin.preimage (f := algebraMap L ℂ) (algebraMap L ℂ).injective.injOn).image
    logHeight₁).bddAbove
  obtain ⟨H, hH⟩ := exists_nat_ge r
  refine ⟨B * 2 ^ B + 2 + B + H, (intermediateFieldInProof_3 M X.Ω b₀)⁻¹, ω, inv_ne_zero n₀, ⟨low.mono (Nat.cast_le.2 (by
    omega)),
    (Set.encard_le_encard (by
      rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans (orbit.trans (Nat.cast_le.2 (by omega))),
    fun σ u => hS σ fun z m => fix _ u ⟨_, mem (.inr ⟨z, m, rfl⟩)⟩⟩, fun b =>
      ⟨⟨alg b, fun x hx => ?_⟩,
    fun σ u x hx => fix σ u ⟨_, mem (.inl (val hx))⟩⟩⟩
  exact ⟨L, _, _, algebraMap L ℂ, ⟨_, mem (.inl (val hx))⟩, rfl,
    ((hr ⟨_, val hx, rfl⟩).trans hH).trans
    ((Nat.cast_le.2 le_add_self).trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (Nat.one_le_cast.2 finrank_pos)))⟩

end ExplicitAbelianVarieties

end
