import P.ExplicitAbelianVarieties.Polarizations.IffLinearIndependentSubmodule
import P.ExplicitAbelianVarieties.Polarizations.LogHeightBound

section

open ExplicitBounds ExplicitBounds.DimCondition ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open MvPolynomial Height Module

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)}
    {X : UniformlyEncardCondition g k C Γ} {ω : ℂ}
  {ψ : ι → FinInProof (Fin g) → ℂ}

theorem UniformlyEncardCondition.IsThetaGenEvalIdentityActionData.sumNeLogHeight_3 [Fintype ι] [DecidableEq ι] (s : X.IsThetaGenEvalIdentityActionData ψ) {r : ℕ}
    (M₀ : M ≠ 0) (hM : 16 * k * r * k ∣ M) (h : X.LowOrbitRangeActionData M B ω) (low : ∀ i,
      X.IsAlgebraicLowActionData M B' (ψ i)) {K : Type} [Field K]
    [NumberField K] (e : K →+* ℂ) (fixed : ∀ z, IsAlgebraic ℚ z → (∀ σ : Γ, σ.1 z = z) →
      z ∈ e.range)
    {w y : (Fin r → ι) → ℂ} (zero : ∀ x, ∑ μ, w μ * ∏ j, ψ (μ j) x = 0) (ne : ∑ μ, w μ * y μ ≠ 0) :
    ∃ v : (Fin r → ι) → K, (∀ x, ∑ μ, e (v μ) * ∏ j, ψ (μ j) x = 0) ∧ ∑ μ, e (v μ) * y μ ≠ 0 ∧ ∀ μ,
        logHeight₁ (v μ) ≤ ((Fintype.card ι ^ r) ^ 2 * (actionInProof_2 B (r * B') + 1) * finrank ℚ K :
          ℕ) := by
  obtain ⟨n, hn, a, ha⟩ := submoduleIdentity_19 h.orbit
  let T := {x // X.map (M • x) = 0}
  let row : T → (Fin r → ι) → ℂ := fun x μ => ∏ j, ψ (μ j) x
  have conj : ∀ (σ : Γ) (x : T), ∃ x' : T, ∀ μ, σ.1 (row x μ) = row x' μ := fun σ x => by
    obtain ⟨x', h₁, h₂⟩ := UniformlyEncardCondition.supportIdentity_3 σ⁻¹ M₀ x.2
    refine ⟨⟨x', h₁⟩, fun μ => (map_prod _ _ _).trans (Finset.prod_congr rfl fun j _ => ?_)⟩
    rw [h₂ _ _ (s.subsingletonElimInProof _ _)]
    exact σ.1.apply_symm_apply _
  have traces :=
    fun x : T => ha ((Fin r → ι) → ℂ) (fun σ => σ.1.toAddMonoidHom.compLeft _) (fun _ _ _ => rfl)
    (fun σ c v => funext fun μ => map_mul σ.1 c (v μ)) (row x) fun σ hσ => funext fun μ =>
      (map_prod σ.1 _ _).trans (Finset.prod_congr rfl fun j _ =>
        ((s.subsingletonElimInProof σ _).mulSmulAIdentityEq M₀ (h.fixed σ hσ) x.2).symm)
  let t : T × Fin n → (Fin r → ι) → ℂ := fun l μ => ∑ j, (a j).1 ω ^ (l.2 : ℕ) * (a j).1 (row l.1 μ)
  have ht : ∀ l, t l = ∑ j, (a j).1 ω ^ (l.2 : ℕ) • (a j).1.toAddMonoidHom.compLeft _ (row l.1) :=
    fun l =>
    funext fun μ => by rw [Finset.sum_apply]; rfl
  have hMulIdentity_42 : ∀ l μ, NumberFieldLogHeightCondition_3 (actionInProof_2 B (r * B')) (t l μ) := fun l μ =>
    NumberFieldLogHeightCondition_3.trace hn (l.2.2.le.trans hn) (fun j => h.low.map _) fun j =>
      (Nat.cast_mul (α := ℝ) r B' ▸ NumberFieldLogHeightCondition_3.inlMemInr fun i => (low (μ i)).low _ l.1.2).map _
  choose ρ hρ using fun l μ => fixed (t l μ) (hMulIdentity_42 l μ).isAlgebraicAdjoin_4 fun σ => by
    have := congrFun ((traces l.1).1 l.2 σ) μ
    rwa [← ht l] at this
  obtain ⟨v, h₁, h₂, ⟨μ₀, h₃⟩, h₄⟩ := ModelTranscendentalCondition.sumNeLogHeight e ρ (by positivity)
    (fun l => logHeightLeCard_2 (i := e) fun μ => hρ l μ ▸ hMulIdentity_42 l μ) y w (fun l => by
      choose x hx using fun j => conj (a j) l.1
      simp only [hρ, t, hx, Finset.mul_sum, mul_left_comm (w _)]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ => by rw [← Finset.mul_sum, zero, mul_zero]) ne
  refine ⟨v, fun x => ?_, h₂, fun μ => ?_⟩
  · have hom : (∑ μ, MvPolynomial.C (e (v μ)) * ∏ j,
      MvPolynomial.X (μ j) : MvPolynomial ι ℂ).IsHomogeneous r :=
      IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
        simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ =>
          isHomogeneous_X ℂ (μ j)) _
    have sec := WittVectorMvPolynomialCondition.eval (w := 1) (x := fun x i => ψ i x) (fun i =>
      (s.isTheta i).formInProof) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    refine congrFun (UniformlyEncardCondition.fEqZero_2 sec M₀ hM fun x hx => ?_) x
    let L : ((Fin r → ι) → ℂ) →ₗ[ℂ] ℂ := Fintype.linearCombination ℂ fun μ => e (v μ)
    have : row ⟨x, hx⟩ ∈ LinearMap.ker L := Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      have := congrArg e (h₁ (⟨x, hx⟩, i))
      simp only [map_sum, map_mul, hρ, map_zero] at this
      refine (congrArg L (ht (⟨x, hx⟩, i))).symm.trans ?_
      rw [← this, Fintype.linearCombination_apply]
      exact Finset.sum_congr rfl fun μ _ => mul_comm _ _) (traces ⟨x, hx⟩).2
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at this
    exact (Finset.sum_congr rfl fun μ _ => mul_comm _ _).trans this
  · have e₁ : ![v μ, 1] = v ∘ ![μ, μ₀] := by
      ext i
      fin_cases i <;> simp [h₃]
    rw [logHeight₁_eq_logHeight, e₁]
    refine ((logHeight_comp_le _ _).trans h₄).trans_eq ?_
    rw [Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring

open IntermediateField in
theorem existsNumberFieldFinrank_2 {K : intermediateFieldInProof_5} [NumberField K] (e : AlgebraicClosureCarrier →+* ℂ)
    (alg : IsAlgebraic ℚ ω)
    (orbit : (Set.range fun σ : subgroupRingAut_2 (e '' K) => σ.1 ω).encard ≤ B) :
      ∃ (L : intermediateFieldInProof_5) (_ : NumberField L), K ≤ L ∧
      finrank ℚ L ≤ finrank ℚ K * B ∧ ∀ z, IsAlgebraic ℚ z → (∀ σ : subgroupRingAut_2 (e '' K),
        σ.1 ω = ω → σ.1 z = z) →
        ∃ y ∈ L, e y = z := by
  classical
  obtain ⟨a, rfl⟩ := GroundNumberFieldCondition.xIdentity_10 e alg
  have := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K AlgebraicClosureCarrier := .tower_top (K := ℚ) K
  have int : IsIntegral K a := Algebra.IsIntegral.isIntegral a
  have := adjoin.finiteDimensional int
  have num : NumberField K⟮a⟯ := .of_module_finite K _
  have le : K ≤ K⟮a⟯.restrictScalars ℚ := fun z m => K⟮a⟯.algebraMap_mem ⟨z, m⟩
  refine ⟨K⟮a⟯.restrictScalars ℚ, num, le, (finrank_mul_finrank ℚ K K⟮a⟯).symm.trans_le
    (Nat.mul_le_mul_left _ ?_), fun z hz h => ?_⟩
  · rw [adjoin.finrank int, ← Polynomial.card_rootSet_eq_natDegree (K := AlgebraicClosureCarrier)
      (minpoly.irreducible int).separable
      (IsAlgClosed.splits _), ← Nat.cast_le (α := ℕ∞), Set.coe_fintypeCard,
        ← e.injective.encard_image]
    refine (Set.encard_le_encard ?_).trans orbit
    rintro _ ⟨z, m, rfl⟩
    have : Normal K AlgebraicClosureCarrier := (IsAlgClosure.mk inferInstance inferInstance).normal
    obtain ⟨γ, rfl⟩ :=
      minpoly.exists_algEquiv_of_root' int.isAlgebraic (Polynomial.aeval_eq_zero_of_mem_rootSet m)
    obtain ⟨σ, hσ⟩ := existsRingAut e γ.toRingEquiv
    exact ⟨⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact (hσ x).trans (congrArg e (γ.commutes ⟨x, hx⟩))⟩,
      hσ a⟩
  · obtain ⟨y, hy⟩ := @zMemAlgebraMap (K⟮a⟯.restrictScalars ℚ) num e z hz fun σ =>
      h ⟨σ.1, fun x ⟨u, m, q⟩ => σ.2 x ⟨u, le m, q⟩⟩ (σ.2 _ ⟨a, mem_adjoin_simple_self K a, rfl⟩)
    exact ⟨y, y.2, hy⟩

end ExplicitAbelianVarieties

end

section

open ExplicitBounds ExplicitBounds.DimCondition ExplicitBounds.NatRecIntEquivNatTheory ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Module NumberField Height MvPolynomial

variable {K : intermediateFieldInProof_5} [NumberField K] {A : OverSpecGrpData K} {e : AlgebraicClosureCarrier →+* ℂ} {g k m n B : ℕ}
    {F : AlgebraicNumbersChartOpensComplex A e g}
  {X : UniformlyEncardCondition g k (AdditiveOverSpecCarrier A (e.comp (algebraMap K AlgebraicClosureCarrier))) (subgroupRingAut_2 (e '' K))} {ω c : ℂ}
    {ψ : Fin m → FinInProof (Fin g) → ℂ}

theorem UniformlyEncardCondition.IsThetaGenEvalIdentityActionData.mvPolynomialNeAeval_3 (s : X.IsThetaGenEvalIdentityActionData ψ) {r M B' : ℕ} (M₀ : M ≠ 0)
    (hM : 16 * k * r * k ∣ M)
    (h : X.LowOrbitRangeActionData M B ω) (low : ∀ i, X.IsAlgebraicLowActionData M B' (ψ i)) :
      ∃ S : List ((Fin r → Fin m) → AlgebraicClosureCarrier), S.length ≤ m ^ r ∧
      (∀ Q ∈ S, ∀ μ, ∃ x : K, x = Q μ ∧
        logHeight₁ x ≤ ((m ^ r) ^ 2 * (actionInProof_2 B (r * B') + 1) * finrank ℚ K : ℕ)) ∧
      ∀ v, (∀ x, ∑ μ, e (v μ) * ∏ j, ψ (μ j) x = 0) ↔ v ∈ Submodule.span AlgebraicClosureCarrier {Q | Q ∈ S} := by
  obtain ⟨T, le, span, ind⟩ := exists_linearIndependent AlgebraicClosureCarrier {Q : (Fin r → Fin m) → AlgebraicClosureCarrier |
    (∀ x, ∑ μ, e (Q μ) * ∏ j, ψ (μ j) x = 0) ∧ ∀ μ, ∃ x : K, x = Q μ ∧
      logHeight₁ x ≤ ((m ^ r) ^ 2 * (actionInProof_2 B (r * B') + 1) * finrank ℚ K : ℕ)}
  obtain ⟨T, rfl⟩ := ind.setFinite.exists_finset_coe
  refine ⟨T.toList, T.length_toList.trans_le (ind.finset_card_le_finrank.trans_eq (by simp)),
    fun Q q => (le (Finset.mem_toList.1 q)).2, fun v => ?_⟩
  simp only [Finset.mem_toList]
  rw [show Submodule.span AlgebraicClosureCarrier {Q | Q ∈ T} = _ from span]
  refine ⟨fun z => by_contra fun o => ?_, fun q x => ?_⟩
  · obtain ⟨φ, φ₀, φ₁⟩ := Submodule.exists_dual_map_eq_bot_of_notMem o inferInstance
    have val (u) : e (φ u) = ∑ μ, e (u μ) * e (φ fun j => if μ = j then 1 else 0) := by
      rw [φ.pi_apply_eq_sum_univ, map_sum]
      simp only [smul_eq_mul, map_mul]
    obtain ⟨u, u₀, u₁, lamSubmodule⟩ := s.sumNeLogHeight_3 M₀ hM h low (e.comp (algebraMap K AlgebraicClosureCarrier))
      (fun _ => zMemAlgebraMap e) z (val v ▸ (map_ne_zero e).2 φ₀)
    rw [Fintype.card_fin] at lamSubmodule
    exact u₁ ((val fun μ => u μ).symm.trans ((map_eq_zero e).2 (φ₁.le ⟨_, Submodule.subset_span
      ⟨u₀, fun μ => ⟨_, rfl, lamSubmodule μ⟩⟩, rfl⟩)))
  · induction q using Submodule.span_induction with
    | mem _ h => exact h.1 x
    | zero => simp
    | add _ _ _ _ a b => simp [add_mul, Finset.sum_add_distrib, a, b]
    | smul _ _ _ a => simp [mul_assoc, ← Finset.mul_sum, a]

theorem UniformlyEncardCondition.finrankEqValuationIdentity {M : ℕ} (M₀ : M ≠ 0) (d : 16 * k ∣ M) (L : intermediateFieldInProof_5) [NumberField L]
    (low : ∀ b x, X.map ((M * k) • x) = 0 → ∃ y ∈ L, e y = c * X.evalIdentity_10 b x ∧ NumberFieldLogHeightCondition_3 B (e y)) :
    ∃ (L' : intermediateFieldInProof_5) (_ : NumberField L'), L ≤ L' ∧ finrank ℚ L' ≤ finrank ℚ L * (2 * M ^ 2) ∧
      ∀ l b, ∃ y ∈ L', e y = c * valuationIdentity_4 (16 * k) X.Ω (nNeValuation M l) b ∧ NumberFieldLogHeightCondition_3 B (e y) := by
  have := NeZero.mk (ne_zero_of_dvd_ne_zero M₀ d)
  obtain ⟨ε, hε⟩ := CompletionCondition.existsXIdentity e
  obtain ⟨ζ, hζ⟩ : ∃ ζ, e ζ = expInProof_3 (1 / M ^ 2) := ⟨ε (1 / M ^ 2), (hε _).trans (by simp)⟩
  have one : ζ ^ (2 * M ^ 2) = 1 := e.injective (by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, hζ, map_one, ← zpow_natCast, ← expIdentity_17,
      expIdentity_9 (t := 0) 1 (by push_cast; field_simp; ring), expEqOne])
  obtain ⟨L', _, le, mem, deg, -⟩ := BotLtDvdMulTheory.zIdentity_5 (K := L) (by positivity) one
  refine ⟨L', ‹_›, le, deg, fun l b => ?_⟩
  obtain ⟨j, r, v⟩ := valuationIdentityEqPow X.pNeEval M₀ d l b
  obtain ⟨y, hy, q, a⟩ := low 0 (explicitBounds_4 r) (by
    rw [valuationIntegerIdentity, mul_comm, mul_smul, ← Nat.cast_smul_eq_nsmul ℝ M,
      smul_inv_smul₀ (Nat.cast_ne_zero.2 M₀), X.exponent])
  have p0 : explicitBounds_4 (0 : FactorialCarrier (Fin g) (16 * k)) = 0 := by
    ext <;> simp [explicitBounds_4]
  have root : NumberFieldLogHeightCondition_3 0 (e (ζ ^ j)) := ⟨L', _, _, e.comp (algebraMap L' AlgebraicClosureCarrier), ⟨ζ, mem⟩ ^ j, by
    simp, by
    rw [logHeight₁_zpow, (mul_eq_zero.1 ((logHeight₁_pow _ (2 * M ^ 2)).symm.trans (by
      rw [show (⟨ζ, mem⟩ : L') ^ _ = 1 from Subtype.ext one, logHeight₁_one]))).resolve_left (by
        positivity)]
    simp⟩
  refine ⟨ζ ^ j * y, mul_mem (zpow_mem mem j) (le hy), ?_, by
    simpa only [map_mul, zero_add] using root.mul a⟩
  rw [map_mul, map_zpow₀, hζ, q, v, mul_left_comm, UniformlyEncardCondition.evalIdentity_10, p0,
    ite_eq_left (show DetIdentityCondition _ _ from fun _ _ => ⟨0, by simp [explicitBounds]⟩)]
  simp [expDifferentiable, explicitBounds, expEqOne, intermediateFieldInProof_3]

theorem UniformlyEncardCondition.subDivisibility_2 (b : FactorialCarrier (Fin g) (16 * k)) :
    DetIdentityCondition X.map.ker ((16 : ℝ) • explicitBounds_4 b) ↔ ∀ a : FactorialCarrier (Fin g) k,
    X.map (explicitBounds_2 (valuationInteger a)) = 0 →
      (k : ℤ) ∣ (valuationInteger b).1 ⬝ᵥ (valuationInteger a).2 - (valuationInteger b).2 ⬝ᵥ
      (valuationInteger a).1 := by
  have := NeZero.mk X.ne_zero
  have k₀ : (k : ℝ) ≠ 0 := NeZero.ne _
  have key (l) : (∃ n : ℤ, explicitBounds ((16 : ℝ) • explicitBounds_4 b) (explicitBounds_2 l) = n) ↔
    (k : ℤ) ∣ (valuationInteger b).1 ⬝ᵥ l.2 - (valuationInteger b).2 ⬝ᵥ l.1 := by
    rw [valuationIntegerIdentity, smul_smul, explicitBoundsIdentity,
      subIdentity_5, show (16 : ℝ) * _ = (k : ℝ)⁻¹ by
        push_cast; field_simp]
    exact exists_congr fun n => (inv_mul_eq_iff_eq_mul₀ k₀).trans (by norm_cast)
  refine ⟨fun h a o => (key _).1 (h _ o), fun h y o => ?_⟩
  obtain ⟨l, rfl⟩ := X.integral y o
  obtain ⟨a, ha⟩ := valuationIntegerIdentity_2 (m := k) l
  obtain ⟨q, hq⟩ := ha 0
  rw [show valuationInteger (0 : FactorialCarrier (Fin g) k) = 0 from rfl, zero_add, zero_add] at hq
  rw [hq, AddMonoidHom.mem_ker, addIdentity_14, explicitBoundsEq, Int.cast_natCast,
    Nat.cast_smul_eq_nsmul, map_add, X.exponent,
    add_zero] at o
  rw [key, hq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, dotProduct_add,
    dotProduct_add,
    dotProduct_smul, dotProduct_smul, add_sub_add_comm, ← smul_sub]
  exact (h a o).add (dvd_mul_right _ _)

def SpacePtsConditionCondition.ExpKerCondition (C : SpacePtsConditionCondition g k m) (A : OverSpecGrpData K) : Prop :=
  (∃ (e : _) (F : AlgebraicNumbersChartOpensComplex A e g) (Ω : _),
  ValuationSubringRegularOnCondition F.exp.ker Ω k ∧ IdealSpanCondition e C.intermediateFieldInProof_3 (ExplicitAbelianVarieties.intermediateFieldInProof_3 8 Ω)) ∧ ∀ l, ∀ a ∈ C.classes,
    ∀ t,
    valuationInteger l = (4 * denseInProof_2 g k) • (valuationInteger a + k • t) → ∀ i j (s : explicitBoundsDimCondition K),
      (∀ P : AlgebraMapCarrier_2 A, 4 ^ 2 • P = 0 → s • P = P) →
        s.1 (C.value i l / C.value j l) = C.value i l / C.value j l

theorem existsComputableNumberField (frames : NumberFieldZModCarrierCondition) (linear : NumberFieldAlgebraicNumbersCondition) (linar : NumberFieldAlgebraicNumbersCondition_4)
    (liftInProof_7 : SubmoduleSpanCondition_9) (cover : F.ChartMvPolynomialChartAtSourceData X) {b D H : ℕ} (hg : g ≤ b) (hn : 2 ≤ n)
      (hK : finrank ℚ K ≤ n)
    (existsMvPolynomialTotalDegree : ∀ z ∈ K, PrimeAlgebraicNumbersCondition_2 n z) (good : DimCondition_2 g n A) (c₀ : c ≠ 0)
      (h : X.LowOrbitRangeActionData (framesInProof g k) B ω)
    (low : ∀ b, X.IsAlgebraicLowActionData (framesInProof g k) B (c • X.evalIdentity_10 b) ∧ ∀ σ : RingAut ℂ, σ ω = ω →
      ∀ x, X.map (framesInProof g k • x) = 0 → σ (c * X.evalIdentity_10 b x) = c * X.evalIdentity_10 b x)
    (hD : framesInProof_2 b n k B + n * B * (2 * framesInProof b k ^ 2) + B = D) (hH : 3 ^ (D * D) = H) :
    ∃ m, ∃ C : SpacePtsConditionCondition g k m, C.IsAdmissibleImpl K n ∧
      C.MatrixDerivationCondition ((H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)) ∧
      C.DenMinpolyCondition A ∧ C.ExpKerCondition A := by
  have k₀ := X.ne_zero
  have M₀ : framesInProof g k ≠ 0 := by
    unfold framesInProof denseInProof
    positivity
  obtain ⟨m, hm, ψ, s, hψ⟩ :=
    UniformlyEncardCondition.existsOrbitLin M₀ (Nat.mul_dvd_mul_right (dvd_mul_right _ _) k) h c₀
    (fun b => (low b).1) fun b σ => (low b).2 σ.1
  obtain ⟨f, Λ, model⟩ := s.existsIsThetaCastSmulEqNsmul
  obtain ⟨A', ch, iso, origin, points⟩ :=
    flatLeCard frames linear cover s model fun i => (hψ i).isAlgebraicAdjoin
  have zero : X.map (framesInProof g k • 0) = 0 := by simp
  choose o ho using fun i =>
    zMemAlgebraMap (K := K) e ((hψ i).low 0 zero).isAlgebraicAdjoin_4 fun σ => by
    simpa using s.subsingletonElimInProof σ i 1 0 0 one_ne_zero (by simp) (by simp)
  replace hm : m ≤ (16 * k) ^ (2 * b) * B :=
    hm.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hr := mulLeMulPowLePowLeftLe (N := 16 * k) (by omega) hg
  have T₀ : denseInProof_2 g k ≠ 0 := left_ne_zero_of_mul M₀
  have tor (l) : X.map (framesInProof g k • nNeValuation (denseInProof_2 g k) l) = 0 := by
    rw [nNeValuation, show framesInProof g k = k * denseInProof_2 g k from mul_comm _ _, mul_smul,
      ← Nat.cast_smul_eq_nsmul ℝ (denseInProof_2 g k), smul_inv_smul₀ (Nat.cast_ne_zero.2 T₀),
        X.exponent]
  obtain ⟨L₀, _, -, eReal_5, mem⟩ := existsNumberFieldFinrank_2 e h.low.isAlgebraicAdjoin_4 h.orbit
  obtain ⟨L, _, le, deg, table⟩ :=
    X.finrankEqValuationIdentity (B := B) (c := c) T₀ (dvd_mul_right _ _) L₀ fun a x hx =>
    (mem _ ((low a).1.low x hx).isAlgebraicAdjoin_4 fun σ q => (low a).2 σ.1 q x hx).imp fun y q =>
      ⟨q.1, q.2, by rw [q.2]; exact (low a).1.low x hx⟩
  choose w w₁ w₂ w₃ using table
  choose v v₁ v₂ using fun i l => mem _ ((hψ i).low _ (tor l)).isAlgebraicAdjoin_4 fun σ q =>
    ((s.subsingletonElimInProof σ i).mulSmulAIdentityEq M₀ (h.fixed σ q) (tor l)).symm
  obtain ⟨S, len, rat, ker⟩ := s.mvPolynomialNeAeval_3 M₀ dvd_rfl h hψ
  have t0 : nNeValuation (ν := Fin g) (denseInProof_2 g k) 0 = 0 := by ext <;> simp [nNeValuation, explicitBounds_2]
  have spanBound (a : FactorialCarrier (Fin g) 8) (a') (q : valuationInteger a' = (2 * k) • valuationInteger a) :
    e (w 0 a') = c * intermediateFieldInProof_3 8 X.Ω a := by
    have : explicitBounds_4 a' = explicitBounds_4 a := by
      rw [valuationIntegerIdentity, valuationIntegerIdentity, q,
        ← natCast_zsmul, explicitBoundsEq, smul_smul]
      congr 1
      push_cast
      field_simp
      norm_num
    simp [w₂, t0, valuationIdentityIdentity_8 X.pNeEval, expDifferentiable, explicitBounds, expEqOne,
      intermediateFieldInProof_3, this]
  have lt (a : Fin 8) : 2 * k * a < 16 * k := by nlinarith [a.2, k₀.bot_lt]
  choose y hy using fun a : FactorialCarrier (Fin g) 8 =>
    (⟨_, spanBound a (fun i => ⟨_, lt (a.1 i)⟩, fun i => ⟨_, lt (a.2 i)⟩)
    (by ext <;> simp [valuationInteger])⟩ : ∃ y, e y = c * intermediateFieldInProof_3 8 X.Ω a)
  let R := LinearMap.funLeft ℂ ℂ fun l : FactorialCarrier (Fin g) (16 * k * denseInProof_2 g k) =>
    nNeValuation (denseInProof_2 g k) (valuationInteger l)
  have col (a) (d : DetIdentityCondition X.map.ker ((16 : ℝ) • explicitBounds_4 a)) :
    (e ∘ fun l => w (valuationInteger l) a) = c • R (X.evalIdentity_10 a) :=
    funext fun l => (w₂ _ _).trans (by
      rw [valuationIdentityIdentity_8 X.pNeEval, UniformlyEncardCondition.evalIdentity_10, ite_eq_left d]; rfl)
  have val (i) : (e ∘ fun l => v i (valuationInteger l)) = R (ψ i) := funext fun l => v₂ _ _
  have form (u : (Fin (denseInProof g (16 * k)) → Fin m) → AlgebraicClosureCarrier) (z : Fin m → AlgebraicClosureCarrier) :
      e (∑ μ, u μ * ∏ j, z (μ j)) = ∑ μ, e (u μ) * ∏ j, (e ∘ z) (μ j) := by simp
  have := NeZero.mk k₀
  have rep : IdealSpanCondition e y (intermediateFieldInProof_3 8 X.Ω) := ⟨c⁻¹, inv_ne_zero c₀, funext fun a => by simp [hy, c₀]⟩
  have fix (l : FactorialCarrier (Fin g) (16 * k * denseInProof_2 g k)) (a : FactorialCarrier (Fin g) k)
    (ha : X.map (explicitBounds_2 (valuationInteger a)) = 0) (t)
      (q : valuationInteger l = (4 * denseInProof_2 g k) • (valuationInteger a + k • t)) (i j)
        (γ : explicitBoundsDimCondition K)
      (p : ∀ P : AlgebraMapCarrier_2 A, 4 ^ 2 • P = 0 → γ • P = P) :
      γ.1 (v i (valuationInteger l) / v j (valuationInteger l)) = v i (valuationInteger l) / v j
        (valuationInteger l) := by
    have z (i) := cover.isLocalRingIdentity (s.subsingletonElimInProof · i) (x := explicitBounds_2 (valuationInteger a + k • t)) (by
      rw [addIdentity_14, ← natCast_zsmul, explicitBoundsEq, Int.cast_natCast,
        Nat.cast_smul_eq_nsmul, map_add, X.exponent,
        add_zero]
      exact ha) ((v₂ i (valuationInteger l)).trans (congrArg _ (by
        rw [q, nNeValuation, ← natCast_zsmul, explicitBoundsEq, smul_smul,
          ← Nat.cast_smul_eq_nsmul ℝ 4]
        congr 1
        push_cast
        field_simp))) γ p
    rw [map_div₀, z, z]
  refine ⟨m, ⟨{a | X.map (explicitBounds_2 (valuationInteger a)) = 0}, fun l => w (valuationInteger l), y,
    fun i l => v i (valuationInteger l), fun i => o i, S⟩,
    ⟨k₀, ⟨0, (congrArg _ (by ext <;> simp [explicitBounds_2, valuationInteger])).trans (map_zero _), rfl⟩,
      ⟨e, _, c⁻¹, X.pNeEval, inv_ne_zero c₀, fun l a => by rw [w₂, inv_mul_cancel_left₀ c₀]⟩,
      le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_), fun u => .trans ⟨fun z x => ?_,
        fun z l => ?_⟩ (ker u),
      ⟨fun i => (o i).2, fun Q q μ => (rat Q q μ).elim fun x p => p.1 ▸ x.2⟩, fun l q => ?_,
      ((linar K A e g F _ k n y hn k₀ cover.expKer rep).1 good).1, fun l a ha t q i j =>
        algebraMapAlgebraicNumbers_2 hn existsMvPolynomialTotalDegree good.2 (fix l a ha t q i j)⟩, ?_, ?_,
          ⟨e, F, _, cover.expKer, rep⟩, fix⟩
  · rintro _ ⟨i, rfl⟩
    refine vMemSubmodule e (val i ▸ Submodule.mem_comap.1 (Submodule.span_le.2 ?_
      (liftInProof_7 _ _ _ _ X _ (s.isTheta i))))
    rintro _ ⟨a, rfl⟩
    by_cases d : DetIdentityCondition X.map.ker ((16 : ℝ) • explicitBounds_4 a)
    · exact Submodule.mem_comap.2 ((Submodule.smul_mem_iff _ c₀).1
        (Submodule.subset_span ⟨_, ⟨a, (X.subDivisibility_2 a).1 d, rfl⟩, col a d⟩))
    · rw [UniformlyEncardCondition.evalIdentity_10, ite_eq_right d]
      exact zero_mem _
  · rintro _ ⟨a, d, rfl⟩
    refine vMemSubmodule e (col a ((X.subDivisibility_2 a).2 d) ▸ Submodule.smul_mem _ _
      (Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (s.genInProof a))))
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨_, ⟨i, rfl⟩, val i⟩
  · have hom : (∑ μ, C (e (u μ)) * ∏ j, MvPolynomial.X (μ j) : MvPolynomial _ ℂ).IsHomogeneous _ :=
      IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul
        (IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _
    have sec := WittVectorMvPolynomialCondition.eval (w := 1) (x := fun x i => ψ i x) (fun i =>
      (s.isTheta i).formInProof) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    refine congrFun (sec.gEqZero_3 X.pNeEval (.mul_right (by decide) _) T₀ (by
      simp [denseInProof_2]) fun l => ?_) x
    simpa [v₂] using congrArg e (z l)
  · exact e.injective (by simpa [v₂] using z _)
  · exact ⟨fun i => e.injective (by simpa [v₂, q, t0] using (ho i).symm),
      fun a a' p => e.injective (((congrArg (e <| w · a') q).trans (spanBound a a' p)).trans (hy a).symm)⟩
  · have n₁ : 1 ≤ finrank ℚ K := finrank_pos
    have factorialBound : (m ^ denseInProof g (16 * k)) ^ 2 *
      (actionInProof_2 B (denseInProof g (16 * k) * actionInProof_2 B B) + 1) *
        finrank ℚ K ≤ framesInProof_2 b n k B := by
      rw [framesInProof_2, add_assoc, add_assoc, add_assoc]
      refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ 2) ?_) hK) le_self_add
      · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hr)
      · unfold actionInProof_2
        gcongr
    have small : m ≤ framesInProof_2 b n k B ∧ n ≤ framesInProof_2 b n k B ∧
      actionInProof_2 B B ≤ framesInProof_2 b n k B := by
      have := Nat.le_mul_of_pos_right (actionInProof_2 B B) (two_pos.trans_le hn)
      unfold framesInProof_2
      omega
    have subMembership : denseInProof_2 g k ≤ framesInProof b k :=
      (Nat.mul_le_mul_left _ hr).trans (Nat.le_mul_of_pos_right _ k₀.bot_lt)
    replace deg : finrank ℚ L ≤ D :=
      (deg.trans (Nat.mul_le_mul (eReal_5.trans (Nat.mul_le_mul_right _ hK))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left subMembership _)))).trans (hD ▸ le_add_right le_add_self)
    replace len :=
      len.trans ((Nat.le_self_pow two_ne_zero _).trans
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      ((Nat.le_mul_of_pos_right _ n₁).trans factorialBound)))
    have hB : framesInProof_2 b n k B ≤ D ∧ B ≤ D := hD ▸ ⟨le_add_right le_self_add, le_add_self⟩
    have short {z} (p : z ∈ L) (q : NumberFieldLogHeightCondition_3 D (e z)) := encEqA (algebraMap L AlgebraicClosureCarrier) ⟨z, p⟩ deg
      ((NumberFieldLogHeightCondition_3.logHeightLeFinrank_5 (i := e.comp (algebraMap L AlgebraicClosureCarrier)) q).trans (by push_cast; gcongr)) hH
    refine ⟨le_add_left (add_le_add (add_le_add le_rfl (small.1.trans hB.1)) (len.trans hB.1)),
      fun z hz =>
      Exists.imp (fun P q => ⟨q.1, le_add_right (le_add_left q.2.1), fun i =>
        le_add_right (le_add_right (q.2.2.1 i)),
        q.2.2.2⟩) (?_ : ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧
          (∀ i, (P.coeff i).natAbs ≤ (H * H) ^ H * 2 ^ H * H ^ H) ∧ Polynomial.aeval z P = 0)⟩
    rcases hz with ⟨l, a, rfl⟩ | ⟨i, l, rfl⟩ | ⟨Q, q, μ, rfl⟩
    · exact short (w₁ _ _) ((w₃ _ _).mono (Nat.cast_le.2 hB.2))
    · exact short (le (v₁ _ _)) (v₂ _ _ ▸ ((hψ i).low _ (tor _)).mono
        (Nat.cast_le.2 (small.2.2.trans hB.1)))
    · obtain ⟨x, p, r⟩ := rat Q q μ
      exact p ▸ encEqA (algebraMap K AlgebraicClosureCarrier) x (hK.trans (small.2.1.trans hB.1))
        (r.trans (Nat.cast_le.2 ((factorialBound.trans hB.1).trans (Nat.le_mul_self D)))) hH
  refine SpacePtsConditionCondition.DenMinpolyCondition.originPoints ⟨ch, origin _ (funext ho), fun z => (points z).trans
    (and_congr_right fun z₀ => ⟨?_, fun hz => by_contra fun off => ?_⟩)⟩ iso
  · rintro ⟨x, a, hz⟩ u hu
    obtain ⟨P, hP⟩ := X.pNeEval.existsToFunMapAdd
    obtain ⟨x, rfl⟩ := P.surjective x
    obtain ⟨d, -, hd⟩ := model.value x
    rw [hP, hd, smul_smul] at hz
    generalize a * d = t at hz
    refine e.injective ((form u z).trans ?_)
    simp only [hz, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_left_comm _ (∏ _j, t),
      map_zero,
      ← Finset.mul_sum, (ker u).2 (Submodule.subset_span hu), mul_zero]
  · obtain ⟨Q, hQ, Q₀, Q₁⟩ := model.isHomogeneousIffClosure s (y := e ∘ z)
      (fun h0 => z₀ (funext fun i => e.injective ((congrFun h0 i).trans (map_zero e).symm))) fun x a
        q => off ⟨x, a, q⟩
    obtain ⟨u, u₀, u₁, -⟩ := s.sumNeLogHeight_2 M₀ dvd_rfl h hψ (e.comp (algebraMap K AlgebraicClosureCarrier))
      (fun _ => zMemAlgebraMap e) hQ Q₀ Q₁
    exact u₁ ((form (fun μ => u μ) z).symm.trans
      ((map_eq_zero e).2 ((Submodule.span_le (p := LinearMap.ker
      (Fintype.linearCombination AlgebraicClosureCarrier fun μ : Fin _ → Fin m => ∏ j, z (μ j)))).2 (fun Q q =>
        hz Q q) ((ker _).1 u₀))))

end ExplicitAbelianVarieties

end
