import P.PureShimuraBounds.AlgebraicPointConditions.BallCondition
import P.PureShimuraBounds.AlgebraicPointConditions.AevalEqSpan
import P.PureShimuraBounds.ModelsAndOptimalHeights.ValuationLtOne
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree
import P.SiegelModularVarieties.AnalyticZeroLoci.FreeAlgebraLePow
import P.PureShimuraVarieties.SiegelSets.BijAnalyticAt

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.NeIffEvalMvPolynomialTheory.InvLeIffOneLeMulNormLePiNormTheory
open MvPolynomial Filter Topology Metric K PureShimura.Z
open SiegelModularVarieties.F (AlgebraicNumbersImpl)
variable {σ : Type} [Fintype σ] {R : ℕ} {S : (σ → ℂ) → Prop} {b : σ → ℂ}

theorem mvPolynomialMatrix_7 (R : ℕ) : {P : MvPolynomial σ ℂ | matrixInProof_9 R P}.Finite := by
  classical
  exact ((Set.Finite.pi' fun _ : subringInProof_17 σ R => hMap_23.polynomialBUnionRootsFinite R).image valuationLtOne_3).subset fun P h => ⟨fun m => P.coeff (finsuppAntidiagIffDegree m), fun m => h.2 _, subringEqP h.1⟩
theorem rNeEval {z : ℂ} (h : IsAlgebraicSubringCondition R z) : z ∈ AlgebraicNumbersImpl := let ⟨P, a, _, _, e⟩ := h
  mem_algebraicClosure_iff.2 (IsAlgebraic.extendScalars (algebraMap ℤ ℚ).injective_int ⟨P, a, e⟩)
omit [Fintype σ] in
theorem eisensteinSeriesUpperHalfPlane (b : σ → ℂ) : b ∈ Yv b := (zeroLocus_span _).ge fun _ p => p.2
theorem isOpenMemTarget (h : ElimCardValuationSubringCondition R S) (s : S b) : ∀ᶠ y in 𝓝 b, y ∈ Yv b → S y := by
  obtain ⟨f, e⟩ : ∃ f : LstSubgroupCondition.ι ℂ (σ → ℂ) → σ, ∀ y : σ → ℂ, LstSubgroupCondition.e (K := ℂ) y = y ∘ f := ⟨Prod.fst, fun _ => funext fun _ => rfl⟩
  replace e : ∀ (y : σ → ℂ) P, ev (K := ℂ) y P = eval y (rename f P) := fun y P => by rw [ev, e, eval_rename]
  have : ∀ᶠ y in 𝓝 b, ∀ P ∈ {P | matrixInProof_9 R P}, ∀ Q ∈ {P | matrixInProof_9 R P},
      eval b (rename f P) ≠ eval b (rename f Q) → eval y (rename f P) ≠ eval y (rename f Q) :=
    (eventually_all_finite (mvPolynomialMatrix_7 R)).2 fun P _ => (eventually_all_finite (mvPolynomialMatrix_7 R)).2 fun Q _ => eventually_imp_distrib_left.2
      fun n => (isOpen_ne_fun (MvPolynomial.continuous_eval _) (MvPolynomial.continuous_eval _)).mem_nhds n
  filter_upwards [this] with y k m
  refine h () b () y (fun P Q p q => ?_) s
  change ev b P = ev b Q ↔ ev y P = ev y Q
  rw [e, e, e, e]
  refine ⟨fun u => sub_eq_zero.1 ((map_sub _ _ _).symm.trans (m _ (Ideal.subset_span ⟨fun i => ?_, (map_sub _ _ _).trans (sub_eq_zero.2 u)⟩))),
    fun u => by_contra fun n => k P p Q q n u⟩
  rw [coeff_sub]
  exact sub_mem (supportEqAlgebraMap _ (fun j => rNeEval (p.2 j)) i) (supportEqAlgebraMap _ (fun j => rNeEval (q.2 j)) i)

theorem existsBall_2 : SubgroupAlgebraicIndependent := fun σ _ R S P Q _ h n => by_contra fun c => n (by
  have : Countable AlgebraicNumbersImpl := ((Algebraic.countable ℚ ℂ).mono fun _ => mem_algebraicClosure_iff.1 : (AlgebraicNumbersImpl : Set ℂ).Countable)
  have d : ∀ (T : MvPolynomial σ ℂ) y, DifferentiableAt ℂ (eval · T) y := fun T y =>
    (AnalyticOnNhd.eval_mvPolynomial T y trivial).differentiableAt
  refine (logLeFinrank (B := {b | S b ∧ eval b Q ≠ 0}) (g := fun b => eval b P / eval b Q) (τ := Yv) (zeroLocusGt AlgebraicNumbersImpl) fun b m => ?_).mono
    (by rintro z ⟨b, u, v, e⟩; exact ⟨b, ⟨u, v⟩, (eq_div_of_mul_eq v e).symm⟩)
  obtain ⟨s, I, bs⟩ := valuationSubringInProof.existsAlgebraicIndependentFind b
  obtain ⟨f, pairIdentity, H⟩ := A.freeAlgebraLePow s σ b I bs
  obtain ⟨β, ⟨analyticAtGtPolynomial, e1⟩, e2, -⟩ := H b (eisensteinSeriesUpperHalfPlane b) pairIdentity
  have e := e2.self_of_nhds (eisensteinSeriesUpperHalfPlane b)
  have t : Tendsto β (𝓝 (b ∘ I)) (𝓝 b) := by have := analyticAtGtPolynomial.continuousAt.tendsto; rwa [← e] at this
  have k := coeffEqSupport (β := β) (w₀ := b ∘ I) (g := fun b => eval b P / eval b Q) (T := fun b => S b ∧ eval b Q ≠ 0) (by
      filter_upwards [analyticAtGtPolynomial.eventually_analyticAt, e1, t.eventually (isOpenMemTarget h m.1), t.eventually ((d Q b).continuousAt.eventually_ne m.2)]
        with w a1 a2 a3 a4Impl using ⟨a1.differentiableAt, a3 a2.1, a4Impl⟩)
    (fun y u => by simp only [div_eq_mul_inv]; exact (d P y).mul ((d Q y).inv u.2))
    fun x u v => by_contra fun z => c ⟨x, u, fun t a => (v t a).1, (v 0 (mem_ball_self one_pos)).2, z⟩
  filter_upwards [e2, (show Continuous fun y : σ → ℂ => y ∘ I by fun_prop).continuousAt.eventually k] with y a1 a2 u
  rwa [← a1 (u ▸ eisensteinSeriesUpperHalfPlane y), ← e] at a2)

theorem subringEqOne : EvalExpCondition := fun σ _ R S P b n h d z x s => by
  classical
  have : mulIdentity (cardGt b) (Fintype.card σ) 0 := ⟨n⟩
  have := (logDet.subringLinearMap (s := cardGt b) h).comp
  obtain ⟨xs, hx⟩ := aevalEqSpan (μ := subringInProof_17 σ R) (fun x m => ∏ i, x i ^ (m i).1) s
  have c := containsSpecialLinearIntermediate b (contDiffAtEqFderiv ℂ (subringInProof_17 σ R → σ → ℂ))
  obtain ⟨⟨spanUniv_3, ⟨a, e⟩, q⟩, -⟩ := ForAllDataInProof.intermediateFieldInProof_10 Unit (subringInProof_17 σ R → σ → ℂ) _ (ValInvImpTheory.factorialBound b) (containsSpecialLinearIntermediate b _) c (fun _ p => (∀ m, S (p.2 m)) ∧
    ∀ c : subringInProof_17 σ R → ℂ, (∀ m, eval (p.2 m) (valuationLtOne_3 c) = 0) → ∀ x, S x → eval x (valuationLtOne_3 c) = 0) (addSubmonoidImp b) () () xs (by simpa only [evalEqSum_3] using hx)
  have al := ForAllDataInProof.algebraicIndependentAlgebraic_2.1 Unit _ _ (ValInvImpTheory.factorialBound (ValInvImpTheory.factorialBound b)) (ValInvImpTheory.powIdentity_2 (containsSpecialLinearIntermediate b _)) (ValInvImpTheory.powIdentity_2 c) () spanUniv_3 (·.elim) q
  rw [ValInvImpTheory.addIdentity_4, ValInvImpTheory.addIdentity_4] at al
  have := e (fun m => P.coeff (finsuppAntidiagIffDegree m))
  rw [subringEqP d] at this
  exact this (fun m => z _ (a m) fun j => AckLeAckLtAckRightTheory.subringMono (al (m, j)) (ValInvImpTheory.up le_rfl)) x s

end PureShimuraBounds.NeIffEvalMvPolynomialTheory.InvLeIffOneLeMulNormLePiNormTheory
