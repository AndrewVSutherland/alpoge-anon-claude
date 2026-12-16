import P.ExplicitAbelianVarieties.GoodReduction.DimCondition
import P.ExplicitAbelianVarieties.GoodReduction.ComapSubmodule2
import P.ExplicitAbelianVarieties.SearchProcedure.Below
import P.ExplicitAbelianVarieties.GoodReduction.ExistsEtaleChart
import P.ExplicitAbelianVarieties.GoodReduction.SymCondition

section

open ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.IsOpenInterPreimageIsOpenComplTheory ExplicitBounds.TorusAlgebraization
namespace ExplicitAbelianVarieties

open Filter Topology MvPolynomial

theorem addIdentity_427 {D E : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {Δ : AddSubgroup D} {Λ : AddSubgroup E}
    (discrete : ∀ᶠ v in 𝓝 0, v ∈ Λ → v = 0) {K : Set D} (hK : IsCompact K) (cover : ∀ z, ∃ w ∈ K,
      z - w ∈ Δ)
    {G : D → E ⧸ Λ} (periodic : ∀ z, ∀ v ∈ Δ, G (z + v) = G z)
    (lift : ∀ w, ∃ P : D → E, AnalyticAt ℂ P w ∧ ∀ᶠ z in 𝓝 w, G z = P z) :
    ∃ T : D →L[ℂ] E, ∀ z, G z = G 0 + T z := by
  have statement_eq_proof_type {P Q : D → E} {w} (countablePolynomial : ContinuousAt P w) (countableAlgebraicNumbers : ContinuousAt Q w) (hP : ∀ᶠ z in 𝓝 w,
    G z = P z)
      (hQ : ∀ᶠ z in 𝓝 w, G z = Q z) : fderiv ℂ P w = fderiv ℂ Q w := by
    have m : ∀ᶠ z in 𝓝 w, P z - Q z ∈ Λ :=
      (hP.and hQ).mono fun z hz => QuotientAddGroup.eq_iff_sub_mem.1 (hz.1.symm.trans hz.2)
    rw [← fderiv_add_const (f := Q) (P w - Q w)]
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [m, (tendsto_sub_nhds_zero_iff.2 (countablePolynomial.sub countableAlgebraicNumbers).tendsto).eventually discrete] with z
      z₁ z₂
    exact eq_add_of_sub_eq' (sub_eq_zero.1 (z₂ (Λ.sub_mem z₁ m.self_of_nhds)))
  choose P depInProof_5 hP using lift
  have isOpenMemTarget (w) : (fun z => fderiv ℂ (P z) z) =ᶠ[𝓝 w] fderiv ℂ (P w) := by
    filter_upwards [(depInProof_5 w).eventually_analyticAt, (hP w).eventually_nhds] with z z₁ z₂
    exact statement_eq_proof_type (depInProof_5 z).continuousAt z₁.continuousAt (hP z) z₂
  have d : Differentiable ℂ fun z => fderiv ℂ (P z) z := fun w =>
    (depInProof_5 w).fderiv.differentiableAt.congr_of_eventuallyEq (isOpenMemTarget w)
  obtain ⟨T, hT⟩ :=
    d.exists_const_forall_eq_of_bounded ((hK.image d.continuous).isBounded.subset (by
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, hw, m⟩ := cover z
    obtain ⟨v, rfl⟩ : ∃ v, z = w + v := ⟨z - w, by abel⟩
    have c : ContinuousAt (fun x => x + v) w := by fun_prop
    refine ⟨w, hw, (statement_eq_proof_type (depInProof_5 w).continuousAt ((depInProof_5 _).continuousAt.comp c) (hP w) ?_).trans
      (fderiv_comp_add_right v)⟩
    exact (c.eventually (hP (w + v))).mono fun x e => (periodic x v (by
      simpa using m)).symm.trans e))
  have lc : IsLocallyConstant fun z => G z - (T z : E ⧸ Λ) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun w => ?_
    obtain ⟨r, r₀, hr⟩ :=
      Metric.eventually_nhds_iff_ball.1 ((depInProof_5 w).eventually_analyticAt.and (isOpenMemTarget w))
    filter_upwards [hP w, Metric.ball_mem_nhds w r₀] with z z₁ z₂
    rw [z₁, (hP w).self_of_nhds, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub]
    exact congrArg _ (Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℂ) (f := fun x =>
      P w x - T x)
      (convex_ball w r).isPreconnected
      (fun x hx => ((hr x hx).1.differentiableAt.sub T.differentiableAt).differentiableWithinAt)
      (fun x hx => by
        rw [fderiv_fun_sub (hr x hx).1.differentiableAt T.differentiableAt,
          (hr x hx).2.symm.trans (hT x),
          T.fderiv, sub_self, Pi.zero_apply]) z₂ (Metric.mem_ball_self r₀))
  exact ⟨T, fun z => eq_add_of_sub_eq (by simpa using lc.apply_eq_of_preconnectedSpace z 0)⟩

variable {g : ℕ} {ι : Type} [Fintype ι] {e : algebraicClosureInProof →+* ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
  {f : (Fin g → ℂ) → ι → ℂ} {σ : RingAut ℂ}

private theorem subIff_65 (h : SiegelAlgebraMapCondition e Λ f) {z z' w : Fin g →
    ℂ} (a : ExplicitBoundsCondition_8 f σ z w) : ExplicitBoundsCondition_8 f σ z' w ↔ z' - z ∈ Λ := by
  obtain ⟨c, a⟩ := a
  have c₀ := cNeZero_3 h a
  have a' (i) : σ (f z i) = c * f w i := congrFun a i
  rw [← h.inj]
  refine ⟨fun ⟨b, k⟩ => ⟨σ.symm (b / c), funext fun i => σ.injective ((congrFun k i).trans ?_)⟩,
    fun ⟨b, k⟩ => ⟨σ b * c, funext fun i => by simp [k, a', mul_assoc]⟩⟩
  simp [a', ← mul_assoc, c₀]

theorem analyticAtIdentity_14 (h : SiegelAlgebraMapCondition e Λ f) {Z W : (Fin g → ℂ) → Fin g →
    ℂ} (hZImpl : ∀ w, ExplicitBoundsCondition_8 f σ (Z w) w)
    (hW : ∀ z, ExplicitBoundsCondition_8 f σ z (W z)) (y : Fin 2 → Fin g → ℂ) :
      ∃ P : _ → Fin g → ℂ, AnalyticAt ℂ P y ∧
      ∀ᶠ x in 𝓝 y, (W (Z (x 0) + Z (x 1)) : _ ⧸ Λ) = P x := by
  obtain ⟨p, d, hom, ne, law⟩ :=
    h.analyticOnNhdUnivGt h (.proj 0 + .proj 1 : (Fin 2 → Fin g → ℂ) →L[ℂ] Fin g → ℂ)
    (fun z hz => add_mem (hz 0) (hz 1)) (Z ∘ y)
  let F (x : Fin 2 → Fin g → ℂ) (i) :=
    eval₂ (σ.toRingHom.comp e) (fun s : Σ _ : Fin 2, ι => f (x s.1) s.2) (p i)
  have natStarIdentityGt : Differentiable ℂ F := differentiable_pi.2 fun i => differentiableGtEval_5 _
    (v := fun (x : Fin 2 → Fin g → ℂ) (s : Σ _ : Fin 2, ι) => f (x s.1) s.2)
    (fun s => (differentiable_pi.1 h.diff s.2).comp (differentiable_apply s.1)) (p i)
  have relIntermediateField : AnalyticAt ℂ F y :=
    analyticOnNhdInProof_4 isOpen_univ natStarIdentityGt.differentiableOn y trivial
  choose c hc using hZImpl
  have conj (x : Fin 2 → Fin g → ℂ) (i) :
    σ (eval₂ e (fun s : Σ _ : Fin 2, ι => f (Z (x s.1)) s.2) (p i)) =
      (d.prod fun j n => c (x j) ^ n) * F x i := (eval₂_comp_left σ.toRingHom e _ (p i)).trans
    (evalEqProd _ (hom i) (x := fun j => f (x j)) (x' :=
      fun j i => σ (f (Z (x j)) i)) fun j => hc (x j))
  clear_value F
  have value (x : Fin 2 → Fin g → ℂ) : ∃ a : ℂ, F x = a • f (W (Z (x 0) + Z (x 1))) := by
    obtain ⟨a, ha⟩ := law (Z ∘ x)
    obtain ⟨b, hb⟩ := hW (Z (x 0) + Z (x 1))
    refine ⟨(d.prod fun j n => c (x j) ^ n)⁻¹ * (σ a * b), funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc,
      eq_inv_mul_iff_mul_eq₀ (prodNeZero_3 d fun j =>
      cNeZero_3 h (hc _)),
      ← conj, mul_assoc]
    exact (congrArg σ (congrFun ha i)).trans ((map_mul σ _ _).trans (congrArg _ (congrFun hb i)))
  have F₀ : F y ≠ 0 := fun z => ne (funext fun i => σ.injective ((conj y i).trans (by simp [z])))
  obtain ⟨a, ha⟩ := value y
  obtain ⟨P, q, depInProof_5, -, -, chartImpl⟩ :=
    AddSubgroupDifferentiableData.exists_etaleChart ⟨h.diff, h.ne, h.imm, h.inj, h.existsValuationSubringAlgebraMap⟩ (W (Z (y 0) + Z (y 1)))
    (left_ne_zero_of_smul (ha.symm.trans_ne F₀))
  rw [← ha] at depInProof_5 chartImpl
  refine ⟨P ∘ F, depInProof_5.comp relIntermediateField, ?_⟩
  filter_upwards [relIntermediateField.continuousAt.eventually chartImpl, relIntermediateField.continuousAt.eventually_ne F₀] with x k x₀
  obtain ⟨b, hb⟩ := value x
  refine QuotientAddGroup.eq_iff_sub_mem.2 ((h.inj _ _).1 ⟨b⁻¹ * q (F x), ?_⟩)
  rw [mul_smul, Function.comp_apply, ← k ⟨_, b, hb⟩, hb,
    inv_smul_smul₀ (left_ne_zero_of_smul (hb.symm.trans_ne x₀))]

theorem existsFinrankBoundLaw (h : SiegelAlgebraMapCondition e Λ f) (finrankBound_4 : ∀ z, ∃ w,
    ExplicitBoundsCondition_8 f σ z w) (gEqInl : ∀ w, ∃ z, ExplicitBoundsCondition_8 f σ z w)
    (origin : ExplicitBoundsCondition_8 f σ 0 0) : ∃ φ : _ ⧸ Λ →+ _ ⧸ Λ, ExplicitBoundsCondition_6 f σ φ := by
  refine existsAddMonoidHomMk_3 h finrankBound_4 (fun z w z' w' a a' => ?_) fun _ _ => id
  choose W hW using finrankBound_4
  choose Z hZImpl using gEqInl
  have law {z z' u} (x : Fin 2 → Fin g → ℂ) (a : ExplicitBoundsCondition_8 f σ z (x 0))
    (a' : ExplicitBoundsCondition_8 f σ z' (x 1)) :
      ExplicitBoundsCondition_8 f σ (z + z') u ↔ (W (Z (x 0) + Z (x 1)) : _ ⧸ Λ) = u := by
    rw [QuotientAddGroup.eq_iff_sub_mem]
    refine subIff_30 h ((subIff_65 h (hW _)).2 ?_)
    rw [add_sub_add_comm]
    exact add_mem ((subIff_65 h (hZImpl _)).1 a) ((subIff_65 h (hZImpl _)).1 a')
  obtain ⟨C, hC, cover⟩ := h.existsValuationSubringAlgebraMap
  choose r hr cover using cover
  obtain ⟨T, hT⟩ := addIdentity_427 (Δ := .pi Set.univ fun _ : Fin 2 => Λ)
    (AddSubgroupDifferentiableData.vEqZero_4 ⟨h.diff, h.ne, h.imm, h.inj, h.existsValuationSubringAlgebraMap⟩) (isCompact_univ_pi fun _ => hC)
    (fun x => ⟨r ∘ x, fun j _ => hr _, fun j _ => cover _⟩)
    (fun x v hvImpl => (law (x + v) ((subIff_30 h (hZImpl _)).2 (by
      simpa using hvImpl 0 trivial))
      ((subIff_30 h (hZImpl _)).2 (by
        simpa using hvImpl 1 trivial))).1 (hW _)) (analyticAtIdentity_14 h hZImpl hW)
  have zero := (law (u := 0) 0 origin origin).1 (by rwa [add_zero])
  have left := (law (u := w) ![w, 0] a origin).1 (by rwa [add_zero])
  have right := (law (u := w') ![0, w'] origin a').1 (by rwa [zero_add])
  rw [hT, zero, QuotientAddGroup.mk_zero, zero_add] at left right
  rw [law ![w, w'] a a', hT, zero, QuotientAddGroup.mk_zero, zero_add, QuotientAddGroup.mk_add,
    ← left, ← right,
    ← QuotientAddGroup.mk_add, ← map_add]
  simp

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.DimCondition ExplicitBounds.TorusAlgebraization
namespace ExplicitAbelianVarieties

theorem algebraicNumbersIff_3 (K : intermediateFieldInProof_5) [NumberField K] {e : AlgebraicClosureCarrier →+* ℂ} {g m : ℕ}
    {f : (Fin g → ℂ) → Fin m → ℂ} {Λ}
    (h : AddSubgroupDifferentiableData f Λ) (alg : ∀ (n : ℕ) z, n ≠ 0 → n • z ∈ Λ → ∃ y, IdealSpanCondition e y (f z))
    (intermediateFieldAlgebraicNumbers : ∀ σ : subgroupRingAut_2 (e '' K),
      (∃ a : ℂ, σ.1 ∘ f 0 = a • f 0) ∧ ∀ z, ∃ z', ∃ a : ℂ, σ.1 ∘ f z = a • f z') :
    ∃ (A : OverSpecGrpData K) (F : AlgebraicNumbersChartOpensComplex A e g) (c : MatrixLinearIndependentCondition A.X (Fin m)) (T : (Fin g →
      ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      (∀ z, F.exp (T z) = 0 ↔ z ∈ Λ) ∧ (∀ y z, IdealSpanCondition e y (f z) → ∃ P,
        AdditiveOverSpecCarrier.toFunAdditive A e rfl P = F.exp (T z)) ∧
        (∀ (P : AlgebraMapCarrier_2 A) y z, AdditiveOverSpecCarrier.toFunAdditive A e rfl P = F.exp (T z) →
          (c.AevalIdentityCondition P.specInProof_2 y ↔ IdealSpanCondition e y (f z))) ∧
        ∀ (P : AlgebraMapCarrier_2 A) (y : Fin m → AlgebraicClosureCarrier) (s : explicitBoundsDimCondition K),
          c.AevalIdentityCondition P.specInProof_2 y →
          (s • P = P ↔ ∀ i j, s.1 (y i / y j) = y i / y j) := by
  have tor : SiegelAlgebraMapCondition e Λ f := ⟨h.1, h.2, h.4, h.3, h.5, fun z n n₀ k =>
    (alg n z n₀ k).elim fun y ⟨c, _, q⟩ => ⟨c, y, q⟩⟩
  obtain ⟨B, c, u, hu⟩ := tor.existsAlgebraMapAlgebraicNumbers K fun σ hσ => by
    let τ : subgroupRingAut_2 (e '' K) := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
    refine existsFinrankBoundLaw tor (intermediateFieldAlgebraicNumbers τ).2 (fun w => ?_) (intermediateFieldAlgebraicNumbers τ).1
    obtain ⟨z, a, q⟩ := (intermediateFieldAlgebraicNumbers τ⁻¹).2 w
    refine ⟨z, (σ a)⁻¹, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul,
      eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ).2 (cNeZero_3 tor q)), ← map_mul]
    exact (congrArg σ (congrFun q i)).symm.trans (σ.apply_symm_apply _)
  obtain rfl : topologicalKrullDimUnbotD ⟨B.X, B.grp, B.proper, B.integral⟩ = g :=
    (hu.finrankIdentity_6 tor).trans (by simp)
  obtain ⟨F⟩ := ((algebraMapAlgebraicNumbers K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ :=
    hu.existsExpAlgebraMap tor (w := F.exp) ⟨F.parameterExp.1, F.parameterExp.2, F.parameterExp.3, F.parameterExp.4⟩
  have rep (z) : F.exp (T.symm.toLinearEquiv z) = u z := (hT _).trans (congrArg u (by simp))
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, F, ⟨c.U, c.t, c.existsDifferentiableOnMetric, c.cover, c.one, c.inf, c.mul,
    c.gen⟩,
    T.symm.toLinearEquiv, fun z => ?_, fun y z ⟨a, _, q⟩ => ?_, fun P y z hP =>
      ⟨fun k => ?_, fun ⟨a, a₀, q⟩ => ?_⟩,
    fun P y s (k : c.PrimeValCondition P.specInProof_2 y) => ?_⟩
  · rw [rep]
    exact SetLike.ext_iff.1 hu.ker _
  · rw [rep]
    exact (hu.algebraicClosureIdentity_2 z).2 ⟨a, y, q⟩
  · obtain ⟨a, q⟩ :=
      ((hP.trans (rep z)).symm ▸ hu.co z).iffChartSmulApply.1 (OverSpecOpensFromSpecData.PrimeValCondition.map c e k)
    exact ⟨(a : ℂ)⁻¹, inv_ne_zero a.ne_zero, (eq_inv_smul_iff₀ a.ne_zero).2 q.symm⟩
  · obtain ⟨Q, hQ, hQ'⟩ :=
      OverSpecOpensFromSpecData.PrimeValCondition.sizeBound c (algebraMap K AlgebraicClosureCarrier) e (P := (u z).overSpec_3)
      ((hu.co z).iffChartSmulApply.2 ⟨Units.mk0 a⁻¹ (inv_ne_zero a₀), (eq_inv_smul_iff₀ a₀).2 q.symm⟩)
    obtain rfl : Q = P :=
      injectiveGt_4 B e ((AdditiveOverSpecCarrier_2.ext hQ').trans (hP.trans (rep z)).symm)
    exact hQ
  · have k' : c.PrimeValCondition (s • P).specInProof_2 fun i => s.1 (y i) :=
      OverSpecOpensFromSpecData.PrimeValCondition.map c (s.1 : AlgebraicClosureCarrier →+* AlgebraicClosureCarrier) k
    refine ⟨fun q i j => ?_, fun q => OverSpecOpensFromSpecData.PrimeValCondition.ext c (P := (s • P).overSpec_3)
      (Q := P.overSpec_3) k' ?_⟩
    · obtain ⟨a, ha⟩ := k.iffChartSmulApply.1 (q ▸ k')
      rw [map_div₀, congrFun ha i, congrFun ha j]
      exact mul_div_mul_left _ _ a.ne_zero
    · obtain ⟨j, -, u, -⟩ := id k
      refine k.iffChartSmulApply.2 ⟨Units.mk0 _ (div_ne_zero ((map_ne_zero s.1).2 u.ne_zero) u.ne_zero),
        funext fun i => ?_⟩
      have := q i j
      rw [map_div₀, div_eq_iff ((map_ne_zero s.1).2 u.ne_zero)] at this
      exact this.trans (div_mul_comm ..)

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.DimCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix NumberField IntermediateField

def ContDiffOnContinuousOnCondition (n : ℕ) (u : AlgebraicClosureCarrier) (v : Set AlgebraicClosureCarrier) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosureCarrier →+* PadicAlgCl p),
  n < p → ∃ z ∈ v, z ≠ 0 ∧ ‖ι u‖ ≤ ‖ι z‖

def ToLexCondition_2 (n : ℕ) {g : ℕ} (y : FactorialCarrier (Fin g) 8 → AlgebraicClosureCarrier) : Prop :=
  ∀ a b : FactorialCarrier (Fin g) 8,
    ContDiffOnContinuousOnCondition n (y a) (y '' {b' | ∃ t, valuationInteger b' = valuationInteger b + 2 • t})

def PrimeAlgebraicNumbersCondition_2 (n : ℕ) (z : AlgebraicClosureCarrier) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosureCarrier →+* PadicAlgCl p) (γ : RingAut AlgebraicClosureCarrier),
  n < p → ExplicitBoundsDimConditionCondition ι 1 γ → γ z = z

def AlgebraicNumbersValuationIdentity {g N M s : ℕ} (w : FactorialCarrier (Fin g) s → FactorialCarrier (Fin g) N → AlgebraicClosureCarrier) : Prop :=
  ∃ (e : AlgebraicClosureCarrier →+* ℂ) (Ω : _) (κ : ℂ),
  IsSymmPosDefCondition Ω ∧ κ ≠ 0 ∧ ∀ l b, valuationIdentity_4 N Ω (nNeValuation M (valuationInteger l)) b = κ * e (w l b)

structure SpacePtsConditionCondition (g k m : ℕ) where
  classes : Set (FactorialCarrier (Fin g) k)
  table : FactorialCarrier (Fin g) (16 * k * denseInProof_2 g k) → FactorialCarrier (Fin g) (16 * k) → AlgebraicClosureCarrier
  intermediateFieldInProof_3 : FactorialCarrier (Fin g) 8 → AlgebraicClosureCarrier
  value : Fin m → FactorialCarrier (Fin g) (16 * k * denseInProof_2 g k) → AlgebraicClosureCarrier
  origin : Fin m → AlgebraicClosureCarrier
  formsImpl : List ((Fin (denseInProof g (16 * k)) → Fin m) → AlgebraicClosureCarrier)

namespace SpacePtsConditionCondition

variable {g k m : ℕ} (c : SpacePtsConditionCondition g k m)

def ClassesCondition (b : FactorialCarrier (Fin g) (16 * k)) : Prop :=
  ∀ a ∈ c.classes, (k : ℤ) ∣ (valuationInteger b).1 ⬝ᵥ (valuationInteger a).2 - (valuationInteger b).2 ⬝ᵥ
    (valuationInteger a).1

structure IsAdmissibleImpl (K : intermediateFieldInProof_5) (n : ℕ) : Prop where
  ne_zero : k ≠ 0
  zero_mem : ∃ a ∈ c.classes, valuationInteger a = 0
  evalIdentityLtOfLtOfLe : AlgebraicNumbersValuationIdentity (M := denseInProof_2 g k) c.table
  genInProof : Submodule.span AlgebraicClosureCarrier (Set.range c.value) = Submodule.span AlgebraicClosureCarrier ((fun b l =>
    c.table l b) '' {b | c.ClassesCondition b})
  kernel : ∀ v, (∀ l, ∑ μ, v μ * ∏ j, c.value (μ j) l = 0) ↔
    v ∈ Submodule.span AlgebraicClosureCarrier {Q | Q ∈ c.formsImpl}
  mvPolynomialDistinct : (∀ i, c.origin i ∈ K) ∧ ∀ Q ∈ c.formsImpl, ∀ μ, Q μ ∈ K
  zero : ∀ l, valuationInteger l = 0 → (∀ i, c.value i l = c.origin i) ∧
    ∀ b b', valuationInteger b' = (2 * k) • valuationInteger b → c.table l b' = c.intermediateFieldInProof_3 b
  distIdentity_20 : ToLexCondition_2 n c.intermediateFieldInProof_3
  formallyUnramifiedLocalization : ∀ l, ∀ a ∈ c.classes, ∀ t,
    valuationInteger l = (4 * denseInProof_2 g k) • (valuationInteger a + k • t) →
    ∀ i j, PrimeAlgebraicNumbersCondition_2 n (c.value i l / c.value j l)

def MatrixDerivationCondition (H : ℕ) : Prop :=
  k + m + c.formsImpl.length ≤ H ∧ ∀ z, (∃ l b, c.table l b = z) ∨ (∃ i l, c.value i l = z) ∨
  (∃ Q ∈ c.formsImpl, ∃ μ, Q μ = z) → ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧
    (∀ i, (P.coeff i).natAbs ≤ H) ∧
    Polynomial.aeval z P = 0

def DenMinpolyCondition {K : intermediateFieldInProof_5} (A : OverSpecGrpData K) : Prop :=
  ∃ ch : MatrixLinearIndependentCondition A.X (Fin m), ch.AevalIdentityCondition (0 : AlgebraMapCarrier_2 A).specInProof_2 c.origin ∧
  ∀ y : Fin m → AlgebraicClosureCarrier, (∃ P : AlgebraMapCarrier_2 A, ch.AevalIdentityCondition P.specInProof_2 y) ↔ y ≠ 0 ∧
    ∀ Q ∈ c.formsImpl, ∑ μ, Q μ * ∏ j, y (μ j) = 0

end SpacePtsConditionCondition

def NumberFieldAlgebraicNumbersCondition_4 : Prop :=
  ∀ (K : intermediateFieldInProof_5) [NumberField K] (A : OverSpecGrpData K) (e : AlgebraicClosureCarrier →+* ℂ) g
  (F : AlgebraicNumbersChartOpensComplex A e g) Ω k n
  (y : FactorialCarrier (Fin g) 8 → AlgebraicClosureCarrier), 2 ≤ n → k ≠ 0 → ValuationSubringRegularOnCondition F.exp.ker Ω k →
    IdealSpanCondition e y (intermediateFieldInProof_3 8 Ω) →
  (DimCondition_2 g n A ↔ ToLexCondition_2 n y ∧
    ∀ (w : heightOneSpectrum_2 K) (E : CharZeroIsAlgClosedCondition_7 w) (s : explicitBoundsDimCondition K) (P : AlgebraMapCarrier_2 A), n < E.p →
    ExplicitBoundsDimConditionCondition E.e 1 s.1 → 4 • P = 0 → s • P = P)

def SubmoduleSpanCondition_9 : Prop :=
  ∀ (g k : ℕ) (C : Type) [AddCommGroup C] Γ (X : UniformlyEncardCondition g k C Γ) F, X.AddSubmonoidModelCondition F →
  F ∈ Submodule.span ℂ (Set.range X.evalIdentity_10)

def NumberFieldPrimeCondition_4 : Prop := ∀ (L : intermediateFieldInProof_5) [NumberField L] (n : ℕ),
  (∀ z ∈ L, PrimeAlgebraicNumbersCondition_2 n z) ↔ ∀ p : ℕ, p.Prime → n < p → ¬ (p : ℤ) ∣ discr L

end ExplicitAbelianVarieties

end
