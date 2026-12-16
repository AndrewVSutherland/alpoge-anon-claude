import P.PureShimuraBounds.AlgebraicPointConditions.CommuteMembership
import P.PureShimuraBounds.AlgebraicPointConditions.AlgebraicNumbersIsAlgebraicCondition
import P.PureShimuraVarieties.LieLattices.ScalarColumnImage

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.F.addSubgroupLam
open Matrix Complex Filter Topology Metric MvPolynomial PureShimura PureShimura.N PureShimura.N.AddEqOfEqSubTransposePowTheory
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelModularVarieties.CountImpl (ofRealIdentity_5 ClosureAnalyticAtCondition)
open PureShimura.N.EventuallyNhdsIffBallGermTheory (subalgebraInProof_41 mvPolynomialEqAeval algebraMapLeMul filterInProof_5 MeasureSubgroupEquivCondition)
open PureShimura.N.MatchScalarsInterMemTheory (prodMemF differentiableAtGtIntegral)
variable {D : Dt} {α κ κ' : Type}

theorem mvPolynomialIffEval (α : Type) [Fintype α] (δ : ℕ) : ∃ m, ∀ 𝒢 : Set (MvPolynomial α ℂ), (∀ P ∈ 𝒢, P.totalDegree ≤ δ) →
    ∃ f : Fin m → MvPolynomial α ℂ, (∀ k, (f k).totalDegree ≤ δ) ∧ ∀ x, (∀ k, eval x (f k) = 0) ↔ ∀ P ∈ 𝒢, eval x P = 0 := by
  let W := restrictTotalDegree α ℂ δ
  refine ⟨Module.finrank ℂ W, fun 𝒢 h => ?_⟩
  let U := (Submodule.span ℂ 𝒢).comap W.subtype
  obtain ⟨π, e⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  refine ⟨fun k => (π (Module.finBasis ℂ W k)).1.1, fun k => (mem_restrictTotalDegree _ _ _).1 (π _).1.2, fun x => ⟨fun u P m => ?_,
    fun u k => (Submodule.span_le (p := LinearMap.ker (aeval (R := ℂ) x).toLinearMap)).2 (fun P m => u P m) (π _).2⟩⟩
  have z : (aeval (R := ℂ) x).toLinearMap ∘ₗ W.subtype ∘ₗ U.subtype ∘ₗ π = 0 := (Module.finBasis ℂ W).ext u
  let p : U := ⟨⟨P, (mem_restrictTotalDegree _ _ _).2 (h P m)⟩, Submodule.subset_span m⟩
  have := LinearMap.congr_fun z p.1
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, show π p.1 = p from LinearMap.congr_fun e p] at this
def elimInr_21 {n : ℕ} : FlipCondition n ℂ →ₗ[ℂ] Fin n × Fin n → ℂ := ⟨⟨fun T p => T p.1 p.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def sumIdentity_86 {V : Type} [AddCommGroup V] [Module ℂ V] (A : V →ₗ[ℂ] κ → ℂ) (A' : V →ₗ[ℂ] κ' → ℂ) : V →ₗ[ℂ] κ ⊕ κ' → ℂ :=
  ⟨⟨fun x => Sum.elim (A x) (A' x), fun x y => funext (Sum.rec (congrFun (A.map_add x y)) (congrFun (A'.map_add x y)))⟩,
    fun c x => funext (Sum.rec (congrFun (A.map_smul c x)) (congrFun (A'.map_smul c x)))⟩
theorem starEqAeval {u v G G' : FlipCondition D.n ℂ} (a : IsUnitCondition D G) (a' : IsUnitCondition D G') (e : G' = u * G) (c : u * v = v * u) :
    prodMemF G' * v * G' = prodMemF G * v * G := by
  refine xEqE a'.1.ne_zero ?_
  rw [← mul_assoc, ← mul_assoc, differentiableAtGtIntegral a', one_mul, e, mul_assoc u, ← mul_assoc G, ← mul_assoc G, differentiableAtGtIntegral a, one_mul, ← mul_assoc,
    ← mul_assoc, c]
theorem subringMembership_54 {x : MatrixMvPolynomialCondition D.n ℂ} (h : SubringMatrixCondition_6 x) (i j : Fin D.n) : ad D.L ℂ x i j ∈ (⊥ : Subring ℂ) := by
  simp only [PureShimura.ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul]
  exact sum_mem fun k _ => mul_mem (h k) (intCast_mem _ _)
theorem formsImpl {K : ℕ} {Z : (Fin K → ℂ) →ₗ[ℂ] MatrixMvPolynomialCondition D.n ℂ} {A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ} (z : MvPolynomialSubgroupCondition_17 Z ∧ MvPolynomialSubgroupCondition_17 A) {c : ℝ} (hc : 0 ≤ c) :
    ∃ c' : ℝ, 1 ≤ c' ∧ ∀ (Y : ℝ) (v : FlipCondition D.n ℤ), 1 ≤ Y → (∀ i j, |(v i j : ℝ)| ≤ Y) →
      ∃ A' : (Fin K → ℂ) →ₗ[ℂ] (Fin D.n × Fin D.n) ⊕ κ → ℂ, MvPolynomialSubgroupCondition_17 A' ∧
        (∀ s, A' s = 0 → Commute (v.map Int.cast) (ad D.L ℂ (Z s)) ∧ A s = 0) ∧
        ∀ ζ w, Commute (v.map Int.cast) (ad D.L ℂ w) → ‖Z ζ + w‖ ≤ c → (∀ k, ‖A ζ k‖ ≤ c) → ∀ k, ‖A' ζ k‖ ≤ c' * Y := by
  obtain ⟨b, b0Impl, hb⟩ := EventuallyNhdsIffBallGermTheory.cbImpl (D := D)
  have p2 : 0 ≤ b * c := by positivity
  refine ⟨b * c + c + 1, by linarith, fun Y v y h => ?_⟩
  have Vleft : ‖(fun i j => (v i j : ℂ) : submoduleInProof_4 D.n)‖ ≤ Y := (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i =>
    (pi_norm_le_iff_of_nonneg (by linarith)).2 fun j => (Complex.norm_intCast _).trans_le (h _ _)
  replace hb : ∀ w i j, ‖(ad D.L ℂ w * v.map (Int.cast : ℤ → ℂ) - v.map (Int.cast : ℤ → ℂ) * ad D.L ℂ w : FlipCondition D.n ℂ) i j‖ ≤
    b * ‖w‖ * ‖(fun i j => (v i j : ℂ) : submoduleInProof_4 D.n)‖ := fun w => hb w _
  have Vright : ∀ i j, v.map (Int.cast : ℤ → ℂ) i j ∈ (⊥ : Subring ℂ) := fun _ _ => intCast_mem _ _
  generalize v.map (Int.cast : ℤ → ℂ) = V at *
  refine ⟨sumIdentity_86 (elimInr_21 ∘ₗ (LinearMap.mulRight ℂ V - LinearMap.mulLeft ℂ V) ∘ₗ SubmoduleCondition_4.matrixInProof_14 D.L ℂ ∘ₗ Z) A, fun ζ u => ?_, fun s u =>
      ⟨(sub_eq_zero.1 (Matrix.ext fun i j => congrFun u (.inl (i, j)))).symm, funext fun k => congrFun u (.inr k)⟩,
    fun ζ w submoduleExpSym submoduleInProof_20 hValuationEqMax => ?_⟩
  · rintro (⟨i, j⟩ | k)
    · exact sub_mem (sum_mem (t := Finset.univ) fun e _ => mul_mem (subringMembership_54 (z.1 ζ u) i e) (Vright e j))
        (sum_mem (t := Finset.univ) fun e _ => mul_mem (Vright i e) (subringMembership_54 (z.1 ζ u) e j))
    · exact z.2 ζ u k
  · rintro (⟨i, j⟩ | k)
    · have := (hb (Z ζ + w) i j).trans (mul_le_mul (mul_le_mul_of_nonneg_left submoduleInProof_20 b0Impl) Vleft (norm_nonneg _) p2)
      rw [SubmoduleCondition_4.addIdentity_2, add_mul, mul_add, submoduleExpSym.eq, add_sub_add_right_eq_sub] at this
      exact this.trans (by nlinarith)
    · exact (hValuationEqMax k).trans (by nlinarith)
def LinearIndependentEvalCondition (θ : MatrixMvPolynomialCondition D.n ℝ → α → ℂ) (m δ : ℕ) := {V : Set (MatrixMvPolynomialCondition D.n ℝ) // ∃ f : Fin m → MvPolynomial α ℂ, (∀ k, (f k).totalDegree ≤ δ) ∧
  ∀ y ∈ D.X, ∀ x, IdealIndRenameBindData x (θ y) → (y ∈ V ↔ ∀ k, eval x (f k) = 0)}
variable (h0 : ClosureAnalyticAtCondition) (auImpl : SubfieldCountableCondition) (fixedFieldMemIcc : N.NumberFieldSubmoduleCondition)
include h0 auImpl fixedFieldMemIcc
theorem logLeFinrank [Fintype α] {θ : MatrixMvPolynomialCondition D.n ℝ → α → ℂ} {𝔊} (h : commuteInProof θ 𝔊) (m δ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    NormedAddCommGroupNormedSpace_2 ε (fun V : LinearIndependentEvalCondition θ m δ => filterInProof_5 V.1) (fun V => MeasureSubgroupEquivCondition V.1) {q | q.1 ∈ 𝔊} := by
  classical
  obtain ⟨K, κ, _, x₀, G, Z, A, 𝔉, c, F, h, s⟩ := h
  have mvPolynomialIff : ∀ {ζ y} d, ComapIdentitySubmoduleCondition D (G ζ) x₀ y → (D.DifferentiableOnIccCondition d y ↔ D.DifferentiableOnIccCondition (prodMemF (G ζ) * d * G ζ) x₀) := fun {ζ _} d t => by
    rw [(((auImpl _).2.2 _ h.mem).2.2.2 _ _ (h.aut ζ) t).2.2, inv_eq_right_inv (differentiableAtGtIntegral (h.aut ζ))]
  have p1 := h.pm _ (subalgebraInProof_41 ((Fin D.n × Fin D.n) ⊕ Fin K)) (fun x j => x (.inr j)) fun j => subalgebraMembership_4 (Sum.inr j)
  have p3Impl : submonoidInProof_3 (subalgebraInProof_41 ((Fin D.n × Fin D.n) ⊕ Fin K)) fun x => algebraMapLeMul fun e => x (.inl e) := fun i j => subalgebraMembership_4 (Sum.inl (i, j))
  obtain ⟨C, hC⟩ := ballIdentity h0 δ ((Fin D.n × Fin D.n) ⊕ κ) (Fin m) (fun ζ m => (h.box ζ m).1) h.analyticAtGtPolynomial
    (subalgebraInProof_9 := fun d ζ => D.DifferentiableOnIccCondition (prodMemF (G ζ) * algebraMapLeMul d * G ζ) x₀) (submonoidConstGt (((submonoidGt p1).mul p3Impl).mul p1) x₀) hε
  obtain ⟨x₂, x2Impl⟩ := Finite.exists_le fun j : Fin K => ‖Z (Pi.single j 1) + 0‖
  obtain ⟨x₃, powBoundInProof_2⟩ := Finite.exists_le fun e : Fin K × κ => ‖A (Pi.single e.1 1) e.2‖
  obtain ⟨c₂, c0⟩ := Finite.exists_le ![0, c, x₂, x₃]
  obtain ⟨c', ofNatCond, arrGt⟩ := formsImpl h.int (c0 0)
  refine ⟨C * c' ^ ε, fun ⟨V, f, f1, f2⟩ Y S v y hS hcard => ?_⟩
  obtain ⟨S', hS', rfl⟩ := (Finset.subset_set_image_iff (s := 𝔉) (f := fun ζ => mvPolynomialEqAeval (G ζ) x₀)).1 fun p hp => s (hS p hp).1
  replace hS : ∀ ζ ∈ S', filterInProof_5 V Y (mvPolynomialEqAeval (G ζ) x₀) (v (mvPolynomialEqAeval (G ζ) x₀)) := fun ζ m => (hS _ (Finset.mem_image_of_mem _ m)).2
  have y' : Y ≤ c' * Y := le_mul_of_one_le_left (by linarith) ofNatCond
  have t := fun ζ (m : ζ ∈ S') => (h.box ζ (hS' m)).2.2.2
  obtain ⟨_, hp, p', hp', d, ζ, h1, h2, rfl, h4, h5, h6Impl, h7⟩ := hC (c' * Y) S' (fun ζ e => v (mvPolynomialEqAeval (G ζ) x₀) e.1 e.2) f (y.trans y') f1
    (fun p m => ⟨hS' m, (f2 _ (t p m).1 _ ((h.loc p (hS' m)).self_of_nhds.2 _ (t p m))).1 (hS p m).1, (mvPolynomialIff _ (t p m)).1 (hS p m).2.1,
      fun e => ((hS p m).2.2 _ _).trans y'⟩)
    (fun p' m' => by
      obtain ⟨A', a1, a2, a3⟩ := arrGt Y _ y (hS p' m').2.2
      refine ⟨A', a1, fun j => a3 _ 0 (by rw [SubmoduleCondition_4.xEqZero_2]; exact Commute.zero_right _) ((x2Impl j).trans (c0 2))
        fun k => (powBoundInProof_2 (j, k)).trans (c0 3), fun w ζ e u => ?_, fun p m u => ?_⟩
      · exact (congrArg (D.DifferentiableOnIccCondition · x₀) (starEqAeval (h.aut ζ) (h.aut _) (h.add ζ w (a2 w e).2) (((Commute.one_right _).add_right
          (a2 w e).1).add_right (((a2 w e).1.pow_right 2).smul_right _)).eq.symm)).mpr u
      obtain ⟨-, b1Impl, b2Impl, -⟩ := h.box p (hS' m)
      refine a3 p _ ?_ (b2Impl.trans (c0 1)) fun k => (b1Impl k).trans (c0 1)
      rw [SubmoduleCondition_4.matrixMapSmulEq]
      exact Commute.smul_right (EventuallyNhdsIffBallGermTheory.comapIffValuation_2 auImpl (t p m).1 ((mvPolynomialIff _ (t p m)).2 u)) _)
    (by
      rw [Real.mul_rpow (by linarith) (by linarith), ← mul_assoc]
      exact hcard.trans_le (Nat.cast_le.2 Finset.card_image_le))
  refine ⟨_, Finset.mem_image_of_mem _ hp, _, Finset.mem_image_of_mem _ hp', ?_⟩
  choose H H0 hH using h7
  obtain ⟨b1Impl, b2Impl⟩ := EventuallyNhdsIffBallGermTheory.constantCoeffEqAlgebraMap auImpl h.mem fixedFieldMemIcc (g := fun s => G (ζ s)) (h.pm _ _ _ (subalgebraIffAnalyticAt.2 h2)) (fun _ => h.aut _) (t _ hp)
  obtain ⟨ρ, r1, r2⟩ := EventuallyNhdsIffBallGermTheory.existsBall (b1Impl.eventually_analyticAt.and (h1.eventually_analyticAt.and (b2Impl.and
    ((h2.continuousAt.eventually (h.loc _ (hS' hp))).and (h6Impl.and (eventually_all.2 fun e => eventually_all.2 (hH e)))))))
  refine ⟨fun t => mvPolynomialEqAeval (G (ζ (ρ * t))) x₀, fun t => algebraMapLeMul (d (ρ * t)), ⟨EventuallyNhdsIffBallGermTheory.differentiableAtGtTop fun t ht => (r1 t ht).1,
    fun t ht => (r1 t ht).2.2.1.1, by_contra fun n => h5 (r2 (fun s => ζ s = ζ 0) fun t ht => (r1 t ht).2.2.2.1.1 ?_)⟩,
    EventuallyNhdsIffBallGermTheory.differentiableAtGtTop (f := d) fun t ht => (r1 t ht).2.1, by simp only [mul_zero], ?_, fun j => ⟨H (j 0) (j 1), H0 _ _, fun t ht => ?_⟩,
    fun t ht => ⟨(f2 _ (r1 t ht).2.2.1.1 _ ((r1 t ht).2.2.2.1.2 _ (r1 t ht).2.2.1)).2 (r1 t ht).2.2.2.2.1.1,
      (mvPolynomialIff _ (r1 t ht).2.2.1).2 (r1 t ht).2.2.2.2.1.2⟩⟩
  · rw [← show mvPolynomialEqAeval (G (ζ (ρ * t))) x₀ = mvPolynomialEqAeval (G (ζ 0)) x₀ from by_contra fun m => n ⟨t, ht, by simpa only [mul_zero] using m⟩]
    exact (r1 t ht).2.2.1
  · change algebraMapLeMul (d (ρ * 0)) = _
    rw [mul_zero, h4]
    rfl
  · refine (congrArg (eval · _) (funext fun i => ?_)).trans ((r1 t ht).2.2.2.2.2 (j 0) (j 1))
    fin_cases i <;> rfl

theorem subgroupFintype (sl : SubringExtCondition) (valuationLePow : AnalyticOnNhdMetricCondition) (lamBinEntropy : AnalyticOnNhdMetricCondition_2) (sg : AnalyticAtFderivCondition) : SubMembershipIsAlgebraicCondition := fun D M κ _ θ 𝒯 hM h3 b P c hc => by
  choose n i' 𝔊 continuousLinearMapInProof subgroupInProof_2 using commuteMembership auImpl fixedFieldMemIcc hM sl valuationLePow lamBinEntropy h3 b
  obtain ⟨𝒞, s1, s2⟩ := sg D P c hc
  have := s1.fintype
  choose m hm using mvPolynomialIffEval κ
  choose! C hC using fun (δ e : ℕ) (he : 0 < e) => NormedAddCommGroupNormedSpace_2.valuationIdentity_6 (fun i : Σ a : 𝒞, n a => logLeFinrank h0 auImpl fixedFieldMemIcc (continuousLinearMapInProof _ i.2) (m δ) δ
    (show 0 < 1 / (e : ℝ) by positivity)) (matrixInProof_963 := {q | D.KillingFormToSubmoduleCondition P c q.1}) fun q h =>
      let ⟨a, u, w⟩ := s2 _ h
      let ⟨i, z⟩ := subgroupInProof_2 a _ w
      ⟨⟨⟨a, u⟩, i⟩, z⟩
  refine ⟨fun δ e => ⌈C δ e⌉₊, ?_⟩
  rintro δ e _ he ⟨𝒢, h1, rfl⟩ T S v hT hS hcard
  obtain ⟨f, f1, f2⟩ := hm δ 𝒢 fun P u => let ⟨⟨_, a, b⟩, _⟩ := h1 P u; b.totalDegree_le.trans a
  refine hC δ e he ⟨_, f, f1, fun y u x ⟨s, s0, w⟩ => (and_iff_right u).trans (.trans (forall₂_congr fun P u => ?_) (f2 x).symm)⟩ T S v hT
    (fun p u => ⟨(hS p u).2.1, (hS p u).1, (hS p u).2.2⟩)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)) hcard)
  obtain ⟨⟨_, -, k⟩, -⟩ := h1 P u
  rw [w, EventuallyNhdsIffBallGermTheory.hom k, mul_eq_zero, or_iff_right (pow_ne_zero _ s0)]

end PureShimuraBounds.F.addSubgroupLam
