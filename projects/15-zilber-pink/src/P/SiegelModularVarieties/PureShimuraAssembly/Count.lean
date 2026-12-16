import P.SiegelModularVarieties.AnalyticGerms.ResCastAdd

set_option autoImplicit false
noncomputable section
namespace PureShimura.N.EventuallyNhdsIffBallGermTheory
open Matrix Complex Filter Topology PureShimura.Dt SymplecticEmbeddingZilberPink.B PureShimura.N.AddEqOfEqSubTransposePowTheory PureShimura.N.IsNilpotentMulLeftMapNhdsEqOfEquivTheory Metric MvPolynomial
open SiegelModularVarieties.CountImpl (ofRealIdentity_5 ValuationSubmonoidCondition MvPolynomialTotalDegreeCondition_2 natDegreeNeEval Germ ClosureAnalyticAtCondition)
open PureShimura.N.MatchScalarsInterMemTheory (prodMemF differentiableAtGtIntegral)
variable {D : Dt}

def MeasureSubgroupEquivCondition (V : Set (MatrixMvPolynomialCondition D.n ℝ)) (p : MatrixMvPolynomialCondition D.n ℝ) (v : FlipCondition D.n ℤ) : Prop := ∃ (y : ℂ → MatrixMvPolynomialCondition D.n ℝ) (w : ℂ → FlipCondition D.n ℂ),
  D.MetricBallCondition y ∧ SiegelModularVarieties.OpensDifferentiableAtToMulData (SiegelModularVarieties.existsNeZeroInjective w) ∧ y 0 = p ∧ w 0 = v.map (Int.cast : ℤ → ℂ) ∧ SiegelModularVarieties.MvPolynomialMetricCondition 1 (SiegelModularVarieties.existsNeZeroInjective w) ∧
    ∀ t ∈ ball (0 : ℂ) 1, y t ∈ V ∧ D.DifferentiableOnIccCondition (w t) (y t)
def filterInProof_5 (V : Set (MatrixMvPolynomialCondition D.n ℝ)) (T : ℝ) (p : MatrixMvPolynomialCondition D.n ℝ) (v : FlipCondition D.n ℤ) : Prop :=
  p ∈ V ∧ D.DifferentiableOnIccCondition (v.map (Int.cast : ℤ → ℂ)) p ∧ ∀ i j, |(v i j : ℝ)| ≤ T
def SSImpl (a : D.IsCompactIndLinearIndependentYData) (B : ℝ) (s : Set (MatrixMvPolynomialCondition D.n ℝ)) : Set (MatrixMvPolynomialCondition D.n ℝ) := {y | ∃ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) ∧ ∃ x ∈ s,
  D.subringInProof_7 (a.subringExt fun j => I * t j) x y ∧ ‖y + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ B}
def mvPolynomialEqAeval (g : FlipCondition D.n ℂ) (x : MatrixMvPolynomialCondition D.n ℝ) : MatrixMvPolynomialCondition D.n ℝ := Classical.epsilon fun y => ComapIdentitySubmoduleCondition D g x y
theorem y0Impl : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem

theorem submoduleSubfieldLeC (a : D.IsCompactIndLinearIndependentYData) {k M : ℕ} {v : FlipCondition D.n ℤ} {B c : ℝ}
    (h : ∀ (ζ : Fin (a.m + k) → ℂ) (t : Fin a.m → ℝ) y, (∀ j, ‖ζ (Fin.castAdd k j) - I * (t j / (2 * M) : ℝ)‖ ≤ 2) →
      (∀ i, ‖ζ (Fin.natAdd a.m i)‖ ≤ 2) → ‖y + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ |B| →
      v.map (Int.cast : ℤ → ℂ) * D.ofRealIdentity_2 y = D.ofRealIdentity_2 y * v.map (Int.cast : ℤ → ℂ) → ‖natDegreeNeEval (submoduleSubfield a v) ζ‖ ≤ c)
    (e : (Fin D.n × Fin D.n) ⊕ Fin k) (l : Fin (a.m + k)) : |(submoduleSubfield a v e l : ℝ)| ≤ c := by
  have s : ∀ i, ‖(Pi.single l 1 : _ → ℂ) i‖ ≤ 2 := fun i => by rw [Pi.single_apply]; split_ifs <;> norm_num
  have := (norm_le_pi_norm _ e).trans (h (Pi.single l 1) 0 0 (fun j => by simpa using s _) (fun i => s _) (by simp)
    (by rw [comapIdentityEqOfRealHom_2, matrixIdentity_13, map_zero, Matrix.map_zero _ ofReal_zero, mul_zero, zero_mul]))
  simpa [natDegreeNeEval, Pi.single_apply] using this

variable (auImpl : SubfieldCountableCondition) {x₀ y₁ : MatrixMvPolynomialCondition D.n ℝ} (h₀ : x₀ ∈ D.X)
include auImpl h₀
theorem wittVectorIdentity {g : FlipCondition D.n ℂ} (u : IsUnitCondition D g) (t : ComapIdentitySubmoduleCondition D g x₀ y₁) : mvPolynomialEqAeval g x₀ = y₁ :=
  (((auImpl D).2.2 x₀ h₀).2.2.2 _ _ u t).1 _ (Classical.epsilon_spec (p := fun y => ComapIdentitySubmoduleCondition D g x₀ y) ⟨_, t⟩)
theorem comapIffValuation_2 {v : FlipCondition D.n ℤ} (h : D.DifferentiableOnIccCondition (v.map (Int.cast : ℤ → ℂ)) x₀) :
    v.map (Int.cast : ℤ → ℂ) * D.ofRealIdentity_2 x₀ = D.ofRealIdentity_2 x₀ * v.map (Int.cast : ℤ → ℂ) := by
  have e : v.map (Int.cast : ℤ → ℂ) = (v.map (Int.cast : ℤ → ℝ)).map ofReal := Matrix.ext fun _ _ => (ofReal_intCast _).symm
  rw [e] at h ⊢
  have := congrArg ofRealHom.mapMatrix (((auImpl D).2.2 x₀ h₀).2.2.1 _ h)
  rw [map_mul, map_mul] at this
  rw [comapIdentityEqOfRealHom_2]
  exact this

theorem constantCoeffEqAlgebraMap (fixedFieldMemIcc : NumberFieldSubmoduleCondition) {g : ℂ → FlipCondition D.n ℂ} (analyticAtGtPolynomial : submonoidInProof_3 (subalgebraInProof_14 0) g) (elimMono : ∀ s, IsUnitCondition D (g s)) (t : ComapIdentitySubmoduleCondition D (g 0) x₀ y₁) :
    AnalyticAt ℂ (fun s => D.co D.y₀ (mvPolynomialEqAeval (g s) x₀)) 0 ∧ ∀ᶠ s in 𝓝 0, ComapIdentitySubmoduleCondition D (g s) x₀ (mvPolynomialEqAeval (g s) x₀) := by
  obtain ⟨Φ, analyticAtInProof_2, -, hConeEquivFrame⟩ := fixedFieldMemIcc D _ y0Impl y₁ t.1
  have i := differentiableAtGtIntegral (elimMono 0)
  have hAnalyticAtEqSubmonoid : AnalyticAt ℂ (F := submoduleInProof_4 D.n) (fun s => g s * prodMemF (g 0)) 0 := (analyticAtGtPolynomial.mul (submonoidInProof_3.const _)).analyticAtGtPolynomial
  have T : Tendsto (fun s => g s * prodMemF (g 0)) (𝓝 0) (𝓝 1) := by rw [← i]; exact hAnalyticAtEqSubmonoid.continuousAt
  have ev : ∀ᶠ s in 𝓝 0, ComapIdentitySubmoduleCondition D (g s) x₀ (mvPolynomialEqAeval (g s) x₀) ∧ Φ (g s * prodMemF (g 0)) = D.co D.y₀ (mvPolynomialEqAeval (g s) x₀) :=
    (T.eventually (hConeEquivFrame _ univ_mem)).mono fun s e => by
      have u := mulAssocMulNonsingInvCancelLeft (elimMono s) (mulEqLie (elimMono 0) i)
      obtain ⟨y, -, b, c⟩ := e u
      rw [(((auImpl D).2.2 x₀ h₀).2.2.2 _ _ (elimMono 0) t).2.1 _ _ u, mul_assoc, mul_eq_one_comm.1 i, mul_one] at b
      rw [wittVectorIdentity auImpl h₀ (elimMono s) b]
      exact ⟨b, c.symm⟩
  exact ⟨(analyticAtInProof_2.comp_of_eq hAnalyticAtEqSubmonoid i).congr (ev.mono fun _ e => e.2), ev.mono fun _ e => e.1⟩

variable {a : D.IsCompactIndLinearIndependentYData} {k M : ℕ} {ξ : Fin k → MatrixMvPolynomialCondition D.n ℂ} (hξ : ∀ i, D.pm x₀ *ᵥ ξ i = ξ i) {r : ℝ} {V : Set (MatrixMvPolynomialCondition D.n ℝ)}
include hξ
theorem mvPolynomialPolynomial_2 {p : (Fin a.m → ℂ) × (Fin k → ℂ)} (t : ComapIdentitySubmoduleCondition D (G a ξ p) x₀ y₁) (z : Fin a.m → ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) :
    D.subringInProof_7 (a.subringExt z) y₁ y ↔ ComapIdentitySubmoduleCondition D (G a ξ ((z, 0) + p)) x₀ y := by
  rw [addIdentity_39 a ξ auImpl]
  exact (((auImpl D).2.2 x₀ h₀).2.2.2 _ _ (lieInProof_4 a auImpl h₀ hξ p) t).2.1 _ _ (subringExt_3 a auImpl z)

theorem finrankBound (fixedFieldMemIcc : NumberFieldSubmoduleCondition) {Q : (Fin D.n × Fin D.n → ℂ) → (Fin (a.m + k) → ℂ) → Prop} {v : FlipCondition D.n ℤ} {p : Fin (a.m + k) → ℂ}
    (t : ComapIdentitySubmoduleCondition D (G a ξ (P M r p)) x₀ y₁) (hQ : ∀ᶠ ζ in 𝓝 p, (ComapIdentitySubmoduleCondition D (G a ξ (P M r ζ)) x₀ y₁ → ζ = p) ∧
      ∀ d y, ComapIdentitySubmoduleCondition D (G a ξ (P M r ζ)) x₀ y → Q d ζ → y ∈ V ∧ D.DifferentiableOnIccCondition (algebraMapLeMul d) y)
    (h : Germ Q (fun e => v e.1 e.2) p) : MeasureSubgroupEquivCondition V y₁ v := by
  obtain ⟨d, ζ, h1, h2, rfl, h4, h5, h6Impl, h7⟩ := h
  choose H H0 hH using h7
  obtain ⟨b1Impl, b2Impl⟩ := constantCoeffEqAlgebraMap auImpl h₀ fixedFieldMemIcc (g := fun s => G a ξ (P M r (ζ s)))
    (submonoidGt_2 a ξ (subMemMulMemGt M r (subalgebraIffAnalyticAt.2 h2)).1 (subMemMulMemGt M r (subalgebraIffAnalyticAt.2 h2)).2) (fun s => lieInProof_4 a auImpl h₀ hξ _) t
  obtain ⟨ρ, c1, c2⟩ := existsBall (b1Impl.eventually_analyticAt.and (h1.eventually_analyticAt.and (b2Impl.and
    ((h2.continuousAt.eventually hQ).and (h6Impl.and (eventually_all.2 fun e => eventually_all.2 (hH e)))))))
  have e : mvPolynomialEqAeval (G a ξ (P M r (ζ (ρ * 0)))) x₀ = y₁ := by rw [mul_zero]; exact wittVectorIdentity auImpl h₀ (lieInProof_4 a auImpl h₀ hξ _) t
  refine ⟨fun t => mvPolynomialEqAeval (G a ξ (P M r (ζ (ρ * t)))) x₀, fun t => algebraMapLeMul (d (ρ * t)), ⟨differentiableAtGtTop fun t ht => (c1 t ht).1,
    fun t ht => (c1 t ht).2.2.1.1, by_contra fun n => h5 (c2 (fun s => ζ s = ζ 0) fun t ht => (c1 t ht).2.2.2.1.1 ?_)⟩,
    differentiableAtGtTop (f := d) fun t ht => (c1 t ht).2.1, e, ?_, fun j => ⟨H (j 0) (j 1), H0 _ _, fun t ht => ?_⟩,
    fun t ht => (c1 t ht).2.2.2.1.2 _ _ (c1 t ht).2.2.1 (c1 t ht).2.2.2.2.1⟩
  · have m : mvPolynomialEqAeval (G a ξ (P M r (ζ (ρ * t)))) x₀ = y₁ := (by_contra fun m => n ⟨t, ht, m⟩ : _ = _).trans e
    rw [← m]
    exact (c1 t ht).2.2.1
  · change algebraMapLeMul (d (ρ * 0)) = _
    rw [mul_zero, h4]
    rfl
  · refine (congrArg (eval · _) (funext fun i => ?_)).trans ((c1 t ht).2.2.2.2.2 (j 0) (j 1))
    fin_cases i <;> rfl

theorem cardEqLinearMap {v : FlipCondition D.n ℤ} {s : Fin (a.m + k) → ℂ} (h : natDegreeNeEval (submoduleSubfield a v) s = 0) (ζ : Fin (a.m + k) → ℂ) :
    (G a ξ (P M r (ζ + s)))⁻¹ * v.map (Int.cast : ℤ → ℂ) * G a ξ (P M r (ζ + s)) =
      (G a ξ (P M r ζ))⁻¹ * v.map (Int.cast : ℤ → ℂ) * G a ξ (P M r ζ) := by
  have c : Commute (v.map (Int.cast : ℤ → ℂ)) (ad D.L ℂ (a.subringExt ((2 * M : ℂ) • fun j => s (Fin.castAdd k j)))) := by
    rw [subringExtEqMatrix, map_smul, matrixIdentity_13, map_smul, ← matrixIdentity_13]
    exact Commute.smul_right (sub_eq_zero.1 (Matrix.ext fun i j => (matrixGtCastAdd a v s i j).symm.trans (congrFun h _))).symm _
  have c' : Commute (v.map (Int.cast : ℤ → ℂ)) (D.e2 (a.subringExt ((2 * M : ℂ) • fun j => s (Fin.castAdd k j)))) :=
    ((Commute.one_right _).add_right c).add_right ((c.pow_right 2).smul_right _)
  rw [addEqCastAdd M r ζ fun i => (submoduleSubfieldEqNatAdd a v s i).symm.trans (congrFun h _), addIdentity_39 a ξ auImpl, Matrix.mul_inv_rev, mul_assoc, mul_assoc,
    ← mul_assoc (v.map _), c'.eq, mul_assoc, nonsing_inv_mul_cancel_left _ _ (subringExt_3 a auImpl _).1, mul_assoc]

variable (fixedFieldMemIcc : NumberFieldSubmoduleCondition) (hM : 0 < M) {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} (hV : SiegelModularVarieties.F.ClosedImpl D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) V) {η : ℝ}
  (hValuePos_3 : 0 < η) {Θ : (Fin a.m → ℂ) × MatrixMvPolynomialCondition D.n ℂ → κ → ℂ}
  (analyticAtGtPolynomial : AnalyticOnNhd ℂ Θ (ball 0 (Real.exp (Real.pi * η / M)) ×ˢ ball (D.co D.y₀ x₀) η))
  (lamBinEntropy : ∀ᶠ x in 𝓝[D.X] x₀, ∀ z y, (∀ j, -η < (z j).im) → D.subringInProof_7 (a.subringExt z) x y →
    SiegelModularVarieties.IdealIndRenameBindData (Θ (fun j => SiegelModularVarieties.ex (z j / (2 * M)), D.co D.y₀ x)) (θ y))
include fixedFieldMemIcc hValuePos_3 in
theorem maxLeRange {W : Set (MatrixMvPolynomialCondition D.n ℝ)} (hW : W ∈ 𝓝[D.X] x₀) : ∃ (ψ : (Fin k → ℂ) → MatrixMvPolynomialCondition D.n ℂ) (r : ℝ), 0 < r ∧ ∀ u ∈ ball 0 r,
    AnalyticAt ℂ ψ u ∧ ψ u ∈ ball (D.co D.y₀ x₀) η ∧ ∃ x ∈ W, ComapIdentitySubmoduleCondition D (G a ξ (0, u)) x₀ x ∧ D.co D.y₀ x = ψ u := by
  obtain ⟨Φ, analyticAtInProof_2, -, hConeEquivFrame⟩ := fixedFieldMemIcc D _ y0Impl x₀ h₀
  have i : AnalyticAt ℂ (fun u : Fin k → ℂ => ((0 : Fin a.m → ℂ), u)) 0 := analyticAt_const.prod analyticAt_id
  have hMulEqMapMul_2 : AnalyticAt ℂ (fun u => Φ (G a ξ (0, u))) 0 :=
    (analyticAtInProof_2.comp_of_eq (analyticAtInProof_4 a ξ 0) (valueEqZero_21 a ξ)).comp_of_eq i rfl
  have ev : ∀ᶠ u in 𝓝 0, ∃ x ∈ W, ComapIdentitySubmoduleCondition D (G a ξ (0, u)) x₀ x ∧ D.co D.y₀ x = Φ (G a ξ (0, u)) :=
    (((tendstoInProof_5 a ξ).comp i.continuousAt).eventually (hConeEquivFrame W hW)).mono fun u e => e (lieInProof_4 a auImpl h₀ hξ _)
  obtain ⟨x, -, t, e⟩ := ev.self_of_nhds
  rw [show G a ξ (0, 0) = 1 from valueEqZero_21 a ξ] at t
  rw [(((auImpl D).2.2 x₀ h₀).2.2.2 _ _ mulOneOneMulVec (grindInProof h₀)).1 x t] at e
  rw [e]
  exact ⟨_, Metric.eventually_nhds_iff_ball.1 (hMulEqMapMul_2.eventually_analyticAt.and
    ((hMulEqMapMul_2.continuousAt.eventually_mem (ball_mem_nhds _ hValuePos_3)).and ev))⟩

include fixedFieldMemIcc hM hV hValuePos_3 analyticAtGtPolynomial lamBinEntropy
theorem chartImpl : ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r < r₁ → r ≤ 1 / 4 → ∃ (n : ℕ) (F : Fin n → (Fin (a.m + k) → ℂ) → ℂ),
    (∀ q ∈ closure (ofRealIdentity_5 '' {ζ | (∀ j, 0 ≤ (ζ j).im) ∧ ‖(P M r ζ).2‖ < r}), ∀ i, AnalyticAt ℂ (F i) q) ∧
    ∀ ζ y, (∀ j, -r < ((P M r ζ).1 j).im) → ‖(P M r ζ).2‖ < r → ComapIdentitySubmoduleCondition D (G a ξ (P M r ζ)) x₀ y →
      (y ∈ V ↔ ∀ i, F i (ofRealIdentity_5 ζ) = 0) := by
  obtain ⟨ψ, r₁, tendstoGtAtTop, hψ⟩ := maxLeRange auImpl h₀ hξ fixedFieldMemIcc hValuePos_3 (a := a) lamBinEntropy
  obtain ⟨n, Q, hQ⟩ := aevalNeEval hV
  clear lamBinEntropy hV fixedFieldMemIcc
  refine ⟨min r₁ η, lt_min tendstoGtAtTop hValuePos_3, fun r tendstoGtAtTop r1 r2 => ⟨n, fun i q => eval (Θ (fun j => Real.exp (Real.pi * r / M) *
    q (Fin.castAdd k j), ψ fun i => logLeNatAbs (q (Fin.natAdd a.m i)))) (Q i), fun q hq i => ?_, fun ζ y h1 h2 t => ?_⟩⟩
  · obtain ⟨q1Impl, u, hu, e⟩ : q ∈ closedBall 0 1 ∩ (fun q i => q (Fin.natAdd a.m i)) ⁻¹'
        ((fun u i => exp (2 * Real.pi * I * (u i + I))) '' closedBall (0 : Fin k → ℂ) r) := by
      refine closure_minimal ?_ (isClosed_closedBall.inter
        (((isCompact_closedBall _ _).image (by fun_prop)).isClosed.preimage (by fun_prop))) hq
      rintro _ ⟨ζ, ⟨b, c⟩, rfl⟩
      refine ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_), _,
        mem_closedBall_zero_iff.2 c.le, funext fun i => by simp only [P, ofRealIdentity_5, sub_add_cancel]⟩
      rw [ofRealIdentity_5, norm_exp, Real.exp_le_one_iff]
      simpa using mul_nonneg Real.two_pi_pos.le (b j)
    rw [mem_closedBall_zero_iff] at q1Impl hu
    have l := fun i => expEqAnalyticAt (((norm_le_pi_norm u i).trans hu).trans r2)
    simp only [fun i => show exp (2 * Real.pi * I * (u i + I)) = q (Fin.natAdd a.m i) from congrFun e i] at l
    obtain ⟨b1Impl, b2Impl, -⟩ := hψ u (mem_ball_zero_iff.2 (hu.trans_lt (r1.trans_le (min_le_left _ _))))
    have c : ∀ j, AnalyticAt ℂ (fun q : Fin (a.m + k) → ℂ => q j) q := subalgebraIffAnalyticAt.2 analyticAt_id
    have e' : (fun i => logLeNatAbs (q (Fin.natAdd a.m i))) = u := funext fun i => (l i).1
    have c1 : AnalyticAt ℂ (fun (q : Fin (a.m + k) → ℂ) i => logLeNatAbs (q (Fin.natAdd a.m i))) q :=
      subalgebraIffAnalyticAt.1 fun i => (l i).2.comp_of_eq (c _) rfl
    have c2 : AnalyticAt ℂ (fun (q : Fin (a.m + k) → ℂ) j => (Real.exp (Real.pi * r / M) : ℂ) * q (Fin.castAdd k j)) q :=
      subalgebraIffAnalyticAt.1 fun j => analyticAt_const.mul (c _)
    refine SiegelModularVarieties.CountImpl.analyticAtGtMvPolynomial _ q (subalgebraIffAnalyticAt.2 ((analyticAtGtPolynomial _ ⟨mem_ball_zero_iff.2 ((pi_norm_lt_iff (Real.exp_pos _)).2 fun j => ?_),
      ?_⟩).comp_of_eq (c2.prod (b1Impl.comp_of_eq c1 e')) rfl)) (Q i)
    · refine (norm_mul _ _).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) ((norm_le_pi_norm q _).trans q1Impl)).trans_lt ?_)
      rw [Complex.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_exp]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (r1.trans_le (min_le_right _ _)) Real.pi_pos) (Nat.cast_pos.2 hM)
    · rwa [← e'] at b2Impl
  · obtain ⟨-, -, x, m, t', e⟩ := hψ _ (mem_ball_zero_iff.2 (h2.trans (r1.trans_le (min_le_left _ _))))
    have := m _ y (fun j => (neg_lt_neg (r1.trans_le (min_le_right _ _))).trans (h1 j)) ((mvPolynomialPolynomial_2 auImpl h₀ hξ t' _ y).2 (by
      rwa [Prod.mk_add_mk, add_zero, zero_add]))
    rw [e] at this
    have e1 : (fun j => (Real.exp (Real.pi * r / M) : ℂ) * ofRealIdentity_5 ζ (Fin.castAdd k j)) =
        fun j => SiegelModularVarieties.ex ((P M r ζ).1 j / (2 * M)) := funext fun j => by
      simp only [SiegelModularVarieties.ex, ofRealIdentity_5, P]
      rw [ofReal_exp, ← exp_add, sub_div, mul_div_cancel_left₀ _ (modelInProof_2 hM)]
      congr 1
      push_cast
      linear_combination (Real.pi * r / M : ℂ) * I_mul_I
    have e2 : (fun i => logLeNatAbs (ofRealIdentity_5 ζ (Fin.natAdd a.m i))) = (P M r ζ).2 := funext fun i => by
      simpa only [P, ofRealIdentity_5, sub_add_cancel] using (expEqAnalyticAt (((norm_le_pi_norm _ i).trans h2.le).trans r2)).1
    exact hQ y t.1 _ (by rw [e1, e2]; exact this)

omit hξ
theorem detLog (h0 : ClosureAnalyticAtCondition) (sl : SubringExtCondition) (B : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ s ∈ 𝓝[D.X] x₀, NormedAddCommGroupNormedSpace_2 ε (filterInProof_5 V) (MeasureSubgroupEquivCondition V) (SSImpl a B s) := by
  classical
  obtain ⟨k, ξ, hξ, s1, O, hO, s2⟩ := sl D a x₀ h₀
  replace s1 : ∀ O ∈ 𝓝 0, {x | ∃ p ∈ O, ComapIdentitySubmoduleCondition D (G a ξ p) x₀ x} ∈ 𝓝[D.X] x₀ := s1
  replace s2 : ∀ p ∈ O, ∀ p' ∈ O, ∀ x, ComapIdentitySubmoduleCondition D (G a ξ p) x₀ x → ComapIdentitySubmoduleCondition D (G a ξ p') x₀ x → p = p' := s2
  obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨r₁, tendstoGtAtTop, hr⟩ := chartImpl auImpl h₀ hξ fixedFieldMemIcc hM hV hValuePos_3 analyticAtGtPolynomial lamBinEntropy
  obtain ⟨r, tendstoGtAtTop, r1⟩ := exists_between (lt_min tendstoGtAtTop (lt_min δ0 (by norm_num : (0 : ℝ) < 1 / 4)))
  rw [lt_min_iff, lt_min_iff] at r1
  obtain ⟨n, F, hcoordEach, NumberFieldLamCondition⟩ := hr r tendstoGtAtTop r1.1 r1.2.2.le
  obtain ⟨R, hR⟩ := rel a ξ M r x₀
  obtain ⟨c, c1, hc⟩ := submoduleSubfieldLeMul a (k := k) M hM B
  clear hr lamBinEntropy analyticAtGtPolynomial hV sl
  have elimMono := lieInProof_4 a auImpl h₀ hξ
  simp only [fun p => (inv_eq_right_inv (differentiableAtGtIntegral (elimMono p))).symm] at hR
  have mvPolynomialIff : ∀ {ζ y} d, ComapIdentitySubmoduleCondition D (G a ξ (P M r ζ)) x₀ y → (ValuationSubmonoidCondition R d ζ ↔ D.DifferentiableOnIccCondition (algebraMapLeMul d) y) := fun d t =>
    (hR d _).trans ((((auImpl D).2.2 x₀ h₀).2.2.2 _ _ (elimMono _) t).2.2 _).symm
  have hE : ∀ ζ, MvPolynomialTotalDegreeCondition_2 F (fun i j => if i = j then 1 else 0) ζ ↔ ∀ i, F i (ofRealIdentity_5 ζ) = 0 := fun ζ => by simp [MvPolynomialTotalDegreeCondition_2]
  let 𝔉 : Set (Fin (a.m + k) → ℂ) := {ζ | ∃ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) ∧ ‖(-fun j => I * (t j : ℂ), 0) + P M r ζ‖ < r ∧
    (∃ x, ComapIdentitySubmoduleCondition D (G a ξ ((-fun j => I * (t j : ℂ), 0) + P M r ζ)) x₀ x) ∧ ComapIdentitySubmoduleCondition D (G a ξ (P M r ζ)) x₀ (mvPolynomialEqAeval (G a ξ (P M r ζ)) x₀) ∧
      ‖mvPolynomialEqAeval (G a ξ (P M r ζ)) x₀ + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ B}
  have sub : 𝔉 ⊆ {ζ | (∀ j, 0 ≤ (ζ j).im) ∧ ‖(P M r ζ).2‖ < r} :=
    fun ζ ⟨t, ht, e, _⟩ => ⟨fun j => ((box hM e tendstoGtAtTop r1.2.2.le ht).1 j).1, (isOpenMemTarget hM e).2⟩
  obtain ⟨C, hC⟩ := h0 _ (Finset.univ.sup fun l => (R l).totalDegree) (Fin D.n × Fin D.n)
    ((Fin D.n × Fin D.n) ⊕ (Fin D.n × Fin D.n)) ((Fin D.n × Fin D.n) ⊕ Fin k) (Fin n) (Fin n) F 𝔉 1
    (fun ζ ⟨t, ht, e, _⟩ => (box hM e tendstoGtAtTop r1.2.2.le ht).1) (fun q hq => hcoordEach q (closure_mono (Set.image_mono sub) hq)) ε hε
  refine ⟨_, s1 _ (ball_mem_nhds 0 tendstoGtAtTop), C * c ^ ε, fun T S v hT hS hcard => ?_⟩
  obtain ⟨S', hS', rfl⟩ := (Finset.subset_set_image_iff (s := 𝔉) (f := fun ζ => mvPolynomialEqAeval (G a ξ (P M r ζ)) x₀)).1 fun y hy => by
    obtain ⟨t, ht, x, ⟨p, m, u⟩, w, b⟩ := (hS y hy).1
    obtain ⟨ζ, e⟩ := surjectiveInProof_12 r hM ((fun j => I * (t j : ℂ), 0) + p)
    have e' : (-fun j => I * (t j : ℂ), 0) + P M r ζ = p := by
      rw [e]; exact Prod.ext (neg_add_cancel_left _ _) (by simp)
    have w' := (mvPolynomialPolynomial_2 auImpl h₀ hξ u _ y).1 w
    rw [← e] at w'
    have f := wittVectorIdentity auImpl h₀ (elimMono _) w'
    exact ⟨ζ, ⟨t, ht, by rw [e']; exact mem_ball_zero_iff.1 m, ⟨x, by rw [e']; exact u⟩, by rwa [f], by rwa [f]⟩, f⟩
  have hS2 := fun ζ (h : ζ ∈ S') => (hS _ (Finset.mem_image_of_mem _ h)).2
  have hT' : T ≤ c * T := le_mul_of_one_le_left (by linarith) c1
  have mulLeCast : ∀ (v : FlipCondition D.n ℤ) ζ, ValuationSubmonoidCondition R (fun e => (v e.1 e.2 : ℂ)) ζ ↔
      D.DifferentiableOnIccCondition ((G a ξ (P M r ζ))⁻¹ * v.map (Int.cast : ℤ → ℂ) * G a ξ (P M r ζ)) x₀ := fun v => hR _
  have matrixInProof_58 : ∀ {ζ y} (v : FlipCondition D.n ℤ), ComapIdentitySubmoduleCondition D (G a ξ (P M r ζ)) x₀ y →
      (ValuationSubmonoidCondition R (fun e => (v e.1 e.2 : ℂ)) ζ ↔ D.DifferentiableOnIccCondition (v.map (Int.cast : ℤ → ℂ)) y) := fun v => mvPolynomialIff _
  have key : ∀ v : FlipCondition D.n ℤ, (∀ i j, |(v i j : ℝ)| ≤ T) → (∀ e j, |(submoduleSubfield a (k := k) v e j : ℝ)| ≤ c * T) ∧
      (∀ s ζ, natDegreeNeEval (submoduleSubfield a v) s = 0 → ValuationSubmonoidCondition R (fun e => (v e.1 e.2 : ℂ)) ζ → ValuationSubmonoidCondition R (fun e => (v e.1 e.2 : ℂ)) (ζ + s)) ∧
      ∀ p ∈ S', ValuationSubmonoidCondition R (fun e => (v e.1 e.2 : ℂ)) p → ‖natDegreeNeEval (submoduleSubfield a v) p‖ ≤ c * T := fun v b => by
    refine ⟨submoduleSubfieldLeC a (hc v T hT b), fun s ζ hs h => ?_, fun p hp h => ?_⟩
    · rwa [mulLeCast, cardEqLinearMap auImpl h₀ hξ hs ζ, ← mulLeCast]
    · obtain ⟨t, ht, e, -, w, b'⟩ := hS' hp
      exact hc v T hT b p t _ (box hM e tendstoGtAtTop r1.2.2.le ht).2.1 (box hM e tendstoGtAtTop r1.2.2.le ht).2.2.1
        (b'.trans (le_abs_self _)) (comapIffValuation_2 auImpl w.1 ((matrixInProof_58 v w).1 h))
  obtain ⟨p, hp, p', hp', hG⟩ := hC (c * T) S' (fun ζ e => v (mvPolynomialEqAeval (G a ξ (P M r ζ)) x₀) e.1 e.2)
    (fun i j => if i = j then 1 else 0) R (hT.trans hT')
    (fun l => Finset.le_sup (f := fun l => (R l).totalDegree) (Finset.mem_univ l))
    (fun p hp => by
      obtain ⟨t, ht, e, -, w, -⟩ := hS' hp
      exact ⟨hS' hp, (hE p).2 ((NumberFieldLamCondition _ _ (box hM e tendstoGtAtTop r1.2.2.le ht).2.2.2 (isOpenMemTarget hM e).2 w).1 (hS2 p hp).1),
        (matrixInProof_58 (v _) w).2 (hS2 p hp).2.1, fun e => ((hS2 p hp).2.2 _ _).trans hT'⟩)
    (fun p' hp' => ⟨_, key (v _) (hS2 p' hp').2.2⟩)
    (by
      rw [Real.mul_rpow (by linarith) (by linarith), ← mul_assoc]
      exact hcard.trans_le (Nat.cast_le.2 Finset.card_image_le))
  obtain ⟨t, ht, e, ⟨x, u⟩, w, -⟩ := hS' hp
  have ev : ∀ᶠ ζ in 𝓝 p, ‖(-fun j => I * (t j : ℂ), 0) + P M r ζ‖ < r :=
    (continuous_const.add (continuousInProof_17 M r)).norm.continuousAt.eventually_lt continuousAt_const e
  exact ⟨_, Finset.mem_image_of_mem _ hp, _, Finset.mem_image_of_mem _ hp', finrankBound auImpl h₀ hξ fixedFieldMemIcc
    (Q := fun d ζ => MvPolynomialTotalDegreeCondition_2 F (fun i j => if i = j then 1 else 0) ζ ∧ ValuationSubmonoidCondition R d ζ) w (ev.mono fun ζ e' =>
      ⟨fun w' => injectiveInProof_70 r hM (add_left_cancel (s2 _ (hδ (mem_ball_zero_iff.2 (e'.trans r1.2.1))) _
        (hδ (mem_ball_zero_iff.2 (e.trans r1.2.1))) x ((mvPolynomialPolynomial_2 auImpl h₀ hξ w' _ x).1 ((mvPolynomialPolynomial_2 auImpl h₀ hξ w _ x).2 u)) u)),
      fun d y w' q => ⟨(NumberFieldLamCondition _ _ (box hM e' tendstoGtAtTop r1.2.2.le ht).2.2.2 (isOpenMemTarget hM e').2 w').2 ((hE ζ).1 q.1), (mvPolynomialIff _ w').1 q.2⟩⟩) hG⟩

omit auImpl h₀ fixedFieldMemIcc hM hV hValuePos_3 analyticAtGtPolynomial lamBinEntropy
theorem countImpl : onePosMvPolynomial := fun h0 _ auImpl fixedFieldMemIcc sl valuationLePow lamBinEntropy D M κ _ θ 𝒯 hM h3 b a V ε hV hε => by
  obtain ⟨B, hB⟩ := valuationLePow D a
  obtain ⟨C, hC⟩ := a.existsValuationSubringAlgebraMap.1.induction_on (p := fun s => NormedAddCommGroupNormedSpace_2 ε (filterInProof_5 V) (MeasureSubgroupEquivCondition V) (SSImpl a B s))
    (NormedAddCommGroupNormedSpace_2.aevalIff fun _ ⟨_, _, _, h, _⟩ => h)
    (fun _ _ e h => h.mvPolynomialNeAeval_2 h fun _ ⟨t, ht, x, m, w⟩ => Or.inl ⟨t, ht, x, e m, w⟩)
    (fun _ _ h k => h.mvPolynomialNeAeval_2 k fun _ ⟨t, ht, x, m, w⟩ => m.imp (fun m => ⟨t, ht, x, m, w⟩) fun m => ⟨t, ht, x, m, w⟩)
    fun x hx => by
      obtain ⟨η, hValuePos_3, Θ, analyticAtGtPolynomial, m⟩ := lamBinEntropy D M κ θ 𝒯 hM h3 b a x hx
      obtain ⟨s, hs, h⟩ := detLog auImpl (a.existsValuationSubringAlgebraMap.2 hx) fixedFieldMemIcc hM hV hValuePos_3 analyticAtGtPolynomial m h0 sl B hε
      exact ⟨s, nhdsWithin_mono _ a.existsValuationSubringAlgebraMap.2 hs, h⟩
  exact ⟨C, fun T S v hT hS => hC T S v hT fun p hp => ⟨hB (hS p hp).2.1, (hS p hp).1, (hS p hp).2.2⟩⟩

end PureShimura.N.EventuallyNhdsIffBallGermTheory
