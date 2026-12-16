import P.MixedShimuraVarieties.ThetaFormComparison.DynamicalSetting
import P.MixedShimuraVarieties.CutOutByForms.SubmoduleCompletion
import P.MixedShimuraVarieties.MixedShimuraData.SubgroupZModSpanIdentityDerivation
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord
import P.MixedShimuraVarieties.CutOutByForms.ForallMemImageGood
import P.MixedShimuraVarieties.MixedSiegelBounds.LeAddRightSelfLeFactorial
import P.MixedShimuraVarieties.CutOutByForms.TransitionMap
import P.MixedShimuraVarieties.MixedShimuraData.ContinuousOnMemBall

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.commuteInProof.FunLeftInjectiveOfSurjectiveExistsTheory
open Matrix PureShimura MixedShimura MixedShimura.SubmoduleFinAttributeCandData MvPolynomial Filter Topology Set OptimalSubvarieties.JacobiForms
open SiegelModularVarieties (Pt IdealIndRenameBindData)
open SiegelModularVarieties.F (isHomogeneousIdentity)
open OptimalSubvarieties (co detEqUniv elimAddCases)
open SiegelOptimalBounds (SubfieldWittVectorCondition E MvPolynomialEvalCondition_5 Le)
open PureShimuraBounds.B (ZModTailDistSigData)
open MixedSiegelBounds.A (kkImpl)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {A A' κ κ' : Type} [Fintype κ] [Fintype κ'] {Y S W : Set A} {W' : Set A'} {θ : A → κ → ℂ} {θ' : A' → κ' → ℂ} {δ ω k : ℕ}
  (L : (κ → ℂ) →ₗ[ℂ] (κ' → ℂ))
omit [Fintype κ'] in
theorem pull {P : MvPolynomial κ' ℂ} (h : SubfieldWittVectorCondition univ δ P) : ∃ P', SubfieldWittVectorCondition univ δ P' ∧ ∀ x, eval x P' = eval (L x) P := by
  classical
  obtain ⟨⟨k, a, b⟩, -⟩ := h
  refine ⟨eval₂Hom C (fun i => ∑ j, C (L (Pi.single j 1) i) * X j) P, ⟨⟨k, a, one_mul k ▸ b.eval₂ _ _ (isHomogeneous_C κ) fun _ =>
    .sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _⟩, fun _ => trivial⟩, fun x => RingHom.congr_fun (f := (eval x).comp _)
      (ringHom_ext (fun _ => by simp) fun i => ?_) P⟩
  conv_rhs => rw [pi_eq_sum_univ' x]
  simp [mul_comm]
omit [Fintype κ] in
theorem univInProof_3 (s : W ⊆ Y) (h : ∀ p ∈ Y, p ∉ W → ∃ P, SubfieldWittVectorCondition univ δ P ∧ eval (θ p) P ≠ 0 ∧ ∀ q ∈ W, eval (θ q) P = 0) : MvPolynomialEvalCondition_5 Y θ univ δ W :=
  ⟨{P | SubfieldWittVectorCondition univ δ P ∧ ∀ q ∈ W, eval (θ q) P = 0}, fun _ => And.left, Subset.antisymm (fun p m => ⟨s m, fun _ u => u.2 p m⟩)
    fun p m => by_contra fun n => let ⟨P, a, b, c⟩ := h p m.1 n; b (m.2 P ⟨a, c⟩)⟩
theorem primrecGtEncode {P : MvPolynomial κ ℂ} (h : SubfieldWittVectorCondition univ δ P) {x y} (p : IdealIndRenameBindData x y) : eval y P = 0 ↔ eval x P = 0 :=
  let ⟨⟨k, _, a⟩, b⟩ := h; evalIff_2 (θ := id) (f := fun x => eval x P) ⟨k, P, a, b, rfl⟩ p
theorem cardInProof_120 {𝒯} (fx : SiegelOptimalBounds.subgroupRingAut) (finsuppAntidiagIffDegree : SiegelModularVarieties.F.ModelInProof Y θ 𝒯) (hS : SiegelModularVarieties.F.Subvariety Y (isHomogeneousIdentity θ) S) (hω : Fintype.card κ + 2 ≤ ω)
    (hd : MixedSiegelBounds.MvPolynomialUnivCondition θ (SiegelModularVarieties.F.dim Y (isHomogeneousIdentity θ) S) ω S) (l : W ⊆ S) (on : ∀ p ∈ S, ∃ z ∈ W, IdealIndRenameBindData (θ z) (θ p)) :
    ZModTailDistSigData W θ ((ω ^ kkImpl (Fintype.card κ) + 1) ^ kkImpl (Fintype.card κ)) := fun U F P hF hP => by
  have sY := computableGtSub hS.1
  have n0 := (fx.submoduleMatrix_13 _ _ _ (fx.coeffX_2 _ _ _ _ _ finsuppAntidiagIffDegree).1).1
  have cl : ∀ Z, SiegelModularVarieties.F.ClosedImpl S (isHomogeneousIdentity θ) Z ↔ SiegelModularVarieties.F.ClosedImpl Y (isHomogeneousIdentity θ) Z ∧ Z ⊆ S := fun Z => ⟨fun h => ⟨closedInProof_2 ((computableGtSub h).trans sY) fun p m n =>
    (em (p ∈ S)).elim (fun s => valueNeZero_41 h s n) fun s => (valueNeZero_41 hS.1 m s).imp fun _ z => ⟨z.1, fun q u => z.2.1 q (computableGtSub h u), z.2.2⟩,
      computableGtSub h⟩, fun h => closedInProof_2 h.2 fun p m n => valueNeZero_41 h.1 (sY m) n⟩
  have mvPolynomialInProof_9 : ∀ Z ⊆ S, SiegelModularVarieties.F.Subvariety S (isHomogeneousIdentity θ) Z ↔ SiegelModularVarieties.F.Subvariety Y (isHomogeneousIdentity θ) Z := fun Z s => ⟨fun h => ⟨((cl Z).1 h.1).1, h.2.1,
    fun A B a b u => (h.2.2 (A ∩ S) (B ∩ S) ((cl _).2 ⟨n0 _ _ a hS.1, inter_subset_right⟩) ((cl _).2 ⟨n0 _ _ b hS.1, inter_subset_right⟩)
      fun p m => (u m).imp (⟨·, s m⟩) (⟨·, s m⟩)).imp (·.trans inter_subset_left) (·.trans inter_subset_left)⟩,
    fun h => ⟨(cl Z).2 ⟨h.1, s⟩, h.2.1, fun A B a b => h.2.2 A B ((cl A).1 a).1 ((cl B).1 b).1⟩⟩
  have idealMvPowerSeries_4 : SiegelModularVarieties.F.ModelInProof S θ 𝒯 := ⟨fun p m => finsuppAntidiagIffDegree.ne p (sY m), fun p m => finsuppAntidiagIffDegree.aevalIdentity_3 p (sY m), fun x x0 c h => by
    obtain ⟨p, m, q⟩ := finsuppAntidiagIffDegree.image x x0 c fun k P a b => h k P a fun τ t => b τ (sY t)
    refine ⟨p, by_contra fun n => ?_, q⟩
    obtain ⟨_, ⟨k, P, a, e, rfl⟩, b, d⟩ := valueNeZero_41 hS.1 m n
    exact d ((primrecGtEncode ⟨⟨k, le_rfl, a⟩, e⟩ q).1 (h k P a b))⟩
  rw [← show SiegelModularVarieties.F.dim S (isHomogeneousIdentity θ) S = SiegelModularVarieties.F.dim Y (isHomogeneousIdentity θ) S from congrArg sSup (Set.ext fun _ => exists_congr fun _ => and_congr_right fun _ =>
    forall_congr' fun _ => and_congr_left (mvPolynomialInProof_9 _))] at hd
  have n1 := fx.submoduleMatrix_13 _ _ _ (fx.coeffX_2 _ _ _ _ _ idealMvPowerSeries_4).1
  have mvPolynomialInProof : ω ≤ ω ^ kkImpl (Fintype.card κ) := Nat.le_self_pow ((by positivity : 0 < _).trans_le (MixedSiegelBounds.A.powBoundInProof_343 _)).ne' ω
  have isUnitComap : MvPolynomialEvalCondition_5 S θ univ (ω ^ kkImpl (Fintype.card κ) + 1) {p ∈ S | θ p ∈ U} := univInProof_3 (sep_subset _ _) fun p m n => by
    obtain ⟨f, a, b⟩ := Submodule.exists_le_ker_of_notMem fun u => n ⟨m, u⟩
    obtain ⟨Q, c, d⟩ := pull (LinearMap.pi fun _ : Unit => f) ⟨⟨1, Nat.le_add_left _ _, isHomogeneous_X ℂ ()⟩, fun _ => trivial⟩
    exact ⟨Q, c, ((d _).trans (eval_X _)).trans_ne a, fun q u => ((d _).trans (eval_X _)).trans (b u.2)⟩
  have cc : SiegelModularVarieties.F.ClosedImpl S (isHomogeneousIdentity θ) {p ∈ S | θ p ∈ U} := closedInProof_2 (sep_subset _ _) fun p m n => by
    obtain ⟨𝒢, a, e⟩ := isUnitComap
    obtain ⟨Q, b, d⟩ : ∃ Q ∈ 𝒢, eval (θ p) Q ≠ 0 := by_contra fun z => n (e.ge ⟨m, fun Q b => by_contra fun d => z ⟨Q, b, d⟩⟩)
    obtain ⟨⟨k, -, u⟩, v⟩ := a Q b
    exact ⟨_, ⟨k, Q, u, v, rfl⟩, fun q t => (e.le t).2 Q b, d⟩
  have traceEqZero := fun {p} m => detLogIff idealMvPowerSeries_4.ne (p := p) m
  have i : ∀ {x Z}, SiegelModularVarieties.F.ClosedImpl S (isHomogeneousIdentity θ) Z → x ∈ Z → {q ∈ S | IdealIndRenameBindData (θ x) (θ q)} ⊆ Z := fun c u q v => (ackMembershipMembership c (computableGtSub c u) v.1 v.2).2 u
  refine ((ncard_coe_finset P).symm.trans_le (ncard_le_ncard_of_injOn (fun x => {q ∈ S | IdealIndRenameBindData (θ x) (θ q)}) (fun x u => ?_)
    (fun x u y v e => (hP x u).2.2 y v (e.ge ⟨l (hP y v).1, oneNeZeroOneSmul _⟩).2) (n1.2.1 _ cc).1)).trans
      (MixedSiegelBounds.A.ncardCard_2 fx idealMvPowerSeries_4 (MixedSiegelBounds.A.cardInProof_33 fx idealMvPowerSeries_4 ((mvPolynomialInProof_9 S subset_rfl).2 hS) hω hd) le_rfl (hω.trans (mvPolynomialInProof.trans (Nat.le_succ _))) isUnitComap).1
  have m := l (hP x u).1
  have m0 : x ∈ {q ∈ S | IdealIndRenameBindData (θ x) (θ q)} := ⟨m, oneNeZeroOneSmul _⟩
  refine ⟨⟨⟨traceEqZero m, ⟨x, m0⟩, fun A B a b t => (t m0).imp (i a) (i b)⟩, i cc ⟨m, (hP x u).2.1⟩⟩, fun Z z t => ?_⟩
  obtain ⟨_, ⟨y, v, rfl⟩, w⟩ := (n1.2.2.1 ((fun y => {q ∈ S | IdealIndRenameBindData (θ y) (θ q)}) '' (F ∩ W)) ((F.finite_toSet.inter_of_left _).image _)
    (forall_mem_image.2 fun y v => traceEqZero (l v.2))).2 Z z.1 fun p b => by
      obtain ⟨q, c, d⟩ := on p (z.2 b).1
      obtain ⟨y, y1Impl, y2, hRLeY⟩ := hF q c ((ackMembershipMembership cc (l c) (z.2 b).1 d).1 (z.2 b)).2
      exact ⟨_, ⟨y, ⟨y1Impl, y2⟩, rfl⟩, i (traceEqZero (l y2)) ⟨l c, hRLeY⟩ ⟨(z.2 b).1, d⟩⟩
  exact w.trans (i (traceEqZero m) ((ackMembershipMembership (traceEqZero m) (l v.2) m (w (t m0)).2).1 m0))
variable {L} (i : Function.Injective L) {φ : A' → A} (m : ∀ z ∈ W', φ z ∈ W ∧ θ' z = L (θ (φ z)))
include i
omit [Fintype κ] [Fintype κ'] in
theorem iffExistsCongrAndCongrRight {x y} : IdealIndRenameBindData (L x) (L y) ↔ IdealIndRenameBindData x y := exists_congr fun s => and_congr_right fun _ => by rw [← map_smul, i.eq_iff]
include m
theorem existsLeftInverseOfInjectiveLinearGt {u : A → ℂ} (h : CoeffWeightedHomogeneousComponent W θ k u) : CoeffWeightedHomogeneousComponent W' θ' k fun z => u (φ z) := by
  obtain ⟨π, e⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 i)
  obtain ⟨h, C, c⟩ := h
  refine ⟨fun x a y b s t => h _ (m x a).1 _ (m y b).1 s (i (by rw [map_smul, ← (m x a).2, ← (m y b).2, t])),
    |C| * ‖π.toContinuousLinearMap‖ ^ k, fun x a => (c _ (m x a).1).trans ?_⟩
  rw [mul_assoc, ← mul_pow, (m x a).2]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) ((congrArg norm (LinearMap.congr_fun e _)).symm.trans_le
    (π.toContinuousLinearMap.le_opNorm _)) k) (by positivity) (abs_nonneg C)
omit [Fintype κ] [Fintype κ'] in
theorem subringIdentityEqMul (on : ∀ x ∈ W, ∃ z ∈ W', φ z = x) (h : ZModTailDistSigData W θ δ) : ZModTailDistSigData W' θ' δ := fun U F P hF hP => by
  classical
  have p : ∀ x ∈ P, ∀ y ∈ P, IdealIndRenameBindData (θ (φ x)) (θ (φ y)) → x = y := fun x u y v t => (hP x u).2.2 y v (by
    rwa [(m x (hP x u).1).2, (m y (hP y v).1).2, iffExistsCongrAndCongrRight i])
  rw [← Finset.card_image_of_injOn (f := φ) fun x u y v e => p x u y v (e ▸ oneNeZeroOneSmul _)]
  refine h (U.comap L) (F.image φ) _ (fun x u v => ?_) (Finset.forall_mem_image.2 fun x u => ⟨(m x (hP x u).1).1,
    Submodule.mem_comap.2 ((m x (hP x u).1).2 ▸ (hP x u).2.1), Finset.forall_mem_image.2 fun y v t => congrArg φ (p x u y v t)⟩)
  obtain ⟨z, w, rfl⟩ := on x u
  obtain ⟨y, y1Impl, y2, hRLeY⟩ := hF z w ((m z w).2.symm ▸ Submodule.mem_comap.1 v)
  exact ⟨_, Finset.mem_image_of_mem _ y1Impl, (m y y2).1, by rwa [(m y y2).2, (m z w).2, iffExistsCongrAndCongrRight i] at hRLeY⟩
end

def mvPolynomialEqAeval : Dt := ⟨0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, 0, Subsingleton.elim _ _,
  (Subsingleton.elim 1 _).subst (motive := PosDef) PosDef.one⟩
theorem polynomialIdentity_26 (boundedDegreePolynomial : SubringBaseCondition) (ambientImpl_2 : IsAlgClosedSubmoduleCondition) (l1 : LieMinpolyIdentityCondition) (aevalIdentityElim : SubringBaseCondition_2) (sep : PolynomialNatDegreeCondition) {g r M Δ k : ℕ} (lv : MixedSiegelBounds.subringInProof 7 g M) {𝔥} {T : Pt (g + r)}
    (ad : OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 T) {u : Pt (g + r) → ℂ} (fb : ZModTailDistSigData (OptimalSubvarieties.submoduleSubmodule 𝔥 T) (co M) Δ) (mvPolynomialInProof : 0 < k)
    (analyticAtGtPolynomial : ∀ (ι : Type) [Fintype ι] (Φ : (ι → ℂ) → Pt (g + r)) v, (∀ i j, AnalyticAt ℂ (fun v => Φ v i j) v) →
      (∀ᶠ v in 𝓝 v, Φ v ∈ OptimalSubvarieties.submoduleSubmodule 𝔥 T) → AnalyticAt ℂ (fun v => u (Φ v)) v) (hb : CoeffWeightedHomogeneousComponent (OptimalSubvarieties.submoduleSubmodule 𝔥 T) (co M) k u) {p} (m : p ∈ OptimalSubvarieties.submoduleSubmodule 𝔥 T)
    (u0 : u p ≠ 0) : ∃ P, SubfieldWittVectorCondition univ (Δ * k) P ∧ eval (co M p) P ≠ 0 ∧ ∀ z ∈ OptimalSubvarieties.submoduleSubmodule 𝔥 T, u z = 0 → eval (co M z) P = 0 := by
  obtain ⟨B, hB⟩ := ambientImpl_2 g mvPolynomialEqAeval
  have : Subsingleton (MatrixMvPolynomialCondition B.D.n ℝ) := by rw [hB]; exact inferInstanceAs (Subsingleton (Fin 0 → ℝ))
  have maxLeMaxRightMap := lv.aDvdM three_pos (SiegelOptimalBounds.cardLeMinpoly 7 (by omega))
  obtain ⟨_, θ, _, bs⟩ := boundedDegreePolynomial B.D M lv.1 maxLeMaxRightMap
  obtain ⟨⟨-, -, ⟨_, _, valuationLtOne⟩, -⟩, ⟨_, finsuppAntidiagIffDegree⟩, -, al⟩ := aevalIdentityElim g M lv r B _ θ _ bs
  have y0Impl : B.D.y₀ ∈ B.D.X := mem_connectedComponentIn B.D.mem
  obtain ⟨j, j0Impl⟩ := Function.ne_iff.1 (bs.model.ne _ y0Impl)
  have xMembership_2 : ∀ z : B.P r, z.1 ∈ detEqUniv g r → B.filterInProof_4 z ∈ B.E.X := fun z h => ((l1 g r B).1 ⊥ (fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero)
    z ⟨h, Subsingleton.elim B.D.y₀ z.2 ▸ y0Impl⟩).1.2.1
  have finrankEqProd := (((l1 g r B).2 (𝔥, ⊤) (T, B.D.y₀)).1 ⟨ad, xMembership_2 _ ad.1, fun _ _ _ _ => trivial, L.yMemSubmodule⟩).1
  have w : ∀ z ∈ OptimalSubvarieties.submoduleSubmodule 𝔥 T, (z, B.D.y₀) ∈ submoduleSubmodule (B := B) (𝔥, ⊤) (T, B.D.y₀) := fun z h => ⟨h, xMembership_2 _ h.1, L.yMemSubmodule⟩
  let L : (elimAddCases g r M → ℂ) →ₗ[ℂ] _ := LinearMap.pi fun i : elimAddCases g r M × _ => θ B.D.y₀ i.2 • LinearMap.proj (φ := fun _ => ℂ) i.1
  have i : Function.Injective L := fun x y e => funext fun c => mul_left_cancel₀ j0Impl (congrFun e (c, j))
  have e : ∀ z : B.P r, intermediateFieldIdentity (co M) θ z = L (co M z.1) := fun z => funext fun c =>
    (mul_comm _ _).trans (congrArg (θ · c.2 * _) (Subsingleton.elim _ _))
  have t : ∀ z ∈ submoduleSubmodule (B := B) (𝔥, ⊤) (T, B.D.y₀), _ := fun z h => And.intro h.1 (e z)
  obtain ⟨P, a, b, c⟩ := sep g r M B _ θ _ _ _ _ _ _ Δ k (fun z => u z.1) lv.1 maxLeMaxRightMap valuationLtOne bs finsuppAntidiagIffDegree finrankEqProd (al _ _ finrankEqProd).1
    (subringIdentityEqMul i t (fun z h => ⟨_, w z h, rfl⟩) fb) mvPolynomialInProof (fun ι _ Φ v a b => analyticAtGtPolynomial ι (fun v => (Φ v).1) v
      (fun i j => analyticAt_pi_iff.1 a (.inl (i, j))) (b.mono fun _ => And.left)) (existsLeftInverseOfInjectiveLinearGt i t hb) _ (w p m) u0
  obtain ⟨Q, q, d⟩ := pull L a
  exact ⟨Q, q, (d _).trans_ne (e (p, _) ▸ b), fun z h v => (d _).trans (e (z, _) ▸ c _ (w z h) v)⟩

theorem ackBoundAmbient {j Z n : ℕ} (h : n ≤ Z) : Le (j + 5) Z (kkImpl n) :=
  (Le.pow .ackBound ((Le.add (.subInProof_2 h) .ackBound).mul (Le.add (.subInProof_2 h) .ackBound))).mul (Le.pow (Le.add (.subInProof_2 h) .ackBound) .ackBound)
theorem secSep (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (fx : SiegelOptimalBounds.subgroupRingAut) (ambientImpl_2 : IsAlgClosedSubmoduleCondition) (l1 : LieMinpolyIdentityCondition) (aevalIdentityElim : SubringBaseCondition_2)
    (lm : ∀ g M, MixedSiegelBounds.subringInProof 7 g M → OptimalSubvarieties.matrixInProof_45.matrixInProof_25 g M ∧ OptimalSubvarieties.matrixInProof_45.TwoNegCondition g M) (dg : MixedSiegelBounds.SubringConditionNcardCondition) (vEqZero : SymplecticEmbeddingZilberPink.MatrixIsHomogeneousCondition) : DynamicalSettingSubmoduleCondition_2 := by
  intro fst sec sr totalDegreeIffEval sep hh F grImpl n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R starIdentity_2 cs natDegreeEqQ q0 matrixInProof_82 bal lv Γ lb mp δ V ⟨𝒱, v1, v2⟩
  have powerSeriesCardLe := lv.mono (show 7 ≤ 9 by norm_num) le_rfl
  replace lm := (lm _ M powerSeriesCardLe).1
  have intermediateFieldInProof_7 := lv.subalgebraBound_2
  have matrixGeneralLinearGroup_2 := starIdentity_2.2.1
  obtain ⟨N, hN⟩ : ∃ N, N = δ + R + M := ⟨_, rfl⟩
  have bN : SiegelOptimalBounds.ContainsSpecialLinearImpl N := lv.arithmeticAllDegreesForm_3.mono (by omega)
  have pairIdentity : E 95 M ≤ E 95 N := SiegelOptimalBounds.stepIffWIdentityLe 95 (by omega)
  obtain ⟨a₁, a1, fs⟩ := fst g M r _ (lv.mono le_rfl le_self_add) ⟨pairIdentity, SiegelOptimalBounds.cardLeMinpoly 95 (by omega)⟩
  obtain ⟨a₂, a2, j, j1Impl, 𝒥, sc, isSymmEqFromRows⟩ := sec n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R starIdentity_2 cs natDegreeEqQ q0 matrixInProof_82 bal lv
  obtain ⟨𝔥, ad, sz, hw⟩ := hh n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R starIdentity_2 cs natDegreeEqQ q0 matrixInProof_82 bal lv
  obtain ⟨𝒟, ε, finiteTypeEqSpec, d⟩ := OptimalSubvarieties.matrixInProof_45.existsGoodMatrixGt a.l a.b (r := r + 0) lm (bN.E 95) ⟨pairIdentity, SiegelOptimalBounds.cardLeMinpoly 95 (by omega)⟩
  have zMod_16 : MixedSiegelBounds.MvPolynomialUnivCondition _ (SiegelModularVarieties.F.dim _ (SiegelModularVarieties.F.mvPolynomialIsHomogeneous_3 𝒟.θ univ) _) _ _ := (dg _ M powerSeriesCardLe _ _ 𝒟 _ finiteTypeEqSpec _).2 _
    ⟨𝔥, _, ad, LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨S, h, rfl⟩; rw [(Submodule.mem_bot ℚ).1 h]; simp), rfl⟩ ⟨𝔥, _, ad, sz, rfl⟩
  have matrixInProof_23 := ((Fintype.card_congr ε).symm.trans (Fintype.card_fin _)).trans_le finiteTypeEqSpec.2.1
  rw [OptimalSubvarieties.matrixInProof_45.formsEqEvalIff ε d, SiegelOptimalBounds.addIdentity_3, SiegelOptimalBounds.addIdentity_3] at zMod_16
  rw [SiegelOptimalBounds.addIdentity_3] at a1 fs matrixInProof_23
  have b1Impl : E 1 (R + M) ≤ E (1 + 95) N := SiegelOptimalBounds.up (SiegelOptimalBounds.stepIffWIdentityLe 1 (by omega))
  have b3Impl : E 3 R ≤ E (1 + 95) N := SiegelOptimalBounds.up (SiegelOptimalBounds.stepIffWIdentityLe 3 (by omega))
  have w1Impl : Fintype.card (elimAddCases (g + g') (r + 0) M) + 2 ≤ E (126 + 1) N := SiegelOptimalBounds.polynomialIdentity_2 bN (Le.add (.subInProof_2 (SiegelOptimalBounds.up matrixInProof_23)) .ackBound)
  replace zMod_16 := MixedSiegelBounds.A.MvPolynomialUnivCondition.mono (OptimalSubvarieties.matrixInProof_45.evalRoot ε d zMod_16) (SiegelOptimalBounds.polynomialIdentity_2 (k := 126) bN (Le.pow (Le.add (.subInProof_2
    (SiegelOptimalBounds.up (SiegelOptimalBounds.stepIffWIdentityLe 2 (show R ≤ N by omega)))) .ackBound) (.subInProof_2 (SiegelOptimalBounds.up le_rfl))))
  obtain ⟨⟨_, finsuppAntidiagIffDegree⟩, -⟩ := a.b.conjInProof_5 _ (r + 0) M _ _ lm.good
  have submoduleInProof_8 := a.b.extInProof_2 _ (r + 0) M _ _ lm.good
  have modularFormEta := (lm.mvPolynomialEqAeval_2 _ _ _ ad).1
  have hAsIdealIdentity : OptimalSubvarieties.submoduleSubmodule 𝔥 (mvPolynomialPolynomial_3 e τ μ₀) ⊆ SiegelModularVarieties.fixedFieldMemIcc (OptimalSubvarieties.subgroupInProof_5 _ _ M) (OptimalSubvarieties.submoduleSubmodule 𝔥 (mvPolynomialPolynomial_3 e τ μ₀)) := fun z h =>
    (submoduleInProof_8.sep z h.1 z h.1 (oneNeZeroOneSmul _)).imp fun _ u => ⟨u.1, z, h, u.2⟩
  have on : ∀ p ∈ SiegelModularVarieties.fixedFieldMemIcc (OptimalSubvarieties.subgroupInProof_5 _ _ M) (OptimalSubvarieties.submoduleSubmodule 𝔥 (mvPolynomialPolynomial_3 e τ μ₀)), ∃ z ∈ OptimalSubvarieties.submoduleSubmodule 𝔥 (mvPolynomialPolynomial_3 e τ μ₀), IdealIndRenameBindData (co M z) (co M p) :=
    fun p ⟨γ, u, z, h, t⟩ => ⟨z, h, t ▸ ((submoduleInProof_8.mem γ).1 u).2 z h.1⟩
  have fb := cardInProof_120 fx finsuppAntidiagIffDegree modularFormEta w1Impl zMod_16 hAsIdealIdentity on
  obtain ⟨𝒢, g1, g2⟩ := MixedSiegelBounds.A.univCard fx finsuppAntidiagIffDegree modularFormEta w1Impl zMod_16
  have realInProof_67 := fun j => ackBoundAmbient (j := j) (Nat.le_of_add_right_le w1Impl)
  have lieInProof_7 := fun j => Le.pow (Le.subInProof_2 (le_refl (E (126 + 1) N))) (realInProof_67 j)
  have gMemIdeal : ∀ μ ∈ MixedShimura.hermitianDomain D μ₀, e.σ μ ∈ B.X r := fun μ u => ((e.pt μ _).1 ⟨u, rfl⟩).1
  obtain ⟨π₁, π₂, p1, p2⟩ := (a.b.hB1 g' 0).2 g r M
  let L := LinearMap.funLeft ℂ ℂ fun k => (π₁ k, (π₂ k).2)
  have i : Function.Injective L := LinearMap.funLeft_injective_of_surjective _ _ _ fun k =>
    let ⟨t, u, v⟩ := p2 k.1 (none, k.2) (.inr rfl); ⟨t, show (π₁ t, (π₂ t).2) = k by rw [u, v]⟩
  have eL : ∀ μ ∈ MixedShimura.hermitianDomain D μ₀, co M (mvPolynomialPolynomial_3 e τ μ) = L (intermediateFieldIdentity (co M) (fun y => SiegelModularVarieties.spanBound M (τ y)) (e.σ μ)) := fun μ u => funext fun k => by
    have s := isSymmEqFromRows _ (gMemIdeal μ u).2
    refine (p1 _ (gMemIdeal μ u).1 _ ⟨s.1, s⟩ k).trans (congrArg (_ * ·) (Eq.trans ?_ (((a.b.hB1 g' 0).1 _ ⟨s.1, s⟩).2.2.2 M (π₂ k)).2))
    rcases π₂ k with ⟨_ | o, _⟩
    exacts [rfl, o.1.1.elim0]
  refine MixedSiegelBounds.A.univInProof_2 (univInProof_3 (δ := E (127 + 1) N) (fun _ => And.left) fun p pXImpl pV => ?_) (ackBoundPowBound (m := 0) grImpl bN hN.le)
  have toSubringMembership : ∀ μ ∈ V, mvPolynomialPolynomial_3 e τ μ ∈ OptimalSubvarieties.submoduleSubmodule 𝔥 (mvPolynomialPolynomial_3 e τ μ₀) := fun μ u => hw.ge ⟨μ, (v2.le u).1, rfl⟩
  have arrGt : ∀ {w} {P : MvPolynomial (elimAddCases (g + g') (r + 0) M) ℂ}, SubfieldWittVectorCondition univ w P → Le 99 (E 127 N) w → SubfieldWittVectorCondition univ (E (127 + 1) N) P :=
    fun u l => ⟨u.1.imp fun _ z => ⟨z.1.trans (SiegelOptimalBounds.polynomialIdentity_2 bN l), z.2⟩, u.2⟩
  by_cases pS : p ∈ SiegelModularVarieties.fixedFieldMemIcc (OptimalSubvarieties.subgroupInProof_5 _ _ M) (OptimalSubvarieties.submoduleSubmodule 𝔥 (mvPolynomialPolynomial_3 e τ μ₀)); swap
  · obtain ⟨P, u, v⟩ : ∃ P ∈ 𝒢, eval (co M p) P ≠ 0 := by_contra fun z => pS (g2.ge ⟨pXImpl, fun P u => by_contra fun v => z ⟨P, u, v⟩⟩)
    exact ⟨P, arrGt (g1 P u) (lieInProof_7 _), v, fun _ ⟨_, μ, s, t⟩ => (primrecGtEncode (g1 P u) t).2 ((g2.le (hAsIdealIdentity (toSubringMembership μ s))).2 P u)⟩
  obtain ⟨_, h, t⟩ := on p pS
  obtain ⟨μ₁, u₁, rfl⟩ := hw.le h
  obtain ⟨f, f1, f2⟩ : ∃ f ∈ 𝒱, f μ₁ ≠ 0 := by_contra fun z => pV ⟨pXImpl, μ₁, v2.ge ⟨u₁, fun f u => by_contra fun v => z ⟨f, u, v⟩⟩, t⟩
  have s3Impl := sr n D μ₀ h₀ g r B 𝔲 e R starIdentity_2
  obtain ⟨k, u, mvPolynomialInProof, k1Impl, analyticAtGtPolynomial, hb, u0, valuationEqOne_12⟩ := totalDegreeIffEval n D μ₀ h₀ g r B 𝔲 e M _ _ _ Γ _ _ _ _ 𝒥 (bN.E _) a1 (a2.trans b1Impl) (j1Impl.trans b1Impl)
    ⟨s3Impl.1.trans b3Impl, s3Impl.2.1.trans b3Impl, fun _ _ _ => (s3Impl.2.2.1 _ _ _).imp (·.trans b3Impl) (·.trans b3Impl), fun t v A z w i =>
      (s3Impl.2.2.2 t v A z w i).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b3Impl) z)⟩ fs
    ⟨sc.differentiableAtGtTop, sc.law, sc.low, fun y v => (sc.differentiableOnIdentity_2 y v).imp fun _ z => ⟨z.1.trans b1Impl, z.2⟩⟩
    (fun γ v => ⟨lb.1.1 γ v, let ⟨β, b, δ, δ', b', t, z⟩ := lb.2 γ v; ⟨β, b, δ, ⟨δ', b', t⟩, z⟩⟩)
    (fun μ v μ' v' z => (mp.sep μ v μ' v').1 (by rwa [eL μ v, eL μ' v', iffExistsCongrAndCongrRight i])) δ f (v1 f1) μ₁ u₁ f2
  choose! ψ natAddIdentity natAddIdentity_2 using fun z (h : z ∈ OptimalSubvarieties.submoduleSubmodule 𝔥 (mvPolynomialPolynomial_3 e τ μ₀)) => hw.le h
  have tr : ∀ z ∈ OptimalSubvarieties.submoduleSubmodule 𝔥 (mvPolynomialPolynomial_3 e τ μ₀), _ := fun z h => And.intro (mem_image_of_mem e.σ (natAddIdentity z h)) ((congrArg (co M) (natAddIdentity_2 z h)).symm.trans
    (eL _ (natAddIdentity z h)))
  have valuationIdentity_15 : ∀ μ ∈ MixedShimura.hermitianDomain D μ₀, u (e.σ (ψ (mvPolynomialPolynomial_3 e τ μ))) = u (e.σ μ) := fun μ v =>
    have w := tr _ (hw.ge ⟨μ, v, rfl⟩)
    (hb.1 _ ⟨μ, v, rfl⟩ _ w.1 1 ((i (w.2.symm.trans (eL μ v))).trans (one_smul _ _).symm)).trans (by rw [one_pow, one_mul])
  obtain ⟨_, T, d₀, _, -, tMembership, -, hT⟩ := x.existsIdealSpan B.D
  obtain ⟨FInProof, _, _, c1, -, -, c2⟩ := vEqZero _ _ _ _ _ c B.D.mem
  have eT := fun y v => (hT y v).2.2.2.2.2 _ (c2 _ _ (natDegreeEqQ y v)).1
  obtain ⟨P, colIdentityMemValuationSubring, BinaryPolynomialImpl, subIff⟩ := polynomialIdentity_26 x.base ambientImpl_2 l1 aevalIdentityElim sep powerSeriesCardLe ad fb mvPolynomialInProof (fun ι _ Φ v analyticAtInProof_2 ev => by
    let sh := OptimalSubvarieties.elimBoxEq g r g' 0
    have e1 : ∀ z ∈ OptimalSubvarieties.submoduleSubmodule 𝔥 (mvPolynomialPolynomial_3 e τ μ₀), ∀ s t, z (sh s) (sh t) = fromBlocks (e.σ (ψ z)).1 0 0 (τ (e.σ (ψ z)).2) s t := fun z h s t => by
      conv_lhs => rw [← natAddIdentity_2 z h]
      exact congrArg₂ _ (sh.symm_apply_apply s) (sh.symm_apply_apply t)
    have e2 : ∀ z ∈ OptimalSubvarieties.submoduleSubmodule 𝔥 (mvPolynomialPolynomial_3 e τ μ₀), (of fun s t => z (sh (.inr s)) (sh (.inr t))) = τ (e.σ (ψ z)).2 := fun z h =>
      Matrix.ext fun s t => e1 z h (.inr s) (.inr t)
    have idealMvPolynomial := fun z h => (gMemIdeal _ (natAddIdentity z h)).2
    have botGt : AnalyticAt ℂ (fun v => FInProof (of fun s t => Φ v (sh (.inr s)) (sh (.inr t)))) v := by
      obtain ⟨O, oneMemPow, powBoundInProof, oneBound⟩ := eventually_nhds_iff.1 (ev.and (AnalyticAt.pi fun s => AnalyticAt.pi fun t =>
        analyticAtInProof_2 (sh (.inr s)) (sh (.inr t))).eventually_analyticAt)
      exact AnalyticAt.pi fun s => AnalyticAt.pi fun t => OptimalSubvarieties.UniformizingMaps.Q.continuousOnMemBall _ O powBoundInProof ((c1 s t).comp (fun w y =>
        (oneMemPow w y).2.differentiableAt.differentiableWithinAt) fun w y => (e2 _ (oneMemPow w y).1).symm.subst (motive := (· ∈ SiegelModularVarieties.existsSurjectiveMapRingHom c.prodMemF))
          (natDegreeEqQ _ (idealMvPolynomial _ (oneMemPow w y).1)).1) v oneBound
    refine analyticAtGtPolynomial ι (fun v => e.σ (ψ (Φ v))) v (analyticAt_pi_iff.2 (Sum.rec (fun s => (analyticAtInProof_2 (sh (.inl s.1)) (sh (.inl s.2))).congr
      (ev.mono fun w y => e1 _ y (.inl s.1) (.inl s.2))) (analyticAt_pi_iff.1 ((((tMembership _).2 ?_).comp botGt).congr
        (g := fun v => B.D.co B.D.y₀ (e.σ (ψ (Φ v))).2) (ev.mono fun w y =>
          (congrArg (fun z => T (FInProof z)) (e2 _ y)).trans (eT _ (idealMvPolynomial _ y)).1))))) (ev.mono fun w y => (tr _ y).1)
    exact (eT _ (idealMvPolynomial _ ev.self_of_nhds)).2.elim fun _ z => ((congrArg (fun z => d₀ (FInProof z)) (e2 _ ev.self_of_nhds)).trans z.2.2).trans_ne z.1)
    (existsLeftInverseOfInjectiveLinearGt i tr hb) h ((valuationIdentity_15 _ u₁).trans_ne u0)
  have k2Impl : k ≤ E 127 N := k1Impl.trans (SiegelOptimalBounds.up ((SiegelOptimalBounds.stepIffWIdentityLe 1 (SiegelOptimalBounds.polynomialIdentity_2 (k := 1 + 95) bN (Le.add (.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly _ (by omega)))
    (.subInProof_2 le_rfl)))).trans_eq (SiegelOptimalBounds.addIdentity_3 _ _ _)))
  exact ⟨P, arrGt colIdentityMemValuationSubring ((Le.pow (Le.add (lieInProof_7 _) .ackBound) (realInProof_67 _)).mul (.subInProof_2 k2Impl)), mt (primrecGtEncode colIdentityMemValuationSubring t).1 BinaryPolynomialImpl, fun _ ⟨_, μ, s, t⟩ =>
    (primrecGtEncode colIdentityMemValuationSubring t).2 (subIff _ (toSubringMembership μ s) ((valuationIdentity_15 μ (v2.le s).1).trans (valuationEqOne_12 μ (v2.le s).1 ((v2.le s).2 f f1))))⟩
end MixedShimuraBounds.commuteInProof.FunLeftInjectiveOfSurjectiveExistsTheory
