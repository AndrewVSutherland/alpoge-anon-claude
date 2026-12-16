import P.MixedShimuraVarieties.LieAlgebraLifts.MatrixSuccCondition
import P.MixedShimuraVarieties.MixedLieSubalgebras.ExistsMvPolynomialIdeal
import P.MixedShimuraVarieties.MixedLieSubalgebras.SubmatrixLeTrace

set_option autoImplicit false
noncomputable section
namespace MixedShimura.N
open Matrix Complex Filter Topology Metric MvPolynomial PureShimura PureShimura.N PureShimura.N.AddEqOfEqSubTransposePowTheory SubmoduleFinAttributeCandData
open SiegelModularVarieties (Pt matrixSymplecticGroup idealMvPowerSeries_2 IdealIndRenameBindData MvPolynomialMetricCondition derivationInProof)
open SiegelModularVarieties.CountImpl (ofRealIdentity_5)
open SiegelModularVarieties.CountImpl.IsAlgebraicSubringCondition (EEImpl)
open PureShimura.N.EventuallyNhdsIffBallGermTheory (subalgebraInProof_41)
open PureShimura.N.MatchScalarsInterMemTheory (prodMemF differentiableAtGtIntegral)
open OptimalSubvarieties.N (existsMvPolynomialIdeal)
variable {g r : ℕ} {B : SubmoduleFinAttributeCandData g} {α β : Type}

abbrev toLexInProof (B : SubmoduleFinAttributeCandData g) (r : ℕ) := ((idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r)) × idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r)) ⊕ Fin B.E.n × Fin B.E.n
def zModMatrix {R : Type} (d : toLexInProof B r → R) : FlipCondition B.E.n R := of fun i j => d (.inr (i, j))
def CardMonoCondition (μ : ℕ × ℕ) (d : toLexInProof B r → ℂ) (T : Pt (g + r)) : Prop :=
  OptimalSubvarieties.bMemV (existsMvPolynomialIdeal fun e => d (.inl e)) T ≤ μ.1 ∧ OptimalSubvarieties.rNeDistBound (existsMvPolynomialIdeal fun e => d (.inl e)) T ≤ μ.2
def subalgebraInProof_9 (μ : ℕ × ℕ) (d : toLexInProof B r → ℂ) (x : B.P r) : Prop := CardMonoCondition μ d x.1 ∧ B.E.DifferentiableOnIccCondition (zModMatrix d) (B.filterInProof_4 x)
def idealMatrix_2 (l : B.L r) (x : B.P r) : ℕ × ℕ := (OptimalSubvarieties.bMemV (OptimalSubvarieties.integralBound l.1) x.1, OptimalSubvarieties.rNeDistBound (OptimalSubvarieties.integralBound l.1) x.1)
structure CardSubMembershipCondition (l : B.L r) (Y : ℝ) (v : toLexInProof B r → ℤ) : Prop where
  valuationLePow : ∀ e, |(v e : ℝ)| ≤ Y
  sp : (existsMvPolynomialIdeal fun e => (v (.inl e) : ℂ)) = OptimalSubvarieties.integralBound l.1
  du : ∃ L : idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r) → matrixSymplecticGroup (g + r) ℤ, (∀ k i j, |(L k i j : ℝ)| ≤ Y) ∧
    ∀ W, W ∈ OptimalSubvarieties.integralBound l.1 ↔ ∀ k, (OptimalSubvarieties.toC (derivationInProof (L k)) * W).trace = 0
  pj : ∃ N, B.E.AddSubmonoidFormIsHomogeneousData l.2 N (zModMatrix v)
theorem subalgebraIffMul (a : SubmoduleFrameSubalgebraEmbGraphData) (b : LieCanonicalHeightsAddBoundGraphData) {l : B.L r} {Y v} (h : CardSubMembershipCondition l Y v) {p x : B.P r} (hp : IntegralIdentityLogCondition l p) (hx : x ∈ B.X r) :
    subalgebraInProof_9 (idealMatrix_2 l p) (fun e => v e) x ↔ IntegralIdentityLogCondition l x := by
  obtain ⟨N, pj⟩ := h.pj
  refine and_congr (by rw [CardMonoCondition, h.sp]; exact (((a.l.conjInProof_24 g r).1 _ _ hp.1).1 _ hx.1).symm)
    (((b.addBound_3 _ _ _ (SubmoduleCondition_4.submoduleSubmoduleIdentity hp.2)).2.2.2.2.2.2.2.2 N _ pj _ (filterMembership hx)).trans ⟨fun u => ?_, SubmoduleCondition_4.submoduleSubmoduleIdentity⟩)
  exact ((b.dimInProof_5 _ _ _).1 hp.2).1 _ (SubmoduleCondition_4.submoduleSubmoduleIff b.addBound_3 b.dimInProof_3 hp.2 u)

abbrev subringInProof_4 (α β : Type) (δ : ℕ) := {f : β → MvPolynomial α ℂ // ∀ k, ∃ e ≤ δ, (f k).IsHomogeneous e}
variable (Θ : B.P r → α → ℂ) {δ : ℕ}
def filterInProof_5 (c : ℝ) (f : subringInProof_4 α β δ) (Y : ℝ) (p : B.P r) (l : B.L r) : Prop :=
  (∀ k, eval (Θ p) (f.1 k) = 0) ∧ OptimalSubvarieties.MorGtSubmoduleCondition c p.1 ∧ IntegralIdentityLogCondition l p ∧ ∃ v, CardSubMembershipCondition l Y v
def MeasureSubgroupEquivCondition (f : subringInProof_4 α β δ) (p : B.P r) (l : B.L r) : Prop := ∃ (Y : ℝ) (v : toLexInProof B r → ℤ) (p' : B.P r) (x : ℂ → B.P r) (d : ℂ → toLexInProof B r → ℂ),
  CardSubMembershipCondition l Y v ∧ IntegralIdentityLogCondition l p' ∧ MetricBallCondition x ∧ x 0 = p ∧ SiegelModularVarieties.OpensDifferentiableAtToMulData d ∧ (d 0 = fun e => (v e : ℂ)) ∧ MvPolynomialMetricCondition 1 d ∧
    ∀ t ∈ ball (0 : ℂ) 1, (∀ k, eval (Θ (x t)) (f.1 k) = 0) ∧ subalgebraInProof_9 (idealMatrix_2 l p') (d t) (x t)
variable {Θ}
theorem evalIff_68 (f : subringInProof_4 α β δ) {x y : α → ℂ} (h : IdealIndRenameBindData x y) : (∀ k, eval x (f.1 k) = 0) ↔ ∀ k, eval y (f.1 k) = 0 := by
  obtain ⟨s, s0, rfl⟩ := h
  refine forall_congr' fun k => ?_
  obtain ⟨e, -, u⟩ := f.2 k
  rw [EventuallyNhdsIffBallGermTheory.hom u, mul_eq_zero, or_iff_right (pow_ne_zero _ s0)]
theorem starEqAeval {D : Dt} {u v G G' : FlipCondition D.n ℂ} (a : IsUnitCondition D G) (a' : IsUnitCondition D G') (e : G' = u * G) (c : u * v = v * u) :
    prodMemF G' * v * G' = prodMemF G * v * G := by
  refine xEqE a'.1.ne_zero ?_
  rw [← mul_assoc, ← mul_assoc, differentiableAtGtIntegral a', one_mul, e, mul_assoc u, ← mul_assoc G, ← mul_assoc G, differentiableAtGtIntegral a, one_mul, ← mul_assoc,
    ← mul_assoc, c]
theorem subringMembership_54 {D : Dt} {x : MatrixMvPolynomialCondition D.n ℂ} (h : SubringMatrixCondition_6 x) (i j : Fin D.n) : ad D.L ℂ x i j ∈ (⊥ : Subring ℂ) := by
  simp only [PureShimura.ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul]
  exact sum_mem fun k _ => mul_mem (h k) (intCast_mem _ _)

theorem formsImpl {K : ℕ} {κ : Type} {Λ : (Fin K → ℂ) →ₗ[ℂ] Pt (g + r)} {Z : (Fin K → ℂ) →ₗ[ℂ] MatrixMvPolynomialCondition B.E.n ℂ} {A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ}
    (z : (∀ ζ, SubringMatrixCondition_6 ζ → ∀ a b, Λ ζ a b ∈ (⊥ : Subring ℂ)) ∧ MvPolynomialSubgroupCondition_17 Z ∧ MvPolynomialSubgroupCondition_17 A) {c : ℝ} (hc : 0 ≤ c) : ∃ c' : ℝ, 1 ≤ c' ∧
    ∀ (l : B.L r) Y v, 1 ≤ Y → CardSubMembershipCondition l Y v → ∃ A' : (Fin K → ℂ) →ₗ[ℂ] ((idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r)) ⊕ OptimalSubvarieties.AlgebraicNumbersCondition B.E.n) ⊕ κ → ℂ, MvPolynomialSubgroupCondition_17 A' ∧
      (∀ s, A' s = 0 → EEImpl (Λ s) ∈ OptimalSubvarieties.integralBound l.1 ∧ Commute (zModMatrix fun e => (v e : ℂ)) (ad B.E.L ℂ (Z s)) ∧ A s = 0) ∧
      ∀ ζ, ∀ W ∈ OptimalSubvarieties.integralBound l.1, ∀ w, (∀ i j, ‖EEImpl (Λ ζ) i j - W i j‖ ≤ c) → Commute (zModMatrix fun e => (v e : ℂ)) (ad B.E.L ℂ w) →
        ‖Z ζ + w‖ ≤ c → (∀ k, ‖A ζ k‖ ≤ c) → ∀ k, ‖A' ζ k‖ ≤ c' * Y := by
  obtain ⟨b, b0Impl, hb⟩ := EventuallyNhdsIffBallGermTheory.cbImpl (D := B.E)
  obtain ⟨m, m0, hm⟩ : ∃ m : ℝ, 0 ≤ m ∧ m = (g + r : ℕ) + (g + r : ℕ) := ⟨_, by positivity, rfl⟩
  have p1 : 0 ≤ m * m * c := by positivity
  have p2 : 0 ≤ b * c := by positivity
  refine ⟨m * m * c + b * c + c + 1, by linarith, fun l Y v y h => ?_⟩
  obtain ⟨L, l1, l2Impl⟩ := h.du
  have Vleft : ‖(fun i j => (v (.inr (i, j)) : ℂ) : submoduleInProof_4 B.E.n)‖ ≤ Y := (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i =>
    (pi_norm_le_iff_of_nonneg (by linarith)).2 fun j => (Complex.norm_intCast _).trans_le (h.valuationLePow _)
  replace hb : ∀ w i j, ‖(ad B.E.L ℂ w * (zModMatrix fun e => (v e : ℂ)) - (zModMatrix fun e => (v e : ℂ)) * ad B.E.L ℂ w) i j‖ ≤ _ := fun w => hb w _
  have Vright : ∀ i j, (zModMatrix fun e => (v e : ℂ)) i j ∈ (⊥ : Subring ℂ) := fun _ _ => intCast_mem _ _
  generalize (zModMatrix fun e => (v e : ℂ)) = V at *
  refine ⟨sumIdentity_86 (sumIdentity_86 (LinearMap.pi fun k => traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ (OptimalSubvarieties.toC (derivationInProof (L k))) ∘ₗ EEImpl ∘ₗ Λ)
    (elimInr_21 ∘ₗ (LinearMap.mulRight ℂ V - LinearMap.mulLeft ℂ V) ∘ₗ SubmoduleCondition_4.matrixInProof_14 B.E.L ℂ ∘ₗ Z)) A, fun ζ u => ?_, fun s u =>
      ⟨(l2Impl _).2 fun k => congrFun u (.inl (.inl k)), (sub_eq_zero.1 (Matrix.ext fun i j => congrFun u (.inl (.inr (i, j))))).symm,
        funext fun k => congrFun u (.inr k)⟩, fun ζ W w1Impl w w2Impl submoduleExpSym submoduleInProof_20 hValuationEqMax => ?_⟩
  · rintro ((k | ⟨i, j⟩) | k)
    · exact (OptimalSubvarieties.N.inrEqToC (L k) (Λ ζ)).subst (motive := (· ∈ (⊥ : Subring ℂ)))
        (sum_mem fun e _ => mul_mem (intCast_mem _ _) (z.1 ζ u _ _))
    · exact sub_mem (sum_mem (t := Finset.univ) fun e _ => mul_mem (subringMembership_54 (z.2.1 ζ u) i e) (Vright e j))
        (sum_mem (t := Finset.univ) fun e _ => mul_mem (Vright i e) (subringMembership_54 (z.2.1 ζ u) e j))
    · exact z.2.2 ζ u k
  · rintro ((k | ⟨i, j⟩) | k)
    · have := OptimalSubvarieties.N.submatrixLeTrace (Y := EEImpl (Λ ζ) - W) (l1 k) w2Impl
      rw [Matrix.mul_sub, trace_sub, (l2Impl W).1 w1Impl k, sub_zero, ← hm] at this
      exact this.trans (by nlinarith)
    · have := (hb (Z ζ + w) i j).trans (mul_le_mul (mul_le_mul_of_nonneg_left submoduleInProof_20 b0Impl) Vleft (norm_nonneg _) p2)
      rw [SubmoduleCondition_4.addIdentity_2, add_mul, mul_add, submoduleExpSym.eq, add_sub_add_right_eq_sub] at this
      exact this.trans (by nlinarith)
    · exact (hValuationEqMax k).trans (by nlinarith)

section
variable {K : ℕ} {κ : Type} {X : (Fin K → ℂ) → B.P r} {Λ z₀ G Z} {A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ} {addSubgroupLam 𝔉 c F}
  (h : contDiffOnInProof_3 Θ X Λ z₀ G Z A addSubgroupLam 𝔉 c F) (μ : ℕ × ℕ)
def unpairPair (_ : contDiffOnInProof_3 Θ X Λ z₀ G Z A addSubgroupLam 𝔉 c F) (μ : ℕ × ℕ) (d : toLexInProof B r → ℂ) (ζ : Fin K → ℂ) : Prop :=
  (CardMonoCondition μ d (Λ ζ) ∧ B.E.DifferentiableOnIccCondition (prodMemF (G ζ) * zModMatrix d * G ζ) z₀) ∧ addSubgroupLam ζ
theorem unpairPairGt_4 (a : SubmoduleFrameSubalgebraEmbGraphData) : divisorsImageImage (subalgebraInProof_41 (toLexInProof B r ⊕ Fin K)) fun x => unpairPair h μ (fun e => x (.inl e)) fun j => x (.inr j) := by
  obtain ⟨L, _, R, hR⟩ := OptimalSubvarieties.N.valuationLePow_3 a.k (g + r) μ.1 μ.2 (idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r))
  have p : ElimSubmonoidCondition (subalgebraInProof_41 (toLexInProof B r ⊕ Fin K)) fun x j => x (.inr j) := fun j => subalgebraMembership_4 (Sum.inr j)
  obtain ⟨p1, p2⟩ := h.pm _ _ p
  have p3Impl : submonoidInProof_3 (subalgebraInProof_41 (toLexInProof B r ⊕ Fin K)) fun x => zModMatrix fun e => x (.inl e) := fun i j => subalgebraMembership_4 (Sum.inl (Sum.inr (i, j)))
  have primrecGtPair : ElimSubmonoidCondition (subalgebraInProof_41 (toLexInProof B r ⊕ Fin K)) fun x => Sum.elim (fun e => x (.inl (.inl e))) (OptimalSubvarieties.padicIntIffValuation (Λ fun j => x (.inr j))) := by
    rintro (e | e)
    exacts [subalgebraMembership_4 (Sum.inl (Sum.inl e)), piApplyEqSumUnivProdIdentityGt p (elimInr_21 ∘ₗ Λ) e]
  have primrecGt : divisorsImageImage (subalgebraInProof_41 (toLexInProof B r ⊕ Fin K)) fun x => CardMonoCondition μ (fun e => x (.inl e)) (Λ fun j => x (.inr j)) :=
    ⟨L, inferInstance, fun x l => eval (Sum.elim (fun e => x (.inl (.inl e))) (OptimalSubvarieties.padicIntIffValuation (Λ fun j => x (.inr j)))) (R l),
      fun l => evalMembership_3 primrecGtPair (R l), fun x => (hR _ _).1.symm⟩
  exact (primrecGt.depGt (submonoidConstGt (((submonoidGt p1).mul p3Impl).mul p1) z₀)).depGt p2
variable {μ}
theorem matrixIffSubmoduleMatrix_2 (b : LieCanonicalHeightsAddBoundGraphData) {ζ d} (t : ComapIdentitySubmoduleCondition B.E (G ζ) z₀ (B.filterInProof_4 (X ζ))) : unpairPair h μ d ζ ↔ subalgebraInProof_9 μ d (X ζ) ∧ addSubgroupLam ζ := by
  rw [unpairPair, subalgebraInProof_9, h.fst, (((b.aut _).2.2 _ h.mem).2.2.2 _ _ (h.aut ζ) t).2.2, inv_eq_right_inv (differentiableAtGtIntegral (h.aut ζ))]
theorem addGt_13 (a : SubmoduleFrameSubalgebraEmbGraphData) {l : B.L r} {Y v p} (hvImpl : CardSubMembershipCondition l Y v) (hp : IntegralIdentityLogCondition l p) {ζ t} (e1 : EEImpl (Λ t) ∈ OptimalSubvarieties.integralBound l.1)
    (e2 : Commute (zModMatrix fun e => (v e : ℂ)) (ad B.E.L ℂ (Z t))) (e3Impl : A t = 0) (u : unpairPair h μ (fun e => v e) ζ) :
    unpairPair h μ (fun e => v e) (ζ + t) := by
  obtain ⟨e4, e5⟩ := ((a.l.conjInProof_24 g r).1 _ _ hp.1).2.1 (Λ ζ) (Λ t) e1
  rw [unpairPair, starEqAeval (h.aut ζ) (h.aut _) (h.add ζ t e3Impl).1
    (((Commute.one_right _).add_right e2).add_right ((e2.pow_right 2).smul_right _)).eq.symm, CardMonoCondition, hvImpl.sp, map_add, e4, e5, ← hvImpl.sp]
  exact ⟨u.1, (h.add ζ t e3Impl).2 u.2⟩
theorem finrankBound (b : LieCanonicalHeightsAddBoundGraphData) {l : B.L r} {Y v p'} (hvImpl : CardSubMembershipCondition l Y v) (hp' : IntegralIdentityLogCondition l p') (f : subringInProof_4 α β δ) {p} (hp : p ∈ 𝔉)
    (k : SiegelModularVarieties.CountImpl.Germ (fun d ζ => (∀ k, eval (F (ofRealIdentity_5 ζ)) (f.1 k) = 0) ∧ unpairPair h (idealMatrix_2 l p') d ζ) v p) : MeasureSubgroupEquivCondition Θ f (X p) l := by
  obtain ⟨d, ζ, h1, h2, rfl, h4, h5, h6Impl, h7⟩ := k
  choose H H0 hH using h7
  obtain ⟨b1Impl, b2Impl⟩ := h.constantCoeffEqAlgebraMap ζ h2 hp
  obtain ⟨ρ, r1, r2⟩ := EventuallyNhdsIffBallGermTheory.existsBall (b1Impl.eventually_analyticAt.and (h1.eventually_analyticAt.and (b2Impl.and
    (h6Impl.and (eventually_all.2 fun e => eventually_all.2 (hH e))))))
  have o := EventuallyNhdsIffBallGermTheory.differentiableAtGtTop (f := fun s => contDiffAtEqFderiv (X (ζ s))) fun t ht => (r1 t ht).1
  refine ⟨Y, v, p', fun t => X (ζ (ρ * t)), fun t => d (ρ * t), hvImpl, hp', ⟨⟨fun i => o (.inl i), fun t ht => (r1 t ht).2.2.1.1.1⟩,
      fun i => o (.inr i), fun t ht => (r1 t ht).2.2.1.1.2, by_contra fun n => h5 (r2 (fun s => ζ s = ζ 0) fun t ht =>
        (r1 t ht).2.2.1.2.2.2 (r1 t ht).2.2.2.1.2.2 (by_contra fun m => n ⟨t, ht, by simpa only [mul_zero] using m⟩))⟩,
    by simp only [mul_zero], EventuallyNhdsIffBallGermTheory.differentiableAtGtTop (f := d) fun t ht => (r1 t ht).2.1, by simp only [mul_zero, h4],
    fun j => ⟨H (j 0) (j 1), H0 _ _, fun t ht => ?_⟩, fun t ht => ⟨(evalIff_68 f (r1 t ht).2.2.1.2.2.1).1 (r1 t ht).2.2.2.1.1,
      ((matrixIffSubmoduleMatrix_2 h b (r1 t ht).2.2.1.2.1).1 (r1 t ht).2.2.2.1.2).1⟩⟩
  refine (congrArg (eval · _) (funext fun i => ?_)).trans ((r1 t ht).2.2.2.2 (j 0) (j 1))
  fin_cases i <;> rfl
end

theorem logLeFinrank (a : SubmoduleFrameSubalgebraEmbGraphData) (b : LieCanonicalHeightsAddBoundGraphData) [Fintype α] [Fintype β] {𝔊} (h : MatrixSuccCondition Θ 𝔊) {c₁ ε : ℝ} (hc : 0 < c₁) (hε : 0 < ε) (μ : ℕ × ℕ) :
    NormedAddCommGroupNormedSpace_2 ε (filterInProof_5 (β := β) (δ := δ) Θ c₁) (MeasureSubgroupEquivCondition Θ) {q | q.1 ∈ 𝔊 ∧ idealMatrix_2 q.2 q.1 = μ} := by
  classical
  obtain ⟨K, κ, _, X, Λ, z₀, G, Z, A, addSubgroupLam, 𝔉, c, F, h, s⟩ := h
  obtain ⟨C₁, finrankEqProd⟩ := (a.l.conjInProof_24 g r).2 c₁ hc
  obtain ⟨C, hC⟩ := ballIdentity a.G.countInProof_10 δ (((idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r)) ⊕ OptimalSubvarieties.AlgebraicNumbersCondition B.E.n) ⊕ κ) β (fun ζ m => (h.box ζ m).1) h.analyticAtGtPolynomial
    (unpairPairGt_4 h μ a) hε
  obtain ⟨x₁, x1⟩ := Finite.exists_le fun e : Fin K × idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r) => ‖EEImpl (Λ (Pi.single e.1 1)) e.2.1 e.2.2 - 0‖
  obtain ⟨x₂, x2Impl⟩ := Finite.exists_le fun j : Fin K => ‖Z (Pi.single j 1) + 0‖
  obtain ⟨x₃, powBoundInProof_2⟩ := Finite.exists_le fun e : Fin K × κ => ‖A (Pi.single e.1 1) e.2‖
  obtain ⟨c₂, c0⟩ := Finite.exists_le ![0, c, C₁, x₁, x₂, x₃]
  obtain ⟨c', ofNatCond, arrGt⟩ := formsImpl h.int (c0 0)
  refine ⟨C * c' ^ ε, fun f Y S l y hS hcard => ?_⟩
  obtain ⟨S', hS', rfl⟩ := (Finset.subset_set_image_iff (s := 𝔉) (f := X)).1 fun p hp => s (hS p hp).1.1
  replace hS := fun ζ (m : ζ ∈ S') => hS _ (Finset.mem_image_of_mem _ m)
  have rk : ∀ ζ ∈ S', idealMatrix_2 (l (X ζ)) (X ζ) = μ := fun ζ m => (hS ζ m).1.2
  choose! v hvImpl using fun ζ m => (hS ζ m).2.2.2.2
  have y' : Y ≤ c' * Y := le_mul_of_one_le_left (by linarith) ofNatCond
  have polynomialInProof := fun ζ (m : ζ ∈ S') => (h.constantCoeffEqAlgebraMap (fun _ => ζ) analyticAt_const (hS' m)).2.self_of_nhds
  have ad : ∀ p' ∈ S', ∀ p ∈ S', subalgebraInProof_9 μ (fun e => v p' e) (X p) ↔ IntegralIdentityLogCondition (l (X p')) (X p) := fun p' m' p m => by
    rw [← rk p' m']
    exact subalgebraIffMul a b (hvImpl p' m') (hS p' m').2.2.2.1 (polynomialInProof p m).1
  obtain ⟨p, hp, p', hp', k⟩ := hC (c' * Y) S' v f.1 (y.trans y')
    (fun k => (f.2 k).elim fun e u => u.2.totalDegree_le.trans u.1)
    (fun p m => ⟨hS' m, (evalIff_68 f (polynomialInProof p m).2.2.1).2 (hS p m).2.1, (matrixIffSubmoduleMatrix_2 h b (polynomialInProof p m).2.1).2 ⟨(ad p m p m).2 (hS p m).2.2.2.1,
      (h.box p (hS' m)).2.2.2⟩, fun e => ((hvImpl p m).valuationLePow e).trans y'⟩)
    (fun p' m' => by
      obtain ⟨A', a1, a2, a3⟩ := arrGt _ Y _ y (hvImpl p' m')
      refine ⟨A', a1, fun j => a3 _ 0 (zero_mem _) 0 (fun i i' => (x1 (j, i, i')).trans (c0 3))
        (by rw [SubmoduleCondition_4.xEqZero_2]; exact Commute.zero_right _) ((x2Impl j).trans (c0 4)) fun k => (powBoundInProof_2 (j, k)).trans (c0 5),
        fun t ζ e => addGt_13 h a (hvImpl p' m') (hS p' m').2.2.2.1 (a2 t e).1 (a2 t e).2.1 (a2 t e).2.2, fun p m u => ?_⟩
      have u1 := ((matrixIffSubmoduleMatrix_2 h b (polynomialInProof p m).2.1).1 u).1
      obtain ⟨W, w1Impl, w2Impl⟩ := finrankEqProd _ _ (hS p m).2.2.1 ((ad p' m' p m).1 u1).1
      obtain ⟨-, b1Impl, b2Impl, -⟩ := h.box p (hS' m)
      rw [h.fst] at w2Impl
      refine a3 p W w1Impl _ (fun i j => (w2Impl i j).trans (c0 2)) ?_ (b2Impl.trans (c0 1)) fun k => (b1Impl k).trans (c0 1)
      rw [SubmoduleCondition_4.matrixMapSmulEq]
      exact Commute.smul_right (EventuallyNhdsIffBallGermTheory.comapIffValuation_2 b.aut (filterMembership (polynomialInProof p m).1) (v := zModMatrix (v p')) u1.2) _)
    (by
      rw [Real.mul_rpow (by linarith) (by linarith), ← mul_assoc]
      exact hcard.trans_le (Nat.cast_le.2 Finset.card_image_le))
  rw [← rk p' hp'] at k
  exact ⟨_, Finset.mem_image_of_mem _ hp, _, Finset.mem_image_of_mem _ hp', finrankBound h b (hvImpl p' hp') (hS p' hp').2.2.2.1 f (hS' hp) k⟩
end MixedShimura.N
