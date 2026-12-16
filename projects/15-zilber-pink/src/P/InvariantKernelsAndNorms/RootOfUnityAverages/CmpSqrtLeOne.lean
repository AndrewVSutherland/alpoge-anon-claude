import P.InvariantKernelsAndNorms.RootOfUnityAverages.NhdsCondition
import P.InvariantKernelsAndNorms.RootOfUnityAverages.StarIdentity
import P.PureShimuraVarieties.GaloisActionOnPoints.BijDenNeZero
import P.PureShimuraVarieties.HermitianSymmetricDomains.ContinuousContinuous
import P.PureShimuraVarieties.HermitianSymmetricDomains.StatementEqProofType2

set_option autoImplicit false
noncomputable section
namespace PureShimura.SupportMonomialCondition_2
open Matrix Complex Metric Filter Topology
open W (subgroupInProof_4 idealEqLog submoduleResidueField subgroupRingAut subringInProof_13 IntermediateFieldLargePosCoeMkData idealMvPolynomial_8)
open InvariantKernel (instValuationSubringMax derivLogDeriv matrixZMod mvPolynomialInProof_22 FlipClosedCondition ModelClosedConditionCondition IsHomogeneousAevalCondition PrimrecPrimrecRelCondition_2 HasDerivAtCondition ValuationSubringOverCondition_3 artinLSeriesFilter NhdsSubgroupCondition)
open AutomorphicForms (StarCastGtCondition cardEqT kroneckerMapEqTrace BasisAevalIdentityCondition)
open AutomorphicForms.P (castGtMembership castGtEqOne)
variable {D : Dt}

def submonoidInProof_9 (gp : IsHomogeneousAevalCondition) (D : Dt) : Submonoid (FlipCondition D.n ℝ) where
  carrier := subgroupInProof_4 D
  mul_mem' ha hb := ((gp D).2.2.1 _ ha).2.2 _ hb
  one_mem' := by simpa [L.valueEqZero] using (gp D).2.1 0
theorem aevalMemSubmodule {gp : IsHomogeneousAevalCondition} (g : submonoidInProof_9 gp D) : StarCastGtCondition D g.1 := ((gp D).2.2.1 _ g.2).1
instance (gp : IsHomogeneousAevalCondition) : Group (submonoidInProof_9 gp D) := { (inferInstance : Monoid (submonoidInProof_9 gp D)) with
  inv g := ⟨g.1⁻¹, ((gp D).2.2.1 _ g.2).2.1⟩
  inv_mul_cancel g := Subtype.ext (nonsing_inv_mul _ (aevalMemSubmodule g).1.1) }
instance (gp : IsHomogeneousAevalCondition) : MulAction (submonoidInProof_9 gp D) D.X where
  smul g x := ⟨g.1 *ᵥ x.1, (aevalMemSubmodule g).2 _ x.2⟩
  one_smul _ := Subtype.ext (one_mulVec _)
  mul_smul g h x := Subtype.ext (mulVec_mulVec x.1 g.1 h.1).symm
def y0Impl (D : Dt) : D.X := ⟨D.y₀, mem_connectedComponentIn D.mem⟩

theorem valuePos_135 (x : D.X) {v : MatrixMvPolynomialCondition D.n ℝ} (h : v ≠ 0) : 0 < instValuationSubringMax D x v :=
  (connectedComponentIn_subset _ _ x.2).2.dotProduct_mulVec_pos h
theorem valueNonneg_169 (x : D.X) (v : MatrixMvPolynomialCondition D.n ℝ) : 0 ≤ instValuationSubringMax D x v := by
  by_cases h : v = 0
  · simp [h, instValuationSubringMax]
  · exact (valuePos_135 x h).le
theorem evalIffAeval (y a b : MatrixMvPolynomialCondition D.n ℝ) : instValuationSubringMax D y (a + b) + instValuationSubringMax D y (a - b) = 2 * instValuationSubringMax D y a + 2 * instValuationSubringMax D y b := by
  simp only [instValuationSubringMax, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub]
  ring
theorem relIndexNeZero {g : FlipCondition D.n ℝ} (h : StarCastGtCondition D g) : idealMvPolynomial_8 D D g :=
  ⟨(rank_of_isUnit g ((isUnit_iff_isUnit_det g).2 h.1.1)).trans (Fintype.card_fin _), rfl, h.1.2, h.2 _ (y0Impl D).2⟩
theorem injOnInProof {x z : D.X} (h : D.co D.y₀ x = D.co D.y₀ z) : x = z := by
  obtain ⟨a, b, -⟩ := ((L.continuousContinuous D).1 D.y₀ (y0Impl D).2).2 _ x.2
  obtain ⟨-, c, -⟩ := ((L.continuousContinuous D).1 D.y₀ (y0Impl D).2).2 _ z.2
  obtain ⟨-, u, -, v⟩ := (L.comapIdentityConnectedComponentIn D).2.2 D.y₀ (y0Impl D).2
  rw [← h] at c
  exact Subtype.ext ((v (D.e2 (D.co D.y₀ x)) z ((L.comapIdentityConnectedComponentIn D).1 _ (u _ a)) ⟨c.1, c.2⟩).1 x ⟨b.1, b.2⟩)
theorem rangeIdentity_2 {gp : IsHomogeneousAevalCondition} (g : submonoidInProof_9 gp D) {l t : FlipCondition D.n ℝ} (h : l * g.1 = g.1 * t) (x : D.X) : (g • x).1 ∈ subgroupRingAut D l ↔ x.1 ∈ subgroupRingAut D t := by
  refine and_congr (iff_of_true (g • x).2 x.2) ?_
  change l *ᵥ g.1 *ᵥ x.1 = g.1 *ᵥ x.1 ↔ _
  rw [mulVec_mulVec, h, ← mulVec_mulVec]
  exact (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (aevalMemSubmodule g).1.1)).eq_iff

theorem chartImpl {c d : ℕ} {t : FlipCondition D.n ℝ} {β χ} (h : HasDerivAtCondition c D t D.y₀ (d := d) β χ) {C : ℝ} (h1 : 1 ≤ C) (hc : c ≤ C) :
    ∃ ψ : (Fin d → ℂ) → D.X, ψ 0 = y0Impl D ∧ (∀ a ∈ ball 0 1, (ψ a).1 ∈ subgroupRingAut D t ∧ D.co D.y₀ (ψ a) = β a ∧ ∀ b ∈ ball 0 1,
      ‖a - b‖ ≤ C * √(derivLogDeriv D (ψ a) (ψ b)) ∧ √(derivLogDeriv D (ψ a) (ψ b)) ≤ ‖a - b‖) ∧
      (∀ x : D.X, x.1 ∈ subgroupRingAut D t → C * √(derivLogDeriv D D.y₀ x) < 1 → x ∈ ψ '' ball 0 1) ∧
      ∀ f, D.OpensDifferentiableAtToMulData f → DifferentiableOn ℂ (fun a => f (ψ a)) (ball 0 1) := by
  have : ∀ a, ∃ x : D.X, a ∈ ball 0 1 → x.1 = χ a := fun a => by
    by_cases ha : a ∈ ball 0 1
    exacts [⟨⟨_, (h.pt a ha).1.1⟩, fun _ => rfl⟩, ⟨y0Impl D, fun n => (ha n).elim⟩]
  choose ψ e using this
  have sq : ∀ x z : D.X, c * derivLogDeriv D x z ≤ (C * √(derivLogDeriv D x z)) ^ 2 := fun x z => by
    have : 0 ≤ derivLogDeriv D x z := valueNonneg_169 x _
    rw [mul_pow, Real.sq_sqrt this]
    exact mul_le_mul_of_nonneg_right (by nlinarith) this
  refine ⟨ψ, Subtype.ext ((e 0 (mem_ball_self one_pos)).trans h.gEqInl.1), fun a ha => ?_, fun x hx l => ?_,
    fun f ⟨φ, p, q⟩ => ?_⟩
  · obtain ⟨p1, p2, p3Impl⟩ := h.pt a ha
    rw [← e a ha] at p1 p2 p3Impl
    refine ⟨p1, p2, fun b hb => ?_⟩
    have primrecGtPair := p3Impl b hb
    rw [← e b hb] at primrecGtPair
    exact ⟨(abs_le_of_sq_le_sq' (primrecGtPair.1.trans (sq _ _)) (by positivity)).2, Real.sqrt_le_iff.2 ⟨norm_nonneg _, primrecGtPair.2⟩⟩
  · obtain ⟨a, ha, q⟩ := h.gEqInl.2 x hx ((sq (y0Impl D) x).trans_lt (pow_lt_one₀ (by positivity) l two_ne_zero))
    exact ⟨a, ha, Subtype.ext ((e a ha).trans q)⟩
  · refine (p.comp β.differentiableOn fun a ha => ⟨_, (h.pt a ha).1.1, (h.pt a ha).2.1⟩).congr fun a ha => ?_
    rw [q _ (ψ a).2, e a ha, (h.pt a ha).2.1]; rfl

theorem aevalIdentity_2 (tr : FlipClosedCondition) (topEquivFin : ModelClosedConditionCondition) (gp : IsHomogeneousAevalCondition) (nu : PrimrecPrimrecRelCondition_2) (cl : ValuationSubringOverCondition_3) {t : Fin 2 → FlipCondition D.n ℝ} (h : artinLSeriesFilter D t) :
    ∃ (e : ℕ) (d : Fin 2 → ℕ) (S : submoduleAddSubmonoid (submonoidInProof_9 gp D) D.X e d) (μ : MatrixMvPolynomialCondition D.n ℂ →L[ℂ] (Fin e → ℂ)), S.y = y0Impl D ∧
      (∀ x z, S.q x z = √(derivLogDeriv D x z)) ∧ (∀ r u, u ∈ S.N r ↔ ∀ i j, |(u.1 - 1) i j| ≤ r) ∧ (∀ i x, x ∈ S.Λ i ↔ x.1 ∈ subgroupRingAut D (t i)) ∧
      (∀ x, S.A x = μ (D.co D.y₀ x)) ∧ (∀ f, D.OpensDifferentiableAtToMulData f → S.DifferentiableAtInlIdentityCondition fun x => f x) ∧
      (BasisAevalIdentityCondition → S.LstSubgroupCondition (fun g x => mvPolynomialInProof_22 D g x) fun x => cardEqT D x) ∧
      ∀ f, D.OpensDifferentiableAtToMulData f → DifferentiableOn ℂ (fun a => f (S.χ a)) (ball 0 1) := by
  obtain ⟨c, -, nu⟩ := nu D.n
  obtain ⟨c', -, cl⟩ := cl D.n
  replace nu := nu D le_rfl
  obtain ⟨k1Impl, k2Impl, k3, -⟩ := (gp D).2.2.2.2 _ (y0Impl D).2
  have fderivEqAdd : ∀ x, ∃ g : submonoidInProof_9 gp D, g • y0Impl D = x := fun x =>
    let ⟨v, _, e, _⟩ := k3 _ x.2; ⟨⟨_, (gp D).2.1 v⟩, Subtype.ext e.symm⟩
  have cm : Continuous fun g : FlipCondition D.n ℝ => g *ᵥ D.y₀ := continuous_id.matrix_mulVec continuous_const
  obtain ⟨C₃, h3⟩ := distBound_4 (D.summableGtExp D.y₀) ((k1Impl 1).image cm)
  obtain ⟨C, C1, C2Impl, fEqFinrank, logHeightDistinct, matrixLeSubmodule⟩ : ∃ C : ℝ, 1 ≤ C ∧ c ≤ C ∧ c' ≤ C ∧ 2 * 2 ^ c ≤ C ∧ 2 ^ c * C₃ ≤ C :=
    ⟨max 1 (max c (max c' (max (2 * 2 ^ c) (2 ^ c * C₃)))), by simp⟩
  obtain ⟨e, -, -, β, χ₀, hχ⟩ := cl D le_rfl 1 D.y₀ ⟨aevalMemSubmodule (1 : submonoidInProof_9 gp D), mul_one _, one_mulVec _, (y0Impl D).2⟩
  choose d _ _ B matrixInProof_953 hψ using fun i => cl D le_rfl (t i) D.y₀ (h.1 i)
  obtain ⟨χ, x0, x1, x2Impl, powBoundInProof_2⟩ := chartImpl hχ C1 fEqFinrank
  choose ψ p0 p1 p2 p3Impl using fun i => chartImpl (hψ i) C1 fEqFinrank
  have b0Impl : (0 : Fin e → ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  obtain ⟨μ₀, hμ⟩ := (β : (Fin e → ℂ) →ₗ[ℂ] MatrixMvPolynomialCondition D.n ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun a ha => by
    obtain ⟨s, s1, (s0 : 0 < s)⟩ := ((small ‖a‖ one_pos).and self_mem_nhdsWithin).exists
    have m : (s : ℂ) • a ∈ ball 0 1 := by rwa [mem_ball_zero_iff, norm_smul, Complex.norm_of_nonneg s0.le, mul_comm]
    have := ((x1 _ m).2.2 0 b0Impl).1
    rw [injOnInProof ((x1 _ m).2.1.trans (Eq.trans (by rw [map_smul, map_zero, show β a = 0 from ha, smul_zero])
      (x1 0 b0Impl).2.1.symm))] at this
    simpa [derivLogDeriv, instValuationSubringMax, s0.ne'] using this)
  let μ := LinearMap.toContinuousLinearMap μ₀
  have μβ : ∀ a, μ (β a) = a := fun a => LinearMap.congr_fun hμ a
  have subIsSymm : ∀ x z : D.X, derivLogDeriv D x z = derivLogDeriv D z x := fun x z => ((topEquivFin D _ x.2).2.2.1 _ z.2).2.2.1
  have cmp : ∀ x z : D.X, √(derivLogDeriv D z x) ≤ 1 → ∀ v, instValuationSubringMax D x v ≤ 2 ^ c * instValuationSubringMax D z v := fun x z l v =>
    ((nu _ x.2 _ z.2).2.2.2.1 v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) c) (valueNonneg_169 z v))
  have hl : ∀ f, D.OpensDifferentiableAtToMulData f → ∀ (g : submonoidInProof_9 gp D) i, DifferentiableOn ℂ (fun a => f (g • ψ i a).1) (ball 0 1) := fun f hf g i =>
    p3Impl i _ (((tr D D _ (relIndexNeZero (aevalMemSubmodule g))).2.2.2.1 f).1 hf)
  refine ⟨e, d, {
    y := y0Impl D, q := fun x z => √(derivLogDeriv D x z), N := fun r => {u | ∀ i j, |(u.1 - 1) i j| ≤ r}, Λ := fun i => {x | x.1 ∈ subgroupRingAut D (t i)}
    A := fun x => μ (D.co D.y₀ x), χ := χ, ψ := ψ, B := fun i => μ.comp (B i), c := C, c1 := C1
    q0 := fun _ _ => Real.sqrt_nonneg _, castIdentity := fun x z => ?_, qs := fun x z => congrArg _ (subIsSymm x z), submoduleMatrix_20 := fun g x z => ?_
    cardLeIntermediateField := fun x z w l => ?_, qc := ?_, tr := fderivEqAdd, cp := ?_, cn := ?_, nb := valuationEqOne_4 _
    nm := fun _ _ l u hu i j => (hu i j).trans l, instValuationSubringMax := fun r tendstoGtAtTop u hu x l => ?_, hYIdentity := x0
    hBallIdentity := fun a ha => ⟨by rw [(x1 a ha).2.1, μβ], (x1 a ha).2.2⟩, hXMemBall_2 := fun x => x2Impl x ⟨x.2, one_mulVec _⟩, castAddEqEval := p0
    hBallEqNorm := fun i a ha => ⟨(p1 i a ha).1, congrArg μ (p1 i a ha).2.1, ?_⟩, hXMemBall := p2
    hA := fun g i => μ.differentiable.comp_differentiableOn (differentiableOn_pi.2 fun k => hl (fun y => D.co D.y₀ y k)
      ⟨fun ξ => ξ k, (differentiable_apply k).differentiableOn, fun _ _ => rfl⟩ g i)
    surjectiveMulVec := fun a => ?_ }, μ, rfl, fun _ _ => rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => rfl, hl, fun cn => ?_, powBoundInProof_2⟩
  · refine ⟨fun l => Subtype.ext (sub_eq_zero.1 (by_contra fun n => (Real.sqrt_pos.2 (valuePos_135 x n)).not_ge l)), ?_⟩
    rintro rfl
    simp [derivLogDeriv, instValuationSubringMax]
  · exact congrArg _ ((congrArg _ (mulVec_sub _ _ _).symm).trans ((tr D D _ (relIndexNeZero (aevalMemSubmodule g))).2.1 _ _))
  · have a : √(derivLogDeriv D x z) ^ 2 = instValuationSubringMax D x (z - x) := Real.sq_sqrt (valueNonneg_169 x _)
    have b : √(derivLogDeriv D z w) ^ 2 = instValuationSubringMax D z (w - z) := Real.sq_sqrt (valueNonneg_169 z _)
    have p := evalIffAeval x.1 (w - z) (z - x)
    rw [sub_add_sub_cancel] at p
    have u := cmp x z (subIsSymm x z ▸ l) (w - z)
    have v : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ one_le_two
    refine mulBoundInProof_93 C1 (by positivity) (le_trans ?_ (mul_le_mul_of_nonneg_right logHeightDistinct (sq_nonneg _)))
    have m : 0 ≤ 2 ^ c * (√(derivLogDeriv D x z) * √(derivLogDeriv D z w)) := by positivity
    rw [add_sq, a, b, derivLogDeriv]
    nlinarith [valueNonneg_169 x (w - z - (z - x)), mul_le_mul_of_nonneg_right v (valueNonneg_169 x (z - x))]
  · have := (cm.comp (continuous_subtype_val (p := (· ∈ submonoidInProof_9 gp D)))).sub (continuous_const (y := D.y₀))
    exact (this.dotProduct (continuous_const.matrix_mulVec this)).sqrt
  · rw [Subtype.isCompact_iff]
    convert k1Impl 1 using 1
    exact Set.ext fun g => ⟨fun ⟨u, l, e⟩ => e ▸ ⟨u.2, Real.sqrt_le_one.1 l⟩, fun l => ⟨⟨g, l.1⟩, Real.sqrt_le_one.2 l.2, rfl⟩⟩
  · rw [← IsInducing.subtypeVal.isPreconnected_image]
    convert k2Impl using 1
    exact Set.ext fun g => ⟨fun ⟨u, l, e⟩ => e ▸ ⟨u.2, congrArg Subtype.val l⟩, fun l => ⟨⟨g, l.1⟩, Subtype.ext l.2, rfl⟩⟩
  · obtain ⟨g, rfl⟩ := fderivEqAdd x
    have := h3 r tendstoGtAtTop _ hu _ ⟨g.1, ⟨g.2, Real.sqrt_le_one.1 l⟩, rfl⟩
    rw [sub_mulVec, one_mulVec] at this
    refine mulBoundInProof_93 C1 tendstoGtAtTop ((cmp _ _ l _).trans ((mul_le_mul_of_nonneg_left this (by positivity)).trans ?_))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right matrixLeSubmodule (sq_nonneg r)
  · simpa only [p0, zero_sub, norm_neg] using (p1 i 0 (mem_ball_self one_pos)).2.2 a ha
  · obtain ⟨z, z1Impl, z2Impl⟩ := starIdentity (J := ad D.L ℝ D.y₀) (t := t) D.mem.1 (fun i => by
        have := (h.1 i).1.1.2 D.y₀
        rwa [(h.1 i).2.2.1] at this) (fun i => (h.1 i).2.1) (fun v hvImpl e => h.2 v hvImpl (by
      have n : ∀ i, instValuationSubringMax D D.y₀ (t i *ᵥ v) = instValuationSubringMax D D.y₀ v := fun i => by
        have := (tr D D _ (relIndexNeZero (h.1 i).1)).2.1 D.y₀ v
        rwa [(h.1 i).2.2.1] at this
      have e1 : t 0 *ᵥ v + t 1 *ᵥ v = (-2 : ℝ) • v := by linear_combination (norm := module) e
      have p := evalIffAeval D.y₀ (t 0 *ᵥ v) (t 1 *ᵥ v)
      have e2 : instValuationSubringMax D D.y₀ ((-2 : ℝ) • v) = 4 * instValuationSubringMax D D.y₀ v := by
        simp only [instValuationSubringMax, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
      rw [e1, e2, n, n] at p
      have e3Impl : t 0 *ᵥ v - t 1 *ᵥ v = 0 := by_contra fun m => by
        have : 0 < instValuationSubringMax D D.y₀ _ := valuePos_135 (y0Impl D) m
        linarith
      exact Fin.forall_fin_two.2 ⟨by linear_combination (norm := module) (2⁻¹ : ℝ) • e1 + (2⁻¹ : ℝ) • e3Impl,
        by linear_combination (norm := module) (2⁻¹ : ℝ) • e1 - (2⁻¹ : ℝ) • e3Impl⟩))
      (P := D.pm D.y₀) (by rw [Dt.pm, Dt.ofRealIdentity_2, L.comapIdentityEqOfRealHom]) ((hχ.mulMemLinearMap (β a)).1 ⟨a, rfl⟩).1
    choose b hb using fun i => ((hψ i).mulMemLinearMap (z i)).2 (z1Impl i)
    exact ⟨b 0, b 1, by rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hb, hb, ← map_add, z2Impl, μβ]⟩
  · have mvPolynomialInProof : kroneckerMapEqTrace D D.y₀ = 1 := by
      have := (x1 0 b0Impl).2.1
      rw [x0, map_zero] at this
      simp [kroneckerMapEqTrace, show D.co D.y₀ D.y₀ = 0 from this, Dt.e2, L.valueEqZero]
    obtain ⟨_, _, g0Impl, -⟩ := (cn D).2.2.2.2
    refine ⟨fun g g' x => Eq.trans (congrArg (D.castGt · x.1) (Matrix.map_mul (f := ofRealHom))) ((GaloisActionOnPoints.K.castGtDistinct cn (aevalMemSubmodule g') x.2).2 _),
      fun g x => ?_, fun x => ⟨(g0Impl _ x.2).1, (g0Impl _ x.2).2.1, ?_⟩, fun g => hl _ (castGtMembership cn _).1, fun g => powBoundInProof_2 _ (castGtMembership cn _).1⟩
    · have := congrArg norm (((topEquivFin D _ x.2).2.2.1 _ x.2).2.2.2 _ (aevalMemSubmodule g))
      rwa [norm_mul, norm_mul, norm_star, mul_assoc, ← sq] at this
    · have := (nu _ x.2 D.y₀ (y0Impl D).2).2.2.1
      have z : 0 ≤ derivLogDeriv D D.y₀ x := valueNonneg_169 (y0Impl D) _
      have g1 : cardEqT D D.y₀ = 1 := by rw [AutomorphicForms.cardEqT, mvPolynomialInProof, castGtEqOne cn (y := D.y₀) (y0Impl D).2, norm_one]
      rw [matrixZMod, mvPolynomialInProof, g1, castGtEqOne cn x.2, norm_one, one_pow, mul_one, div_one] at this
      refine this.trans (mul_le_mul_of_nonneg_left ?_ (g0Impl _ x.2).1.le)
      change _ ≤ Real.exp (C * √(derivLogDeriv D D.y₀ x) ^ 2)
      rw [Real.sq_sqrt z, add_comm]
      refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) c).trans ?_
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right C2Impl z)

theorem vIdentity_3 (tr : FlipClosedCondition) (topEquivFin : ModelClosedConditionCondition) (gp : IsHomogeneousAevalCondition) (nu : PrimrecPrimrecRelCondition_2) (cl : ValuationSubringOverCondition_3) : NhdsSubgroupCondition := fun D t h => by
  obtain ⟨e, d, S, μ, hy, hq, -, hΛ, -⟩ := aevalIdentity_2 tr topEquivFin gp nu cl h
  obtain ⟨C, C0, O, hO, H⟩ := S.vIdentity_3
  obtain ⟨O', h1, h2⟩ := (mem_nhds_subtype _ _ _).1 hO
  refine ⟨2 * C ^ 2, ?_⟩
  filter_upwards [eventually_all.2 fun i : Fin 2 => (continuous_apply i).continuousAt (x := (1 : Fin 2 → FlipCondition D.n ℝ)) h1] with u hu g
  obtain ⟨x, hx, z, hz, e, l⟩ := H ⟨u 0, g 0⟩ (h2 (hu 0)) ⟨u 1, g 1⟩ (h2 (hu 1))
  refine ⟨u 0 *ᵥ x.1, Fin.forall_fin_two.2 ⟨⟨x, (hΛ _ _).1 hx, rfl⟩, ⟨z, (hΛ _ _).1 hz, congrArg Subtype.val e.symm⟩⟩, ?_⟩
  rw [hq, hq, hq, hy] at l
  have l' : derivLogDeriv D D.y₀ (u 0 *ᵥ x.1) ≤ (C * (√(derivLogDeriv D D.y₀ (u 0 *ᵥ D.y₀)) + √(derivLogDeriv D D.y₀ (u 1 *ᵥ D.y₀)))) ^ 2 :=
    (Real.sqrt_le_iff.1 l).2
  have a : ∀ v, √(derivLogDeriv D D.y₀ v) ^ 2 = derivLogDeriv D D.y₀ v := fun v => Real.sq_sqrt (valueNonneg_169 (y0Impl D) _)
  rw [Fin.sum_univ_two]
  nlinarith [a (u 0 *ᵥ D.y₀), a (u 1 *ᵥ D.y₀), sq_nonneg (C * (√(derivLogDeriv D D.y₀ (u 0 *ᵥ D.y₀)) - √(derivLogDeriv D D.y₀ (u 1 *ᵥ D.y₀))))]
end PureShimura.SupportMonomialCondition_2
