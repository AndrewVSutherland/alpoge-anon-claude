import P.InvariantKernelsAndNorms.RootOfUnityAverages.DerivationMemSymplecticGroup

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.submoduleInProof_47
open Matrix Complex Metric MeasureTheory PureShimura PureShimura.SupportMonomialCondition_2 Filter
open W (subgroupInProof_4 subgroupRingAut submoduleResidueField idealEqLog)
open InvariantKernel (instValuationSubringMax derivLogDeriv mvPolynomialInProof_22 FlipClosedCondition ModelClosedConditionCondition IsHomogeneousAevalCondition artinLSeriesFilter SubmoduleAlgCondition submoduleInProof_4 SubgroupCondition_3)
open AutomorphicForms (cardEqT BasisAevalIdentityCondition StarCastGtCondition adjoinEqA)
open AutomorphicForms.P (normLeC connectedComponentInEqCastGtEq)
open FixedLocusForms.Std (subringMatrixIdentityEq SubgroupMemPtsMulActionEquivMapOf matrixInProof_34 powGt_32)
open Real (exp_pos exp_le_exp)

theorem xLeExp_2 (x : ℝ) : x ≤ x.exp := by linarith [Real.add_one_le_exp x]
theorem powLeExp_32 {x : ℝ} (h : 2 ^ 49 ≤ x) : x ^ 16 ≤ x.exp := le_trans (by
  rw [le_div_iff₀ (by positivity), pow_succ x 16]
  exact mul_le_mul_of_nonneg_left (le_trans (by norm_num [Nat.factorial]) h) (by positivity))
    (Real.pow_div_factorial_le_exp x (by linarith) 17)
theorem submoduleEqJ {R : ℕ} (h : 8192 ≤ R) : (2 + 2 * R : ℝ) ^ (R + 5) ≤ X 2 R ∧ 2 ^ 49 ≤ X 2 R ∧ R ≤ X 2 R := by
  have r : (8192 : ℝ) ≤ R := by exact_mod_cast h
  have a := Real.pow_div_factorial_le_exp (R : ℝ) (by linarith) 3
  rw [show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num [Nat.factorial]] at a
  have b : (R + 5 : ℝ) * R ≤ Real.exp R := by nlinarith [mul_le_mul_of_nonneg_right r (sq_nonneg (R : ℝ))]
  have c : (2 + 2 * R : ℝ) ^ (R + 5) ≤ X 2 R := (pow_le_pow_left₀ (by positivity) (le_trans (by nlinarith) b) _).trans (by
    rw [← Real.exp_nat_mul]; exact exp_le_exp.2 (by exact_mod_cast b))
  exact ⟨c, le_trans ((pow_le_pow_left₀ two_pos.le (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (by omega))) c,
    (xLeExp_2 _).trans (xLeExp_2 _)⟩
theorem ackBound {C B : ℝ} {e n k : ℕ} (h : 2 ^ 49 ≤ C) (he : e ≤ C) (hn : n ≤ C) (hk : C.exp.exp.exp ≤ k)
    (hB : B = C * (3 * C * C.exp) * (C ^ 4 * 2)) : ∃ σ δ τ V : ℝ, 0 < σ ∧ δ = C ^ 8 * σ * B ∧ C ^ 9 * δ < 1 ∧ 0 < τ ∧ B * τ ≤ σ ^ 2 ∧
      (C * (C * (B + 2 * C)) ^ 2).exp ≤ V ∧ k * τ ^ 2 = 1 ∧ C.exp * (2 * V * C * δ) + (1 + 3 ^ (e * 2 + 1)) *
        ((8 + 8 * (4 * (n + 1) * C ^ 9) ^ (n ^ 2 + 1)) * (2 * (C ^ 9 * δ))) * V ≤ 1 / 12 := by
  have C1 : 64 ≤ C := by linarith
  have C0 : 0 < C := by linarith
  have a : ∀ i ≤ 15, 64 * C ^ i ≤ C.exp := fun i l => (mul_le_mul_of_nonneg_right C1 (by positivity)).trans
    (((pow_succ' C i).ge.trans (pow_le_pow_right₀ (by linarith) (by omega))).trans (powLeExp_32 h))
  have a0 := a 0 (by omega)
  have a1 := a 1 (by omega)
  have b := powLeExp_32 (h.trans (xLeExp_2 C))
  have hExpEqBy_5 : C.exp ^ (n ^ 2 + 1) ≤ C.exp.exp := by
    rw [← Real.exp_nat_mul]
    refine exp_le_exp.2 ?_
    push_cast
    linarith [a 3 (by omega), mul_le_mul_of_nonneg_right (pow_le_pow_left₀ n.cast_nonneg hn 2) C0.le]
  have powBoundInProof_2 : 3 ^ (e * 2 + 1) ≤ C.exp.exp := (pow_le_pow_left₀ three_pos.le (show 3 ≤ Real.exp 2 by
    linarith [Real.add_one_le_exp 2]) _).trans (by rw [← Real.exp_nat_mul]; exact exp_le_exp.2 (by push_cast; linarith))
  generalize C.exp = E at *
  have E1Impl : 64 ≤ E := by linarith
  have subalgebraInProof_4 : 0 < E := by linarith
  have e3Impl := exp_le_exp.2 (le_self_pow₀ (show 1 ≤ E by linarith) three_ne_zero)
  have hN := ((pow_le_pow_left₀ (by positivity) (show 4 * (n + 1) * C ^ 9 ≤ E by
    linarith [a 9 (by omega), a 10 (by omega), mul_le_mul_of_nonneg_right hn (pow_pos C0 9).le]) _).trans hExpEqBy_5).trans e3Impl
  have inlInr_2 : 0 ≤ (4 * (n + 1) * C ^ 9) ^ (n ^ 2 + 1) := by positivity
  have hV : (C * (C * (B + 2 * C)) ^ 2).exp ≤ (E ^ 3).exp := exp_le_exp.2 (le_trans (b := C * (C * (8 * (C ^ 6 * E))) ^ 2) (by
    gcongr
    · rw [hB]; positivity
    · linarith [mul_le_mul (le_self_pow₀ (show 1 ≤ C by linarith) (show 6 ≠ 0 by omega)) (show 1 ≤ E by linarith) zero_le_one (by positivity)])
      (by linarith [mul_le_mul_of_nonneg_right (a 15 le_rfl) (sq_nonneg E)]))
  have kV : (E ^ 3).exp ^ 34 ≤ k := le_trans (by
    rw [← Real.exp_nat_mul]
    exact exp_le_exp.2 (le_trans ((mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)).trans ((pow_succ' E 3).ge.trans
      (pow_le_pow_right₀ (by linarith) (by omega)))) b)) hk
  have constantZeroImpl : 0 < B := by rw [hB]; positivity
  have hExpEqLeTrans : B ≤ (E ^ 3).exp := le_trans (b := E ^ 2) (by linarith [mul_le_mul_of_nonneg_right (a 6 (by omega)) subalgebraInProof_4.le])
    (((pow_le_pow_right₀ (by linarith) (by omega)).trans b).trans e3Impl)
  have MvPolynomialCardCondition_5 := (xLeExp_2 E).trans e3Impl
  replace powBoundInProof_2 := powBoundInProof_2.trans e3Impl
  replace a : ∀ i ≤ 15, C ^ i ≤ (E ^ 3).exp := fun i l => by linarith [a i l, pow_pos C0 i]
  clear hExpEqBy_5 e3Impl hk b hB
  generalize (E ^ 3).exp = V, (4 * (n + 1) * C ^ 9) ^ (n ^ 2 + 1) = N at *
  have ContainsSpecialLinearCardCondition_9 : 4 ≤ V := by linarith
  have valueEqZero_27 : 0 < V := by linarith
  have mvPolynomialInProof : (0 : ℝ) < k := (pow_pos valueEqZero_27 _).trans_le kV
  obtain ⟨σ, s0, s1⟩ : ∃ σ > 0, V ^ 10 * σ = 1 * V ^ 2 := ⟨(V ^ 8)⁻¹, by positivity, by field_simp⟩
  replace s1 : V ^ 8 * σ = 1 := mul_right_cancel₀ (pow_pos valueEqZero_27 2).ne' (by linarith)
  obtain ⟨τ, t0, t1⟩ : ∃ τ > 0, (k : ℝ) * τ ^ 2 = 1 :=
    ⟨(√k)⁻¹, by positivity, by rw [inv_pow, Real.sq_sqrt mvPolynomialInProof.le, mul_inv_cancel₀ mvPolynomialInProof.ne']⟩
  have t2 : V ^ 17 * τ ≤ 1 := (abs_le_of_sq_le_sq' (by linarith [mul_le_mul_of_nonneg_right kV (sq_nonneg τ)]) zero_le_one).2
  have d1 : C ^ 8 * σ * B ≤ V * σ * V := by gcongr; exact a 8 (by omega)
  have d0 : 0 < C ^ 8 * σ * B := by positivity
  refine ⟨σ, _, τ, V, s0, rfl, ?_, t0, le_of_mul_le_mul_left (a := V ^ 16) ?_ (by positivity), hV, t1, ?_⟩
  · linarith [mul_le_mul (a 9 (by omega)) d1 d0.le valueEqZero_27.le, finrankEqSubmodule ContainsSpecialLinearCardCondition_9 s0.le (show 3 < 8 by omega)]
  · linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hExpEqLeTrans t0.le) (pow_pos valueEqZero_27 16).le, congrArg (· ^ 2) s1]
  refine le_trans (b := V * (2 * V * V * (V * σ * V)) + (V + V) * ((8 * V + 8 * V) * (2 * (V * (V * σ * V)))) * V) (by
    have := a 9 (by omega)
    gcongr <;> linarith) ?_
  linarith [finrankEqSubmodule ContainsSpecialLinearCardCondition_9 s0.le (show 5 < 6 by omega), mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (E1Impl.trans MvPolynomialCardCondition_5) 2)
    (show 0 ≤ V ^ 6 * σ by positivity)]

variable {D : Dt} {gp : IsHomogeneousAevalCondition} {c k R : ℕ} {η : ℝ} {t : Fin 2 → FlipCondition D.n ℝ}
theorem matrixInProof_943 (cn : BasisAevalIdentityCondition) (tr : FlipClosedCondition) (gp : IsHomogeneousAevalCondition) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) (H : matrixInProof_34 c η (normLeC hy) y t) : matrixInProof_34 c η D y t :=
    fun k toSubringInProof Γ Ω ι _ s l f w => by
  have eXImpl := connectedComponentInEqCastGtEq hy
  have hDLeG : subgroupInProof_4 (normLeC hy) = subgroupInProof_4 D := by unfold subgroupInProof_4 StarCastGtCondition; rw [eXImpl]; rfl
  have iooCarrier : subgroupRingAut (normLeC hy) = subgroupRingAut D := by unfold subgroupRingAut; rw [eXImpl]
  have eCImpl : submoduleResidueField (normLeC hy) = submoduleResidueField D := by unfold submoduleResidueField; rw [eXImpl]; rfl
  obtain ⟨-, -, -, SpanBoundArithmeticActionCondition, j, j1Impl, j2Impl, hValuationSubringGtPowerSeries, ArithmeticActionSpanBoundCondition⟩ := tr (normLeC hy) D (1 : FlipCondition D.n ℝ)
    ⟨rank_one.trans (Fintype.card_fin _), rfl, fun x => by simp, (one_mulVec y).symm ▸ hy⟩
  simp only [one_mulVec, eXImpl] at SpanBoundArithmeticActionCondition hValuationSubringGtPowerSeries ArithmeticActionSpanBoundCondition
  have j0Impl : ∀ x ∈ D.X, j x ≠ 0 := fun x m z => by
    obtain ⟨_, _, b, -⟩ := (cn (normLeC hy)).2.2.2.2
    exact (b x (eXImpl.ge m)).1.ne (by rw [← (hValuationSubringGtPowerSeries x m).1, z]; simp)
  have finrankEqProd : ∀ (F F₁ : MatrixMvPolynomialCondition D.n ℝ → ℂ), ∀ x ∈ D.X, F x = F₁ x * j x ^ k → idealEqLog D k F x = idealEqLog (normLeC hy) k F₁ x := fun F F₁ x m e => by
    rw [idealEqLog, idealEqLog, e, ← (hValuationSubringGtPowerSeries x m).1, mul_pow, pow_right_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), norm_mul,
      norm_pow, mul_assoc]
  have rangeIdentity_3 : ∀ a, ∀ x ∈ D.X, f a x = f a x * (j x)⁻¹ ^ k * j x ^ k := fun a x m => by
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (j0Impl x m), one_pow, mul_one]
  have hCastRingHomEqCone := fun γ m => ((gp D).2.2.1 _ (w.grp γ m).1).1
  have jjImpl : ∀ γ ∈ Γ, ∀ x ∈ D.X, D.castGt (adjoinEqA D γ) x * j x = j (arithmeticAction γ x) * (normLeC hy).castGt (adjoinEqA D γ) x := fun γ m =>
    (ArithmeticActionSpanBoundCondition (L.idealIdentity ℝ γ) (L.idealIdentity ℝ γ) ((mul_one _).trans (one_mul _).symm)).2.2 (hCastRingHomEqCone γ m)
  obtain ⟨u, u1, primrecGtUnpair, wittVector⟩ := H k toSubringInProof Γ Ω ι s l (fun a x => f a x * (j x)⁻¹ ^ k) ⟨by rw [iooCarrier, hDLeG]; exact w.cls, by rw [hDLeG]; exact w.den,
    by rw [iooCarrier, hDLeG, eCImpl]; exact fun h m o a p x q r => (w.evalGtAddBound h m o a p x q r).imp fun _ b => ⟨b.1, congrArg (· * _) b.2.1, b.2.2⟩,
    by rw [hDLeG, eXImpl]; exact w.grp, by rw [eCImpl]; exact w.fin, by
      rw [iooCarrier]
      refine fun γ a => ⟨(w.eqv γ a).1, (w.eqv γ a).2.1, fun x m => mul_right_cancel₀ (pow_ne_zero k (j0Impl (arithmeticAction γ.1 x)
        ((hCastRingHomEqCone _ γ.2).2 x m.1))) ((rangeIdentity_3 _ _ ((hCastRingHomEqCone _ γ.2).2 x m.1)).symm.trans (((w.eqv γ a).2.2 x m).trans ?_))⟩
      rw [mul_right_comm, ← mul_pow, mul_comm _ (j _), show adjoinEqA (normLeC hy) γ.1 = adjoinEqA D γ.1 from rfl, ← jjImpl _ γ.2 x m.1, mul_pow, mul_assoc,
        mul_comm (j x ^ k), ← rangeIdentity_3 a x m.1],
    by rw [iooCarrier]; exact fun a => ⟨powGt_32 ((SpanBoundArithmeticActionCondition _).1 (w.valuationLePow a).1) j2Impl.1 k, fun x m => (finrankEqProd _ _ x m.1 (rangeIdentity_3 a x m.1)).ge.trans ((w.valuationLePow a).2 x m)⟩⟩
  rw [eXImpl] at primrecGtUnpair
  rw [iooCarrier, eCImpl] at wittVector
  refine ⟨fun x => u x * j x ^ k, (SpanBoundArithmeticActionCondition _).2 (powGt_32 u1 j1Impl.1 k), fun x m => ⟨(finrankEqProd _ _ x m rfl).trans_le (primrecGtUnpair x m).1, fun γ n => ?_⟩,
    fun a x m o => (finrankEqProd _ _ x m.1 ?_).trans_le (wittVector a x m o)⟩
  · beta_reduce
    rw [(primrecGtUnpair x m).2 γ n, mul_right_comm, ← mul_pow, mul_comm _ (j _), show adjoinEqA (normLeC hy) γ = adjoinEqA D γ from rfl, ← jjImpl γ n x m]
    ring
  · simp only [Pi.sub_apply, sub_mul, ← rangeIdentity_3 a x m.1]

variable {e : ℕ} {d : Fin 2 → ℕ} {S : submoduleAddSubmonoid (submonoidInProof_9 gp D) D.X e d} {μ : MatrixMvPolynomialCondition D.n ℂ →L[ℂ] (Fin e → ℂ)} {τ : ℝ} (hy : S.y = y0Impl D)
  (hq : ∀ x z, S.q x z = √(derivLogDeriv D x z)) (t2 : k * τ ^ 2 = 1)
include hy hq t2
theorem bijectiveIdentity {ν : Seminorm ℝ (MatrixMvPolynomialCondition D.n ℝ)} (hν : ∀ v, ν v ^ 2 = instValuationSubringMax D D.y₀ v) (h : artinLSeriesFilter D t)
    (hN : ∀ r u, u ∈ S.N r ↔ ∀ v, ν ((u.1 - 1) *ᵥ v) ≤ r * ν v) (hΛ : ∀ i x, x ∈ S.Λ i ↔ x.1 ∈ subgroupRingAut D (t i))
    (hl : ∀ f, D.OpensDifferentiableAtToMulData f → S.DifferentiableAtInlIdentityCondition fun x => f x) {r : ℝ} (tendstoGtAtTop : 0 ≤ r) (r1 : 2 * r ≤ 1) (r2 : (4 * r) ^ 2 ≤ η) (c1 : (1 : ℝ) ≤ c)
    {Γ : Subgroup (memPts D.n)} {Ω} {ι : Type} [MulAction Γ ι] {s l} {f : ι → _} (w : SubgroupMemPtsMulActionEquivMapOf c η D D.y₀ t k Γ Ω s l f) :
    S.submoduleInProof_29 {x | x.1 ∈ Ω} r (τ ^ 2) s (fun a => {x | x.1 ∈ subgroupRingAut D (l a)}) (fun a g => l a * g.1 = g.1 * t (s a)) fun a x => f a x := by
  have matrixInProof_43 : ∀ g : submonoidInProof_9 gp D, (g • S.y).1 = g.1 *ᵥ D.y₀ := fun g => by rw [hy]; rfl
  have n0 := apply_nonneg ν
  refine ⟨fun a g hg x => (rangeIdentity_2 g hg x).trans (hΛ _ _).symm,
    fun a x hx => let ⟨h, m, e, c⟩ := w.cls a x hx; ⟨⟨h, m⟩, Subtype.ext ((matrixInProof_43 _).trans e), c⟩, fun g hh i => ?_,
    fun g hh a b mulBoundInProof constantCoeffEqAdd u hu v hvImpl fa fb x hx q => ?_, fun a => hl _ (w.valuationLePow a).1⟩
  · obtain ⟨a, rfl, α, m, c3Impl, ofNatCond⟩ := w.den g.1 g.2 (matrixInProof_43 g ▸ hh) i
    obtain ⟨u, rfl⟩ : ∃ u : submonoidInProof_9 gp D, α = g.1 * u.1 := ⟨g⁻¹ * ⟨α, m⟩, congrArg Subtype.val (mul_inv_cancel_left g ⟨α, m⟩).symm⟩
    refine ⟨a, rfl, u, (hN _ _).2 fun v => (abs_le_of_sq_le_sq' ?_ (mul_nonneg (sq_nonneg τ) (n0 v))).2, c3Impl⟩
    have := mul_le_mul_of_nonneg_left (ofNatCond v) (sq_nonneg (τ ^ 2))
    rw [← mul_sub_one, ← mulVec_mulVec, subringMatrixIdentityEq (aevalMemSubmodule g).1, ← hν, ← hν] at this
    linarith [le_mul_of_one_le_left (sq_nonneg (ν ((u.1 - 1) *ᵥ v))) c1, congrArg (· ^ 2 * (c * ν ((u.1 - 1) *ᵥ v) ^ 2)) t2]
  have n : ∀ i a, s a = i → ∀ u ∈ S.N r, l a * (g * u).1 = (g * u).1 * t (s a) → ∀ v,
      instValuationSubringMax D (g.1 *ᵥ D.y₀) ((l a * g.1 - g.1 * t i) *ᵥ v) ≤ η * instValuationSubringMax D D.y₀ v := fun i a e u hu fa v => by
    subst e
    obtain ⟨z, rfl⟩ : ∃ z, v = u.1 *ᵥ z := ⟨u.1⁻¹ *ᵥ v, by rw [mulVec_mulVec, mul_nonsing_inv _ (aevalMemSubmodule u).1.1, one_mulVec]⟩
    have is : ∀ v, ν (t (s a) *ᵥ v) = ν v := fun v => (sq_eq_sq₀ (n0 _) (n0 _)).1 (by
      rw [hν, hν, ← subringMatrixIdentityEq (h.1 (s a)).1.1 D.y₀ v, (h.1 _).2.2.1])
    have k1Impl := (hN _ _).1 hu z
    have k2Impl := (hN _ _).1 hu (t (s a) *ᵥ z)
    have k3 := map_sub_le_add ν ((u.1 - 1) *ᵥ t (s a) *ᵥ z) (t (s a) *ᵥ (u.1 - 1) *ᵥ z)
    have k4 := map_sub_le_add ν (u.1 *ᵥ z) ((u.1 - 1) *ᵥ z)
    rw [is] at k2Impl k3
    rw [← sub_mulVec, sub_sub_cancel, one_mulVec] at k4
    rw [mulVec_mulVec, show (l a * g.1 - g.1 * t (s a)) * u.1 = g.1 * ((u.1 - 1) * t (s a) - t (s a) * (u.1 - 1)) by
      rw [Submonoid.coe_mul] at fa; rw [sub_mul, mul_assoc, fa]; noncomm_ring, ← mulVec_mulVec, subringMatrixIdentityEq (aevalMemSubmodule g).1, sub_mulVec,
      ← mulVec_mulVec, ← mulVec_mulVec, ← hν, ← hν]
    have k5 : ν z ≤ 2 * ν (u.1 *ᵥ z) := by linarith [mul_le_mul_of_nonneg_right r1 (n0 z)]
    exact (pow_le_pow_left₀ (n0 _) (show _ ≤ 4 * r * ν (u.1 *ᵥ z) by linarith [mul_le_mul_of_nonneg_left k5 tendstoGtAtTop]) 2).trans
      ((mul_pow _ _ _).trans_le (mul_le_mul_of_nonneg_right r2 (sq_nonneg _)))
  rw [hq, matrixInProof_43] at q
  obtain ⟨z, z1Impl, z2Impl, powMemAddSubmonoid, finCasesExacts⟩ := w.evalGtAddBound g.1 g.2 (matrixInProof_43 g ▸ hh) ![a, b] (Fin.forall_fin_two.2 ⟨⟨mulBoundInProof, n 0 a mulBoundInProof u hu fa⟩, constantCoeffEqAdd, n 1 b constantCoeffEqAdd v hvImpl fb⟩)
    x.1 (Fin.forall_fin_two.2 hx) ⟨x.2, (Real.sqrt_le_iff.1 (q.trans (by linarith))).2⟩
  rw [one_div, inv_eq_of_mul_eq_one_right t2] at finCasesExacts
  exact ⟨⟨z, powMemAddSubmonoid⟩, ⟨z1Impl 0, z1Impl 1⟩, by rw [hq]; exact Real.sqrt_le_iff.2 ⟨sq_nonneg τ, finCasesExacts⟩, z2Impl⟩
theorem continuousLinearMapProj (cn : BasisAevalIdentityCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (topEquivFin : ModelClosedConditionCondition) (ha : SubmoduleAlgCondition) (ke : FinrankSubringCondition) (notBallCountable : SubfieldExplicitInequalities R D.n) (hk : X 2 R ≤ k)
    (hA : ∀ x, S.A x = μ (D.co D.y₀ x)) (J : S.LstSubgroupCondition (fun g x => mvPolynomialInProof_22 D g x) fun x => cardEqT D x) (t0 : 0 < τ) {B : ℝ} (B1Impl : 1 ≤ B)
    (t1 : S.c * (B * τ) ≤ 1) {Φ : submoduleInProof_4 D.n → ℂ} (m : Measurable Φ) (b : ∀ g, ‖Φ g‖ ≤ 1) : ∃ U, D.OpensDifferentiableAtToMulData U ∧ ∀ h : submonoidInProof_9 gp D,
      ‖U (h • S.y).1 / mvPolynomialInProof_22 D h S.y ^ k‖ ≤ X 2 R ∧ ((∀ g, Φ (h * g).1 = Φ g.1) → ∀ x : D.X, U (h • x).1 = mvPolynomialInProof_22 D h x ^ k * U x) ∧
      ∀ ψ δ, DifferentiableOn ℂ ψ (ball 0 (3 * (S.c * (B * τ)))) → (∀ g : submonoidInProof_9 gp D, S.q S.y (g • S.y) < B * τ →
        ‖Φ (h * g).1 * mvPolynomialInProof_22 D g S.y ^ k - ψ (S.A (g • S.y))‖ ≤ δ) →
        ‖U (h • S.y).1 / mvPolynomialInProof_22 D h S.y ^ k - ψ 0‖ ≤ δ + X 2 R / B ^ 2 * (1 + ‖ψ 0‖) := by
  obtain ⟨ch, -⟩ := addBound_2 D
  obtain ⟨ν, hν⟩ := ha gp D
  obtain ⟨k1Impl, k2Impl, k3, k4⟩ := ke D ν R hν notBallCountable k hk
  replace k4 := k4 _ (one_le_pow₀ B1Impl (n := 2))
  let _ : MeasurableSpace (submonoidInProof_9 gp D) := borel _
  have : BorelSpace (submonoidInProof_9 gp D) := ⟨rfl⟩
  obtain ⟨ν, _, em, rfl⟩ := volumeMeasure (gp := gp) hν
  have c0 := S.coeffEqF
  have constantZeroImpl := one_pos.trans_le B1Impl
  have y1Impl : S.y.1 = D.y₀ := congrArg _ hy
  clear hν
  rw [em.integrable_map_iff] at k1Impl
  simp only [em.setIntegral_map, em.integral_map] at k2Impl k3 k4
  rw [← y1Impl] at k1Impl k2Impl k3 k4
  obtain ⟨u, u1, primrecGtUnpair⟩ := J.proj (mulEqDiagonal cn topEquivFin J y1Impl) (measurableGtMvPolynomial em) (isAdicCompleteIdeal_2 hA) (bjImpl cn hq) (aevalIdentity_12 topEquivFin hA y1Impl) (k := k) (μ := ν)
    (Φ := fun g => Φ g.1) (measurableSet_Iio (a := B * τ)) (by positivity) t1
    (fun s h _ => mul_lt_mul_of_pos_left h c0) (mul_pos constantZeroImpl t0) k1Impl k2Impl k3 (le_trans (setIntegral_mono_set k1Impl.integrableOn
      (Eventually.of_forall fun _ => Real.sqrt_nonneg _) (HasSubset.Subset.eventuallyLE fun g hg => le_of_not_gt fun o =>
        hg ((hq _ _).trans_lt ((matrixInProof_58 t2 t0 constantZeroImpl).2 o)))) k4) (m.comp em.measurable) fun _ => b _
  have ex := Subtype.val_injective.extend_apply u 0
  generalize Function.extend Subtype.val u 0 = U at ex
  refine ⟨U, (AutomorphicForms.P.pullIff ch).2 fun v hvImpl => ?_, by simp only [ex]; exact primrecGtUnpair⟩
  obtain ⟨r, tendstoGtAtTop, r1, K, K1, K2, subgroupInProof_7⟩ := AutomorphicForms.P.isOpenMemTarget ch hvImpl
  obtain ⟨T, hT⟩ := K2.bddAbove_image (f := fun x => √(derivLogDeriv D S.y x)) ((continuous_sub_right _).dotProduct
    (continuous_const.matrix_mulVec (continuous_sub_right _))).sqrt.continuousOn
  have : ∀ a, ∃ x : D.X, a ∈ ball v r → x.1 = ch.pt a := fun a => by
    by_cases ha : a ∈ ball v r
    exacts [⟨⟨_, K1 (subgroupInProof_7 ha)⟩, fun _ => rfl⟩, ⟨y0Impl D, fun n => (ha n).elim⟩]
  choose p hp using this
  exact ((u1 _ p v r T tendstoGtAtTop (fun g => (((AutomorphicForms.P.pullIff ch).1 (AutomorphicForms.P.castGtMembership cn (g.1.map ofReal)).1).mono r1).congr fun a ha =>
    congrArg (mvPolynomialInProof_22 D g) (hp a ha)) fun a ha => by rw [hq, hp a ha]; exact hT ⟨_, subgroupInProof_7 ha, rfl⟩).congr_of_eventuallyEq
    (mem_of_superset (ball_mem_nhds v tendstoGtAtTop) fun a ha => (congrArg U (hp a ha).symm).trans (ex _))).differentiableWithinAt

omit hy hq t2
theorem submoduleMembership_49 (cn : BasisAevalIdentityCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (tr : FlipClosedCondition) (topEquivFin : ModelClosedConditionCondition) (gp : IsHomogeneousAevalCondition) (ha : SubmoduleAlgCondition) (ap : SubmoduleCardCondition_2) (hn : SubmoduleFiniteDimensionalCondition) (ke : FinrankSubringCondition) (h : artinLSeriesFilter D t)
    (notBallCountable : SubfieldExplicitInequalities R D.n) (am : matrixInProof_19 R (1 + t 0 + (1 + t 1))) (hη : 1 ≤ R * η) (hc : X 6 R ≤ c) : matrixInProof_34 c η D D.y₀ t :=
    fun k toSubringInProof Γ Ω ι _ s l f w => by
  obtain ⟨ν, hν, -⟩ := SupportMonomialDegCondition.traceBound (AutomorphicForms.P.mvPolynomialEqAeval (y0Impl D).2).2
  obtain ⟨n1, n2Impl, toNNRealSubmodule⟩ := submoduleEqJ notBallCountable.1
  obtain ⟨e, d, S, μ, hy, hC, hq, hN, hΛ, hA, hl, J, Q⟩ := derivationMemSymplecticGroup tr topEquivFin gp cn hn h notBallCountable am n1 hν
  replace hc : (X 2 R).exp.exp.exp ≤ c := (xLeExp_2 _).trans hc
  have hk := hc.trans (Nat.cast_le.2 toSubringInProof)
  have P := fun τ t2 => continuousLinearMapProj (τ := τ) hy hq t2 cn addBound_2 topEquivFin ha ke notBallCountable ((((xLeExp_2 _).trans (xLeExp_2 _)).trans (xLeExp_2 _)).trans hk) hA J
  rw [← hC] at n2Impl toNNRealSubmodule hc hk Q P
  have c0 := S.coeffEqF
  have c1 := S.c1
  have subalgebraInProof_4 := exp_pos S.c
  have E1Impl : 16 * S.c ≤ S.c.exp := le_trans (by nlinarith) ((pow_le_pow_right₀ c1 (show 2 ≤ 16 by omega)).trans (powLeExp_32 n2Impl))
  have E2 : S.c * (2 * S.c.exp) ≤ c := le_trans (by nlinarith) ((((pow_le_pow_right₀ (by linarith) (show 2 ≤ 16 by omega)).trans
    (powLeExp_32 (n2Impl.trans (xLeExp_2 _)))).trans (xLeExp_2 _)).trans hc)
  obtain ⟨σ, δ, τ, V, s0, hδ, s1, t0, t1, hV, k1Impl, hε⟩ := ackBound n2Impl Q.polynomialEqMvPolynomial ((Nat.cast_le.2 notBallCountable.2.1).trans toNNRealSubmodule) hk rfl
  have R1Impl : S.c.exp ≤ 3 * S.c * S.c.exp := le_mul_of_one_le_left subalgebraInProof_4.le (by linarith)
  obtain ⟨-, -, a2, a3, a4Impl, ackBound_2, -⟩ := Q.isIntegralDistinct (le_trans (by linarith) R1Impl) rfl s0 hδ s1 t0 t1
  have δ0 : 0 < δ := lt_of_lt_of_le (by positivity) a3
  have t3Impl : 3 * S.c * S.c.exp * τ ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_right a2 t0.le, finrankEqSubmodule Q.ofNatCond s0.le (show 0 < 17 by omega)]
  have hValuePos_3 : 0 < η := lt_of_not_ge fun o => by linarith [mul_nonneg (R.cast_nonneg (α := ℝ)) (neg_nonneg.2 o)]
  have H := Q.fin ap (le_trans (by linarith) R1Impl) rfl s0 hδ s1 t0 t1 (bijectiveIdentity hy hq k1Impl hν h hN hΛ hl (inv_pos.2 c0).le
    ((div_le_one c0).2 (by linarith)) (by
      rw [← div_eq_mul_inv, div_pow, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right toNNRealSubmodule hValuePos_3.le, mul_pos c0 hValuePos_3]) (by nlinarith) w) J hV hε k1Impl fun a x hx => by
      have := pow_le_one₀ (n := 2) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) ((w.valuationLePow a).2 x hx)
      rwa [mul_pow, Real.sq_sqrt (pow_nonneg (J.finsuppStrictBound x).1.le k)] at this
  clear hε hV a2 a3 a4Impl ackBound_2 s1 t1 hδ hk hc n1 Q
  obtain ⟨B, hB⟩ : ∃ B : ℂ, ‖B‖ = 2 * Real.exp S.c := ⟨(2 * Real.exp S.c : ℝ), Complex.norm_of_nonneg (by positivity)⟩
  have constantZeroImpl : 0 < ‖B‖ := by linarith
  have B1Impl := norm_pos_iff.1 constantZeroImpl
  obtain ⟨Φ, m1, prodEqMul, sumLeIsNonarchimedean⟩ := existsMatrixTrace hy hq J l f k (δ * τ) B
  obtain ⟨u, ⟨u0, u1, ofRealInv_2⟩, primrecGtUnpair⟩ := P τ k1Impl t0 (B := S.c.exp) (by linarith) (by linarith [mul_pos c0 (mul_pos subalgebraInProof_4 t0)]) m1 prodEqMul
  refine ⟨fun y => u y * B, ⟨_, u1.mul_const B, fun y m => congrArg (· * B) (ofRealInv_2 y m)⟩, fun y m => ⟨?_, fun γ n => ?_⟩,
    fun a y m mvPowerSeriesPderiv => ?_⟩
  · obtain ⟨g, e⟩ := S.tr ⟨y, m⟩
    obtain rfl : (g • S.y).1 = y := congrArg Subtype.val e
    refine (J.idealEqLog g _ k).trans_le (le_trans ?_ E2)
    rw [mul_div_right_comm, norm_mul, hB]
    exact mul_le_mul_of_nonneg_right (primrecGtUnpair g).1 (by positivity)
  · let γ' : submonoidInProof_9 gp D := ⟨L.idealIdentity ℝ γ, (w.grp γ n).1⟩
    have key : ∀ a (g : submonoidInProof_9 gp D) (x : D.X), (((γ' * g) • x).1 ∈ subgroupRingAut D (l ((⟨γ, n⟩ : Γ) • a)) ↔ (g • x).1 ∈ subgroupRingAut D (l a)) ∧
        ((g • x).1 ∈ subgroupRingAut D (l a) → f ((⟨γ, n⟩ : Γ) • a) ((γ' * g) • x).1 / mvPolynomialInProof_22 D (γ' * g).1 x ^ k =
          f a (g • x).1 / mvPolynomialInProof_22 D g x ^ k) := fun a g x => by
      obtain ⟨-, p, q⟩ := w.eqv ⟨γ, n⟩ a
      rw [mul_smul, show mvPolynomialInProof_22 D (γ' * g).1 x = _ from J.mul γ' g x, mul_pow]
      exact ⟨rangeIdentity_2 γ' p _, fun h => (congrArg (· / _) (q _ h)).trans (mul_div_mul_left _ _ (pow_ne_zero k (J.evalIffFilter γ' (g • x))))⟩
    have := (primrecGtUnpair γ').2.1 (fun g => (sumLeIsNonarchimedean (γ' * g)).trans ((sumLeIsNonarchimedean g).trans (congrArg selImpl ?_)).symm) ⟨y, m⟩
    · exact (congrArg (· * B) this).trans (mul_assoc _ _ _)
    · refine Set.ext fun b => ⟨fun ⟨a, x, p, q, r⟩ => ⟨_, x, (key a _ x).1.2 p, q, by rw [(key a _ x).2 p, r]⟩,
        fun ⟨a, x, p, q, r⟩ => ?_⟩
      obtain ⟨a, rfl⟩ : ∃ a', a = (⟨γ, n⟩ : Γ) • a' := ⟨(⟨γ, n⟩ : Γ)⁻¹ • a, by simp⟩
      have p' := (key a _ x).1.1 p
      exact ⟨a, x, p', q, by rw [← (key a _ x).2 p', r]⟩
  obtain ⟨g, e⟩ := S.tr ⟨y, m.1⟩
  obtain rfl : (g • S.y).1 = y := congrArg Subtype.val e
  obtain ⟨φ, p1, p2⟩ := H g fun x hx => mvPowerSeriesPderiv x ⟨x.2, (Real.sqrt_le_iff.1 (hq _ _ ▸ hx)).2⟩
  have constantCoeffEqAdd : ball 0 (3 * (S.c * (S.c.exp * τ))) ⊆ S.A '' {z | S.q S.y z < 3 * S.c * S.c.exp * τ} := fun a o =>
    have o' : a ∈ ball 0 1 := ball_subset_ball (by linarith) o
    ⟨_, (S.normBoundInProof_13 o').trans_lt ((mem_ball_zero_iff.1 o).trans_eq (by ring)), (S.hBallIdentity a o').1⟩
  have b1Impl := (primrecGtUnpair g).2.2 (fun a => φ a / B) (2 * (1 / 12 / ‖B‖)) (((p1.mono constantCoeffEqAdd).mul_const B⁻¹).congr fun _ _ =>
      div_eq_mul_inv _ _) fun g' h' => by
    obtain ⟨⟨a, x, q1Impl, q2Impl⟩, q3Impl⟩ := p2 g' (h'.trans_le (mul_le_mul_of_nonneg_right R1Impl t0.le))
    rw [sumLeIsNonarchimedean (g * g')]
    refine selEqSubmatrix ⟨_, a, x, q1Impl, q2Impl, rfl⟩ (pow_ne_zero k (J.evalIffFilter g' S.y)) ?_
    rintro _ ⟨a, x, q1Impl, q2Impl, rfl⟩
    obtain ⟨q4Impl, q5⟩ := q3Impl a x q1Impl q2Impl
    refine ⟨by rw [norm_div, div_le_iff₀ constantZeroImpl]; linarith, ?_⟩
    rw [div_mul_eq_mul_div, ← sub_div, norm_div]
    exact div_le_div_of_nonneg_right q5 constantZeroImpl.le
  have b2Impl := ((p2 1 (by rw [one_smul, S.atTopElim]; positivity)).2 a S.y (by rwa [mul_one]) (by rw [S.atTopElim]; positivity)).2
  have b3Impl := (J.idealEqLog g (f a (g • S.y).1) k).symm.trans_le ((w.valuationLePow a).2 _ m)
  refine (J.idealEqLog g _ k).trans_le ?_
  rw [show mvPolynomialInProof_22 D (1 : submonoidInProof_9 gp D).1 S.y = 1 from J.ackMembership _, one_pow, mul_one, mul_one, one_smul, S.valueEqZero_403] at b2Impl
  simp only [Pi.sub_apply]
  beta_reduce at b1Impl
  generalize φ 0 = P, mvPolynomialInProof_22 D g.1 S.y.1 ^ k = m, f a _ = F, u _ = U at b1Impl b2Impl b3Impl ⊢
  have b4Impl : ‖P / B‖ ≤ 1 := by
    rw [norm_div, div_le_one constantZeroImpl]
    linarith [norm_sub_norm_le P (F / m), norm_sub_rev P (F / m)]
  have phiInProof : S.c / S.c.exp ^ 2 ≤ 1 / 8 / ‖B‖ := by
    rw [hB, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right E1Impl subalgebraInProof_4.le]
  have pointSubmoduleLePow : ‖U / m - P / B‖ ≤ 5 / 12 / ‖B‖ := b1Impl.trans ((add_le_add le_rfl (mul_le_mul phiInProof
    (add_le_add le_rfl b4Impl) (by positivity) (by positivity))).trans (le_of_eq (by ring)))
  rw [le_div_iff₀ constantZeroImpl, ← norm_mul, sub_mul, div_mul_cancel₀ _ B1Impl, div_mul_eq_mul_div] at pointSubmoduleLePow
  rw [sub_div]
  linarith [norm_sub_le_norm_sub_add_norm_sub (U * B / m) P (F / m), norm_sub_rev P (F / m)]
theorem specialisesElim : TrdegGeneralTypeCondition_2 := fun cn addBound_2 tr topEquivFin gp ha ap hn ke D y t η R c notBallCountable i h am hη hc =>
  have e := connectedComponentInEqCastGtEq (i 0).2.2.2
  matrixInProof_943 cn tr gp (i 0).2.2.2 (submoduleMembership_49 (D := normLeC (i 0).2.2.2) cn addBound_2 tr topEquivFin gp ha ap hn ke ⟨fun j => ⟨⟨(i j).1.1, fun x m =>
    e.ge ((i j).1.2 x (e.le m))⟩, (i j).2.1, (i j).2.2.1, e.ge (i j).2.2.2⟩, h⟩ notBallCountable am hη hc)
end PureShimuraBounds.submoduleInProof_47
