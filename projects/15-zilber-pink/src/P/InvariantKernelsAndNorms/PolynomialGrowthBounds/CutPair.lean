import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CommuteGtMul
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CutOutInWeightMatrixCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.MulLeftRightNsmulMemTheory
open Matrix Finset PureShimura.L
open W (aevalIff_2 matrixInProof_6 TrdegOverCondition_2 IsStarProjectionCondition subgroupInProof_4 Pair DenMatrixCondition PrimeMatrixCondition matrixInProof_7)
open InvariantKernel (isAlgebraicIff submonoidInProof_4 CardSubMembershipCondition MatrixRankEvalDistinctSpanData matrixInProof_8 matrixZModIdentity CommuteIsHomogeneousCondition submonoidInProof_5)
open InvariantKernel.A FixedLocusForms FixedLocusForms.Bc
open FixedLocusForms.TraceFormEmbeddings hiding M

theorem algebraMapMemEval {D H : Dt} {m : ℕ} {ρ : Fin D.n → FlipCondition m ℚ} {ψ a : FlipCondition m ℚ} {z : FlipCondition m ℝ} {t : Fin 2 → FlipCondition D.n ℚ} {e : Fin 2 → FlipCondition m ℚ}
    {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {c : MatrixMvPolynomialCondition D.n ℝ} (p : Pair D m ρ ψ a z t e) (u : MatrixMulApplyCondition H D φ c) (inj : Function.Injective (continuousLinearMapProj_2 ρ))
    {q N : ℕ} (inlInr_2 : 0 < N) (mvPolynomialInProof_5 : 2 * m < q) (dq : ∀ k, q • up ℝ (ρ k) ∈ Λ m) (derivationMvPolynomial : (isKillingDistinct D.L ℤ).det ∣ q) (morSubalgebraEndGt : ∀ x ∈ Λ m, q • ringHomEqSupport ψ x ∈ Λ m)
    {L : FlipCondition D.n ℝ} (hL : MvPolynomialIsHomogeneousCondition D.L L) (instNoIndexOfNat : L * L = 1) {E F g w G v : FlipCondition m ℝ} (cr : ∀ v, L *ᵥ v = v ↔ Commute E (continuousLinearMapProj_2 ρ v)) (aE : Commute E (matrixInProof_6 a))
    (e1 : E * E = E) (e2 : ringHomEqSupport ψ E = E) (e3Impl : q • E ∈ Λ m) (primePadicAlgCl_2 : E * F = F) (fa : ∀ v, continuousLinearMapProj_2 ρ (matrixInProof_4 φ *ᵥ v) * F = 0 → v = 0) {x x' : MatrixMvPolynomialCondition H.n ℝ}
    (hx : x ∈ H.X ∧ matrixInProof_4 φ *ᵥ x + c ∈ W.subgroupRingAut D L) (hx' : x' ∈ H.X ∧ matrixInProof_4 φ *ᵥ x' + c ∈ W.subgroupRingAut D L) (psImpl : matrixInProof_9 ψ (Jy ρ z (matrixInProof_4 φ *ᵥ x + c)))
    (SubmoduleExpSymCondition_2 : Commute (Jy ρ z (matrixInProof_4 φ *ᵥ x + c)) F) (eg : g = 1 + (q ^ 13 * N) • w) (hw : w ∈ Λ m) (g1 : ringHomEqSupport ψ g * g = 1) (g2 : g * (1 - E) = 1 - E)
    (continuousLinearMapInProof : g * (Jy ρ z (matrixInProof_4 φ *ᵥ x + c) * E) = Jy ρ z (matrixInProof_4 φ *ᵥ x' + c) * E * g) (equivFinInProof : Commute F g) (hDLeG : G = 1 + (q ^ 4 * N) • v)
    (hvImpl : v ∈ Λ m) (submonoidInProof : ringHomEqSupport ψ G * G = 1) (aG : Commute (matrixInProof_6 a) G) (G2 : G * F = g * F) (submoduleInProof_65 : Commute F G) (etaleCoordinates_4 : Commute E G)
    (Gc : Commute G (continuousLinearMapProj_2 ρ c)) (MvPolynomialIdealCondition : ∀ x, G * continuousLinearMapProj_2 ρ x * ringHomEqSupport ψ G ∈ LinearMap.range (continuousLinearMapProj_2 ρ))
    (subgroupInProof_6 : ∀ x, G * continuousLinearMapProj_2 ρ (matrixInProof_4 φ *ᵥ x) * ringHomEqSupport ψ G ∈ LinearMap.range (continuousLinearMapProj_2 ρ ∘ₗ (matrixInProof_4 φ).mulVecLin)) :
    ∃ γ ∈ D.subMembership N, idealIdentity ℝ γ * L = L * idealIdentity ℝ γ ∧ arithmeticAction γ '' ((matrixInProof_4 φ *ᵥ · + c) '' H.X) = (matrixInProof_4 φ *ᵥ · + c) '' H.X ∧
      arithmeticAction γ (matrixInProof_4 φ *ᵥ x + c) = matrixInProof_4 φ *ᵥ x' + c ∧ ∀ y, L *ᵥ y = y → g * (Jy ρ z y * E) = Jy ρ z (arithmeticAction γ y) * E * g := by
  have sk := atTopMemSubMembership p
  have q0 : 0 < q := by omega
  obtain ⟨γ, cg, hm, hγ⟩ := expSymEqIdealIdentity p inj q0 dq derivationMvPolynomial morSubalgebraEndGt inlInr_2 hvImpl hDLeG submonoidInProof MvPolynomialIdealCondition
  have i := mul_eq_one_comm.1 submonoidInProof
  have valuationEqMatrix := mulIdentity_211 p (g := idealIdentity ℝ γ) ⟨sk.aevalIdentity.2 submonoidInProof, aG.symm, fun x => by rw [castInProof_3, castInProof_3, ← hγ, mul_assoc, submonoidInProof, mul_one]⟩
  have gc : idealIdentity ℝ γ *ᵥ c = c := inj (by rw [← hγ, Gc.eq, mul_assoc, i, mul_one])
  have k : ∀ v, ∃ w, matrixInProof_4 φ *ᵥ w = idealIdentity ℝ γ *ᵥ matrixInProof_4 φ *ᵥ v := fun v => (subgroupInProof_6 v).imp fun _ r => inj (r.trans (hγ _))
  have hCommuteIdentity_2 : ∀ {y}, L *ᵥ y = y → Commute E (Jy ρ z y) := fun r => commuteInProof_7 p aE ((cr _).1 r)
  have s := inlInProof_2 sk g1 g2 e2
  have ex : idealIdentity ℝ γ *ᵥ (matrixInProof_4 φ *ᵥ x + c) = matrixInProof_4 φ *ᵥ x' + c := by
    obtain ⟨y, r⟩ := k x
    have j := valuationEqMatrix (matrixInProof_4 φ *ᵥ x + c)
    rw [mulVec_add, gc, ← r] at j ⊢
    have : (Jy ρ z (matrixInProof_4 φ *ᵥ y + c) - Jy ρ z (matrixInProof_4 φ *ᵥ x' + c)) * F * G = 0 := by
      generalize Jy ρ z (matrixInProof_4 φ *ᵥ y + c) = J₁, Jy ρ z (matrixInProof_4 φ *ᵥ x' + c) = J', Jy ρ z (matrixInProof_4 φ *ᵥ x + c) = J at *
      linear_combination (norm := noncomm_ring) (J₁ - J') * submoduleInProof_65.eq - j * F + G * SubmoduleExpSymCondition_2.eq + G2 * J - g * SubmoduleExpSymCondition_2.eq - g * J * primePadicAlgCl_2 + continuousLinearMapInProof * F -
        J' * E * equivFinInProof.eq + J' * primePadicAlgCl_2 * g + J' * equivFinInProof.eq - J' * G2
    rw [(IsUnit.of_mul_eq_one _ i).mul_left_eq_zero, Jy, Jy, add_sub_add_right_eq_sub, ← smul_sub, smul_mul_assoc, castInProof_3, castInProof_3, ← map_sub,
      add_sub_add_right_eq_sub, ← mulVec_sub, smul_eq_zero_iff_right two_ne_zero] at this
    rw [sub_eq_zero.1 (fa _ this)]
  have cardInProof_2 : G * E = g * E := by
    have j := valuationEqMatrix (matrixInProof_4 φ *ᵥ x + c)
    have b := hCommuteIdentity_2 hx.2.2
    rw [ex] at j
    have l := trdegBound_4 sk psImpl e1 e2 (.one_right _) b.symm (.one_left _)
    have := xEqY_8 sk psImpl b.symm (k' := ringHomEqSupport ψ G * g * E) ((IsUnit.of_mul_eq_one _ i).mul_left_cancel (by
      generalize Jy ρ z (matrixInProof_4 φ *ᵥ x' + c) = J', Jy ρ z (matrixInProof_4 φ *ᵥ x + c) = J at *
      linear_combination (norm := noncomm_ring) j * ringHomEqSupport ψ G * g * E + J' * i * g * E + J' * s - continuousLinearMapInProof - g * b.eq - i * g * E * J))
      (N := q * N) (by simp only [sk.mul, sk.ddImpl, mul_assoc]; rw [← mul_assoc G, i, one_mul, ← mul_assoc _ g, g1, one_mul])
      (?_ : _ = _ • -(q • E * (q • ringHomEqSupport ψ v * g + q ^ 10 • w) * q • E)) (neg_mem (mul_mem (mul_mem e3Impl (add_mem (mul_mem (morSubalgebraEndGt _ hvImpl)
        (eg ▸ add_mem (one_mem _) (nsmul_mem hw _))) (nsmul_mem hw _))) e3Impl)) (by
        simp only [one_mul, sk.ackMembership, trace_one, Fintype.card_fin] at l
        exact (mul_le_mul_of_nonneg_left l two_pos.le).trans_lt (by exact_mod_cast mvPolynomialInProof_5.trans_le (Nat.le_mul_of_pos_right _ inlInr_2)))
    · simpa only [← mul_assoc, i, one_mul] using congrArg (G * ·) this
    rw [hDLeG, map_add, sk.ackMembership, add_mul, add_mul, one_mul, congrArg (· * E) eg, e2]
    simp only [map_nsmul, mul_add, add_mul, one_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
    module
  refine ⟨γ, InvariantKernel.U.ratLog hm hx.2.1 (ex ▸ hx'.2.1) cg, homogeneousComponentIdentity_3 hm (idealIdentityIdentity γ).1 hL instNoIndexOfNat fun v => ?_, u.finrankBound hm (mulVec_injective_iff_isUnit.2
    (.of_mul_eq_one _ (idealIdentityIdentity γ).1)) k gc hx.1 hx'.1 ex, ex, fun y r => ?_⟩
  · rw [cr, cr, ← hγ, ← commuteIff submonoidInProof (x := E) (y := continuousLinearMapProj_2 ρ v), ← etaleCoordinates_4.eq, mul_assoc E, i, mul_one]
  rw [← (hCommuteIdentity_2 r).eq, ← mul_assoc, ← cardInProof_2, mul_assoc, (hCommuteIdentity_2 r).eq, ← mul_assoc, valuationEqMatrix, mul_assoc, cardInProof_2, s, mul_assoc]
  rfl

theorem elimPos_8 {k n X m m' C uniformPointsSucc r1 r2 addBound hboundaryEq hideal baseInProof_2 baseInProof_4 : ℕ} {zMod_4 : Fin k → ℕ} (hn : k ≤ n) (aevalEqZero : m ≤ m') (C0 : 0 < C) (hValuePos_49 : 0 < uniformPointsSucc)
    (b1Impl : 0 < r1 ∧ r1 ≤ X) (b2Impl : 0 < r2 ∧ r2 ≤ X) (b3Impl : 0 < addBound ∧ addBound ≤ X) (b4Impl : ∀ k, 0 < zMod_4 k ∧ zMod_4 k ≤ X) (pointSubmoduleLePow : 0 < hboundaryEq ∧ hboundaryEq ≤ X)
    (phiInProof : 0 < hideal ∧ hideal ≤ X) (phiInProof_2 : 0 < baseInProof_2 ∧ baseInProof_2 ≤ 1 * (X * X)) (aclInProof : 0 < baseInProof_4 ∧ baseInProof_4 ≤ X) : ∃ q, 0 < q ∧
    q ≤ (X + 2) ^ ((C + uniformPointsSucc + 2 * m' + 2 + 2) * (n + 9)) ∧ ∀ i, Sum.elim zMod_4 ![r1, r2, addBound, uniformPointsSucc * hboundaryEq, hideal, baseInProof_2, baseInProof_4, 2 * X + 2 * m + 1, C] i ∣ q := by
  generalize hK : C + uniformPointsSucc + 2 * m' + 2 = K
  have l : 2 * X + 2 ≤ (X + 2) ^ 2 ∧ X * X ≤ (X + 2) ^ 2 := ⟨by nlinarith, by nlinarith⟩
  generalize hT : (X + 2) ^ 2 = T at l
  have l' : T ≤ K * T := Nat.le_mul_of_pos_left _ (by omega)
  have mvPolynomialBound_3 : ∀ {r}, 0 < r ∧ r ≤ X → 0 < r ∧ r ≤ K * T := fun k => ⟨k.1, by omega⟩
  refine (coeffMemW (T := K * T) _ (Sum.forall.2 ⟨fun k => mvPolynomialBound_3 (b4Impl k), ?_⟩)).imp fun q h => ⟨h.1, h.2.1.trans ?_, h.2.2⟩
  · simp only [Sum.elim_inr, Fin.forall_fin_succ, cons_val_zero, cons_val_succ, IsEmpty.forall_iff, and_true]
    exact ⟨mvPolynomialBound_3 b1Impl, mvPolynomialBound_3 b2Impl, mvPolynomialBound_3 b3Impl, ⟨mul_pos hValuePos_49 pointSubmoduleLePow.1, Nat.mul_le_mul (by omega) (by omega)⟩, mvPolynomialBound_3 phiInProof, ⟨phiInProof_2.1, by omega⟩, mvPolynomialBound_3 aclInProof,
      ⟨by omega, (by omega : _ ≤ K + T).trans (Nat.add_le_mul (by omega) (by omega))⟩, C0, (by omega : C ≤ K).trans
        (Nat.le_mul_of_pos_right _ (by omega))⟩
  rw [pow_mul]
  exact pow_le_pow (by rw [pow_add, hT]; exact Nat.mul_le_mul_right _ (bLePow_2 K X)) (Nat.one_le_pow _ _ (by omega)) (by simpa using hn)

set_option maxHeartbeats 1000000 in
theorem cutPair (pos : MatrixPosDefCondition_3) (ld : SubsemiringDepMatrixCondition_5) : CutOutInWeightMatrixCondition := by
  intro D₀ m₀ ρ₀ matrixInProof_953 a₀ z₀ y₀ t₀ e₀ i H₀ φ₀ c₀ y' s₀ j H₁ φ₁ c₁ e₁ d₀ σ₀ cut σ₁ eeImpl hc U n
  have p₀ := d₀.pair.1
  have U₀ := (evalIdentity σ₀).comp (evalIdentity σ₁)
  obtain ⟨y₁, -, hy₁⟩ := σ₁.evalDistinct.superset ⟨cut.existsMvPolynomialIdeal.2.2.2, (cut.inv j).2.2.2⟩
  obtain ⟨⟨Ψ, f⟩, hS, iso, fa⟩ := xEqZero d₀ (pos _ _ _ _ _ _ _ _ _ d₀) (evalIdentity σ₀) (σ₀.evalDistinct.subset ⟨y', cut.existsMvPolynomialIdeal.2.2.2, rfl⟩).1 hc U
  obtain ⟨c, c0, core⟩ := commuteIdentity_2 f hS
  obtain ⟨_, _, ld⟩ := ld H₀ (s₀ j) H₁ φ₁ c₁ cut.existsMvPolynomialIdeal.1 (cut.inv j).1 (cut.inv j).2.1 σ₁ n
  obtain ⟨uniformPointsSucc, hValuePos_49, hda⟩ := valuationEqAeval fun i : Fin m₀ × Fin m₀ => a₀ i.1 i.2
  have CardBoxCondition := f.le.2.1
  have eCImpl : e₀ i ∈ Subalgebra.centralizer ℚ (subgroupInProof_8 ρ₀ a₀ (φ₀ * φ₁)) := Set.forall_mem_insert.2 ⟨(p₀.inv i).2.2.2.2.2.1,
    Set.forall_mem_range.2 fun k => ((p₀.inv i).2.2.2.2.2.2 _).1 (by rw [mulVec_mulVec, ← Matrix.mul_assoc, mulIdentity_467 σ₀])⟩
  refine ⟨(c.factorial + uniformPointsSucc + 2 * (m₀ * n) + 2 + 2) * (n + 9) * 2 * c * 13, ?_⟩
  rintro D ι X t m ρ ψ a z e q₁ α l e' H φ ι' s l' hn toAffinePoint ex R ⟨infinitePlaceInProof, hκ, hm⟩ ⟨hInjectiveIdentity_3, valuationCondition_96, -⟩ hl ⟨A, submoduleSubfield_3, eA⟩ de σ polynomialDerivative_8 hφ hToBlocks ex' ⟨β, hAlgebraicIndependentEqOfComp, hβ⟩
  have p := R.pair.1
  have sk := atTopMemSubMembership p
  obtain ⟨H', φ', ι'', σ', -, hφ', hRankLeHeight, -⟩ := ld H ι' X (s j) X β l' σ.hom.1 (σ.hom.2.1.ge.trans ((rank_le_height φ).trans hn)) hToBlocks
    (fun _ => ex' j) hAlgebraicIndependentEqOfComp hβ
  have U' := (evalIdentity σ).comp (evalIdentity σ')
  obtain ⟨h, submoduleInProof_71, A', rStrictBound_2, hh, isAdicCompleteIdeal_2⟩ := finrankEqGenus p (evalIdentity σ) _ hAlgebraicIndependentEqOfComp.2.1
  have memOfValuationLeOne := liftIdentity_2 rStrictBound_2 submoduleSubfield_3
  have cardInProof_2 : A * up ℝ (e i) * ringHomEqSupport ψ A = up ℝ e' := (congrArg (· * _) eA.symm).trans (by rw [mul_assoc, (mulIdentity_504 p submoduleSubfield_3).2.1, mul_one]; rfl)
  have cr := cardInProof_2 ▸ existsMonicNatDegree p hInjectiveIdentity_3 hl submoduleSubfield_3
  have MulIdentityMvPolynomialCondition : A' * A * up ℝ (e i) * ringHomEqSupport ψ (A' * A) = up ℝ e' := by
    rw [sk.mul, mul_assoc A', mul_assoc A', ← mul_assoc _ (ringHomEqSupport ψ A), cardInProof_2, ← mul_assoc,
      ← (isAdicCompleteIdeal_2 _ fun v => (cr _).1 (by rw [mulVec_mulVec, ← mulIdentity_4, mulIdentity_467 σ])).eq, mul_assoc, (mulIdentity_504 p rStrictBound_2).2.1, mul_one]
  generalize A' * A = P at memOfValuationLeOne MulIdentityMvPolynomialCondition
  obtain ⟨colIdentityMemValuationSubring, BinaryPolynomialImpl, subIff⟩ := mulIdentity_504 p memOfValuationLeOne
  obtain ⟨κ, toSubringInProof, submatrixEqMul⟩ : ∃ κ : FlipCondition m₀ ℚ →ₗ[ℚ] FlipCondition m ℚ, (∀ x, Commute a (κ x)) ∧ ∀ {x} (r : x ∈ B a₀), κ x = infinitePlaceInProof ⟨x, hS.le r⟩ := by
    obtain ⟨pr, r⟩ := (Algebra.adjoin ℚ (insert a₀ (Set.range ρ₀))).val.toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 Subtype.val_injective)
    exact ⟨infinitePlaceInProof.toLinearMap ∘ₗ pr, fun x => (hκ _).1.symm, fun k => congrArg infinitePlaceInProof (LinearMap.congr_fun r ⟨_, hS.le k⟩)⟩
  have k1Impl : κ 1 = 1 := (submatrixEqMul (one_mem _)).trans (map_one infinitePlaceInProof)
  have km : ∀ {x y}, x ∈ B a₀ → y ∈ B a₀ → κ (x * y) = κ x * κ y := fun r s => by rw [submatrixEqMul r, submatrixEqMul s, submatrixEqMul (mul_mem r s), ← map_mul]; rfl
  have flipCondition : ∀ {x}, x ∈ B a₀ → κ (ringHomEqSupport matrixInProof_953 x) = ringHomEqSupport ψ (κ x) := fun r => by
    rw [submatrixEqMul r, submatrixEqMul (f.fx.sk.mvPolynomialNeAeval f.fx.as r)]
    exact (sk.iff.2 ((hκ _).2.2.2.2.1 _ (f.fx.sk.iff.1 rfl))).symm
  have hPowIdentityIdentity_3 : ∀ v, κ (powIdentity_18 ρ₀ v) = powIdentity_18 ρ (ι *ᵥ v) := LinearMap.congr_fun (f := κ ∘ₗ powIdentity_18 ρ₀) (g := powIdentity_18 ρ ∘ₗ ι.mulVecLin)
    ((Pi.basisFun ℚ _).ext fun k => by
      simpa only [Pi.basisFun_apply, LinearMap.comp_apply, mulVecLin_apply, mulVec_single_one] using!
        (submatrixEqMul (powIdentityMembership p₀ _)).trans ((hκ _).2.2.1 k (powIdentityIdentity k)))
  have botGt : a₀ ∈ B a₀ := Commute.refl a₀
  obtain ⟨θ, hθ⟩ : ∃ θ : FlipCondition m₀ ℚ → FlipCondition m ℝ, ∀ x, P * up ℝ (κ x) * ringHomEqSupport ψ P = θ x := ⟨_, fun _ => rfl⟩
  have hPowIdentityEqMatrix : ∀ v, θ (powIdentity_18 ρ₀ v) = continuousLinearMapProj_2 ρ (h *ᵥ matrixInProof_4 (α * ι) *ᵥ isAdicCompleteIdeal v) := fun v => by
    rw [← hθ, hPowIdentityIdentity_3, mvPolynomialInProof_176, subIff, mulIdentity_4, ← matrixIdentity_8, ← mulVec_mulVec, ← mulVec_mulVec]; rfl
  have hSubmoduleMembership_3 : ∀ {x y}, x ∈ B a₀ → y ∈ B a₀ → θ (x * y) = θ x * θ y := fun r s => by
    simp only [← hθ, km r s, map_mul, mul_assoc]; rw [← mul_assoc _ P, colIdentityMemValuationSubring, one_mul]
  have realInProof_69 : ∀ {x y}, x ∈ B a₀ → y ∈ B a₀ → Commute x y → Commute (θ x) (θ y) := fun r s k =>
    (hSubmoduleMembership_3 r s).symm.trans ((congrArg θ k).trans (hSubmoduleMembership_3 s r))
  have da' : ringHomEqSupport ψ (up ℝ a) = -up ℝ a := by rw [algebraMapDetEq, iffEqNegOfAddEqZeroLeftEq p, map_neg]
  have depInProof_5 : Commute (up ℝ a) P := memOfValuationLeOne.2.1.symm
  have hCommuteEqDep : ∀ x, Commute (up ℝ a) (θ x) := fun x => hθ x ▸ (depInProof_5.mul_right ((toSubringInProof x).map (up ℝ))).mul_right (sk.mvPolynomialNeAeval da' depInProof_5)
  have hDa_2 : ∀ {x}, x ∈ B a₀ → ringHomEqSupport matrixInProof_953 x = x → ringHomEqSupport ψ (θ x) = θ x := fun r s => by
    rw [← hθ, sk.mul, sk.mul, sk.ddImpl, algebraMapDetEq, ← flipCondition r, s, ← mul_assoc]
  have hFactorialIdentity_3 : θ (e₀ i) = up ℝ e' := by rw [← hθ, submatrixEqMul (CardBoxCondition eCImpl), (hκ _).2.2.2.1 i rfl, MulIdentityMvPolynomialCondition]
  have hValuePos_3 : ∀ v, h *ᵥ matrixInProof_4 (α * ι) *ᵥ matrixInProof_4 φ₀ *ᵥ v = matrixInProof_4 φ *ᵥ matrixInProof_4 (β * ι') *ᵥ v := fun v => by
    rw [valuationStrictBound (show _ = matrixInProof_4 φ * matrixInProof_4 ι' by rw [← mulIdentity_4, ← hφ, mulIdentity_4]), valuationStrictBound hh, mulIdentity_4, ← mulVec_mulVec]; rfl
  have hOneBound_26 : ∀ v, h *ᵥ matrixInProof_4 (α * ι) *ᵥ matrixInProof_4 (φ₀ * φ₁) *ᵥ v = matrixInProof_4 (φ * φ') *ᵥ matrixInProof_4 ι'' *ᵥ v := fun v => by
    rw [mulIdentity_4 φ₀, ← mulVec_mulVec, hValuePos_3, valuationStrictBound (show matrixInProof_4 (β * ι') * _ = matrixInProof_4 φ' * matrixInProof_4 ι'' by rw [← mulIdentity_4, ← hφ', mulIdentity_4]), mulIdentity_4, ← mulVec_mulVec]
  have mulBoundCarrier : ∀ {G G'} {W : Submodule ℝ (FlipCondition m ℝ)}, Commute (up ℝ a) G → (∀ y ∈ W, up ℝ a * up ℝ a * y ∈ W) →
      ∀ y ∈ W.comap (LinearMap.mulLeftRight ℝ (G, G')), up ℝ a * up ℝ a * y ∈ W.comap (LinearMap.mulLeftRight ℝ (G, G')) :=
    fun r k y s => by simpa only [Submodule.mem_comap, LinearMap.mulLeftRight_apply, ← mul_assoc, (r.mul_left r).eq] using k _ s
  have integralBoundMembership_4 : ∀ {x}, Commute (up ℝ a) x → ∀ y ∈ (submoduleInProof_70 x).toSubmodule, up ℝ a * up ℝ a * y ∈ (submoduleInProof_70 x).toSubmodule :=
    fun r y s => (r.symm.mul_right r.symm).mul_right s
  have aevalEqZero_8 : ∀ W : Submodule ℝ (FlipCondition m ℝ), (∀ y ∈ W, up ℝ a * up ℝ a * y ∈ W) → (∀ x, θ (powIdentity_18 ρ₀ x) ∈ W) → ∀ v, continuousLinearMapProj_2 ρ v ∈ W := fun W k r v => by
    have := matrixMemW p (matrixInj R.cut.1) toAffinePoint (mulBoundCarrier (G' := ringHomEqSupport ψ P) depInProof_5 k) (fun x => by
      simpa only [matrixEqOne, one_mulVec, ← hθ, hPowIdentityIdentity_3, mvPolynomialInProof_176, matrixIdentity_8] using! r x) ((h * matrixInProof_6 α)⁻¹ *ᵥ v)
    rwa [Submodule.mem_comap, LinearMap.mulLeftRight_apply, subIff, matrixEqOne, one_mulVec, mulVec_mulVec,
      mul_nonsing_inv _ (connectedComponentInSubsetIsClosed (mulMemSubgroup submoduleInProof_71 valuationCondition_96)).1.1, one_mulVec] at this
  have evalEqZero_30 : ∀ W : Submodule ℝ (FlipCondition m ℝ), (∀ y ∈ W, up ℝ a * up ℝ a * y ∈ W) → (∀ x, θ (powIdentity_18 ρ₀ ((φ₀ * φ₁) *ᵥ x)) ∈ W) →
      ∀ v, continuousLinearMapProj_2 ρ (matrixInProof_4 (φ * φ') *ᵥ v) ∈ W := fun W k r => matrixMemW p U' hRankLeHeight k fun x => by simpa only [hPowIdentityEqMatrix, ← matrixIdentity_8, hOneBound_26] using r x
  obtain ⟨r1, b1Impl, z1Impl⟩ := totalDegreeEqElim R.den.2.1
  obtain ⟨r2, b2Impl, z2Impl⟩ := totalDegreeEqElim R.den.2.2.1
  obtain ⟨addBound, b3Impl, powMemAddSubmonoid⟩ := totalDegreeEqElim de
  choose zMod_4 b4Impl finCasesExacts using fun k => totalDegreeEqElim (R.den.1 k)
  obtain ⟨hboundaryEq, pointSubmoduleLePow, connInProof⟩ := totalDegreeEqElim ((hκ ⟨_, hS.le (nsmul_mem botGt uniformPointsSucc)⟩).2.1 ⟨1, one_pos, le_rfl, fun i j => (hda (i, j)).elim fun w r =>
    (congrArg Rat.den r).dvd⟩)
  obtain ⟨hideal, phiInProof, connInProof_2⟩ := totalDegreeEqElim toAffinePoint.1
  obtain ⟨baseInProof_2, phiInProof_2, hDistB⟩ := totalDegreeEqElim (denIdentity polynomialDerivative_8 (denIdentity hAlgebraicIndependentEqOfComp.2.2 hToBlocks.1))
  have aevalEqZero : m ≤ m₀ * n := (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun z => d₀.cut.existsMvPolynomialIdeal.1.1 (funext fun i =>
    (Fin.cast z i).elim0))).trans (hm.trans_le (Nat.mul_le_mul_left _ hn))
  have aclInProof : 0 < (isKillingDistinct D.L ℤ).det.natAbs ∧ (isKillingDistinct D.L ℤ).det.natAbs ≤ X := ⟨Int.natAbs_pos.2 fun z => detNeZero (R := ℚ) D.mem (by
    rw [matrixInProof_58, ← Int.cast_det, z, Int.cast_zero]), by have := R.cut.2.2.1; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this⟩
  obtain ⟨q, q0, q1Impl, natDegreeBound⟩ := elimPos_8 hn aevalEqZero c.factorial_pos hValuePos_49 b1Impl b2Impl b3Impl b4Impl pointSubmoduleLePow phiInProof phiInProof_2 aclInProof
  have finsuppAntidiagIffDegree : ∀ {x : FlipCondition m ℝ} {r k}, k ≠ 0 → r • x ∈ Λ m → r ^ k • x ∈ Λ m := fun {x r k} mvPolynomialInProof w => by
    simpa only [smul_smul, ← pow_succ, Nat.sub_one_add_one mvPolynomialInProof] using nsmul_mem w (r ^ (k - 1))
  have dq := fun k => isHomogeneousDvdCastRingHom (finCasesExacts k q (natDegreeBound (.inl k)))
  have morSubalgebraEndGt : ∀ x ∈ Λ m, q ^ 2 • ringHomEqSupport ψ x ∈ Λ m := fun x w => by
    simpa only [adjoinEqPow, smul_mul_assoc, mul_smul_comm, smul_smul, sq] using
      mul_mem (mul_mem (isHomogeneousDvdCastRingHom (z2Impl q (natDegreeBound (.inr 1)))) (lam w).2.2.1) (isHomogeneousDvdCastRingHom (z1Impl q (natDegreeBound (.inr 0))))
  have dA : q ^ 2 • up ℝ (κ a₀) ∈ Λ m := finsuppAntidiagIffDegree two_ne_zero (by
    obtain ⟨w, r⟩ : uniformPointsSucc * hboundaryEq ∣ q := natDegreeBound (.inr 3)
    have := isHomogeneousDvdCastRingHom (connInProof _ (dvd_mul_right hboundaryEq w))
    rwa [← submatrixEqMul (nsmul_mem botGt uniformPointsSucc), map_nsmul, map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← r] at this)
  have lq : 2 * X + 2 * m + 1 ≤ q := Nat.le_of_dvd q0 (natDegreeBound (.inr 7))
  have l2Impl := Nat.le_self_pow two_ne_zero q
  obtain ⟨hCorePair, core⟩ := core m ψ a κ P (q ^ 2) θ ⟨⟨sk, iffEqNegOfAddEqZeroLeftEq p, R.pair.2.1⟩, k1Impl, km, flipCondition, toSubringInProof, fun x r w => aMemAdjoin R.hcAnd r.symm
    (aevalEqZero_8 _ (integralBoundMembership_4 r) fun v => hθ _ ▸ (w _ (powIdentityMembership p₀ v)).symm), fun x r => detIdentity_2 p.cm.2.2.2.1 (R.hcAnd x (Commute.of_map injectiveInProof_40 (mulIdentity_34 rfl r).symm)
      fun k => Commute.of_map injectiveInProof_40 (mulIdentity_34 (Commute.map (p.lie k k).2.2.symm (up ℝ)) r).symm), ⟨colIdentityMemValuationSubring, depInProof_5⟩, pow_pos q0 2, by omega, morSubalgebraEndGt,
    Set.forall_mem_insert.2 ⟨dA, Set.forall_mem_range.2 fun k => by rw [← powIdentityIdentity (ρ := ρ₀), hPowIdentityIdentity_3]; exact cardIdentity_2 dq (connInProof_2 q (natDegreeBound (.inr 4))) k⟩,
    Set.forall_mem_insert.2 ⟨by
      rwa [(Algebra.commute_of_mem_adjoin_singleton_of_commute (R := ℚ) (c := up ℝ (κ a₀)) (by
        simpa [← AlgHom.map_adjoin_singleton] using ⟨_, submatrixEqMul botGt ▸ ((hκ _).2.2.2.2.2 rfl).1, rfl⟩) depInProof_5.symm).eq, mul_assoc, BinaryPolynomialImpl, mul_one],
      Set.forall_mem_range.2 fun k => by
        rw [hθ, hPowIdentityEqMatrix, ← matrixIdentity_8, hValuePos_3, matrixIdentity_8, matrixIdentity_8, mulVec_mulVec, ← mvPolynomialInProof_176]; exact cardIdentity_2 dq (hDistB q (natDegreeBound (.inr 5))) k⟩⟩
    ((natDegreeBound (.inr 8)).pow two_ne_zero) hθ
  have expLeNorm := Nat.le_self_pow c0.ne' (q ^ 2)
  refine ⟨((q ^ 2) ^ c) ^ 13, by positivity, ?_, ?_⟩
  · rw [pow_mul, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left q1Impl 2) c) 13
  replace morSubalgebraEndGt := fun x w => finsuppAntidiagIffDegree c0.ne' (morSubalgebraEndGt x w)
  replace dq := fun k => finsuppAntidiagIffDegree c0.ne' (finsuppAntidiagIffDegree two_ne_zero (dq k))
  have contDiffAtInProof := finsuppAntidiagIffDegree c0.ne' (finsuppAntidiagIffDegree two_ne_zero (isHomogeneousDvdCastRingHom (powMemAddSubmonoid q (natDegreeBound (.inr 2)))))
  have derivationMvPolynomial : (isKillingDistinct D.L ℤ).det ∣ ((q ^ 2) ^ c : ℕ) := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (((natDegreeBound (.inr 6)).pow two_ne_zero).pow c0.ne'))
  generalize (q ^ 2) ^ c = Q at *
  obtain ⟨e1, e2, subalgebraMatrixGt⟩ := f.eeImpl
  obtain ⟨F, hF⟩ : ∃ F, up ℝ F = θ e₁ := (lam hCorePair).2.2.2.elim fun w r => ⟨(Q : ℚ)⁻¹ • w, by
    rw [map_smul, r, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (by omega))]⟩
  have actionInProof_14 : ∀ b ∈ Subalgebra.centralizer ℚ (subgroupInProof_8 ρ₀ a₀ (φ₀ * φ₁)), ∀ v, Commute (θ b) (continuousLinearMapProj_2 ρ (matrixInProof_4 (φ * φ') *ᵥ v)) := fun b r =>
    evalEqZero_30 _ (integralBoundMembership_4 (hCommuteEqDep b)) fun x => realInProof_69 (CardBoxCondition r) (powIdentityMembership p₀ _) (mvPolynomialGt r x)
  have nz : continuousLinearMapProj_2 ρ (matrixInProof_4 (φ * φ') *ᵥ isAdicCompleteIdeal (ι'' *ᵥ 1)) * up ℝ F ≠ 0 := fun r => σ₁.hom.1.1 (funext fun k => by
    haveI : Nontrivial (FlipCondition m ℚ) := ⟨⟨_, _, R.pair.2.1⟩⟩
    rw [← matrixIdentity_8, ← hOneBound_26, matrixIdentity_8, ← hPowIdentityEqMatrix, hF, ← hSubmoduleMembership_3 (powIdentityMembership p₀ _) (CardBoxCondition subalgebraMatrixGt), ← hθ, (IsUnit.of_mul_eq_one _ colIdentityMemValuationSubring).mul_left_eq_zero,
      (IsUnit.of_mul_eq_one _ BinaryPolynomialImpl).mul_right_eq_zero, map_eq_zero_iff _ injectiveInProof_40] at r
    exact (one_ne_zero (congrFun (fa _ (xEqZero_23 f.fx k1Impl km (mul_mem (powIdentityMembership p₀ _) (CardBoxCondition subalgebraMatrixGt)) r)) k)).elim)
  have ofRealIdentity_13 := hF ▸ gMemA p U' (hF ▸ actionInProof_14 _ subalgebraMatrixGt) nz
  have inj : Function.Injective (continuousLinearMapProj_2 ρ) := (injective_iff_map_eq_zero _).2 fun v r => gMemA p (matrixInj R.cut.1) (f := 1)
    (fun _ => by simp) (x := (φ * φ') *ᵥ ι'' *ᵥ 1) (by simpa only [matrixEqOne, one_mulVec, map_one, mul_one, matrixIdentity_8] using left_ne_zero_of_mul nz)
    v (by simp [matrixEqOne, r])
  have castAddEqZero : h *ᵥ matrixInProof_4 (α * ι) *ᵥ (matrixInProof_4 φ₀ *ᵥ c₁ + c₀) = matrixInProof_4 φ *ᵥ aevalIff_2 (β * ι') c₁ + aevalIff_2 (α * ι) c₀ := by
    rw [mulVec_add, mulVec_add, hValuePos_3]
    refine congrArg _ (inj ?_)
    rw [← (mulIdentity_504 p rStrictBound_2).2.2, ← show _ = A' * continuousLinearMapProj_2 ρ (matrixInProof_4 _ *ᵥ _) from isAdicCompleteIdeal_2 _ (commuteMatrix_5 p (evalIdentity σ)), mul_assoc, (mulIdentity_504 p rStrictBound_2).2.1, mul_one]; rfl
  have totalDegreeEqTrace : ∀ {S v y}, (∀ b ∈ S, Commute (up ℝ b) (continuousLinearMapProj_2 ρ₀ v)) → (∀ x, (∀ b ∈ S, Commute b (powIdentity_18 ρ₀ x)) → Commute y (θ (powIdentity_18 ρ₀ x))) →
      Commute y (continuousLinearMapProj_2 ρ (h *ᵥ matrixInProof_4 (α * ι) *ᵥ v)) := fun r k => vMemW_3 r (W := (submoduleInProof_70 _).toSubmodule.comap
    (continuousLinearMapProj_2 ρ ∘ₗ h.mulVecLin ∘ₗ (matrixInProof_4 (α * ι)).mulVecLin)) fun x w => (hPowIdentityEqMatrix x ▸ k x w :)
  have hA : (fun x => aevalIff_2 φ x + aevalIff_2 (α * ι) c₀) '' W.subgroupRingAut H (matrixInProof_6 l') = (matrixInProof_4 (φ * φ') *ᵥ · + (matrixInProof_4 φ *ᵥ aevalIff_2 (β * ι') c₁ + aevalIff_2 (α * ι) c₀)) '' H'.X := by
    rw [← σ'.evalDistinct, Set.image_image]
    exact Set.image_congr fun x _ => by rw [mulIdentity_4, ← mulVec_mulVec, ← add_assoc, ← mulVec_add]; rfl
  have fx := hA.superset.trans ((Set.image_mono (Set.sep_subset _ _)).trans σ.evalDistinct.subset)
  rw [hA]
  generalize matrixInProof_4 φ *ᵥ aevalIff_2 (β * ι') c₁ + aevalIff_2 (α * ι) c₀ = c' at *
  have MatrixSuccCondition : ∀ b ∈ Subalgebra.centralizer ℚ (subgroupInProof_8 ρ₀ a₀ (φ₀ * φ₁)), e₁ * b * e₁ = b → ∀ w, Commute (Jy ρ z (matrixInProof_4 (φ * φ') *ᵥ w + c')) (θ b) :=
    fun b r k w => (commuteInProof_7 p (hCommuteEqDep b).symm (by
      have := totalDegreeEqTrace (S := {b}) (by rintro _ rfl; exact iso _ r k) fun x w => realInProof_69 (CardBoxCondition r) (powIdentityMembership p₀ _) (w b rfl)
      rw [← hy₁, show matrixInProof_4 φ₀ *ᵥ _ + c₀ = matrixInProof_4 (φ₀ * φ₁) *ᵥ y₁ + (matrixInProof_4 φ₀ *ᵥ c₁ + c₀) by
        rw [mulIdentity_4, ← mulVec_mulVec, ← add_assoc, ← mulVec_add]; rfl, mulVec_add, mulVec_add, hOneBound_26, castAddEqZero] at this
      simpa only [← map_add, mulVec_sub, ← add_assoc, sub_add_cancel] using! (actionInProof_14 b r (w - matrixInProof_4 ι'' *ᵥ y₁)).add_right this)).symm
  rintro N g₀ _ inlInr_2 rfl _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ cg g1 g2 continuousLinearMapInProof
  choose w hw using cg
  have eg : up ℝ (SubgroupZModCondition.isAlgebraicIff g₀) = 1 + (Q ^ 13 * N) • (Int.castRingHom ℝ).mapMatrix (of w) := by
    rw [← map_nsmul, ← map_one (Int.castRingHom ℝ).mapMatrix, ← map_add, ← sub_eq_iff_eq_add'.1 (Matrix.ext fun i j =>
      (hw i j).trans (nsmul_eq_mul _ _).symm : g₀ - 1 = (Q ^ 13 * N) • of w)]
    exact Matrix.ext fun _ _ => Rat.cast_intCast _
  have hCastRingHomIdentity_8 : (Int.castRingHom ℝ).mapMatrix (of w) ∈ Λ m := ⟨_, rfl⟩
  replace g1 := sk.aevalIdentity.1 (show (up ℝ (SubgroupZModCondition.isAlgebraicIff g₀))ᵀ * _ * _ = _ by simpa only [map_mul, traceAlgebraMapEq] using congrArg (up ℝ) g1)
  replace g2 := congrArg (up ℝ) g2
  rw [map_mul, map_sub, map_one] at g2
  change up ℝ _ * (_ * up ℝ _) = _ * up ℝ _ * up ℝ _ at continuousLinearMapInProof
  change ∃ γ ∈ _, _ ∧ _ ∧ _ ∧ ∀ y, matrixInProof_4 l *ᵥ y = y → up ℝ _ * (_ * up ℝ _) = _ * up ℝ _ * up ℝ _
  generalize up ℝ (SubgroupZModCondition.isAlgebraicIff g₀) = g, (Int.castRingHom ℝ).mapMatrix (of w) = w, up ℝ e' = E at *
  subst hFactorialIdentity_3
  have psImpl := psImpl p (vIdentityLiftExp p R.cut.2.1 R.pair.2.2 (fx ⟨x, hx, rfl⟩).1)
  have d0 := f.fx.sk.iff.2 (p₀.inv i).2.2.2.2.1
  have E1Impl := (hSubmoduleMembership_3 (CardBoxCondition eCImpl) (CardBoxCondition eCImpl)).symm.trans (congrArg θ (p₀.inv i).2.2.2.1)
  have E2 := hDa_2 (CardBoxCondition eCImpl) d0
  have hcoordEach := (hSubmoduleMembership_3 (CardBoxCondition subalgebraMatrixGt) (CardBoxCondition subalgebraMatrixGt)).symm.trans (congrArg θ e1)
  have NumberFieldLamCondition := hDa_2 (CardBoxCondition subalgebraMatrixGt) e2
  have GenDirectSumSubmodulesMatrixSubCases := (hSubmoduleMembership_3 (CardBoxCondition subalgebraMatrixGt) (CardBoxCondition eCImpl)).symm.trans (congrArg θ eeImpl)
  have primePadicAlgCl_2 : θ (e₀ i) * θ e₁ = θ e₁ := by simpa only [sk.mul, E2, NumberFieldLamCondition] using congrArg (ringHomEqSupport ψ) GenDirectSumSubmodulesMatrixSubCases
  have hCommuteIdentity_2 : ∀ {y}, y ∈ H'.X → Commute (Jy ρ z (matrixInProof_4 (φ * φ') *ᵥ y + c')) (θ (e₀ i)) := fun r =>
    (commuteInProof_7 p (hCommuteEqDep _).symm ((cr _).1 (fx ⟨_, r, rfl⟩).2)).symm
  have lab_2 : ∀ y, Commute (Jy ρ z y) (up ℝ a) := fun y => (commuteInProof_7 p (Commute.refl _) (commuteElimCard p y).symm).symm
  have SubmoduleExpSymCondition_2 := MatrixSuccCondition _ subalgebraMatrixGt (by rw [e1, e1])
  have equivFinInProof := commuteGtMul sk g1 g2 E2 (hCommuteIdentity_2 hx) continuousLinearMapInProof GenDirectSumSubmodulesMatrixSubCases primePadicAlgCl_2 (SubmoduleExpSymCondition_2 x') psImpl (SubmoduleExpSymCondition_2 x) inlInr_2 morSubalgebraEndGt eg hCastRingHomIdentity_8 hCorePair (by
    have l := trdegBound_4 sk psImpl hcoordEach NumberFieldLamCondition (.one_right _) (SubmoduleExpSymCondition_2 x) (.one_left _)
    simp only [one_mul, sk.ackMembership, trace_one, Fintype.card_fin] at l
    exact (mul_le_mul_of_nonneg_left l two_pos.le).trans_lt (by exact_mod_cast (by omega : 2 * m < Q)))
  have ga := commuteGtMul sk g1 g2 E2 (hCommuteIdentity_2 hx) continuousLinearMapInProof (k := up ℝ a * θ (e₀ i)) (by rw [mul_assoc, E1Impl]) (by rw [← mul_assoc, ← (hCommuteEqDep _).eq, mul_assoc, E1Impl])
    ((lab_2 _).mul_right (hCommuteIdentity_2 hx')) psImpl ((lab_2 _).mul_right (hCommuteIdentity_2 hx)) inlInr_2 morSubalgebraEndGt eg hCastRingHomIdentity_8 (by
      obtain ⟨r, k, w⟩ := totalDegreeEqElim R.den.2.2.2.1
      simpa only [one_smul, mul_smul_comm] using mul_mem (isHomogeneousDvdCastRingHom (w 1 (le_antisymm k.2 k.1).dvd)) contDiffAtInProof) (by
      have l := trdegBound_4 sk psImpl E1Impl E2 (lab_2 _) (hCommuteIdentity_2 hx) (hCommuteEqDep _)
      rw [da', neg_mul, ← map_mul, trace_neg, traceEqAlgebraMap, ← map_neg] at l
      exact (mul_le_mul_of_nonneg_left (l.trans (Rat.cast_le.2 R.den.2.2.2.2.1)) two_pos.le).trans_lt
        (by exact_mod_cast (by omega : 2 * X < Q)))
  have subringInProof_25 : Commute (up ℝ a) w := xEqY_4 (mul_pos (pow_pos (by omega : 0 < Q) 13) inlInr_2) (by
    have : up ℝ a * g = g * up ℝ a := by
      linear_combination (norm := noncomm_ring) ga.eq + up ℝ a * g2 + up ℝ a * inlInProof_2 sk g1 g2 E2 - g2 * up ℝ a + (g - 1) * (hCommuteEqDep (e₀ i)).eq
    simpa only [eg, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, add_right_inj] using this)
  have hConeIdentity : ringHomEqSupport ψ g * θ e₁ = θ e₁ * ringHomEqSupport ψ g := by simpa only [sk.mul, NumberFieldLamCondition] using congrArg (ringHomEqSupport ψ) equivFinInProof.eq
  have mEqZero : ringHomEqSupport ψ (1 - θ e₁ + g * θ e₁) = 1 - θ e₁ + θ e₁ * ringHomEqSupport ψ g := by rw [map_add, map_sub, sk.ackMembership, sk.mul, NumberFieldLamCondition]
  obtain ⟨G, v, hvImpl, hDLeG, submonoidInProof, aG, G2, MvPolynomialIdealCondition, subgroupInProof_6⟩ := core (Q ^ 4 * N) _ (1 - θ e₁ + g * θ e₁) (w * Q • θ e₁) psImpl (lab_2 _).symm
    (mul_pos (pow_pos (by omega) 4) inlInr_2) (by
      simp only [eg, add_mul, one_mul, smul_mul_assoc, mul_smul_comm]; module) (mul_mem hCastRingHomIdentity_8 hCorePair) (subringInProof_25.mul_right ((hCommuteEqDep _).smul_right Q)) (by
      rw [mEqZero]
      linear_combination (norm := noncomm_ring) hcoordEach + hcoordEach - equivFinInProof.eq * θ e₁ - g * hcoordEach - θ e₁ * hConeIdentity - hcoordEach * ringHomEqSupport ψ g + θ e₁ * g1 * θ e₁)
    (by linear_combination (norm := noncomm_ring) hcoordEach - g * hcoordEach) fun b r k => ⟨MatrixSuccCondition b r k x, by
      have u1 : θ e₁ * θ b = θ b := (hSubmoduleMembership_3 (CardBoxCondition subalgebraMatrixGt) (CardBoxCondition r)).symm.trans (congrArg θ (by rw [← k, ← mul_assoc, ← mul_assoc, e1]))
      have primrecGtUnpair : θ b * θ e₁ = θ b := (hSubmoduleMembership_3 (CardBoxCondition r) (CardBoxCondition subalgebraMatrixGt)).symm.trans (congrArg θ (by rw [← k, mul_assoc, e1]))
      rw [mEqZero, ← hConeIdentity, ← equivFinInProof.eq, add_mul, sub_mul, one_mul, mul_assoc _ _ (θ b), u1, sub_self, zero_add, mul_assoc, mul_add, mul_sub,
        ← mul_assoc _ _ g, primrecGtUnpair, mul_one, sub_self, zero_add, ← mul_assoc]
      exact evalInProof sk g1 g2 E2 (hCommuteIdentity_2 hx) continuousLinearMapInProof (by rw [← primrecGtUnpair, mul_assoc, GenDirectSumSubmodulesMatrixSubCases]) (by rw [← u1, ← mul_assoc, primePadicAlgCl_2]) (MatrixSuccCondition b r k x')⟩
  have tendstoGtAtTop := mulMemLinearMap p (matrixInj R.cut.1)
  simp only [matrixEqOne, mulVecLin_one, LinearMap.comp_id] at tendstoGtAtTop
  obtain rfl : l = α * t i * α⁻¹ := by rw [← hl, mul_assoc, projectiveVarieties hInjectiveIdentity_3, mul_one]
  refine (algebraMapMemEval p U' inj inlInr_2 (by omega) dq derivationMvPolynomial morSubalgebraEndGt (matrixIdentity_14 (subsemiringDep_2 (subsemiringDep_2 hInjectiveIdentity_3 (p.inv i).1) (subsemiringDep_3 hInjectiveIdentity_3)).2.2) (by
    rw [← mulIdentity_4, ← mul_assoc, ← mul_assoc, hl, mul_assoc α, (p.inv i).2.1, mul_one, projectiveVarieties hInjectiveIdentity_3, matrixEqOne]) cr (hCommuteEqDep _).symm E1Impl E2 contDiffAtInProof primePadicAlgCl_2 ofRealIdentity_13
    ⟨hx, fx ⟨_, hx, rfl⟩⟩ ⟨hx', fx ⟨_, hx', rfl⟩⟩ psImpl (SubmoduleExpSymCondition_2 x) eg hCastRingHomIdentity_8 g1 g2 continuousLinearMapInProof equivFinInProof hDLeG hvImpl submonoidInProof aG (by
      linear_combination (norm := noncomm_ring) G2 + (g - 1) * hcoordEach) (MvPolynomialIdealCondition _ subalgebraMatrixGt) (MvPolynomialIdealCondition _ eCImpl) (castAddEqZero ▸ totalDegreeEqTrace (S := subgroupInProof_8 ρ₀ a₀ (φ₀ * φ₁))
      (Set.forall_mem_insert.2 ⟨(commuteElimCard p₀ _).symm, Set.forall_mem_range.2 fun k => by rw [mvPolynomialInProof_176, ← matrixIdentity_8]; exact (commuteMatrix_5 p₀ U₀ _).symm⟩)
      fun x r => (MvPolynomialIdealCondition _ r).symm) (aevalEqZero_8 _ (mulBoundCarrier aG tendstoGtAtTop) fun x => subgroupInProof_6 0 _ tendstoGtAtTop ?_ _ ⟨x, rfl⟩)
    (evalEqZero_30 _ (mulBoundCarrier aG (mulMemLinearMap p U')) fun x => subgroupInProof_6 1 _ (mulMemLinearMap p U') ?_ _ ⟨x, rfl⟩)).imp fun γ r => ⟨r.1, injectiveInProof_40 (K := ℝ) ?_, r.2.2⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, (hPowIdentityEqMatrix x).symm⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨matrixInProof_4 ι'' *ᵥ isAdicCompleteIdeal x, ((hPowIdentityEqMatrix _).trans (congrArg _ ((congrArg (h *ᵥ _ *ᵥ ·) (matrixIdentity_8 _ x).symm).trans (hOneBound_26 _)))).symm⟩
  rw [map_mul, map_mul _ _ (isAlgebraicIff γ), show up ℝ (isAlgebraicIff γ) = idealIdentity ℝ γ from Matrix.ext fun _ _ => Rat.cast_intCast _]
  exact r.2.1

end PureShimura.MulLeftRightNsmulMemTheory
