import Mathlib
import P.SpecialClosureComplexity.AuxiliaryModularForms.SubgroupEvalAlgHom
import P.PureShimuraVarieties.DerivativeEstimates.LamNeZero
import P.PureShimuraVarieties.HermitianSymmetricDomains.SurjectiveOfInjectiveSubMulVec
import P.PureShimuraVarieties.HermitianSymmetricDomains.OfRealAmToLinearMap
import P.InvariantKernelsAndNorms.RootOfUnityAverages.SumIteMulVecSum
import P.SiegelModularVarieties.UniformizingMaps.MemSubringIdentity

set_option autoImplicit false
noncomputable section
namespace PureShimura.AuxiliaryModularForms
open Matrix MvPolynomial Filter Topology

section bijInProof_3
variable {D : Dt}

theorem invFunOnEqAdd (ch : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) {w : Fin ch.N → ℂ} {s : ℂ} (h : ch.cd y + s • w ∈ ch.Ω) :
    Function.invFunOn (D.co D.y₀) D.X (D.co D.y₀ y + s • (ch.B *ᵥ w)) = ch.pt (ch.cd y + s • w) := by
  have e : D.co D.y₀ y + s • (ch.B *ᵥ w) = D.co D.y₀ (ch.pt (ch.cd y + s • w)) := by
    rw [MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.submatrixEqMatrix ch h, mulVec_add, mulVec_smul, (ch.bij.2 y hy).2.2]
  have hx := Function.invFunOn_pos (f := D.co D.y₀) (s := D.X) ⟨_, (ch.bij.1 _ h).1, e.symm⟩
  set x := Function.invFunOn (D.co D.y₀) D.X (D.co D.y₀ y + s • (ch.B *ᵥ w)) with hxdef
  have h1 : ch.B *ᵥ ch.cd x = ch.B *ᵥ (ch.cd y + s • w) := by
    rw [(ch.bij.2 x hx.1).2.2, hx.2, e, MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.submatrixEqMatrix ch h]
  have h2 := ch.op.2.2.2.1 h1
  rw [← (ch.bij.2 x hx.1).2.1, h2]

theorem derivIdentity_24 (ch : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) (w : Fin ch.N → ℂ) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) :
    W.pderivEqTotalDegree D (ch.B *ᵥ w) f y = deriv (fun s : ℂ => f (ch.pt (ch.cd y + s • w))) 0 := by
  unfold W.pderivEqTotalDegree
  apply Filter.EventuallyEq.deriv_eq
  have hc : ContinuousAt (fun s : ℂ => ch.cd y + s • w) 0 := by fun_prop
  have h0 : ch.Ω ∈ 𝓝 ((fun s : ℂ => ch.cd y + s • w) 0) := by
    simpa using ch.op.1.mem_nhds (ch.bij.2 y hy).1
  filter_upwards [hc.preimage_mem_nhds h0] with s hs
  rw [invFunOnEqAdd ch hy hs]

theorem derivEqFderiv_4 {N : ℕ} {F : (Fin N → ℂ) → ℂ} {u : Fin N → ℂ} (hF : DifferentiableAt ℂ F u) (w : Fin N → ℂ) :
    deriv (fun s : ℂ => F (u + s • w)) 0 = fderiv ℂ F u w := by
  have hl : HasDerivAt (fun s : ℂ => u + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add u
  have hF' : HasFDerivAt F (fderiv ℂ F u) ((fun s : ℂ => u + s • w) 0) := by simpa using hF.hasFDerivAt
  exact (hF'.comp_hasDerivAt (0 : ℂ) hl).deriv

theorem fderivIdentity_36 (ch : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) (w : Fin ch.N → ℂ) {f : MatrixMvPolynomialCondition D.n ℝ → ℂ}
    (hf : DifferentiableAt ℂ (fun v => f (ch.pt v)) (ch.cd y)) :
    W.pderivEqTotalDegree D (ch.B *ᵥ w) f y = fderiv ℂ (fun v => f (ch.pt v)) (ch.cd y) w := by
  rw [derivIdentity_24 ch hy]; exact derivEqFderiv_4 hf w

theorem existsBij (ch : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition) {β : Fin (W.existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ} (hβ : W.BsImpl D β) :
    ∃ ω : Fin (W.existsFderivContDiff D) → Fin ch.N → ℂ, ∀ a, ch.B *ᵥ ω a = β a :=
  ⟨fun a => (MonodromyFramework.ExistsGtDetOneAddMulCommTheory.isUnitGtElim ch hc ce (β a)).choose, fun a => (MonodromyFramework.ExistsGtDetOneAddMulCommTheory.isUnitGtElim ch hc ce (β a)).choose_spec.trans (hβ.2 a)⟩

theorem addIdentity_1211 (ch : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition) (differentiableAtGtFderiv : OptimalSubvarieties.UniformizingMaps.IsOpenDifferentiableOnCondition_2) {β : Fin (W.existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ}
    (hβ : W.BsImpl D β) (a : Fin (W.existsFderivContDiff D)) (f g : MatrixMvPolynomialCondition D.n ℝ → ℂ) (κ : ℂ) (hf : D.OpensDifferentiableAtToMulData f) (hg : D.OpensDifferentiableAtToMulData g) :
    D.OpensDifferentiableAtToMulData (W.pderivEqTotalDegree D (β a) f) ∧ ∀ y ∈ D.X, W.pderivEqTotalDegree D (β a) (f * g) y = f y * W.pderivEqTotalDegree D (β a) g y + g y * W.pderivEqTotalDegree D (β a) f y ∧
      ∀ u, Set.EqOn u (κ • f + g) D.X → W.pderivEqTotalDegree D (β a) u y = κ * W.pderivEqTotalDegree D (β a) f y + W.pderivEqTotalDegree D (β a) g y := by
  obtain ⟨ω, hω⟩ := existsBij ch hc ce hβ
  have afImpl := (MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.differentiableAtGtTop ch differentiableAtGtFderiv f).1 hf
  have elimMono := (MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.differentiableAtGtTop ch differentiableAtGtFderiv g).1 hg
  rw [← hω a]
  refine ⟨(MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.differentiableAtGtTop ch differentiableAtGtFderiv _).2 ?_, fun y hy => ⟨?_, fun u hu => ?_⟩⟩
  · have e : Set.EqOn (fun v => fderiv ℂ (fun v => f (ch.pt v)) v (ω a))
        (fun v => W.pderivEqTotalDegree D (ch.B *ᵥ ω a) f (ch.pt v)) ch.Ω := fun v hvImpl => by
      have hv' := ch.bij.1 v hvImpl
      dsimp only
      rw [fderivIdentity_36 ch hv'.1 (ω a) (by rw [hv'.2]; exact (afImpl v hvImpl).differentiableAt), hv'.2]
    exact (analyticOnNhd_congr ch.op.1 e).1
      (fun v m => ((ContinuousLinearMap.apply ℂ ℂ (ω a)).analyticAt _).comp (afImpl.fderiv v m))
  · have hfy := afImpl _ (ch.bij.2 y hy).1
    have hgy := elimMono _ (ch.bij.2 y hy).1
    rw [fderivIdentity_36 ch hy _ (f := f * g) (hfy.mul hgy).differentiableAt, fderivIdentity_36 ch hy _ hgy.differentiableAt,
      fderivIdentity_36 ch hy _ hfy.differentiableAt,
      show (fun v => (f * g) (ch.pt v)) = (fun v => f (ch.pt v)) * (fun v => g (ch.pt v)) from rfl,
      (hfy.differentiableAt.hasFDerivAt.mul hgy.differentiableAt.hasFDerivAt).fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, (ch.bij.2 y hy).2.1]
  · have hfy := afImpl _ (ch.bij.2 y hy).1
    have hgy := elimMono _ (ch.bij.2 y hy).1
    have hU : (fun v => u (ch.pt v)) =ᶠ[𝓝 (ch.cd y)] fun v => κ * f (ch.pt v) + g (ch.pt v) := by
      filter_upwards [ch.op.1.mem_nhds (ch.bij.2 y hy).1] with v hvImpl
      rw [hu (ch.bij.1 v hvImpl).1]; rfl
    have hd := (hfy.differentiableAt.hasFDerivAt.const_mul κ).add hgy.differentiableAt.hasFDerivAt
    have hU' := hd.congr_of_eventuallyEq hU
    rw [fderivIdentity_36 ch hy _ (f := u) hU'.differentiableAt, hU'.fderiv, fderivIdentity_36 ch hy _ hfy.differentiableAt,
      fderivIdentity_36 ch hy _ hgy.differentiableAt]
    simp [smul_eq_mul]

theorem algIdentity_2 {ξ : MatrixMvPolynomialCondition D.n ℂ} (h : D.ofRealIdentity_2 D.y₀ *ᵥ ξ = -Complex.I • ξ) :
    ad D.L ℝ D.y₀ *ᵥ MonodromyFramework.AlgImpl.reLmCompLeft D.n ξ = MonodromyFramework.AlgImpl.sublatticeSub_3 D.n ξ ∧ ad D.L ℝ D.y₀ *ᵥ MonodromyFramework.AlgImpl.sublatticeSub_3 D.n ξ = -MonodromyFramework.AlgImpl.reLmCompLeft D.n ξ := by
  have e := MonodromyFramework.AlgImpl.xEqComapIdentity ξ
  set a := MonodromyFramework.AlgImpl.reLmCompLeft D.n ξ
  set b := MonodromyFramework.AlgImpl.sublatticeSub_3 D.n ξ
  have h1 : D.ofRealIdentity_2 D.y₀ *ᵥ ξ = comapIdentity (ad D.L ℝ D.y₀ *ᵥ a) + Complex.I • comapIdentity (ad D.L ℝ D.y₀ *ᵥ b) := by
    conv_lhs => rw [e]
    rw [mulVec_add, mulVec_smul, Dt.ofRealIdentity_2, MonodromyFramework.AlgImpl.comapIdentityIdentity_10, MonodromyFramework.AlgImpl.comapIdentityIdentity_10]
  have h2 : -Complex.I • ξ = comapIdentity b + Complex.I • comapIdentity (-a) := by
    conv_lhs => rw [e]
    ext j
    simp only [comapIdentity, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Complex.ofReal_neg]
    linear_combination (-(b j : ℂ)) * Complex.I_mul_I
  rw [h, h2] at h1
  have r1 := congrArg (MonodromyFramework.AlgImpl.reLmCompLeft D.n) h1
  have r2 := congrArg (MonodromyFramework.AlgImpl.sublatticeSub_3 D.n) h1
  rw [MonodromyFramework.AlgImpl.comapIdentityEqA, MonodromyFramework.AlgImpl.comapIdentityEqA] at r1
  rw [MonodromyFramework.AlgImpl.sublatticeSubEqB, MonodromyFramework.AlgImpl.sublatticeSubEqB] at r2
  exact ⟨r1.symm, by rw [← r2]⟩

theorem mulLeRank (ch : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) : 2 * ch.N ≤ (ad D.L ℝ D.y₀).rank := by
  let φ : (Fin ch.N → ℂ) →ₗ[ℝ] MatrixMvPolynomialCondition D.n ℝ := MonodromyFramework.AlgImpl.reLmCompLeft D.n ∘ₗ (ch.B.mulVecLin.restrictScalars ℝ)
  have hφ : ∀ u, φ u = MonodromyFramework.AlgImpl.reLmCompLeft D.n (ch.B *ᵥ u) := fun u => rfl
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    rw [hφ] at hu
    obtain ⟨h1, -⟩ := algIdentity_2 (MonodromyFramework.ExistsGtDetOneAddMulCommTheory.mulVecMulVecMemEq ch u)
    rw [hu, mulVec_zero] at h1
    have e := MonodromyFramework.AlgImpl.xEqComapIdentity (ch.B *ᵥ u)
    rw [hu, ← h1] at e
    apply ch.op.2.2.2.1
    rw [e, mulVec_zero]
    ext j; simp [comapIdentity]
  have hle : LinearMap.range φ ≤ LinearMap.range (ad D.L ℝ D.y₀).mulVecLin := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨-, h2⟩ := algIdentity_2 (MonodromyFramework.ExistsGtDetOneAddMulCommTheory.mulVecMulVecMemEq ch u)
    exact ⟨-MonodromyFramework.AlgImpl.sublatticeSub_3 D.n (ch.B *ᵥ u), by rw [Matrix.mulVecLin_apply, mulVec_neg, h2, neg_neg]; rfl⟩
  have := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj hinj, finrank_real_of_complex, Module.finrank_fin_fun] at this
  exact this

theorem linearIndependentIdentity_3 (ch : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition) {β : Fin (W.existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ} (hβ : W.BsImpl D β)
    {ω : Fin (W.existsFderivContDiff D) → Fin ch.N → ℂ} (hω : ∀ a, ch.B *ᵥ ω a = β a) : LinearIndependent ℂ ω ∧ W.existsFderivContDiff D = ch.N := by
  have li : LinearIndependent ℂ ω := by
    refine LinearIndependent.of_comp ch.B.mulVecLin ?_
    have : ch.B.mulVecLin ∘ ω = β := funext fun a => hω a
    rw [this]; exact hβ.1
  refine ⟨li, le_antisymm ?_ ?_⟩
  · simpa using li.fintype_card_le_finrank
  · have := mulLeRank ch
    change ch.N ≤ (ad D.L ℝ D.y₀).rank / 2
    omega

theorem consIdentity_8 {m N : ℕ} (x x' t : Fin (m + 1) → ℂ) (l l' : Fin (m + 1) → (Fin N → ℂ) →L[ℂ] ℂ)
    (ω : Fin m → Fin N → ℂ) (C : Matrix (Fin m) (Fin m) ℂ) (μ : (Fin N → ℂ) →L[ℂ] ℂ)
    (A : (Fin N → ℂ) →L[ℂ] (Fin N → ℂ)) (hx : ∀ r, x' r = t r * x r)
    (hl : ∀ r u, l' r (A u) = t r * (l r u + x r * μ u)) (hC : ∀ a, A (∑ b, C b a • ω b) = ω a) :
    (of fun r => Fin.cons (x' r) fun a => l' r (ω a) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det =
      (∏ r, t r) * (of fun r => Fin.cons (x r) fun a => l r (ω a) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det * C.det := by
  have key : (of fun r => Fin.cons (x' r) fun a => l' r (ω a) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) =
      diagonal t * ((of fun r => Fin.cons (x r) fun a => l r (ω a) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
        MonodromyFramework.ExistsGtDetOneAddMulCommTheory.detEqFromCols 1 (fun q => ∑ b, μ (ω b) * C b q) C) := by
    ext r j
    rw [diagonal_mul, mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun q => ?_) j
    · simp [MonodromyFramework.ExistsGtDetOneAddMulCommTheory.detEqFromCols, hx]
    · simp only [MonodromyFramework.ExistsGtDetOneAddMulCommTheory.detEqFromCols, of_apply, Fin.cons_zero, Fin.cons_succ]
      rw [← hC q, hl]
      simp only [map_sum, map_smul, smul_eq_mul, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
  rw [key, det_mul, det_mul, det_diagonal, MonodromyFramework.ExistsGtDetOneAddMulCommTheory.detEqMatrix_3, one_mul]
  ring

theorem idealIdentityCast (γ : memPts D.n) : SymplecticEmbeddingZilberPink.B.idealIdentity ℂ γ = γ.1.map (Int.cast : ℤ → ℂ) := rfl

theorem analyticAtGtCastGt_2 (ch : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) (γ : memPts D.n) {v : Fin ch.N → ℂ} (h : v ∈ ch.Ω) :
    AnalyticAt ℂ (fun v => D.castGt (SymplecticEmbeddingZilberPink.B.idealIdentity ℂ γ) (ch.pt v)) v := by
  have a : MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.AnalyticAtAnalyticAtFunSumCondition ℂ (fun v => ad D.L ℂ (ch.B *ᵥ v)) v := .ad D.L (MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.natDegreeNeEval ch.B.mulVecLin v)
  refine (((((MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.AnalyticAtAnalyticAtFunSumCondition.const (D.natDegreeNeEval_2 D.y₀ * SymplecticEmbeddingZilberPink.B.idealIdentity ℂ γ)).mul (((MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.AnalyticAtAnalyticAtFunSumCondition.const 1).add a).add
    (a.sNeMass.smul (2 : ℂ)⁻¹))).mul (.const (D.natDegreeNeEval_2 D.y₀))).add (.const (1 - D.natDegreeNeEval_2 D.y₀))).det.congr
      ((ch.op.1.eventually_mem h).mono fun x hx => ?_))
  beta_reduce
  rw [Dt.castGt, MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.submatrixEqMatrix ch hx, Dt.e2]

theorem powIdentity_616 {J : ℂ} (hJImpl : J ≠ 0) (m : ℕ) : (m : ℂ) * J ^ (m - 1) = J ^ m * ((m : ℂ) / J) := by
  cases m with
  | zero => simp
  | succ m => rw [Nat.add_sub_cancel, pow_succ]; field_simp

theorem fderivEqCastGt_2 (ch : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) {γ : memPts D.n} (g : ArithmeticActionCondition_2 D.L D.y₀ γ) {v : Fin ch.N → ℂ} (hvImpl : v ∈ ch.Ω)
    {G : (Fin ch.N → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G ch.Ω) (m : ℕ)
    (monicInProof_33 : ∀ u ∈ ch.Ω, G (ch.cd (arithmeticAction γ (ch.pt u))) = D.castGt (SymplecticEmbeddingZilberPink.B.idealIdentity ℂ γ) (ch.pt u) ^ m * G u) (u : Fin ch.N → ℂ) :
    fderiv ℂ G (ch.cd (arithmeticAction γ (ch.pt v))) (fderiv ℂ (fun v => ch.cd (arithmeticAction γ (ch.pt v))) v u) =
      D.castGt (SymplecticEmbeddingZilberPink.B.idealIdentity ℂ γ) (ch.pt v) ^ m * fderiv ℂ G v u +
        G v * ((m : ℂ) * D.castGt (SymplecticEmbeddingZilberPink.B.idealIdentity ℂ γ) (ch.pt v) ^ (m - 1)) * fderiv ℂ (fun v => D.castGt (SymplecticEmbeddingZilberPink.B.idealIdentity ℂ γ) (ch.pt v)) v u := by
  have m1 := (ch.bij.2 _ (MonodromyFramework.AlgImpl.arithmeticActionMembership g (ch.bij.1 v hvImpl).1)).1
  have hJImpl := analyticAtGtCastGt_2 ch γ hvImpl
  have e := (HasFDerivAt.comp (g := G) (f := fun v => ch.cd (arithmeticAction γ (ch.pt v))) v
    (hG _ m1).differentiableAt.hasFDerivAt (ch.differentiableAtGtTop γ g v hvImpl).differentiableAt.hasFDerivAt).unique
      (((hJImpl.differentiableAt.hasFDerivAt.pow m).mul (hG v hvImpl).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
        ((ch.op.1.eventually_mem hvImpl).mono fun x hx => monicInProof_33 x hx))
  have := congrArg (· u) e
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, nsmul_eq_mul] at this
  rw [this]; ring

theorem fderivEqCastGt (ch : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition) {β : Fin (W.existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ} (hβ : W.BsImpl D β)
    {ω : Fin (W.existsFderivContDiff D) → Fin ch.N → ℂ} (hω : ∀ a, ch.B *ᵥ ω a = β a) {γ : memPts D.n} (g : ArithmeticActionCondition_2 D.L D.y₀ γ)
    {v : Fin ch.N → ℂ} (hvImpl : v ∈ ch.Ω) :
    ∃ C : Matrix (Fin (W.existsFderivContDiff D)) (Fin (W.existsFderivContDiff D)) ℂ,
      (∀ a, fderiv ℂ (fun v => ch.cd (arithmeticAction γ (ch.pt v))) v (∑ b, C b a • ω b) = ω a) ∧
        C.det = D.castGt (SymplecticEmbeddingZilberPink.B.idealIdentity ℂ γ) (ch.pt v) := by
  obtain ⟨li, hN⟩ := linearIndependentIdentity_3 ch hc ce hβ hω
  let linearCombinationInProof_3 : (Fin (W.existsFderivContDiff D) → ℂ) →ₗ[ℂ] (Fin ch.N → ℂ) := Fintype.linearCombination ℂ ω
  have inj : Function.Injective linearCombinationInProof_3 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    rw [Fintype.linearCombination_apply] at hu
    funext a
    exact Fintype.linearIndependent_iff.1 li u hu a
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hN])).1 inj
  let e : (Fin (W.existsFderivContDiff D) → ℂ) ≃ₗ[ℂ] (Fin ch.N → ℂ) := LinearEquiv.ofBijective linearCombinationInProof_3 ⟨inj, surj⟩
  have he : ∀ u, e u = ∑ b, u b • ω b := fun u => by
    show Fintype.linearCombination ℂ ω u = _
    rw [Fintype.linearCombination_apply]
  set A := fderiv ℂ (fun v => ch.cd (arithmeticAction γ (ch.pt v))) v with hA
  have j := MonodromyFramework.ExistsGtDetOneAddMulCommTheory.arithmeticEqMvPolynomial ch hc ce hvImpl g
  rw [LinearMap.det_toMatrix'] at j
  have hd : LinearMap.det (A : (Fin ch.N → ℂ) →ₗ[ℂ] (Fin ch.N → ℂ)) ≠ 0 := right_ne_zero_of_mul_eq_one j
  let SubgroupTopCondition_3 := LinearMap.equivOfDetNeZero _ hd
  have hMatrixNonneg : ∀ z, A z = SubgroupTopCondition_3 z := fun z => rfl
  let submoduleResidueField : (Fin (W.existsFderivContDiff D) → ℂ) →ₗ[ℂ] (Fin (W.existsFderivContDiff D) → ℂ) :=
    (e.symm : (Fin ch.N → ℂ) →ₗ[ℂ] _) ∘ₗ (SubgroupTopCondition_3.symm : (Fin ch.N → ℂ) →ₗ[ℂ] _) ∘ₗ (e : (Fin (W.existsFderivContDiff D) → ℂ) →ₗ[ℂ] _)
  refine ⟨LinearMap.toMatrix' submoduleResidueField, fun a => ?_, ?_⟩
  · have h0 : e (Pi.single a 1) = ω a := by
      rw [he]; simp [Pi.single_apply]
    have h1 := he (submoduleResidueField (Pi.single a 1))
    simp only [LinearMap.toMatrix'_apply]
    rw [← h1, hMatrixNonneg]
    simp [submoduleResidueField, h0]
  · have hClosureMembership : submoduleResidueField = (e.symm : (Fin ch.N → ℂ) →ₗ[ℂ] _) ∘ₗ (SubgroupTopCondition_3.symm : (Fin ch.N → ℂ) →ₗ[ℂ] _) ∘ₗ
        (e.symm.symm : (Fin (W.existsFderivContDiff D) → ℂ) →ₗ[ℂ] _) := by rw [LinearEquiv.symm_symm]
    rw [LinearMap.det_toMatrix', hClosureMembership, LinearMap.det_conj, LinearEquiv.det_coe_symm]
    exact (eq_inv_of_mul_eq_one_left j).symm

theorem updateRowGtDet (ch : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition) (fr : Lie.MatrixIsHomogeneousCondition) (differentiableAtGtFderiv : OptimalSubvarieties.UniformizingMaps.IsOpenDifferentiableOnCondition_2)
    {β : Fin (W.existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ} (hβ : W.BsImpl D β) (Γ : Subgroup (memPts D.n)) (hΓ : Γ ≤ D.subMembership 3) (w k : ℕ)
    (s : MatrixMvPolynomialCondition D.n ℝ → Fin (W.existsFderivContDiff D + 1) → ℂ) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) (i : Fin (W.existsFderivContDiff D + 1))
    (hs : ∀ j, SpecialClosureComplexity.ArithmeticActionCastGtCondition D Γ w (s · j)) (hf : SpecialClosureComplexity.ArithmeticActionCastGtCondition D Γ (w * k) f) :
    SpecialClosureComplexity.ArithmeticActionCastGtCondition D Γ (w * (k + W.existsFderivContDiff D) + 1) (fun y => ((Matrix.of fun j => (Fin.cons (s y j) fun a => W.pderivEqTotalDegree D (β a) (s · j) y :
      Fin (W.existsFderivContDiff D + 1) → ℂ)).updateRow i (Fin.cons (k * f y) fun a => W.pderivEqTotalDegree D (β a) f y)).det) := by
  obtain ⟨ω, hω⟩ := existsBij ch hc ce hβ
  let G : Fin (W.existsFderivContDiff D + 1) → (Fin ch.N → ℂ) → ℂ := fun r u => if r = i then f (ch.pt u) else s (ch.pt u) r
  let X : Fin (W.existsFderivContDiff D + 1) → (Fin ch.N → ℂ) → ℂ := fun r u => if r = i then (k : ℂ) * G r u else G r u
  have hLe_48 : G i = fun u => f (ch.pt u) := funext fun u => if_pos rfl
  have hOneLeMul_4 : ∀ r, r ≠ i → G r = fun u => s (ch.pt u) r := fun r h => funext fun u => if_neg h
  have hAnalyticAtEqAnalyticOnNhd : ∀ r, AnalyticOnNhd ℂ (G r) ch.Ω := fun r => by
    by_cases h : r = i
    · subst h; rw [hLe_48]; exact (MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.differentiableAtGtTop ch differentiableAtGtFderiv _).1 hf.1.1
    · rw [hOneLeMul_4 r h]; exact (MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.differentiableAtGtTop ch differentiableAtGtFderiv (s · r)).1 (hs r).1.1
  have hmat : ∀ y ∈ D.X, ((Matrix.of fun j => (Fin.cons (s y j) fun a => W.pderivEqTotalDegree D (β a) (s · j) y :
      Fin (W.existsFderivContDiff D + 1) → ℂ)).updateRow i (Fin.cons (k * f y) fun a => W.pderivEqTotalDegree D (β a) f y)).det =
      (of fun r => Fin.cons (X r (ch.cd y)) fun a => fderiv ℂ (G r) (ch.cd y) (ω a) :
        Matrix (Fin (W.existsFderivContDiff D + 1)) (Fin (W.existsFderivContDiff D + 1)) ℂ).det := by
    intro y hy
    have hcyImpl := (ch.bij.2 y hy).1
    congr 1
    ext r l
    rw [updateRow_apply]
    by_cases h : r = i
    · subst h
      rw [if_pos rfl]
      refine Fin.cases ?_ (fun a => ?_) l
      · simp [X, hLe_48, (ch.bij.2 y hy).2.1]
      · simp only [of_apply, Fin.cons_succ]
        rw [← hω a, fderivIdentity_36 ch hy _ (f := f) ((hAnalyticAtEqAnalyticOnNhd r _ hcyImpl).differentiableAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun u => (congrFun hLe_48 u).symm)), hLe_48]
    · rw [if_neg h]
      refine Fin.cases ?_ (fun a => ?_) l
      · simp [X, hOneLeMul_4 r h, h, (ch.bij.2 y hy).2.1]
      · simp only [of_apply, Fin.cons_succ]
        rw [← hω a, fderivIdentity_36 ch hy _ (f := (s · r)) ((hAnalyticAtEqAnalyticOnNhd r _ hcyImpl).differentiableAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun u => (congrFun (hOneLeMul_4 r h) u).symm)), hOneLeMul_4 r h]
  refine ⟨?_, fun γ hγ y hy => ?_⟩
  · obtain ⟨𝓗, h1, h2, -, -⟩ := MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.isIntegralIdeal hc ce fr differentiableAtGtFderiv D ch
    have m : ∀ r, G r ∈ 𝓗 := fun r => by
      refine (h1 _).2 ?_
      by_cases h : r = i
      · subst h; rw [hLe_48]
        exact MonodromyFramework.ExistsGtDetOneAddMulCommTheory.powGtMem hf.1 fun y hy => congrArg f (ch.bij.2 y hy).2.1
      · rw [hOneLeMul_4 r h]
        exact MonodromyFramework.ExistsGtDetOneAddMulCommTheory.powGtMem (hs r).1 fun y hy => congrArg (s · r) (ch.bij.2 y hy).2.1
    let naturalInProof_65 : Matrix (Fin (W.existsFderivContDiff D + 1)) (Fin (W.existsFderivContDiff D + 1)) 𝓗 := of fun r =>
      Fin.cons (if r = i then (k : 𝓗) * ⟨G r, m r⟩ else ⟨G r, m r⟩) fun a => ⟨fun u => fderiv ℂ (G r) u (ω a), h2 _ (m r) (ω a)⟩
    refine MonodromyFramework.ExistsGtDetOneAddMulCommTheory.powGtMem ((h1 _).1 naturalInProof_65.det.2) fun y hy => ?_
    rw [hmat y hy]
    refine Eq.trans (congrArg det (Matrix.ext fun r l => ?_))
      (RingHom.map_det ((Pi.evalRingHom _ (ch.cd y)).comp 𝓗.val.toRingHom) naturalInProof_65).symm
    refine Fin.cases ?_ (fun a => rfl) l
    by_cases h : r = i
    · simp [naturalInProof_65, X, h]
    · simp [naturalInProof_65, X, h]
  · have g := MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg (hΓ hγ)
    obtain ⟨v, hvImpl, rfl⟩ : ∃ v ∈ ch.Ω, ch.pt v = y := ⟨_, (ch.bij.2 y hy).1, (ch.bij.2 y hy).2.1⟩
    have hy' := (ch.bij.1 v hvImpl).1
    have m1 := MonodromyFramework.AlgImpl.arithmeticActionMembership g hy'
    have hJ0Impl : D.castGt (SymplecticEmbeddingZilberPink.B.idealIdentity ℂ γ) (ch.pt v) ≠ 0 := left_ne_zero_of_mul_eq_one (MonodromyFramework.ExistsGtDetOneAddMulCommTheory.arithmeticEqMvPolynomial ch hc ce hvImpl g)
    obtain ⟨C, hC, carrierInProof_16⟩ := fderivEqCastGt ch hc ce hβ hω g hvImpl
    have hptImpl : ∀ u ∈ ch.Ω, ch.pt (ch.cd (arithmeticAction γ (ch.pt u))) = arithmeticAction γ (ch.pt u) := fun u hu =>
      (ch.bij.2 _ (MonodromyFramework.AlgImpl.arithmeticActionMembership g (ch.bij.1 u hu).1)).2.1
    beta_reduce
    rw [hmat _ m1, hmat _ hy', (ch.bij.1 v hvImpl).2, ← idealIdentityCast]
    rw [consIdentity_8 (x := fun r => X r v) (x' := fun r => X r (ch.cd (arithmeticAction γ (ch.pt v))))
      (t := fun r => if r = i then D.castGt (SymplecticEmbeddingZilberPink.B.idealIdentity ℂ γ) (ch.pt v) ^ (w * k) else D.castGt (SymplecticEmbeddingZilberPink.B.idealIdentity ℂ γ) (ch.pt v) ^ w)
      (l := fun r => fderiv ℂ (G r) v) (l' := fun r => fderiv ℂ (G r) (ch.cd (arithmeticAction γ (ch.pt v)))) (ω := ω) (C := C)
      (μ := ((w : ℂ) / D.castGt (SymplecticEmbeddingZilberPink.B.idealIdentity ℂ γ) (ch.pt v)) • fderiv ℂ (fun v => D.castGt (SymplecticEmbeddingZilberPink.B.idealIdentity ℂ γ) (ch.pt v)) v)
      (A := fderiv ℂ (fun v => ch.cd (arithmeticAction γ (ch.pt v))) v) ?_ ?_ hC, carrierInProof_16, Fin.prod_univ_succAbove _ i]
    · simp only [if_pos, Fin.succAbove_ne, if_false, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    · intro r
      by_cases h : r = i
      · subst h; simp only [X, G, if_pos, hptImpl v hvImpl, hf.2 γ hγ _ hy', ← idealIdentityCast]; ring
      · simp only [X, G, if_neg h, hptImpl v hvImpl, (hs r).2 γ hγ _ hy', ← idealIdentityCast]
    · intro r u
      by_cases h : r = i
      · subst h
        have e := fderivEqCastGt_2 ch g hvImpl (hAnalyticAtEqAnalyticOnNhd r) (w * k) (fun u hu => by
          rw [hLe_48]; simp only [hptImpl u hu, hf.2 γ hγ _ (ch.bij.1 u hu).1, ← idealIdentityCast]) u
        simp only [if_pos]
        rw [e, powIdentity_616 hJ0Impl, hLe_48]
        simp only [X, if_pos, hLe_48, _root_.smul_apply, smul_eq_mul, Nat.cast_mul]
        field_simp
        try ring
      · have e := fderivEqCastGt_2 ch g hvImpl (hAnalyticAtEqAnalyticOnNhd r) w (fun u hu => by
          rw [hOneLeMul_4 r h]; simp only [hptImpl u hu, (hs r).2 γ hγ _ (ch.bij.1 u hu).1, ← idealIdentityCast]) u
        simp only [if_neg h]
        rw [e, powIdentity_616 hJ0Impl]
        simp only [X, if_neg h, _root_.smul_apply, smul_eq_mul]
        field_simp
        try ring

end bijInProof_3

theorem addIdentity_875 (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition) (differentiableAtGtFderiv : OptimalSubvarieties.UniformizingMaps.IsOpenDifferentiableOnCondition_2) (fr : Lie.MatrixIsHomogeneousCondition) : SubringCharZeroCondition_5 := by
  intro D β hβ
  obtain ⟨ch⟩ := MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.ex hc ce differentiableAtGtFderiv D
  exact ⟨fun a f g κ hf hg => addIdentity_1211 ch hc ce differentiableAtGtFderiv hβ a f g κ hf hg,
    fun Γ hΓ w k s f i hs hf => updateRowGtDet ch hc ce fr differentiableAtGtFderiv hβ Γ hΓ w k s f i hs hf⟩

theorem addIdentityLie : SubringCharZeroCondition_5 := addIdentity_875 PureShimura.L.lieInProof_3 PureShimura.L.lieInProof_6 OptimalSubvarieties.UniformizingMaps.Q.differentiableAtGtFderiv PureShimura.L.lieInProof_9

end PureShimura.AuxiliaryModularForms
