import Mathlib
import P.SiegelModularVarieties.UniformizingMaps.SymFromRows
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelModularVarieties.SequenceOfBlowupsCondition
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ} {m : Type} [Fintype m] {U : IooCarrierCondition g m} {f : matrixInProof_34 g → m} {𝓜 : Subalgebra ℂ (submoduleInProof_9 g → ℂ)}

theorem MatrixSubalgebraSubmoduleSymData.field (h : MatrixSubalgebraSubmoduleSymData U f 𝓜) {X : submoduleInProof_9 g → submoduleInProof_9 g} (hX : ∀ q, (fun v => X v q) ∈ 𝓜) {φ : submoduleInProof_9 g → ℂ}
    (hφ : φ ∈ 𝓜) : (fun v => fderiv ℂ φ v (X v)) ∈ 𝓜 := by
  have : (fun v => fderiv ℂ φ v (X v)) = fun v => ∑ q, X v q * fderiv ℂ φ v (Pi.single q 1) := by
    funext v
    conv_lhs => rw [pi_eq_sum_univ' (X v)]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [this]
  exact sumMembership_14 _ fun q => 𝓜.mul_mem (hX q) (h.aevalEqPolynomial φ hφ _)

theorem matrixIdentity_705 (exactsSubmoduleIdentity : SubmoduleSubalgebraSubringCondition) {k l n : Type} [Fintype k] {F : submoduleInProof_9 g → Matrix k n ℂ} {F' : submoduleInProof_9 g → Matrix l n ℂ}
    (hF : AnalyticOnNhdMatrixCondition ℂ F U.Ω) (hF' : AnalyticOnNhdMatrixCondition ℂ F' U.Ω) {γ : submoduleAddSubmonoid g} (hγ : γ ∈ U.Γ) (A : Matrix l k ℂ)
    (h : ∀ v ∈ U.Ω, F' (submoduleInProof_13 γ v) = A * F v) {v : submoduleInProof_9 g} (hvImpl : v ∈ U.Ω) (z : submoduleInProof_9 g) :
    matrixInProof_35 ℂ F' (submoduleInProof_13 γ v) (fderiv ℂ (submoduleInProof_13 γ) v z) = A * matrixInProof_35 ℂ F v z := by
  rw [← matrixIdentity_78 (fun i j => (hF' i j _ (U.intermediateFieldAlgebraicNumbers γ hγ v hvImpl).1).differentiableAt)
    ((exactsSubmoduleIdentity g v).2 γ (U.arrGt_2 γ hγ v hvImpl)).1.differentiableAt,
    matrixIdentity_84 (Filter.mem_of_superset (U.isOpen.mem_nhds hvImpl) h), matrixIdentity_258 _ fun i j => hF i j v hvImpl]

theorem submoduleDet_2 : MatrixInjectiveCondition_2 := by
  intro _ _ exactsSubmoduleIdentity symInProof_9 g m _ U f 𝓜 hM v1 hv1 W ι n hn hW hι hd hOneLeInvIdentity hPowEqMatrix
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let W' : submoduleInProof_9 g → Pt g := fun v => (ι v * (W v).det ^ n) • (W v).adjugate
  have hW' : SumMemSumFnCondition 𝓜 W' := (SumMemSumFnCondition.countableLeIntermediateField hW).smul (𝓜.mul_mem hι (𝓜.pow_mem (SumMemSumFnCondition.det hW) n))
  have hMulIdentity_14 : ∀ v, W' v * W v = (ι v * (W v).det ^ (n + 1)) • (1 : Pt g) := fun v => by
    simp only [W', Matrix.smul_mul, adjugate_mul, smul_smul]
    rw [pow_succ, mul_assoc]
  let L : submoduleInProof_9 g → submoduleInProof_9 g →ₗ[ℂ] submoduleInProof_9 g := fun v =>
    submoduleInProof_306 ∘ₗ LinearMap.mulRight ℂ (W' v) ∘ₗ LinearMap.mulLeft ℂ (W' v)ᵀ ∘ₗ submoduleInProof_100
  have hL : ∀ v z, sym (L v z) = (W' v)ᵀ * sym z * W' v := fun v z =>
    symIdentity_2 (A := (W' v)ᵀ * sym z * W' v) (by simp only [transpose_mul, symIdentity_13, transpose_transpose, Matrix.mul_assoc])
  let X : matrixInProof_34 g → submoduleInProof_9 g → submoduleInProof_9 g := fun p v => L v (Pi.single p 1)
  have hX : ∀ p q, (fun v => X p v q) ∈ 𝓜 := fun p q =>
    ((hW'.algebraicIndependentEqZero.mul (SumMemSumFnCondition.const (sym (Pi.single p 1)))).mul hW') q.1.1 q.1.2
  have hsym : SumMemSumFnCondition 𝓜 (sym (g := g)) := fun i j => by
    simp only [symEqComapDistinct]
    exact (hM.co _).1
  let submoduleBinaryPolynomial : submoduleInProof_9 g → Matrix (nonUnitalSubalgebra g) (Fin g) ℂ := fun v => fromRows (sym v * W v) (W v)
  have hPW : SumMemSumFnCondition 𝓜 submoduleBinaryPolynomial := by
    rintro (i | i) j
    exacts [hsym.mul hW i j, hW i j]
  have hinv : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∀ p, fderiv ℂ (submoduleInProof_13 γ) v (X p v) = X p (submoduleInProof_13 γ v) := by
    intro γ hγ v hvImpl p
    obtain ⟨ε, hε, hl⟩ := hPowEqMatrix γ hγ
    obtain ⟨h1, h2⟩ := hl v hvImpl
    have hj := U.arrGt_2 γ hγ v hvImpl
    set j := den γ.1 (sym v) with hjd
    have h3 : W' (submoduleInProof_13 γ v) * j = (ε ^ (g * n + (g - 1))) • W' v := by
      simp only [W']
      rw [h1, adjugate_smul, adjugate_mul_distrib, det_smul, det_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, smul_smul, smul_smul, ← h2,
        Fintype.card_fin]
      congr 1
      ring
    have h4 : jᵀ * sym (X p (submoduleInProof_13 γ v)) * j = sym (X p v) := by
      rw [hL, hL]
      calc _ = (W' (submoduleInProof_13 γ v) * j)ᵀ * sym (Pi.single p 1) * (W' (submoduleInProof_13 γ v) * j) := by
            simp only [transpose_mul, Matrix.mul_assoc]
        _ = _ := by
            rw [h3, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_pow, ← sq,
              hε, one_pow, one_smul]
    have h5 := symInProof_9 g γ v (X p v) hj
    rw [← h4] at h5
    have hu : IsUnit j := (isUnit_iff_isUnit_det j).2 hj.isUnit
    have hu' : IsUnit jᵀ := (isUnit_iff_isUnit_det _).2 (by rw [det_transpose]; exact hj.isUnit)
    exact vEqW (hu'.mul_left_cancel (hu.mul_right_cancel h5))
  have hφ : ι v1 * (W v1).det ^ (n + 1) ≠ 0 := mul_ne_zero hOneLeInvIdentity (pow_ne_zero _ hd)
  have hd' : (W' v1).det ≠ 0 := fun h0 => by
    have := congrArg det (hMulIdentity_14 v1)
    rw [det_mul, h0, zero_mul, det_smul, det_one, mul_one] at this
    exact pow_ne_zero _ hφ this.symm
  refine ⟨X, fun v => fromCols (of fun i a => matrixInProof_35 ℂ submoduleBinaryPolynomial v (X ⟨(a, a), le_rfl⟩ v) i a) (submoduleBinaryPolynomial v), hX, ?_, hinv,
    fun γ hγ => ?_, fun v _ => rfl, ?_, ?_⟩
  · rintro i (a | a)
    exacts [hM.field (hX _) (hPW i a), hPW i a]
  · obtain ⟨ε, hε, hl⟩ := hPowEqMatrix γ hγ
    have h1 : ∀ v ∈ U.Ω, submoduleBinaryPolynomial (submoduleInProof_13 γ v) = (ε • castMatrix ℂ γ) * submoduleBinaryPolynomial v := fun v hvImpl => by
      have h2 : ∀ y, submoduleBinaryPolynomial y = fromRows (sym y) (1 : Pt g) * W y := fun y => by
        rw [fromRows_mul, Matrix.one_mul]
      rw [h2, h2, (hl v hvImpl).1, Matrix.smul_mul, ← Matrix.mul_assoc (castMatrix ℂ γ),
        ((exactsSubmoduleIdentity g v).2 γ (U.arrGt_2 γ hγ v hvImpl)).2.2.1, Matrix.mul_smul, Matrix.mul_assoc]
    have han : AnalyticOnNhdMatrixCondition ℂ submoduleBinaryPolynomial U.Ω := fun i j => hM.analyticAtGtPolynomial _ (hPW i j)
    refine ⟨ε, hε, fun v hvImpl => ?_⟩
    rw [← Matrix.smul_mul, mul_fromCols, h1 v hvImpl]
    congr 1
    ext i a
    rw [of_apply, ← hinv γ hγ v hvImpl, matrixIdentity_705 exactsSubmoduleIdentity han han hγ _ h1 hvImpl]
    rfl
  · have hu : IsUnit (W' v1) := (isUnit_iff_isUnit_det _).2 hd'.isUnit
    have hu' : IsUnit (W' v1)ᵀ := (isUnit_iff_isUnit_det _).2 (by rw [det_transpose]; exact hd'.isUnit)
    have := (Pi.basisFun ℂ (matrixInProof_34 g)).linearIndependent.map' (L v1) (LinearMap.ker_eq_bot.2 fun z z' h => by
      have h2 := congrArg sym h
      rw [hL, hL] at h2
      exact vEqW (hu'.mul_left_cancel (hu.mul_right_cancel h2)))
    simpa [Function.comp_def] using this
  · have hG : fromCols (of fun i a => matrixInProof_35 ℂ submoduleBinaryPolynomial v1 (X ⟨(a, a), le_rfl⟩ v1) i a) (submoduleBinaryPolynomial v1) =
        fromBlocks 1 (sym v1) 0 1 * fromBlocks ((ι v1 * (W v1).det ^ (n + 1)) • (W' v1)ᵀ) 0
          (of fun i a => matrixInProof_35 ℂ W v1 (X ⟨(a, a), le_rfl⟩ v1) i a) (W v1) := by
      rw [fromBlocks_multiply]
      simp only [Matrix.one_mul, Matrix.zero_mul, zero_add]
      ext (i | i) (a | a)
      · show matrixInProof_35 ℂ (fun v => sym v * W v) v1 (X ⟨(a, a), le_rfl⟩ v1) i a = _
        rw [mulEqAdd_18 (f := sym) (analyticAtGtSym analyticAt_id) (fun i j => hM.analyticAtGtPolynomial _ (hW i j) v1 hv1)]
        have h1 := matrixEqSym (g := g) (differentiableAt_id (x := v1)) (X ⟨(a, a), le_rfl⟩ v1)
        rw [fderiv_id] at h1
        rw [show matrixInProof_35 ℂ sym v1 _ = sym (X ⟨(a, a), le_rfl⟩ v1) from h1, hL, symEqSingle, Matrix.mul_assoc,
          hMulIdentity_14, Matrix.mul_smul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, mul_single_apply_same,
          mul_one]
        rfl
      all_goals rfl
    rw [hG, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_smul, det_transpose, det_one]
    exact mul_ne_zero (by simp) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hφ) hd') hd)

theorem PolynomialMvPolynomialCondition_2.mono {E d : Type} {D D' : Set E} {a : E → d → ℂ} {φ : E → ℂ} (h : PolynomialMvPolynomialCondition_2 D a φ) (hD : D' ⊆ D) :
    PolynomialMvPolynomialCondition_2 D' a φ := h.imp fun _ hP => ⟨hP.1, fun w hw => hP.2 w (hD hw)⟩

theorem submoduleMatrix_70 : InlInrSpanBoundCondition := by
  intro _ exactsSubmoduleIdentity n0 g m _ U f 𝓜 hM v1 hv1 hch X G hF
  let x : submoduleInProof_9 g → matrixInProof_34 g → ℂ := fun v p => U.x v (f p)
  have hx : ∀ v ∈ U.Ω, ∀ z k, fderiv ℂ x v z k = fderiv ℂ (fun y => U.x y (f k)) v z := fun v hvImpl z k => by
    rw [(hasFDerivAt_pi'.1 (analyticAt_pi_iff.2 fun p => hM.analyticAtGtPolynomial _ (hM.co p).2 v hvImpl :
      AnalyticAt ℂ x v).differentiableAt.hasFDerivAt k).fderiv]
    rfl
  let Ξ : submoduleInProof_9 g → Matrix (matrixInProof_34 g) (matrixInProof_34 g) ℂ := fun v => of fun p k => fderiv ℂ (fun y => U.x y (f k)) v (X p v)
  let N : submoduleInProof_9 g → matrixSymplecticGroup g ℂ := fun v => (G v)ᵀ * Matrix.J (Fin g) ℂ * G v
  let Y : matrixInProof_34 g → submoduleInProof_9 g → matrixSymplecticGroup g ℂ := fun p v => (G v)ᵀ * Matrix.J (Fin g) ℂ * matrixInProof_35 ℂ G v (X p v)
  have hG : SumMemSumFnCondition 𝓜 G := hF.hMem_9
  have powerSeriesCoeff_13 : SumMemSumFnCondition 𝓜 Ξ := fun p k => hM.field (hF.castInProof_13 p) (hM.co k).2
  have hN : SumMemSumFnCondition 𝓜 N := (hG.algebraicIndependentEqZero.mul (SumMemSumFnCondition.const _)).mul hG
  have hY : ∀ p, SumMemSumFnCondition 𝓜 (Y p) := fun p =>
    (hG.algebraicIndependentEqZero.mul (SumMemSumFnCondition.const _)).mul fun i j => hM.field (hF.castInProof_13 p) (hG i j)
  have han : AnalyticOnNhdMatrixCondition ℂ G U.Ω := fun i j => hM.analyticAtGtPolynomial _ (hG i j)
  have hinv : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, Ξ (submoduleInProof_13 γ v) = Ξ v ∧ N (submoduleInProof_13 γ v) = N v ∧ ∀ p, Y p (submoduleInProof_13 γ v) = Y p v := by
    intro γ hγ v hvImpl
    obtain ⟨ε, hε, hl⟩ := hF.zMod_5 γ hγ
    have h1 : ∀ A B : matrixSymplecticGroup g ℂ, (ε • (castMatrix ℂ γ * A))ᵀ * Matrix.J (Fin g) ℂ * (ε • (castMatrix ℂ γ * B)) =
        Aᵀ * Matrix.J (Fin g) ℂ * B := fun A B => by
      conv_rhs => rw [← castMatrixEqMatrix ℂ γ]
      simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hε, one_smul, transpose_mul,
        Matrix.mul_assoc]
    refine ⟨?_, by simp only [N, hl v hvImpl, h1], fun p => ?_⟩
    · ext p k
      have hk : AnalyticOnNhdMatrixCondition ℂ (fun y => of fun (_ _ : Unit) => U.x y (f k)) U.Ω := fun _ _ => hM.analyticAtGtPolynomial _ (hM.co k).2
      have := matrixIdentity_705 exactsSubmoduleIdentity hk hk hγ 1 (fun y hy => by rw [Matrix.one_mul, (U.intermediateFieldAlgebraicNumbers γ hγ y hy).2]) hvImpl (X p v)
      rw [Matrix.one_mul, hF.hFderivEqSubmodule γ hγ v hvImpl] at this
      exact congrFun (congrFun this ()) ()
    · simp only [Y]
      rw [← hF.hFderivEqSubmodule γ hγ v hvImpl, matrixIdentity_705 exactsSubmoduleIdentity han han hγ (ε • castMatrix ℂ γ)
        (fun y hy => by rw [hl y hy, Matrix.smul_mul]) hvImpl, hl v hvImpl, Matrix.smul_mul (a := ε) (castMatrix ℂ γ), h1]
  have hL : ∀ v ∈ U.Ω, ∀ t : matrixInProof_34 g → ℂ, fderiv ℂ x v (∑ p, t p • X p v) = t ᵥ* Ξ v := fun v hvImpl t => by
    funext k
    rw [hx v hvImpl]
    simp only [map_sum, map_smul, smul_eq_mul, vecMul, dotProduct, Ξ, of_apply]
  let W : Set (submoduleInProof_9 g) := {v | v ∈ U.Ω ∧ (Ξ v).det ≠ 0 ∧ (G v).det ≠ 0}
  have isOpenInProof_31 : IsOpen W := isOpen_iff_mem_nhds.2 fun v hvImpl =>
    Filter.Eventually.and (U.isOpen.mem_nhds hvImpl.1)
      (((hM.analyticAtGtPolynomial _ powerSeriesCoeff_13.det v hvImpl.1).continuousAt.eventually_ne hvImpl.2.1).and
        ((hM.analyticAtGtPolynomial _ hG.det v hvImpl.1).continuousAt.eventually_ne hvImpl.2.2))
  have hsur : ∀ v ∈ W, ∀ y, fderiv ℂ x v (∑ p, (y ᵥ* (Ξ v)⁻¹) p • X p v) = y := fun v hvImpl y => by
    rw [hL v hvImpl.1, vecMul_vecMul, nonsing_inv_mul _ hvImpl.2.1.isUnit, vecMul_one]
  have hinj : ∀ v ∈ W, Function.Injective (fderiv ℂ x v) := fun v hvImpl =>
    (LinearMap.injective_iff_surjective (f := (fderiv ℂ x v).toLinearMap)).2 fun y => ⟨_, hsur v hvImpl y⟩
  have hNdImpl : ∀ v ∈ W, (N v).det ≠ 0 := fun v hvImpl => by
    simp only [N, det_mul, det_transpose]
    exact mul_ne_zero (mul_ne_zero hvImpl.2.2 (isUnit_det_J (Fin g) ℂ).ne_zero) hvImpl.2.2
  obtain ⟨-, fMembership, hring, hiv, -⟩ := n0 _ _ W x
  let 𝓐 : Subalgebra ℂ (submoduleInProof_9 g → ℂ) :=
    { carrier := {φ | AnalyticOnNhd ℂ φ W ∧ PolynomialMvPolynomialCondition_2 W x φ}
      mul_mem' := fun h h' => ⟨h.1.mul h'.1, (hring _ _ h.2 h'.2).2⟩
      add_mem' := fun h h' => ⟨h.1.add h'.1, (hring _ _ h.2 h'.2).1⟩
      algebraMap_mem' := fun c => ⟨analyticOnNhd_const, by
        show PolynomialMvPolynomialCondition_2 W x fun _ => c
        simpa using fMembership (MvPolynomial.C c)⟩ }
  have hA : ∀ {n : Type} {F : submoduleInProof_9 g → Matrix n n ℂ}, SumMemSumFnCondition 𝓜 F →
      (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, F (submoduleInProof_13 γ v) = F v) → SumMemSumFnCondition 𝓐 F := fun h h' i j =>
    ⟨(hM.analyticAtGtPolynomial _ (h i j)).mono fun _ hvImpl => hvImpl.1,
      (hM.alg _ (h i j) fun γ hγ v hvImpl => by simp only [h' γ hγ v hvImpl]).mono fun _ hvImpl => hvImpl.1⟩
  have hI : ∀ φ ∈ 𝓐, (∀ v ∈ W, φ v ≠ 0) → (fun v => (φ v)⁻¹) ∈ 𝓐 := fun φ h h0 =>
    ⟨fun v hvImpl => (h.1 v hvImpl).inv (h0 v hvImpl), hiv φ h.2 h0⟩
  have hSym := hA powerSeriesCoeff_13 fun γ hγ v hvImpl => (hinv γ hγ v hvImpl).1
  have matrixInProof_63 := hA hN fun γ hγ v hvImpl => (hinv γ hγ v hvImpl).2.1
  have hB : ∀ k, SumMemSumFnCondition 𝓐 fun v => ∑ p, (Ξ v)⁻¹ k p • ((N v)⁻¹ * Y p v) := fun k i j => by
    simp only [Matrix.sum_apply]
    exact sumMembership_14 _ fun p => ((matrixInProof_63.fderivIdentity (hI _ matrixInProof_63.det hNdImpl)).mul
      (hA (hY p) fun γ hγ v hvImpl => (hinv γ hγ v hvImpl).2.2 p)).smul
        (hSym.fderivIdentity (hI _ hSym.det fun v hvImpl => hvImpl.2.1) k p) i j
  refine ⟨⟨G, 1, f, W, fun k v => ∑ p, (Ξ v)⁻¹ k p • ((N v)⁻¹ * Y p v), han, fun γ hγ v hvImpl => ?_, hF.flag, isOpenInProof_31,
    ⟨hv1, fun h0 => ?_, hF.det⟩, fun _ hvImpl => hvImpl.1, hinj, analyticOnNhd_const,
    fun v hvImpl => ⟨one_ne_zero, hvImpl.2.2⟩, fun k i j => (hB k i j).1, fun v hvImpl w => ?_,
    fun j => (hM.coeffNeEval j).mono fun _ hvImpl => hvImpl.1, fun k i j => (hB k i j).2⟩, rfl, rfl, rfl⟩
  · obtain ⟨ε, hε, hl⟩ := hF.zMod_5 γ hγ
    exact ⟨ε, fun h => by simp [h] at hε, hl v hvImpl⟩
  · obtain ⟨t, ht, h1⟩ := exists_vecMul_eq_zero_iff.2 h0
    rw [← hL v1 hv1, ← map_zero (fderiv ℂ x v1)] at h1
    exact ht (funext (Fintype.linearIndependent_iff.1 hF.ind t (hch h1)))
  · simp only [Pi.one_apply, inv_one, one_smul]
    have h1 : G v * ((N v)⁻¹ * ((G v)ᵀ * Matrix.J (Fin g) ℂ)) = 1 :=
      mul_eq_one_comm.1 (by rw [Matrix.mul_assoc]; exact nonsing_inv_mul _ (hNdImpl v hvImpl).isUnit)
    have h2 : ∀ p, G v * ((N v)⁻¹ * Y p v) = matrixInProof_35 ℂ G v (X p v) := fun p => by
      simp only [Y]
      rw [← Matrix.mul_assoc (N v)⁻¹, ← Matrix.mul_assoc (G v), h1, Matrix.one_mul]
    conv_lhs => rw [← hinj v hvImpl (hsur v hvImpl (fderiv ℂ x v w)), matrixIdentity_236]
    simp only [Finset.mul_sum, Finset.smul_sum, Matrix.mul_smul, h2, smul_smul, ← hx v hvImpl.1]
    rw [Finset.sum_comm]
    simp only [vecMul, dotProduct, Finset.sum_smul]

end SiegelModularVarieties.SequenceOfBlowupsCondition
