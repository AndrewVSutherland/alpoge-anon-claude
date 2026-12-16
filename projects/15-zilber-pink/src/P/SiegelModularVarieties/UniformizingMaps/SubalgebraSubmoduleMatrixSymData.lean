import Mathlib
import P.SiegelModularVarieties.UniformizingMaps.InlInrSymConditionCondition
import P.SiegelModularVarieties.UniformizingMaps.MatrixSubalgebraSubmoduleSymDataField
import P.SiegelModularVarieties.UniformizingMaps.MaxIdentityConn
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure SubalgebraSubmoduleMatrixSymData {g : ℕ} {m : Type} [Fintype m] (U : IooCarrierCondition g m) (𝓜 : Subalgebra ℂ (submoduleInProof_9 g → ℂ))
    (X : matrixInProof_34 g → submoduleInProof_9 g → submoduleInProof_9 g) (G : submoduleInProof_9 g → matrixSymplecticGroup g ℂ) : Prop where
  castInProof_13 : ∀ p q, (fun v => X p v q) ∈ 𝓜
  hMem_9 : ∀ i j, (fun v => G v i j) ∈ 𝓜
  hFderivEqSubmodule : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∀ p, fderiv ℂ (submoduleInProof_13 γ) v (X p v) = X p (submoduleInProof_13 γ v)
  zMod_5 : ∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω, G (submoduleInProof_13 γ v) = ε • (castMatrix ℂ γ * G v)
  flag : ∀ v ∈ U.Ω, (G v).toBlocks₁₂ = sym v * (G v).toBlocks₂₂

theorem linearIndependentDistinct (exactsSubmoduleIdentity : SubmoduleSubalgebraSubringCondition) (symInProof_9 : SubmoduleDenCondition_3) {g : ℕ} {m : Type} [Fintype m] {U : IooCarrierCondition g m} {f : matrixInProof_34 g → m}
    {𝓜 : Subalgebra ℂ (submoduleInProof_9 g → ℂ)} (hM : MatrixSubalgebraSubmoduleSymData U f 𝓜) (W : submoduleInProof_9 g → Pt g) (ι : submoduleInProof_9 g → ℂ) (n : ℕ) (hn : 0 < n)
    (hW : ∀ i j, (fun v => W v i j) ∈ 𝓜) (hι : ι ∈ 𝓜) (hPowEqMatrix : ∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω,
      W (submoduleInProof_13 γ v) = ε • (den γ.1 (sym v) * W v) ∧ ι (submoduleInProof_13 γ v) * (den γ.1 (sym v)).det ^ n = ι v) :
    ∃ X G, SubalgebraSubmoduleMatrixSymData U 𝓜 X G ∧ ∀ v1 ∈ U.Ω, (W v1).det ≠ 0 → ι v1 ≠ 0 →
      LinearIndependent ℂ (fun p => X p v1) ∧ (G v1).det ≠ 0 := by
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
  refine ⟨X, fun v => fromCols (of fun i a => matrixInProof_35 ℂ submoduleBinaryPolynomial v (X ⟨(a, a), le_rfl⟩ v) i a) (submoduleBinaryPolynomial v), ⟨hX, ?_, hinv,
    fun γ hγ => ?_, fun v _ => rfl⟩, fun v1 hv1 hd hOneLeInvIdentity => ?_⟩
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
  have hφ : ι v1 * (W v1).det ^ (n + 1) ≠ 0 := mul_ne_zero hOneLeInvIdentity (pow_ne_zero _ hd)
  have hd' : (W' v1).det ≠ 0 := fun h0 => by
    have := congrArg det (hMulIdentity_14 v1)
    rw [det_mul, h0, zero_mul, det_smul, det_one, mul_one] at this
    exact pow_ne_zero _ hφ this.symm
  constructor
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
    beta_reduce
    rw [hG, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_smul, det_transpose, det_one]
    exact mul_ne_zero (by simp) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hφ) hd') hd)

theorem submoduleMatrix_72 : InlInrSubmoduleCondition_2 := by
  intro exactsSubmoduleIdentity symInProof_9 n0 g m _ U f 𝓜 hM W₀ ι n hn monicInProof_36 hι hPowEqMatrix
  obtain ⟨X, G, hF, hptImpl⟩ := linearIndependentDistinct exactsSubmoduleIdentity symInProof_9 hM W₀ ι n hn monicInProof_36 hι hPowEqMatrix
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
  have hDetIff : ∀ v, v ∈ W ↔ v ∈ U.Ω ∧ (Ξ v).det * (N v).det ≠ 0 := fun v =>
    ⟨fun hvImpl => ⟨hvImpl.1, mul_ne_zero hvImpl.2.1 (hNdImpl v hvImpl)⟩, fun hvImpl => ⟨hvImpl.1, left_ne_zero_of_mul hvImpl.2, fun h0 =>
      hvImpl.2 (by simp only [N, det_mul, h0, mul_zero])⟩⟩
  refine ⟨fun v => (Ξ v).det * (N v).det, 𝓜.mul_mem powerSeriesCoeff_13.det hN.det,
    fun γ hγ v hvImpl => by simp only [(hinv γ hγ v hvImpl).1, (hinv γ hγ v hvImpl).2.1],
    fun v1 hv1 hd hOneLeInvIdentity hch => ((hDetIff v1).1 ⟨hv1, fun h0 => ?_, (hptImpl v1 hv1 hd hOneLeInvIdentity).2⟩).2, fun v1 hv1 hδ => ?_⟩
  · obtain ⟨t, ht, h1⟩ := exists_vecMul_eq_zero_iff.2 h0
    rw [← hL v1 hv1, ← map_zero (fderiv ℂ x v1)] at h1
    exact ht (funext (Fintype.linearIndependent_iff.1 (hptImpl v1 hv1 hd hOneLeInvIdentity).1 t (hch h1)))
  refine ⟨⟨G, 1, f, W, fun k v => ∑ p, (Ξ v)⁻¹ k p • ((N v)⁻¹ * Y p v), han, fun γ hγ v hvImpl => ?_, hF.flag, isOpenInProof_31,
    (hDetIff v1).2 ⟨hv1, hδ⟩, fun _ hvImpl => hvImpl.1, hinj, analyticOnNhd_const,
    fun v hvImpl => ⟨one_ne_zero, hvImpl.2.2⟩, fun k i j => (hB k i j).1, fun v hvImpl w => ?_,
    fun j => (hM.coeffNeEval j).mono fun _ hvImpl => hvImpl.1, fun k i j => (hB k i j).2⟩, rfl, rfl, Set.ext hDetIff, hG,
    fun γ hγ => ⟨fun v hvImpl k => by
      simp only [(hinv γ hγ v hvImpl.1).1, (hinv γ hγ v hvImpl.1).2.1, (hinv γ hγ v hvImpl.1).2.2], hF.zMod_5 γ hγ⟩⟩
  · obtain ⟨ε, hε, hl⟩ := hF.zMod_5 γ hγ
    exact ⟨ε, fun h => by simp [h] at hε, hl v hvImpl⟩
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


theorem mvPolynomialZeroLocus : HcoordEachHscalarCondition := by
  intro elimCondition coreInProof_13 c1 coreInProof_11 coreInProof_9 f1 f3Impl f4 g m _ U P hP hZImpl
  set Z := MvPolynomial.zeroLocus ℂ P with spaceInProof_38
  have hvan : MvPolynomial.vanishingIdeal ℂ Z = P := MvPolynomial.IsPrime.vanishingIdeal_zeroLocus P
  have hNeInProof : Z.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    rw [h, MvPolynomial.vanishingIdeal_empty] at hvan
    exact hP.ne_top hvan.symm
  obtain ⟨s, hind, halg⟩ := (elimCondition _ m Z id).1 hNeInProof
  let e := s.equivFin.symm
  let i : Fin s.card → m := fun k => (e k).1
  have linearIndependentInProof_55 : MvPolynomialEvalCondition_14 Z fun z => z ∘ i := hind.zModEqComap e.injective
  have algebraMapSubscheme : ∀ j, PolynomialMvPolynomialCondition_2 Z (fun z => z ∘ i) fun z => z j := fun j =>
    PolynomialMvPolynomialCondition_2.mvPolynomialRename_3 e.symm.injective (by simpa [i] using halg j)
  choose R hR hR0Impl using algebraMapSubscheme
  obtain ⟨Q, hQ⟩ := coreInProof_13 (Fin s.card) (m ⊕ Empty) (Sum.elim R Empty.elim) (by
    rintro (j | j)
    exacts [hR j, j.elim])
  have heq : ∀ z ∈ Z, ∀ j, subInProof_4 (Q.P (.inl j)) (z ∘ i) (z j) = 0 := fun z hz j => by
    obtain ⟨n, hn, c, hc⟩ := hQ (.inl j)
    have h1 := congrArg (fun A => subInProof_4 A (z ∘ i) (z j)) hc
    have h2 := hR0Impl j z hz
    simp only [subInProof_4, Polynomial.map_pow, Polynomial.map_mul, Polynomial.eval_pow, Polynomial.eval_mul,
      Sum.elim_inl] at h1 h2 ⊢
    rw [h2, zero_mul] at h1
    exact pow_eq_zero_iff hn.ne' |>.1 h1
  have hdom := f1 m _ Z i ⟨fun j => Q.P (.inl j), Q.h, Q.ne, fun j => Q.lc _, fun j => Q.sep _⟩ linearIndependentInProof_55 heq
  rw [hvan] at hdom
  have hclImpl : IsClosed Z := by
    have : Z = ⋂ p ∈ P, {x | MvPolynomial.eval x p = 0} := by
      ext x
      simp [spaceInProof_38, MvPolynomial.mem_zeroLocus_iff, MvPolynomial.aeval_eq_eval]
    rw [this]
    exact isClosed_biInter fun p _ => isClosed_eq (MvPolynomial.continuous_eval p) continuous_const
  obtain ⟨finsuppStrictBound, σ, hσ, logHeightLeFinrank⟩ := f3Impl g m _ U Q Z i hclImpl hZImpl heq hdom
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hσ.eventually_analyticAt.and logHeightLeFinrank.eventually_nhds)
  have hsh : ∀ w ∈ ball finsuppStrictBound r, (w, σ w) ∈ openPartialHomeomorphEqTarget U Q := fun w hw =>
    ⟨σ, (hball w hw).1, rfl, (hball w hw).2.mono fun _ h => h.1⟩
  have h0 := mem_ball_self (x := finsuppStrictBound) hr
  obtain ⟨Γ, hΓ, hcov⟩ := coreInProof_11 g _ _ Q.h _ U.Γ (c1 g m _ _ U Q) (finsuppStrictBound, σ finsuppStrictBound) (hsh _ h0)
  have hgr : ∀ᶠ w in 𝓝 finsuppStrictBound, (w, σ w) ∈ connectedComponentIn (openPartialHomeomorphEqTarget U Q) (finsuppStrictBound, σ finsuppStrictBound) := by
    have hc : IsPreconnected ((fun w => (w, σ w)) '' ball finsuppStrictBound r) := (convex_ball finsuppStrictBound r).isPreconnected.image _
      (fun w hw => (continuousAt_id.prodMk (hball w hw).1.continuousAt).continuousWithinAt)
    have := hc.subset_connectedComponentIn (x := (finsuppStrictBound, σ finsuppStrictBound)) ⟨_, h0, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact hsh w hw)
    exact Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw => this ⟨w, hw, rfl⟩
  have mvPowerSeriesPderiv : ∀ p ∈ connectedComponentIn (openPartialHomeomorphEqTarget U Q) (finsuppStrictBound, σ finsuppStrictBound), p.2.1 ∈ U.Ω := fun p hp => by
    obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
    have := h3.self_of_nhds.2.1
    rwa [h2] at this
  have hconn := isConnected_connectedComponentIn_iff.2 (hsh _ h0)
  have hx : ∀ p ∈ connectedComponentIn (openPartialHomeomorphEqTarget U Q) (finsuppStrictBound, σ finsuppStrictBound), ∀ j,
      AnalyticAt ℂ (fun q : inrIdentitySubmodule g (Fin s.card) Empty => U.x q.2.1 j) p := fun p hp =>
    analyticAt_pi_iff.1 (AnalyticAt.comp (f := fun q : inrIdentitySubmodule g (Fin s.card) Empty => q.2.1) (U.analyticAtGtPolynomial _ (mvPowerSeriesPderiv p hp))
      (analyticAt_fst.comp analyticAt_snd))
  have hS : ∀ p ∈ connectedComponentIn (openPartialHomeomorphEqTarget U Q) (finsuppStrictBound, σ finsuppStrictBound),
      p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ Z ∧ U.x p.2.1 ∘ i = p.1 := fun p hp => by
    refine ⟨mvPowerSeriesPderiv p hp, fun f hf => ?_, funext fun k => sub_eq_zero.1 ?_⟩
    · exact coreInProof_9 g _ _ _ _ Γ hcov hconn.isPreconnected (fun q => MvPolynomial.aeval (U.x q.2.1) f)
        (fun q hq => (AnalyticAt.aeval_mvPolynomial (hx q hq) f).restrictScalars)
        ⟨finsuppStrictBound, σ, hσ.continuousAt, (hgr.and logHeightLeFinrank).mono fun w hw => ⟨hw.1, hw.2.2.1 f hf⟩⟩ p hp
    · exact coreInProof_9 g _ _ _ _ Γ hcov hconn.isPreconnected (fun q => U.x q.2.1 (i k) - q.1 k)
        (fun q hq => ((hx q hq _).sub (analyticAt_pi_iff.1 analyticAt_fst k)).restrictScalars)
        ⟨finsuppStrictBound, σ, hσ.continuousAt, (hgr.and logHeightLeFinrank).mono fun w hw =>
          ⟨hw.1, sub_eq_zero.2 (congrFun hw.2.2.2 k)⟩⟩ p hp
  exact ⟨_, i, Q, _, Γ, hΓ, hcov, hconn, fun p hp => ⟨by
      obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
      exact h2 ▸ h3.self_of_nhds, (hS p hp).2⟩,
    f4 g m U _ P i Q.h _ Γ hP linearIndependentInProof_55 (fun j => ⟨R j, hR j, hR0Impl j⟩) hΓ hcov hconn.nonempty hS⟩


end OptimalSubvarieties.UniformizingMaps
