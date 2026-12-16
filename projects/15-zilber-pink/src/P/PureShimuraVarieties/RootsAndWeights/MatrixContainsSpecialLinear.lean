import P.PureShimuraVarieties.RootsAndWeights.StarOneStar
import P.PureShimuraVarieties.RootsAndWeights.ColSmulMemIff
import P.PureShimuraVarieties.RootsAndWeights.DiagonalEqZero

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura.MinusculeWeights.S
open Matrix Complex PureShimura.L PureShimura.LT.M
open W (aevalIff_2 matrixInProof_6 TrdegOverCondition_2 subgroupInProof_4)
open InvariantKernel (matrixInProof_8 matrixZModIdentity CommuteIsHomogeneousCondition)
open LT.A (valuationSubringArithmeticAction valuationSubringInProof)
open Top.U (subIffIdeal mvPolynomialInProof_5)
variable {D : Dt} {J : MatrixMvPolynomialCondition D.n ℝ} {E : dualNumber} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : valuationSubringArithmeticAction → ι → ℤ}
  {𝔪 : Submodule ℂ (PrimrecConstCondition ι)} {ρ : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] PrimrecConstCondition ι} {m : ℕ} {β : Matrix ι (Fin m) ℂ} {ϱ : Fin D.n → FlipCondition m ℚ} {ψ a : FlipCondition m ℚ}
  {z : FlipCondition m ℝ} {n : valuationSubringArithmeticAction → ℤ} {K : SchemeBranchSmoothCurveIntegralData E} {γ : Matrix (Fin m) ι ℂ} {α δ : ℂ} {X : valuationSubringArithmeticAction → PrimrecConstCondition ι} {c : FlipCondition m ℂ}

attribute [local instance 100] LieRing.ofAssociativeRing
theorem subringEqValuationSubring {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} (P : Lie.IntermediateFieldMatrixSubmoduleData D.L J E A ⊤) {ϖ s col} (hJImpl : J ∈ D.X) (cm : Lie.FiniteDimensionalStarCondition E) (primeInProof : P.FullImpl)
    (w : submoduleInProof_90 A ϖ s col) : ∃ ρ, subringInProof_27 D J E (fun p : s => ∏ i, (-P.c i)⁻¹ ^ p.1 i) (fun σ p => p.1 ⬝ᵥ P.μ σ) (ofRealIdentity_4 A ϖ s col Finset.univ) ρ ∧
      (∀ σ, ∃ q : ℚ, natDegreeNeEval_2 ρ σ (comapIdentity J) = diagonal fun p : s => I * (q - (p.1 ⬝ᵥ P.μ σ : ℤ))) ∧ ∀ i, ∃ N : ℕ, 0 < N ∧ ∀ σ,
        (natDegreeNeEval_2 ρ σ (ad D.L ℂ (P.e i) *ᵥ P.f i) * natDegreeNeEval_2 ρ σ (ad D.L ℂ (P.e i) *ᵥ P.f i)).trace =
          @ite _ (valuationSubringInProof E σ.symm (.refl ℂ)) (Classical.dec _) N 0 := by
  have pt : J ∈ pts D.L := connectedComponentIn_subset _ _ hJImpl
  have : LieAlgebra.IsKilling ℂ (G D.L) := LT.letIInProof_2 D.L ℂ pt
  have d := detNeZero_3 P.aevalIff_3.1
  have r' := matrixGt_14 w.two w.neg w.ratFuncEqTop w.valuationLePow
  have top := PullBindCondition.top P pt cm
  obtain ⟨sf, pderivGt⟩ : _ ∧ ValuationSubmonoidCondition (L := G D.L) A P.e P.f := PullBindCondition.pderivGt P cm (RingEquiv.refl ℂ)
  have ne := fun i => (P.mem i).1
  obtain ⟨ρ', hValPderivGt, val', z'⟩ := pderivGt.mulEqZero_4 d w.two ne r' matrixIdentity_163 top
  have rangeMeasure : ∀ i, submoduleZMod_4 A ϖ s col (Pi.single i 1) = matrixInProof_97 s i := fun i => Matrix.ext w.submoduleZModEqSingle
  have sk := equivPerm_3 (starRingEndInProof_3 D.L) subgroupInProof_5 xIdentity_43 (fun i => (P.mem i).2.2) top hValPderivGt val' z' sf
  have kroneckerMapEqTrace := fun x => cardEqLinearMap (x := x) top hValPderivGt val' pderivGt r' d w.two ne fun i => rangeMeasure i ▸ w.submoduleZModNeZero i
  have dq := fun σ : valuationSubringArithmeticAction => wittVector_3 (L := G D.L) (x := σ.symm ∘ comapIdentity J) hValPderivGt val' z' pderivGt d (matrixEqDiagonal w.two w.ratFuncEqTop w.valuationLePow) (γ := σ.symm I) (μ := P.μ σ)
    fun i => ⟨(xIdentitySubgroupEq (P.torsionPoints σ i)).trans (congrArg (· • P.e i) (by rw [map_mul, map_intCast])),
      (xIdentitySubgroupEq (PullBindCondition.relIndexIdentity P cm σ i)).trans (congrArg (· • P.f i) (by rw [map_neg, map_mul, map_intCast]))⟩
  have valuationSubringValuation : ∀ σ : valuationSubringArithmeticAction, valuationSubringInProof E σ (.refl ℂ) ∨ ∀ i, ρ' (σ ∘ P.e i) = 0 ∧ ρ' (σ ∘ P.f i) = 0 := fun σ => (primeInProof σ).imp_right fun u i =>
    ⟨z' _ (u i), (smul_eq_zero.1 ((ρ'.map_smul _ _).symm.trans ((congrArg ρ' (PullBindCondition.starIdentity_2 P cm σ i).symm).trans (z' _ (starIdentityLieSmulMem (starRingEndInProof_3 D.L) subgroupInProof_5
      xIdentity_43 (fun i => (P.mem i).2.2) sf (u i)))))).resolve_left ((PullBindCondition.pderivGt P cm σ).1 i).1⟩
  have l := w.natDegreeEqZeroLocus (I := Finset.univ)
  have ran := all top ((ofRealIdentity_4 A ϖ s col Finset.univ).comap ρ') fun x u => Submodule.mem_comap.2 (by rw [z' x u]; exact zero_mem _)
  obtain ⟨ρ, rfl⟩ : ∃ ρ : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] PrimrecConstCondition s, ρ = ρ' := ⟨_, rfl⟩
  have lie : ∀ x y, ρ (ad D.L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x := hValPderivGt
  have val : ∀ i, ρ (P.e i) = matrixInProof_97 s i ∧ ρ (P.f i) = (matrixInProof_97 s i)ᵀ := val'
  replace valuationSubringValuation : ∀ σ : valuationSubringArithmeticAction, _ ∨ ∀ i, ρ (σ ∘ P.e i) = 0 ∧ ρ (σ ∘ P.f i) = 0 := valuationSubringValuation
  replace dq : ∀ σ : valuationSubringArithmeticAction, ∃ q : ℚ, ρ (σ.symm ∘ comapIdentity J) = diagonal fun p : s => σ.symm I * (q - (p.1 ⬝ᵥ P.μ σ : ℤ)) := dq
  have m0 : ∀ i, ρ (P.e i) ∈ ofRealIdentity_4 A ϖ s col Finset.univ ∧ ρ (P.f i) ∈ ofRealIdentity_4 A ϖ s col Finset.univ := fun i => by
    rw [(val i).1, (val i).2, ← rangeMeasure]; exact l.1.2 i (Finset.mem_univ i)
  have m1 : ∀ y x, ρ y ∈ ofRealIdentity_4 A ϖ s col Finset.univ → ρ x ∈ ofRealIdentity_4 A ϖ s col Finset.univ →
      ρ (ad D.L ℂ y *ᵥ x) ∈ ofRealIdentity_4 A ϖ s col Finset.univ := fun y x u v => by rw [lie]; exact l.1.1 _ u _ v
  have matrixSumApply : ∀ i p q, matrixInProof_97 s i p q ∈ E := fun i p q => by rw [matrixInProof_97, of_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  let V : Submodule ℂ (MatrixMvPolynomialCondition D.n ℂ) := ⨅ (σ : valuationSubringArithmeticAction) (_ : ¬ valuationSubringInProof E σ (.refl ℂ)), (LinearMap.ker ρ).comap (LT.A.S σ)
  have hV : ∀ x, x ∈ V ↔ ∀ σ, valuationSubringInProof E σ (.refl ℂ) ∨ ρ (σ ∘ x) = 0 := fun x => by
    simp only [V, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_ker, or_iff_not_imp_left]; rfl
  refine ⟨ρ, ⟨⟨hJImpl, cm, w.smImpl w.con, fun p => ⟨prod_mem fun i _ => zpow_mem (inv_mem (neg_mem (PullBindCondition.subalgebraMatrixOfReal P cm i))) _, ?_,
    Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (inv_ne_zero (neg_ne_zero.2 (sf i).1))⟩⟩, lie, singleSubmodule ρ lie (fun i =>
    ⟨(P.mem i).2.1, by rw [(val i).1]; exact matrixSumApply i, by rw [(val i).2]; exact fun p q => matrixSumApply i q p⟩) z' top, sk, fun x b => xEqZero_2 pt (ext_of_mulVec_single
    fun l => (PullBindCondition.gen P (LinearMap.ker (ad D.L ℂ x).mulVecLin) (fun x u y v => ?_) (fun σ i => ?_) _).trans (zero_mulVec _).symm),
    ran m0 fun i x u => ⟨(m1 _ x (m0 i).1 u :), (m1 _ x (m0 i).2 u :)⟩, fun X u => (mem_lowerBounds.1 l.2 (V.map ρ) ⟨?_, fun i _ => ⟨⟨_, (hV _).2 fun σ => (valuationSubringValuation σ).imp_right fun y =>
    (y i).1, (val i).1.trans (rangeMeasure i).symm⟩, _, (hV _).2 fun σ => (valuationSubringValuation σ).imp_right fun y => (y i).2, (val i).2.trans
    (congrArg _ (rangeMeasure i).symm)⟩⟩ u).imp fun x y =>
    ⟨y.2, (hV x).1 y.1⟩, fun σ x => ?_⟩, fun σ => (dq σ).imp fun q e => by simp [natDegreeNeEval_2, e, diagonalIdentity_8], fun i => ?_⟩
  · simp only [star_prod, star_zpow₀, star_inv₀, star_neg, show ∀ i, star (P.c i) = P.c i from fun i => (sf i).2.1]
  · rw [LinearMap.mem_ker, mulVecLin_apply] at u v ⊢
    rw [Lie.colIdentity, arithmeticEqMvPolynomial, u, v, valueEqZero, zero_mulVec, mulVec_zero, add_zero]
  · have : σ ∘ (ad D.L ℂ (σ.symm ∘ x) *ᵥ P.e i) = σ ∘ (0 : MatrixMvPolynomialCondition D.n ℂ) := congrArg (fun w : MatrixMvPolynomialCondition D.n ℂ => σ ∘ w) (kroneckerMapEqTrace _ (b σ.symm) i).1
    rwa [mulVecDotProductEq_6, xIdentity_37, submoduleInProof_50] at this
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, v, rfl⟩
    exact ⟨_, (hV _).2 fun σ => ((hV y).1 v σ).imp_right fun u => by rw [mulVecDotProductEq_6, lie, u]; simp, lie x y⟩
  · obtain ⟨q, e⟩ := dq σ
    ext p p'
    simp only [lie, e, ringHomEqSupport, Matrix.sub_apply, Matrix.smul_apply, diagonal_mul, mul_diagonal, smul_eq_mul]
    ring
  obtain ⟨p, p1, p2⟩ := w.expBound_6 i
  refine ⟨∑ p : s, (wt A ϖ p i).natAbs ^ 2, Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨⟨p, p1⟩, Finset.mem_univ _, by simp [p2]⟩,
    fun σ => ?_⟩
  have H : ρ (ad D.L ℂ (P.e i) *ᵥ P.f i) = diagonal fun p : s => (wt A ϖ p i : ℂ) := by
    rw [lie, (val i).1, (val i).2]; exact matrixEqDiagonal w.two w.ratFuncEqTop w.valuationLePow i
  have hBoundedDegreeIdentity_2 : LT.A.subalgebraInProof E (LT.A.B D.L (P.e i) (P.f i)) := .colIdentity (fun k => ((P.mem i).2.1 k).1) fun k => ((P.mem i).2.1 k).2
  rw [natDegreeNeEval_2, ← map_mul, traceIdentity_21]
  split_ifs with u
  · rw [← map_natCast σ, ← Int.cast_natCast]
    rcases u.symm.starIdentity cm with y | y
    · rw [show σ.symm ∘ (ad D.L ℂ (P.e i) *ᵥ P.f i) = ad D.L ℂ (P.e i) *ᵥ P.f i from hBoundedDegreeIdentity_2.congr y, H]; simp [pow_two]
    · rw [show σ.symm ∘ (ad D.L ℂ (P.e i) *ᵥ P.f i) = -(ad D.L ℂ (P.e i) *ᵥ P.f i) from
        (hBoundedDegreeIdentity_2.conj y).trans ((LT.A.triImpl P).mvPolynomialPolynomial_2 i), map_neg, neg_mul_neg, H]
      simp [pow_two]
  · rw [mulVecDotProductEq_6, lie, ((valuationSubringValuation _).resolve_left u i).1]; simp
theorem matrixContainsSpecialLinear (lv : CanonicalHeightsImpl) : LieColCondition := fun D J E r A P ϖ s col n hJImpl cm primeInProof w hn => by
  classical
  have pt : J ∈ pts D.L := connectedComponentIn_subset _ _ hJImpl
  have := cm.1
  have cr : ∀ (σ : valuationSubringArithmeticAction) i, (((-(σ (P.c i)).re)⁻¹ : ℝ) : ℂ) = (-σ (P.c i))⁻¹ := fun σ i => by
    rw [ofReal_inv, ofReal_neg, conj_eq_iff_re.1 ((PullBindCondition.pderivGt P cm σ).1 i).2.1]
  obtain ⟨ρ, R, dq, logBound_4⟩ := subringEqValuationSubring P hJImpl cm primeInProof w
  choose q dq using dq
  obtain ⟨K⟩ := toSubfieldFinBasis E
  obtain ⟨m, β, γ, f⟩ := existsMatrixFrame K s
  have st := fun a => LT.A.yMemSubmoduleMatrix cm (a := a)
  obtain ⟨α, a1, a2, a3⟩ := monicEqAlgebraMap K cm.2.1 st
  obtain ⟨F, _, hF⟩ := finiteDimensionalIffStar E
  obtain ⟨K'⟩ := toSubfieldFinBasis F
  have re : ∀ σ : valuationSubringArithmeticAction, ∀ x ∈ F, (σ x).im = 0 := fun σ x u =>
    conj_eq_iff_im.1 ((cm.2.2 σ x ((hF x).1 u).1).2.symm.trans (congrArg _ ((hF x).1 u).2))
  obtain ⟨x, x1, x2Impl⟩ := K'.mulEqSubmonoid (fun t => re _) (fun t => -(K'.s t α).im * (-1) ^ n (K'.s t)) fun t => mul_ne_zero
    (neg_ne_zero.2 fun u => cm.2.1.elim fun b y => y.2 (conj_eq_iff_im.1 ((K'.s t).injective ((cm.2.2 _ b y.1).2.trans
      (a3 (grpOver _) _ (conj_eq_iff_im.2 u) b y.1))))) (zpow_ne_zero _ (by norm_num))
  have algebraMapInl_3 := (hF x).1 x1
  have hE := fun p => (R.mem.2.2.2 p).1
  obtain ⟨ψ, hψ⟩ := K.sumIdentity_215 (mulMemE (mulMemE (M := βᴴ) (fun p q => st _ (f.submoduleInProof_8 q p)) (N := diagonal ((α * x) • fun p : s =>
    ∏ i, (-P.c i)⁻¹ ^ p.1 i)) fun p q => by
      rw [diagonal_apply]; split_ifs; exacts [mul_mem (mul_mem a1 algebraMapInl_3.1) (hE p), zero_mem _]) f.submoduleInProof_8)
  obtain ⟨a, ha⟩ := f.mulIdentity_172 (X := α • 1) fun p q => mul_mem a1 (by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _])
  choose ϱ hLamBound_3 using fun k => f.mulIdentity_172 (R.existsNeZeroInjective k)
  have matrixInProof_4 := singleIdentitySubringGt hLamBound_3
  have d0 : ∀ σ, I * (2 * n σ + 1 - 2 * q σ : ℝ) = I * (2 * n σ + 1) - 2 * natDegreeNeEval_2 ρ σ (comapIdentity J) ⟨0, w.z.1⟩ ⟨0, w.z.1⟩ := fun σ => by
    rw [dq]; simp; ring
  obtain ⟨z, castIdentity⟩ := f.existsMatrixOfReal_2 (X := fun σ => (I * (2 * n σ + 1 - 2 * q σ : ℝ)) • 1) (fun σ τ e => by
    rw [d0, d0, (hn τ σ).1 e, f.detEqFromCols (matrixInProof_4 _) σ, f.detEqFromCols (matrixInProof_4 _) τ, matrixSumMemEq f.submoduleInProof_8 e, matrixSumMemEq f.lamBinEntropy e]) fun σ => by
    rw [d0, d0, (hn σ (grpOver σ)).2 fun _ _ => rfl, f.isNonarchimedeanIff (show Q β (fun σ => natDegreeNeEval_2 ρ σ (comapIdentity J)) (matrixInProof_12 (∑ k, J k • matrixInProof_6 (ϱ k))) by
      rw [elimGt_2]; exact matrixInProof_4 _) σ, starIdentity_14]
    simp only [map_apply, star_sub, star_mul', star_add, star_star, star_ofNat, star_intCast, star_one,
      show star I = -I from conj_I]
    congr 1; push_cast; ring
  have hOneBound_26 : ∀ i, (((-(P.c i).re)⁻¹ : ℝ) : ℂ) ∈ E := fun i => Set.mem_of_eq_of_mem (cr (.refl ℂ) i) (inv_mem (neg_mem (PullBindCondition.subalgebraMatrixOfReal P cm i)))
  refine ⟨fun i => (-(P.c i).re)⁻¹, fun i => ⟨hOneBound_26 i, PullBindCondition.mvPolynomialPolynomial_3 P pt cm (.refl ℂ) i⟩, ρ, m, β, ϱ, ψ, a, z, ?_⟩
  simp only [show ∀ i, (((-(P.c i).re)⁻¹ : ℝ) : ℂ) = (-P.c i)⁻¹ from cr (.refl ℂ)]
  refine ⟨⟨R, (lv r A ϖ s col E 1 0 w (by simp [one_mem]) (by simp)).2.1⟩, ⟨K, γ, α, α * x, f.submoduleInProof_8, f.lamBinEntropy, f.factorialBoundIdentity, f.gb, hψ, ha, a1,
    mul_mem a1 algebraMapInl_3.1, a2, by rw [star_mul', a2, algebraMapInl_3.2, neg_mul], a3, fun σ p => ?_⟩, hLamBound_3, fun σ => ⟨⟨_, (castIdentity σ).trans (by
      rw [Matrix.smul_mul, Matrix.one_mul])⟩, ?_⟩, ?_⟩
  · have u : 0 < ∏ i, ((-(σ (P.c i)).re)⁻¹ * (-1) ^ P.μ σ i) ^ p.1 i := Finset.prod_pos fun i _ => zpow_pos (PullBindCondition.mvPolynomialPolynomial_3 P pt cm σ i) _
    have v : σ (∏ i, (-P.c i)⁻¹ ^ p.1 i) = (∏ i, (-(σ (P.c i)).re)⁻¹ ^ p.1 i : ℝ) := by
      simp only [map_prod, map_zpow₀, map_inv₀, map_neg, ofReal_prod, ofReal_zpow, cr]
    simp only [mul_zpow, Finset.prod_mul_distrib, ← _root_.zpow_mul, LT.M.prodEqSum_3, mul_comm (P.μ σ _)] at u
    obtain ⟨t, e⟩ := K'.evalEqFderiv σ
    have y : 0 < -(σ α).im * (-1) ^ n σ * (σ x).re := by
      rw [e x x1]
      rcases valuationSubringInProof.starIdentity (σ := K'.s t) (ρ := σ) cm fun b u v => (e b ((hF b).2 ⟨u, v⟩)).symm with y | y
      · rw [y α a1, (hn _ _).1 y]; exact x2Impl t
      · rw [y α a1, (hn _ _).2 y, zpow_sub_one₀ (by norm_num), _root_.zpow_neg, ← _root_.inv_zpow]
        simpa using x2Impl t
    rw [map_mul, map_mul, v, zpow_add₀ (by norm_num), ← mul_assoc I, re_mul_ofReal]
    refine (mul_pos y u).trans_eq ?_
    simp only [dotProduct, mul_re, mul_im, I_re, I_im, re σ x x1]
    ring
  · refine Q.congr (c := matrixInProof_12 (padicAlgCl_2 ϱ z J)) (X' := fun σ => I • ringHomEqSupport fun p : s => 2 * n σ + 1 - 2 * (p.1 ⬝ᵥ P.μ σ))
      (by rw [padicAlgCl_2, two_smul, map_add, map_add, elimGt_2]; exact ((matrixInProof_4 _).add (matrixInProof_4 _)).add castIdentity)
      (fun σ => ?_) σ
    rw [dq, ringHomEqSupport, ← diagonal_one, ← diagonal_smul, ← diagonal_smul, diagonal_add, diagonal_add]
    congr; funext p; simp; ring
  obtain ⟨N, inlInr_2, hN⟩ := logBound_4 ⟨0, P.aevalIff_3.2⟩
  have t := (PullBindCondition.pderivGt P cm (.refl ℂ)).2.isSl2TripleInProof w.two (fun i => (P.mem i).1) ⟨0, P.aevalIff_3.2⟩
  obtain ⟨N', e⟩ := LT.A.addIdentity_238 (L := D.L) (e := P.e ⟨0, P.aevalIff_3.2⟩) (f := P.f ⟨0, P.aevalIff_3.2⟩) rfl
    (t.lie_h_e_smul ℂ) ((t.lie_lie_smul_f ℂ).trans (neg_smul _ _).symm) t.e_ne_zero
  obtain ⟨t₀, u₀⟩ := K.evalEqFderiv (.refl ℂ)
  obtain ⟨T, hT⟩ : ∃ T : FlipCondition D.n ℚ, ∀ x y, (matrixZModIdentity ϱ x * matrixZModIdentity ϱ y).trace = x ⬝ᵥ matrixInProof_8 T *ᵥ y := ⟨of fun i j => (ϱ i * ϱ j).trace, fun x y => by
    simp only [matrixZModIdentity, Finset.sum_mul_sum, trace_sum, dotProduct, mulVec, Finset.mul_sum _ _ (x _)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm, trace_smul, ← ofRealIdentity_7, smul_eq_mul,
      show (matrixInProof_8 (ϱ i * ϱ j)).trace = matrixInProof_8 (of fun i j => (ϱ i * ϱ j).trace) i j from (Rat.cast_sum _ _).symm]
    ring⟩
  let M : ℕ := ∑ t, if valuationSubringInProof E (K.s t).symm (.refl ℂ) then N else 0
  have M0 : 0 < M := Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨t₀, Finset.mem_univ _, by
    rwa [if_pos (show valuationSubringInProof E (K.s t₀).symm (.refl ℂ) from fun b u _ => (K.s t₀).symm_apply_eq.2 (u₀ b u))]⟩
  have b : ∀ x y, toBilin' (matrixInProof_8 (T - (M / (N' + 4 : ℕ) : ℚ) • isKillingDistinct D.L ℚ)) x y =
      (matrixZModIdentity ϱ x * matrixZModIdentity ϱ y).trace - (M / (N' + 4 : ℕ) : ℚ) * (x ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ y) := fun x y => by
    rw [toBilin'_apply', hT, matrixIdentity_331, sub_mulVec, dotProduct_sub, ← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec]
    congr; ext; simp [matrixInProof_8, isKillingDistinct]
  have li := fun x y => f.ext (matrixInProof_4 _) (((matrixInProof_4 x).mul (matrixInProof_4 y)).intermediateFieldGt ((matrixInProof_4 y).mul (matrixInProof_4 x))) fun σ => mulIdentity_227 R σ x y
  refine ⟨M / (N' + 4 : ℕ), by positivity, fun x => sub_eq_zero.1 ((b x x).symm.trans (LinearMap.congr_fun (LT.A.diagonalEqZero (L := D.L)
    (fun x u v => ?_) P (fun x y => by rw [b, b, trace_mul_comm, traceIdentityTraceMulCommEq]) (fun σ x u => LinearMap.ext fun y => ?_)
    (o := ⟨0, P.aevalIff_3.2⟩) ?_ x) x))⟩
  · rw [b, b, LT.A.fderivIdentityEvalEq, LT.A.fderivIdentityEvalEq, li, li, vecMulTransposeDotProductMulVecEq, sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc, trace_mul_comm,
      mul_assoc, mul_assoc]
    ring
  · have := congrArg σ (LinearMap.congr_fun u (σ.symm ∘ y))
    rw [toBilin'_apply', ← matrixIdentity_169] at this
    rw [toBilin'_apply']
    simpa only [dotProduct, map_sum, map_mul, Function.comp_apply, RingEquiv.apply_symm_apply, LinearMap.zero_apply,
      map_zero] using! this
  · rw [b, e, LT.A.fderivIdentityEvalEq, f.trace ((matrixInProof_4 _).mul (matrixInProof_4 _)), Finset.sum_congr rfl fun t _ => hN (K.s t), Rat.cast_div,
      Rat.cast_natCast, Rat.cast_natCast, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (by omega))]
    simp [M]
end PureShimura.MinusculeWeights.S
