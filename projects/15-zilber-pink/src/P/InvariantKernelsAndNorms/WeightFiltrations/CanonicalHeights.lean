import P.InvariantKernelsAndNorms.RootOfUnityAverages.OfRealHomEvalEqProdRoots
import P.InvariantKernelsAndNorms.WeightFiltrations.ReprMulVecInjective
import Mathlib.Analysis.Complex.PhragmenLindelof

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.H
open Matrix Complex Filter Topology
open W (idealEqLog matrixInProof_6 aevalIff_2 DenMatrixCondition SecNilIsNilpotentSecData subgroupRingAut)
open AutomorphicForms (cardEqT kroneckerMapEqTrace adjoinEqA BasisAevalIdentityCondition StarCastGtCondition Bd LinearIndependentEvalCondition)
open N (IsUnitCondition ComapIdentitySubmoduleCondition)
open N.AddEqOfEqSubTransposePowTheory (submonoidInProof_3 ElimSubmonoidCondition subalgebraInProof_14 subalgebraIffAnalyticAt)
open AutomorphicForms.Y (epsilonEpsilonSpec epsilonSpecOfReal matrixEqExp trdegIdentity mulIdentity_6 subringExt_2 castGtIdentity_2 oneIdentity_12 castGtMembership_2 yIdentity_3 analyticAtGt gam)
open AutomorphicForms.P (valuationSubringValuation mulEqArithmeticAction mvPolynomialEqSum)
open U
open scoped N.endInProof

theorem matrixIdentity_203 {F : ℂ → ℂ} {A M : ℝ} {e : ℕ} (d : ∀ ζ : ℂ, 0 ≤ ζ.im → DifferentiableAt ℂ F ζ)
    (g : ∀ ζ : ℂ, 0 ≤ ζ.im → ‖F ζ‖ ≤ A * (1 + ‖ζ‖) ^ e) (b : ∀ s : ℝ, ‖F s‖ ≤ M) : ‖F I‖ ≤ M := by
  have q : ∀ w : ℂ, 0 ≤ w.re → 0 ≤ w.im → 0 ≤ ((2⁻¹ : ℝ) * (w * w)).im := fun w a b => by
    rw [im_ofReal_mul, mul_im]; nlinarith [mul_nonneg a b]
  have := PhragmenLindelof.quadrant_I (f := fun w => F ((2⁻¹ : ℝ) * (w * w))) (C := M) (z := 1 + I)
    (DifferentiableOn.diffContOnCl fun w m => by
      rw [closure_reProdIm, closure_Ioi] at m
      exact ((d _ (q w m.1 m.2)).comp w (f := fun w : ℂ => (2⁻¹ : ℝ) * (w * w)) (by fun_prop)).differentiableWithinAt)
    ⟨1, one_lt_two, e, Asymptotics.IsBigO.of_bound |A| (eventually_inf_principal.2 (.of_forall fun w m => by
      rw [Real.rpow_one, Real.exp_nat_mul, Real.norm_of_nonneg (by positivity)]
      refine (g _ (q w (le_of_lt m.1) (le_of_lt m.2))).trans (mul_le_mul (le_abs_self A) (pow_le_pow_left₀ (by positivity) ?_ e)
        (by positivity) (abs_nonneg A))
      rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by norm_num)]
      linarith [Real.quadratic_le_exp_of_nonneg (norm_nonneg w), norm_nonneg w]))⟩
    (fun s _ => by simpa only [ofReal_mul] using b (2⁻¹ * (s * s)))
    (fun s _ => by
      rw [show ((2⁻¹ : ℝ) : ℂ) * (s * I * (s * I)) = (-(2⁻¹ * (s * s)) : ℝ) by push_cast; linear_combination 2⁻¹ * s * s * I_mul_I]
      exact b _) (by simp) (by simp)
  rwa [show ((2⁻¹ : ℝ) : ℂ) * ((1 + I) * (1 + I)) = I by push_cast; linear_combination 2⁻¹ * I_mul_I] at this

variable {D : Dt} {x h : MatrixMvPolynomialCondition D.n ℝ} {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} {k M : ℕ} {P : memPts D.n} {T : ℝ}
theorem arithmeticActionLeR (T : ℝ) (M0 : 0 < M) : ∃ R, ∀ x P, MatrixEncardCondition D x P T → ∃ γ ∈ D.subMembership M, ‖arithmeticAction γ x‖ ≤ R := by
  by_cases t : 2 ≤ T
  swap
  · exact ⟨0, fun x P s => absurd s.2.1 t⟩
  have M1Impl : (0 : ℤ) < M := by exact_mod_cast M0
  obtain ⟨S, -, h⟩ := idealInclusion le_rfl t (A := {p : MatrixMvPolynomialCondition D.n ℝ × memPts D.n // MatrixEncardCondition D p.1 p.2 T}) (·.1.1) (·.1.2) (·.2)
    (fun a (i : Fin D.n × Fin D.n) => ((a.1.2.1 i.1 i.2 % M : ℤ) : ℝ)) (N := fun _ => M) (fun _ => M.cast_nonneg) fun a i => by
      exact_mod_cast (abs_of_nonneg (Int.emod_nonneg _ M1Impl.ne')).trans_le (Int.emod_lt_of_pos _ M1Impl).le
  refine ⟨∑ a ∈ S, ∑ i, T ^ (D.n + eeImpl D.n) * ‖elimInProof_5 a.1.2 i‖, fun x P s => ?_⟩
  obtain ⟨a, m, g, e⟩ := h ⟨(x, P), s⟩
  refine ⟨_, Subgroup.subset_closure ⟨canonicalHeightsMulNonneg g, fun p q => ?_⟩, le_trans ?_ (Finset.single_le_sum
    (f := fun a : {p : MatrixMvPolynomialCondition D.n ℝ × memPts D.n // MatrixEncardCondition D p.1 p.2 T} => ∑ i, T ^ (D.n + eeImpl D.n) * ‖elimInProof_5 a.1.2 i‖) (fun _ _ => by positivity) m)⟩
  · rw [Units.val_mul, ← P.mul_inv, ← sub_mul, mul_apply]
    exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_right (Int.ModEq.dvd (Int.cast_injective (aEqB_37 ⟨_, rfl⟩ ⟨_, rfl⟩ (e (p, k)))).symm) _
  rw [← (elimInProof_5 a.1.2).sum_repr (arithmeticAction _ x)]
  refine norm_sum_le_of_le _ fun i _ => (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (congrArg abs (elimIdentity_37 x i)).trans_le (differentiableOnIdentity t (s.isTranscendenceBasisEqTrdeg le_rfl ((negMulNegMulAssocLe (L.yMemPts s.1)).trans (powBoundInProof_40 le_rfl t)) i) le_rfl)
theorem arithmeticActionIdentity_114 (h : D.subringInProof_4 M k f) {γ} (i : γ ∈ D.subMembership M) (m : x ∈ D.X) : idealEqLog D k f (arithmeticAction γ x) = idealEqLog D k f x :=
  arithmeticActionIdentity_17 (canonicalHeightsMulNonneg i) m (by rw [h.2 γ i x m, norm_mul, norm_pow]; rfl)
theorem cBound_40 (T : ℝ) (M0 : 0 < M) (h : D.subringInProof_4 M k f) : ∃ C, ∀ x P, MatrixEncardCondition D x P T → idealEqLog D k f x ≤ C := by
  obtain ⟨R, r⟩ := arithmeticActionLeR (D := D) T M0
  obtain ⟨A, e, b⟩ := h.1.2
  refine ⟨|A| * (1 + R) ^ e, fun x P s => ?_⟩
  obtain ⟨γ, i, l⟩ := r x P s
  have m := AutomorphicForms.P.arithmeticActionMembership (canonicalHeightsMulNonneg i) s.1
  exact (arithmeticActionIdentity_114 h i s.1).ge.trans ((filterLeB m).trans ((b _ m).trans (mul_le_mul (le_abs_self A)
    (pow_le_pow_left₀ (by positivity) (by linarith) e) (by positivity) (abs_nonneg A))))
theorem cardPos_2 (s : MatrixEncardCondition D x P T) {Z : MatrixMvPolynomialCondition D.n ℝ} {ρ : ℝ} (z : 𝐐[D, x] Z Z ≤ ρ) (m : matrixZModEqEval Z *ᵥ x ∈ D.X) :
    MatrixEncardCondition D (matrixZModEqEval Z *ᵥ x) P ((1 + 8 * (D.n * (1 + ρ) ^ 2)) * T) := by
  have C := addBound_2 s.1
  have ackBound_4 := (C.valueNonneg_12 Z).trans z
  have n0 : (0 : ℝ) ≤ D.n := D.n.cast_nonneg
  have t := s.2.1
  have mvPolynomialInProof := negMulNegMulAssocLe (L.yMemPts s.1)
  have k1Impl := (C.mvPowerSeriesDvdDiagonal Z x).trans (mul_le_mul z mvPolynomialInProof (C.valueNonneg_12 x) ackBound_4)
  have k2Impl := (C.mvPowerSeriesDvdDiagonal Z _).trans (mul_le_mul z k1Impl (C.valueNonneg_12 _) ackBound_4)
  have k3 := C.addIdentity_46 (x + ⁅Z, x⁆) ((2⁻¹ : ℝ) • ⁅Z, ⁅Z, x⁆⁆)
  rw [← addIdentity_202, N.A.matrixIdentity_39] at k3
  refine ⟨m, by nlinarith [mul_nonneg n0 (sq_nonneg (1 + ρ))], fun i => (aevalIdentity_5 C _ _).trans (mul_le_mul ?_ (s.2.2 i) (C.valueNonneg_12 _)
    (by positivity))⟩
  linarith [C.addIdentity_46 x ⁅Z, x⁆, mul_nonneg ackBound_4 n0, mul_nonneg ackBound_4 (mul_nonneg ackBound_4 n0)]
theorem normLeC_21 (T ρ : ℝ) (M0 : 0 < M) (h : D.subringInProof_4 M k f) : ∃ C, ∀ x P (a : D.IsCompactIndLinearIndependentYData) c (s : ℝ), MatrixEncardCondition D x P T →
    (∀ j, 𝐐[D, x] (cardIdentity_2 (a.N j)) (cardIdentity_2 (a.N j)) ≤ ρ) → ‖TopIsAlgebraicCondition a c k f x s‖ ^ 2 * cardEqT D x ^ k ≤ C := by
  obtain ⟨C, b⟩ := cBound_40 ((1 + 8 * (D.n * (1 + D.n ^ 2 * ((2 * M) ^ 2 * |ρ|)) ^ 2)) * T) M0 h
  refine ⟨C ^ 2, fun x P a c s S q => ?_⟩
  have M1Impl : (0 : ℝ) < 2 * M := by positivity
  obtain ⟨γ, g1, g2, continuousLinearMapInProof⟩ := gam auImpl a M fun j => ⌊s * c j / (2 * M)⌋
  have t := traceEqSum_2 a (fun j => s * c j - ⌊s * c j / (2 * M)⌋ * (2 * M)) S.1 1
  have t' := (mulIdentity_6 auImpl S.1 (lieInProof_4 _ _ _) t (mulEqArithmeticAction g2).1).1 ((mulEqArithmeticAction g2).2.2 _ t.1)
  rw [show adjoinEqA D γ * G a _ _ = G a c s by
    rw [continuousLinearMapInProof, G, G, ← (auImpl D).2.1]
    exact congrArg (fun z => D.e2 (a.subringExt z)) (funext fun j => by simp only [comapIdentity, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring)] at t'
  have e := normEqPow_4 (f := f) (k := k) S.1 t'
  rw [ofReal_im, mul_zero, ofReal_zero, mul_zero, normIdentity_24, arithmeticActionIdentity_114 h g1 t.1] at e
  refine e.trans_le (pow_le_pow_left₀ valueNonneg_88 (b _ P (cardPos_2 S ?_ t.1)) 2)
  have m : (a.m : ℝ) ≤ D.n := by exact_mod_cast (by simpa using a.ind.fintype_card_le_finrank : a.m ≤ D.n)
  rw [one_smul]
  refine ((addBound_2 S.1).matrixLeCard_4 (A := (2 * M) ^ 2 * |ρ|) fun j _ => ?_).trans (by rw [Finset.card_fin]; gcongr)
  rw [N.A.matrixIdentity_39]
  exact mul_le_mul (pow_le_pow_left₀ (Int.sub_floor_div_mul_nonneg _ M1Impl) (Int.sub_floor_div_mul_lt _ M1Impl).le 2)
    ((q j).trans (le_abs_self ρ)) ((addBound_2 S.1).valueNonneg_12 _) (sq_nonneg _)
variable (hx : x ∈ D.X)
include hx
theorem normBoundInProof_61 {a : D.IsCompactIndLinearIndependentYData} {c : MatrixMvPolynomialCondition a.m ℝ} (T : ∀ ζ : ℂ, 0 ≤ ζ.im → ∃ y, ComapIdentitySubmoduleCondition D (G a c ζ) x y) (hf : f ∈ D.castGtDet) :
    ∃ (A : ℝ) (e : ℕ), ∀ ζ : ℂ, 0 ≤ ζ.im → ‖TopIsAlgebraicCondition a c k f x ζ‖ ≤ A * (1 + ‖ζ‖) ^ e := by
  obtain ⟨-, A, e, hA⟩ := hf
  obtain ⟨C, _, c1, -⟩ := (distBound_5 D).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (c1 _ mvPolynomialEqSum).2.2.2.2
  obtain ⟨B, b, constantZeroImpl, hB⟩ := AutomorphicForms.Y.castGtNonneg a distBound_5
  have g0Impl := valuePos_19 hx
  refine ⟨|A| * (1 + C * (B * (1 + ‖comapIdentity c‖) ^ b) ^ 2 / cardEqT D x) ^ e / cardEqT D x ^ k, b * 2 * e, fun ζ z => ?_⟩
  obtain ⟨y, t⟩ := T ζ z
  have k1Impl := toSubmoduleBound_2 hx T le_rfl (mul_nonneg zero_le_two z)
  rw [ofReal_zero, mul_zero, normIdentity_24] at k1Impl
  have k2Impl : ‖TopIsAlgebraicCondition a c k f x ζ‖ * cardEqT D x ^ k ≤ ‖f y‖ := (abs_le_of_sq_le_sq' (by
    rw [mul_pow, ← normEqPow_4 hx t]
    exact mul_le_mul_of_nonneg_left ((pow_le_of_le_one (by positivity) (pow_le_one₀ g0Impl.le (oneBound_33 hx)) two_ne_zero).trans
      (pow_le_pow_left₀ g0Impl.le k1Impl k)) (sq_nonneg _)) valueNonneg_88).2.trans (filterLeB t.1)
  have k3 := (hB (ζ • comapIdentity c) x hx).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show 1 + ‖ζ • comapIdentity c‖ ≤ (1 + ‖comapIdentity c‖) * (1 + ‖ζ‖) by rw [norm_smul]; linarith [norm_nonneg ζ, norm_nonneg (comapIdentity c)]) b) constantZeroImpl)
  have k4 : ‖y‖ ≤ C * (B * (1 + ‖comapIdentity c‖) ^ b) ^ 2 / cardEqT D x * (1 + ‖ζ‖) ^ (b * 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ g0Impl, pow_mul, mul_assoc, ← mul_pow, mul_assoc, ← mul_pow]
    refine (mul_le_mul_of_nonneg_left k1Impl (norm_nonneg y)).trans ?_
    rw [← c3Impl hx t, ← mul_assoc]
    exact mul_le_mul (c1 y t.1).2.2.1 (pow_le_pow_left₀ (norm_nonneg _) k3 2) (sq_nonneg _) C0
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_assoc, pow_mul _ _ e, ← mul_pow]
  exact k2Impl.trans ((hA y t.1).trans (mul_le_mul (le_abs_self A) (pow_le_pow_left₀ (by positivity) (by
    linarith [one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg ζ) : (1 : ℝ) ≤ 1 + ‖ζ‖) (n := b * 2)]) e) (by positivity) (abs_nonneg A)))
open L Finset in
theorem existsSubmoduleDual (m : h ∈ D.pp x) : ∃ (s : ℕ) (τ : Fin s → ℝ) (κ : Fin s → MatrixMvPolynomialCondition D.n ℝ) (Y : MatrixMvPolynomialCondition D.n ℝ), Lie.subringInProof_4 D.L x h τ κ ∧
    ad D.L ℝ (∑ j, κ j) *ᵥ Y = Y ∧ D.subringInProof_7 (I • comapIdentity Y) x (NormedSpace.exp (ad D.L ℝ h) *ᵥ x) ∧
      ∀ σ : ℝ, 0 ≤ σ → ∃ y, D.subringInProof_7 (I • comapIdentity (σ • Y)) x y := by
  obtain ⟨s, e, l, -, t3Impl, o', t2⟩ := specInProof_9 D x hx h m
  have p := yMemPts hx
  have o : MatrixDecData D.L x e := ⟨o'.mvPolynomialNeAeval, o'.sumMemSubmodule_2, o'.sl2⟩
  obtain rfl : h = HsImpl D.L x e l := t2.trans (sum_congr rfl fun i _ => by rw [fderivEqZero, smul_smul, mul_comm]; rfl)
  refine ⟨s, l, fun a => fderivEqZero D.L x (e a), ∑ i, (-2 * (Real.exp (l i) - 1)) • e i, ⟨rfl, fun a => ⟨(t3Impl a).1, fun z => (t3Impl a).2 ?_,
    lieIff_5.2 (mulVecSmulColIdentity p _), ?_⟩, fun a a' d => ⟨?_, ?_⟩, fun ε => ?_⟩, ?_, ?_, fun σ z => ?_⟩
  · rw [← o.coeffEqConstantCoeff a, z, valueEqZero, zero_mulVec]
  · rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, o.matrixIdentity_750 p, mulVec_sub, o.coeffEqConstantCoeff, o.matrixIdentity_707 p, mulVec_sub, mulVec_neg, o.coeffEqConstantCoeff,
      o.matrixIdentity_707 p, neg_neg]
  · have := o.prodMemF p (Pi.single a 1) (Pi.single a' 1)
    rwa [singleIdentity_93, singleIdentity_93] at this
  · rw [Lie.colIdentity, Lie.colIdentity, o.matrixIdentity_750 p, mulVec_sub, o.coeffIdentity_3 d, o.matrixEqZero_122 p d, sub_self]
  · have := o.powEqZero_17 p (ε := fun a => ((ε a : ℤ) : ℝ)) fun a => by rcases Int.units_eq_one_or (ε a) with q | q <;> simp [q]
    simpa only [HsImpl, Int.cast_smul_eq_zsmul, Units.smul_def] using this
  · have := o.hasDerivAtGtMul fun _ => 1
    simp only [HsImpl, one_smul] at this
    simp only [mulVec_sum, mulVec_smul, this]
  · obtain ⟨c⟩ := mulEqOneCommMatrix (matrixPosDef p) ((mulVecSumSumNegDistrib (e := e) p l).sym p)
    have a := o.eNNRealIdentity p _ c Real.exp
    simp only [← (expIdentity_7 c).1, Real.exp_neg, Real.exp_zero, one_smul] at a
    convert logSym D _ e (fun i => Real.exp (l i)) x hx o' fun i => Real.exp_pos _ using 1
    rw [a, y0Impl, sub_add_eq_add_sub, add_sub_assoc, ← sum_sub_distrib]
    exact congrArg _ (sum_congr rfl fun i _ => by rw [show N.polynomialMvPolynomial D x = matrixInProof_21 D.L x from rfl]; module)
  · rw [show σ • ∑ i, (-2 * (Real.exp (l i) - 1)) • e i = ∑ i, (-2 * (1 + σ * (Real.exp (l i) - 1) - 1)) • e i from
      smul_sum.trans (sum_congr rfl fun i _ => by module)]
    exact ⟨_, logSym D _ e (fun i => 1 + σ * (Real.exp (l i) - 1)) x hx o' fun i => by
      linarith [mul_nonneg z (sub_nonneg.2 (Real.one_le_exp (t3Impl i).1.le))]⟩
omit hx

theorem canonicalHeights_10 (algebraMapInProof_10 : MatrixConditionLieCondition) : FinrankAddSubgroupCondition := fun D T M k f M0 hf => by
  obtain ⟨c₀, -, algebraMapInProof_10⟩ := algebraMapInProof_10 D.n
  obtain ⟨C, b⟩ := normLeC_21 T (T ^ c₀) M0 hf
  refine ⟨√(C * ((2 ^ (D.n * 2)) ^ 2) ^ k), fun y x h S => Real.le_sqrt_of_sq_le ?_⟩
  obtain ⟨P, -, -, -, K, -⟩ := elimEqInl S
  have hx := K.1
  obtain ⟨s, τ, κ, Y, F, e, t, u⟩ := existsSubmoduleDual hx S.pt.2.2.1
  obtain ⟨a, a1, a2⟩ := (algebraMapInProof_10 D le_rfl T 1 y x h s τ κ one_pos S F).2.2.1
  obtain ⟨c, rfl⟩ : ∃ c, Yv a c = Y := (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((a1.top Y).1 e)
  replace t : ComapIdentitySubmoduleCondition D (G a c I) x y := by rw [G, subringExtEqMatrix, S.pt.2.2.2]; exact t
  replace u : ∀ ζ : ℂ, 0 ≤ ζ.im → ∃ y, ComapIdentitySubmoduleCondition D (G a c ζ) x y := fun ζ z => existsElimMulComm hx (by
    rw [G, subringExtEqMatrix, show (I * ζ.im) • comapIdentity (Yv a c) = I • comapIdentity (ζ.im • Yv a c) from funext fun i => by simp [comapIdentity, mul_assoc]]
    exact u _ z)
  obtain ⟨A, e, g⟩ := normBoundInProof_61 (k := k) hx u hf.1
  have g0Impl := valuePos_19 hx
  have mvPolynomialInProof := fun s => b x P a c s K fun j => matrixIdentity_37 x _ ▸ a2 j
  have k1Impl := pow_le_pow_left₀ (norm_nonneg _) (matrixIdentity_203 (M := √(C / cardEqT D x ^ k))
    (fun ζ z => (u ζ z).elim fun _ t => (analyticAtInProof_16 hx t hf.1.1).differentiableAt) g fun s =>
      Real.le_sqrt_of_sq_le ((le_div_iff₀ (by positivity)).2 (mvPolynomialInProof s))) 2
  have C0 : 0 ≤ C := le_trans (by positivity) (mvPolynomialInProof 0)
  rw [Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)] at k1Impl
  have k2Impl := normBoundInProof_29 hx (S := {ζ | 0 ≤ ζ.im}) u (u := I * (2 * I.im : ℝ)) (v := I) (t := 2⁻¹) (by norm_num) (by norm_num) fun r m => by
    have m : r.im < 0 := not_le.1 m
    have k := norm_add_le (I - r) I
    have k' := (le_abs_self _).trans (abs_im_le_norm (I - r))
    rw [sub_im, I_im] at k'
    rw [norm_I] at k
    rw [show I * (2 * I.im : ℝ) - r = I - r + I by rw [I_im]; push_cast; ring]
    linarith
  rw [inv_pow, inv_mul_le_iff₀ (by positivity)] at k2Impl
  have k3 := matrixZModEqCastRingHom hx t
  have tendstoGtAtTop : 0 ≤ matrixZMod D y x := div_nonneg (mul_pos (valuePos_19 t.1) g0Impl).le (sq_nonneg _)
  have k4 : ‖MatrixRootCondition a c x (I * (2 * I.im : ℝ))‖ * matrixZMod D y x ≤ cardEqT D x * (2 ^ (D.n * 2)) ^ 2 :=
    le_of_mul_le_mul_right (by
      rw [mul_assoc, k3, mul_left_comm, mul_assoc, ← mul_pow, ← sq]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) k2Impl 2) g0Impl.le) (pow_pos (norm_pos_iff.2 (valueNeZero_69 hx t)) 2)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← normEqPow_4 hx t, mul_assoc, ← mul_pow]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) k4 k) (sq_nonneg _)).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right k1Impl (by positivity)

end PureShimura.InvariantKernel.H
