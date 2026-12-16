import P.PadicFrobeniusMethod.FrobeniusEigenvalues.StarRingEndIsUltrametricDist
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.TendstoPiNhdsPadic
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.LagrangeMemOfMemErase

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomialImpl.A
open Matrix Finset Filter Topology PureShimura.SpecialPointFrobenius PureShimura.L Polynomial Complex
open PadicFrobenius (DetTopCondition_2 DetTopCondition)
open PadicFrobenius.H (cardEqNatDegree idealSpan_3)
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction Eqv)

variable {n : ℕ} {U : CoeffConstantZeroCondition n}
theorem integralBoundBound (σ : valuationSubringArithmeticAction) {v : MatrixMvPolynomialCondition n ℂ} (h : v ∈ integralBound U) : σ ∘ v ∈ integralBound U := toCMemIntegralBound.2 fun φ => toCMemIntegralBound.1 h (φ ∘ₗ (subringMonomial σ).toLinearMap)
theorem comapIdentityMemIntegralBound {x : MatrixMvPolynomialCondition n ℝ} : comapIdentity x ∈ integralBound U ↔ x ∈ submoduleInProof_2 U := ⟨fun h => toRMemSubmodule.2 fun φ => toCMemIntegralBound.1 h (φ ∘ₗ reLm.restrictScalars ℚ),
  fun h => toCMemIntegralBound.2 fun φ => toRMemSubmodule.1 h (φ ∘ₗ ofRealHom.toRatAlgHom.toLinearMap)⟩
theorem integralBoundLeLinearMap {W : subringInProof_5 n ℂ} (h : ∀ a ∈ U, polynomialMvPolynomial_3 ℂ a ∈ W) : integralBound U ≤ W := Submodule.span_le.2 (Set.forall_mem_image.2 h)
theorem rangeIff_3 {δ : FlipCondition n ℚ} {b : ℂ} : b ∈ cardEqNatDegree δ ↔ b ∈ rtImpl δ := PadicFrobenius.H.aevalIff_27.trans (mem_rootSet_of_ne (PadicFrobenius.H.algebraicIndependentIff_2 δ)).symm
theorem rel {ι : Type} [Fintype ι] {δ : FlipCondition n ℚ} {k : Top.dualNumber} {wt : ℂ → ℤ} {q : ℕ} {w : MatrixSubmoduleArithmeticAction q} {Q : ℚ[X]} {u : ℕ → FlipCondition n ℤ}
    (hr : ∀ b ∈ rtImpl δ, b ∈ k ∧ ‖b‖ = 1) (f : submoduleMatrix_2 k w.σ) (toNNRealSubmodule : ¬ q ∣ 3) (h3 : expSym 3 (u 3) 1)
    (h1 : ∀ b ∈ rtImpl δ, ‖aeval b Q‖ = 1 ∧ w.ν (aeval b Q) = w.ν q ^ wt b)
    (h2 : ∀ M, 0 < M → M.Coprime q → Eqv q M (aeval δ Q) (SubgroupZModCondition.isAlgebraicIff (u M))) (b : ι → ℂ) (hb : ∀ i, b i ∈ rtImpl δ) (m : ι → ℤ) :
    ((∀ σ : valuationSubringArithmeticAction, ∑ i, m i * wt (σ (b i)) = 0) → ∏ i, aeval (b i) Q ^ m i = 1) ∧
      ∀ t, 0 < t → (∏ i, aeval (b i) Q ^ m i) ^ t = 1 → ∀ σ : valuationSubringArithmeticAction, ∑ i, m i * wt (σ (b i)) = 0 := by
  classical
  have q0 := w.ν.pos (Nat.cast_ne_zero.2 w.hp.1.ne_zero : (q : ℂ) ≠ 0)
  have e : ∀ σ : valuationSubringArithmeticAction, σ (∏ i, aeval (b i) Q ^ m i) = ∏ i, aeval (σ (b i)) Q ^ m i := fun σ => by simp only [map_prod, map_zpow₀, polynomialIdentity_3]
  have v : ∀ σ : valuationSubringArithmeticAction, w.ν (σ (∏ i, aeval (b i) Q ^ m i)) = w.ν q ^ ∑ i, m i * wt (σ (b i)) := fun σ => by
    rw [e]
    induction (univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert i S a ih => rw [prod_insert a, sum_insert a, map_mul, ih, zpow_add₀ q0.ne', map_zpow₀, (h1 _ (onePointSubfield_5 σ (hb i))).2,
        ← _root_.zpow_mul, mul_comm (m i)]
  have y := aevalIdentity_140 (wt := 0) (u := fun _ => u) (fun b m => ⟨(hr b m).1, (hr b m).2, rfl⟩) (fun _ _ => h3) w toNNRealSubmodule f (fun b m => (h1 b m).1) h2
  refine ⟨fun h => kroneckerMapEqTrace (mem_algebraicClosure_iff.1 (prod_mem fun i _ => zpow_mem (IntermediateField.adjoin_simple_le_iff.2
    (mem_algebraicClosure_iff.2 ⟨_, mem_rootSet.1 (hb i)⟩) (IntermediateField.algebra_adjoin_le_adjoin _ _
      (aeval_mem_adjoin_singleton ℚ _))) _)) (fun r p => ?_) (fun σ => by simp [e, fun i => (h1 _ (onePointSubfield_5 σ (hb i))).1, -map_prod])
    fun z => prodLeR (valuationLePow_4 z) (z.ν.nonneg _) fun i => powLeR_2 (valuationLePow_4 z) ((y 3 z fun x => toNNRealSubmodule x.symm.dvd).2 _ (hb i)).2 _, fun t t0 h σ =>
      (zpow_eq_one_iff_right₀ q0.le (valuationLePow_4 w).ne).1 ((v σ).symm.trans (oneIdentity_26 t0.ne' (by rw [← map_pow, h, map_one])))⟩
  rcases eq_or_ne r q with rfl | x
  · exact ⟨w, fun σ => by rw [v, h, zpow_zero]⟩
  · exact (mvPolynomialMemR p).imp fun z _ σ => by rw [e]; simp [map_prod, fun i => ((y r z x).2 _ (onePointSubfield_5 σ (hb i))).1]

variable {D : Dt} {𝔱 : CoeffConstantZeroCondition D.n} {x : MatrixMvPolynomialCondition D.n ℝ} {δ : FlipCondition D.n ℚ}
theorem existsSetHasMaximalIffNoetherianCen {U : CoeffConstantZeroCondition D.n} (h : x ∈ D.X) (m : x ∈ submoduleInProof_2 U) (a : U ≤ D.cenImpl U) : ∃ 𝔱, DetTopCondition_2 D 𝔱 x ∧ U ≤ 𝔱 := by
  obtain ⟨M, ⟨l, c⟩, z⟩ := set_has_maximal_iff_noetherian.2 inferInstance {W : CoeffConstantZeroCondition D.n | U ≤ W ∧ W ≤ D.cenImpl W} ⟨U, le_rfl, a⟩
  refine ⟨M, ⟨⟨h, fun a p b q => cenIff.1 (c q) a p ▸ zero_mem _, submoduleIff_2.2 l m⟩, fun b => ⟨fun p => cenIff.1 (c p), fun p =>
    (le_sup_left.eq_of_not_lt (z (M ⊔ ℚ ∙ b) ⟨l.trans le_sup_left, fun s hs => cenIff.2 fun t ht => ?_⟩)).ge
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b))⟩⟩, l⟩
  obtain ⟨s, hs', _, r, rfl⟩ := Submodule.mem_sup.1 hs
  obtain ⟨t, ht', _, r', rfl⟩ := Submodule.mem_sup.1 ht
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 r
  obtain ⟨r', rfl⟩ := Submodule.mem_span_singleton.1 r'
  simp [addIdentity_2, matrixMapSmulEq, add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, valueEqZero_5, mulVecDotProductEq b s, p s hs', p t ht',
    cenIff.1 (c hs') t ht']
theorem spanIdentity_17 (mt : DetTopCondition_2 D 𝔱 x) : integralBound (D.subDep x) = .span ℂ (Set.range fun σ : valuationSubringArithmeticAction => σ ∘ (I • comapIdentity x)) := by
  have c : ∀ U, x ∈ submoduleInProof_2 U → Submodule.span ℂ (Set.range fun σ : valuationSubringArithmeticAction => σ ∘ (I • comapIdentity x)) ≤ integralBound U := fun U h =>
    Submodule.span_le.2 (Set.forall_mem_range.2 fun σ => integralBoundBound σ (Submodule.smul_mem _ _ (comapIdentityMemIntegralBound.2 h)))
  refine le_antisymm (integralBoundLeLinearMap fun a h => (sInf_le (s := {U | D.Sub U ∧ x ∈ submoduleInProof_2 U})
    (a := 𝔱 ⊓ ((Submodule.span ℂ (Set.range fun σ : valuationSubringArithmeticAction => σ ∘ (I • comapIdentity x))).restrictScalars ℚ).comap
      ((Algebra.linearMap ℚ ℂ).compLeft _))
    ⟨fun a p b q => (mt.2 b).1 q.1 a p.1 ▸ zero_mem _, comapIdentityMemIntegralBound.1 ((Submodule.smul_mem_iff _ I_ne_zero).1 (algebraMapIdentity_4
      (V := .span ℂ (Set.range fun σ : valuationSubringArithmeticAction => σ ∘ (I • comapIdentity x))) (fun σ v h => ?_)
      (fun m h => ?_) (Submodule.subset_span ⟨1, rfl⟩)))⟩ h).2) (c _ (subDep_2 mt.1.1).2.2)
  · induction h using Submodule.span_induction with
    | mem _ h => obtain ⟨τ, rfl⟩ := h; exact Submodule.subset_span ⟨σ * τ, rfl⟩
    | zero => exact (_root_.funext fun _ => map_zero σ : σ ∘ (0 : MatrixMvPolynomialCondition D.n ℂ) = 0).symm ▸ zero_mem _
    | add a b _ _ p q => exact (_root_.funext fun _ => map_add σ _ _ : σ ∘ (a + b) = σ ∘ a + σ ∘ b) ▸ add_mem p q
    | smul c a _ p => exact (_root_.funext fun _ => map_mul σ _ _ : σ ∘ (c • a) = σ c • σ ∘ a) ▸ Submodule.smul_mem _ _ p
  · rw [show (Int.cast ∘ m : MatrixMvPolynomialCondition D.n ℂ) = comapIdentity (isAdicCompleteIdeal (zeroLocusGt m)) from _root_.funext fun i => by simp [comapIdentity, isAdicCompleteIdeal, zeroLocusGt]] at h ⊢
    exact comapIdentityMemIntegralBound.2 (submoduleMembership ⟨submoduleIff_8.1 (comapIdentityMemIntegralBound.1 (c _ mt.1.2.2 h)), h⟩)
theorem tor (mt : DetTopCondition_2 D 𝔱 x) (sp : SubmoduleLiftCondition D 𝔱 δ) : ∃ (ω : ℂ → MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] ℂ) (wt : ℂ → ℤ), ∀ b ∈ cardEqNatDegree δ, (∀ t ∈ integralBound 𝔱, ∀ v,
    idealSpan_3 ℂ δ *ᵥ v = b • v → ad D.L ℂ t *ᵥ v = ω b t • v) ∧ ∀ σ : valuationSubringArithmeticAction, ω b (σ.symm ∘ (I • comapIdentity x)) = wt (σ b) := by
  have : ∀ b ∈ cardEqNatDegree δ, ∃ ω : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] ℂ, ∀ t ∈ integralBound 𝔱, ∀ v, idealSpan_3 ℂ δ *ᵥ v = b • v → ad D.L ℂ t *ᵥ v = ω t • v := fun b m => by
    obtain ⟨z, z0, e⟩ := PadicFrobenius.H.idealSpanIdentity_3 m
    obtain ⟨φ, p⟩ := Module.Projective.exists_dual_eq_one ℂ z0
    refine ⟨φ ∘ₗ toLin'.toLinearMap.flip z ∘ₗ matrixInProof_14 D.L ℂ, fun t h v w => integralBoundLeLinearMap (W := LinearMap.eqLocus
      (toLin'.toLinearMap.flip v ∘ₗ matrixInProof_14 D.L ℂ) ((φ ∘ₗ toLin'.toLinearMap.flip z ∘ₗ matrixInProof_14 D.L ℂ).smulRight v)) (fun a h => ?_) h⟩
    obtain ⟨c, k⟩ := (PadicFrobenius.H.evalIdentity_9 sp.2.2.1 sp.1.2.2 sp.2.2.2).2 (ad D.L ℚ a + 1) (by
      rw [add_mul, mul_add, sp.1.1.1, sp.1.2.2 a h, one_mul, mul_one]) (fun s p => by
        rw [add_mulVec, (mt.2 s).1 p a h, zero_add, one_mulVec]) b m
    simp only [map_add, map_one, add_mulVec, one_mulVec, ← eq_sub_iff_add_eq, show idealSpan_3 ℂ (ad D.L ℚ a) = ad D.L ℂ (polynomialMvPolynomial_3 ℂ a) from
      subIff_2 (algebraMap ℚ ℂ) a] at k
    change ad D.L ℂ (polynomialMvPolynomial_3 ℂ a) *ᵥ v = φ (ad D.L ℂ (polynomialMvPolynomial_3 ℂ a) *ᵥ z) • v
    rw [k v w, k z e, map_sub, map_smul, p, smul_eq_mul, mul_one, sub_smul, one_smul]
  choose! ω h using this
  have μ : I • comapIdentity x ∈ integralBound 𝔱 := Submodule.smul_mem _ _ (comapIdentityMemIntegralBound.2 mt.1.2.2)
  have : ∀ b ∈ cardEqNatDegree δ, ∃ w : ℤ, ω b (I • comapIdentity x) = w := fun b m => by
    obtain ⟨z, z0, e⟩ := PadicFrobenius.H.idealSpanIdentity_3 m
    have c := congrArg (· *ᵥ z) (show ad D.L ℂ (I • comapIdentity x) ^ 3 = ad D.L ℂ (I • comapIdentity x) by
      rw [matrixMapSmulEq, _root_.smul_pow, comapIdentityIdentity (TorCondition.xMemPts mt.1.1), I_pow_three, neg_smul_neg])
    simp only [pow_three, ← mulVec_mulVec, h b m _ μ z e, mulVec_smul, smul_smul] at c
    replace c := smul_left_injective ℂ z0 c
    generalize ω b _ = s at c
    rcases mul_eq_zero.1 (show s * ((s - 1) * (s + 1)) = 0 by linear_combination c) with h | h
    · exact ⟨0, by simp [h]⟩
    exact (mul_eq_zero.1 h).elim (fun h => ⟨1, by simp [sub_eq_zero.1 h]⟩) fun h => ⟨-1, by simp [eq_neg_of_add_eq_zero_left h]⟩
  choose! wt hw using this
  refine ⟨ω, wt, fun b m => ⟨h b m, fun σ => ?_⟩⟩
  obtain ⟨z, z0, e⟩ := PadicFrobenius.H.idealSpanIdentity_3 m
  have m' := rangeIff_3.2 (onePointSubfield_5 σ (rangeIff_3.1 m))
  have := congrArg (σ.symm.toRingHom ∘ ·) (h _ m' _ μ (σ ∘ z) (((congrArg (· *ᵥ _) (Matrix.ext fun _ _ =>
    (map_ratCast σ _).symm)).trans (mapMulVecFIffEq σ.toRingHom _ z).symm).trans (e ▸ _root_.funext fun _ => map_mul σ _ _)))
  simp only [mapMulVecFIffEq, subIff_2, hw _ m', show σ.symm.toRingHom ∘ σ ∘ z = z from _root_.funext fun _ => σ.symm_apply_apply _] at this
  exact smul_left_injective ℂ z0 ((h b m _ (integralBoundBound σ.symm μ) z e).symm.trans (this.trans (_root_.funext fun i => by simp)))

theorem submoduleGtAct {l : ℕ} [Fact l.Prime] {F : Type} [NormedField F] (J : ℚ_[l] →+* F) (h : ∀ a, ‖J a‖ = ‖a‖)
    (sumLeMul : IsNonarchimedean (norm : F → ℝ)) : IsUltrametricDist F ∧ Continuous J :=
  ⟨IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm sumLeMul, (AddMonoidHomClass.isometry_of_norm J h).continuous⟩
section
variable {ω : ℂ → MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] ℂ} {wt : ℂ → ℤ} (mt : DetTopCondition_2 D 𝔱 x) (hω : ∀ b ∈ cardEqNatDegree δ, (∀ t ∈ integralBound 𝔱, ∀ v,
  idealSpan_3 ℂ δ *ᵥ v = b • v → ad D.L ℂ t *ᵥ v = ω b t • v) ∧ ∀ σ : valuationSubringArithmeticAction, ω b (σ.symm ∘ (I • comapIdentity x)) = wt (σ b))
include mt hω
theorem centerInvariant {l : ℕ} [Fact l.Prime] (logLeNatAbs : EncArrCondition) (P : valuationSubringInProof l) {F : Type} [NormedField F] [CharZero F] (e : ℂ →+* F)
    (subringInProof_20 : Continuous (e.comp P.j)) (Q : ℕ → ℚ[X]) (g : FlipCondition D.n ℚ_[l]) (y : MatrixMvPolynomialCondition D.n ℚ_[l]) (i : ∀ s, DetTopCondition D 𝔱 (aeval δ (Q s)))
    (h : submoduleInProof_23 g (ad D.L _ y)) (t : Tendsto (fun s => (aeval δ (Q s)).map (Rat.castHom ℚ_[l])) atTop (𝓝 g)) : P.j ∘ y ∈ integralBound 𝔱 ∧
      ∀ b ∈ cardEqNatDegree δ, ∃ t, Tendsto (fun s => e (aeval b (Q s))) atTop (𝓝 t) ∧ Ls l t (e (ω b (P.j ∘ y))) := by
  have y1Impl : P.j ∘ y ∈ integralBound 𝔱 := integralBoundMembership_8 _ (submoduleIff_3.2 fun φ => (mt.2 _).2 fun a m => _root_.funext fun c => by
    have f : g *ᵥ polynomialMvPolynomial_3 ℚ_[l] a = polynomialMvPolynomial_3 _ a := tendsto_nhds_unique
      (((continuous_id.matrix_mulVec (continuous_const (y := polynomialMvPolynomial_3 ℚ_[l] a))).tendsto g).comp t) (tendsto_const_nhds.congr fun s =>
        (congrArg (polynomialMvPolynomial_3 ℚ_[l]) ((i s).2.2 a m)).symm.trans (mapMulVecFIffEq (Rat.castHom ℚ_[l]) (aeval δ (Q s)) a))
    have := congrArg φ (congrFun ((mulVecDotProductEq (polynomialMvPolynomial_3 ℚ_[l] a) y).trans (neg_eq_zero.2 ((ringHomEqSupport logLeNatAbs P h).aevalElim f))) c)
    rw [← show (ad D.L ℚ a).map (Rat.castHom ℚ_[l]) = ad D.L _ (polynomialMvPolynomial_3 ℚ_[l] a) from subIff_2 _ a] at this
    simpa [mulVec, dotProduct, ← Rat.smul_def] using this)
  refine ⟨y1Impl, fun b m => ?_⟩
  obtain ⟨z, z0, w⟩ := PadicFrobenius.H.idealSpanIdentity_3 m
  obtain ⟨c, zc⟩ := Function.ne_iff.1 z0
  replace zc := (_root_.map_ne_zero e).2 zc
  have e1 : ∀ A : FlipCondition D.n ℚ, (A.map (Rat.castHom ℚ_[l])).map (e.comp P.j) *ᵥ (e ∘ z) = e ∘ (idealSpan_3 ℂ A *ᵥ z) := fun A => by
    rw [mapMulVecFIffEq]
    exact congrArg (· *ᵥ (e ∘ z)) (Matrix.ext fun a b => (map_ratCast (e.comp P.j) (A a b)).trans (map_ratCast e (A a b)).symm)
  have t' : ∀ c, Tendsto (fun s => e (aeval b (Q s)) * e (z c)) atTop (𝓝 ((g.map (e.comp P.j) *ᵥ (e ∘ z)) c)) := fun c =>
    (tendsto_pi_nhds.1 ((((continuous_id.matrix_map subringInProof_20).matrix_mulVec (continuous_const (y := e ∘ z))).tendsto g).comp t) c).congr
      fun s => (congrFun (e1 (aeval δ (Q s))) c).trans (by rw [PadicFrobenius.H.idealSpanEqAeval w]; exact map_mul e _ _)
  have t1 := ((t' c).div_const (e (z c))).congr fun s => mul_div_cancel_right₀ _ zc
  refine ⟨_, t1, matrixSucc (π := of fun i _ => e (z i)) ((ringHomEqSupport logLeNatAbs P h).map subringInProof_20) (fun p => zc (congrFun (congrFun p c) c))
    (Matrix.ext fun i _ => tendsto_nhds_unique (t' i) (t1.mul_const _)) (Matrix.ext fun i _ => ?_)⟩
  show ((ad D.L _ y).map (e.comp P.j) *ᵥ (e ∘ z)) i = _
  rw [RingHom.coe_comp, ← Matrix.map_map, ← mapMulVecFIffEq, subIff_2, (hω b m).1 _ y1Impl z w]
  exact map_mul e _ _
theorem natDegreeEqPolynomial (sp : SubmoduleLiftCondition D 𝔱 δ) {y : MatrixMvPolynomialCondition D.n ℂ} (y1Impl : y ∈ integralBound 𝔱) (r : ∀ c : cardEqNatDegree δ → ℤ, (∀ σ : valuationSubringArithmeticAction, ∑ b, c b * wt (σ b) = 0) →
    ∑ b, c b * ω b y = 0) : y ∈ integralBound (D.subDep x) := by
  classical
  have le : D.subDep x ≤ 𝔱 := sInf_le mt.1.2
  let Ω : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] cardEqNatDegree δ → ℂ := LinearMap.pi fun b => ω b
  obtain ⟨y', m', z⟩ : Ω y ∈ (integralBound (D.subDep x)).map Ω := by
    by_contra z
    obtain ⟨φ, p, p'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem z inferInstance
    obtain ⟨c, rfl⟩ := (dotProductEquiv ℂ (cardEqNatDegree δ)).surjective φ
    refine p ((dotProduct_comm _ _).trans (algebraMapIdentity_4 (V := ⨅ σ : valuationSubringArithmeticAction, LinearMap.ker (dotProductEquiv ℂ _ fun b : cardEqNatDegree δ => (wt (σ b) : ℂ)))
      (W := LinearMap.ker (dotProductEquiv ℂ _ (Ω y))) (fun τ v h => (Submodule.mem_iInf _).2 fun σ => by
        simpa [dotProduct] using congrArg τ ((Submodule.mem_iInf _).1 h σ)) (fun c h => ?_)
      ((Submodule.mem_iInf _).2 fun σ => (dotProduct_comm _ _).trans ((congrArg (c ⬝ᵥ ·) (_root_.funext fun b =>
        ((hω b b.2).2 σ).symm)).trans (p'.le ⟨_, ⟨_, (spanIdentity_17 mt).ge (Submodule.subset_span ⟨σ.symm, rfl⟩), rfl⟩, rfl⟩)))))
    simpa [dotProduct, mul_comm, Ω] using r c fun σ => Int.cast_injective (α := ℂ) (by
      simpa [dotProduct, mul_comm] using (Submodule.mem_iInf _).1 h σ)
  obtain rfl : y' = y := injectiveLieAlgebra (TorCondition.xMemPts mt.1.1) (toLin'.injective (LinearMap.ext ((PadicFrobenius.H.aevalEqZeroOfDvdAevalEqZeroMinpoly sp.2.2.1).ext fun b m v w =>
    ((hω b m).1 _ (Submodule.span_mono (Set.image_mono le) m') v w).trans ((congrArg (· • v) (congrFun z ⟨b, m⟩)).trans
      ((hω b m).1 _ y1Impl v w).symm))))
  exact m'
theorem subalgebraGt (sp : SubmoduleLiftCondition D 𝔱 δ) {w : MatrixMvPolynomialCondition D.n ℂ} {χ : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] ℂ} (hw : w ≠ 0 ∧ ∀ z ∈ integralBound (D.subDep x), Lie.colIdentity D.L ℂ z w = χ z • w) :
    ∃ b ∈ cardEqNatDegree δ, ∀ z ∈ integralBound (D.subDep x), χ z = ω b z := by
  have le : D.subDep x ≤ 𝔱 := sInf_le mt.1.2
  have K := PadicFrobenius.H.aevalEqZeroOfDvdAevalEqZeroMinpoly sp.2.2.1
  obtain ⟨b, submoduleInProof_8, p⟩ := exists_ne_zero_of_sum_ne_zero ((sum_mulVec _ _ _).symm.trans_ne (by rw [K.ackMembership, one_mulVec]; exact hw.1))
  refine ⟨b, submoduleInProof_8, fun z a => smul_left_injective ℂ p ?_⟩
  have a' := Submodule.span_mono (Set.image_mono le) a
  have c : ad D.L ℂ z * idealSpan_3 ℂ δ = idealSpan_3 ℂ δ * ad D.L ℂ z := toLin'.injective (LinearMap.ext <| K.ext fun c m v w => by
    simp only [toLin'_apply, ← mulVec_mulVec, w, mulVec_smul, (hω c m).1 z a' v w, smul_comm c])
  simp only [← mulVec_smul, ← hw.2 z a, Lie.colIdentity]
  rw [mulVec_smul, ← (hω b submoduleInProof_8).1 z a' _ (K.mulEqDiagonal_2 b _), mulVec_mulVec, mulVec_mulVec]
  exact congrArg (· *ᵥ _) (aevalIdentity_235 c _).symm
end

theorem selSubDep (logLeNatAbs : EncArrCondition) (pl : ValuationSubringComapCondition) (univPiFinset : AdelicGaloisAction.ArithmeticActionSpanBoundCondition) (charPIsLocalRing_2 : FiniteDimensionalSubmoduleMatrix) (sep : PolynomialNatDegreeCondition) (auImpl : DetMatrixCondition_2) (fin : MvPolynomialEvalCondition_4) (S : EvenAevalIdentityValuationData) (ord : BasisIntermediateFieldCondition S) : TopCanonicalHeightsCondition S :=
    fun D x k l _ P hinImpl selImpl cm => by
  classical
  have differentiableOnIdentity : D.subDep x ≤ D.cenImpl (D.subDep x) := fun a p => cenIff.2 fun b q => cm.2.le (Submodule.subset_span ⟨b, q, a, p, rfl⟩)
  obtain ⟨𝔱, mt, le⟩ := existsSetHasMaximalIffNoetherianCen cm.1 (subDep_2 cm.1).2.2 differentiableOnIdentity
  obtain ⟨k₁, _, ord⟩ := ord D selImpl
  obtain ⟨δ, sp, mNePolynomial, -⟩ := sep D 𝔱 x mt
  obtain ⟨N, inlInr_2, ord⟩ := ord 𝔱 x δ mt sp
  obtain ⟨ω, wt, hω⟩ := tor mt sp
  obtain ⟨E₀, _, vIdentity_4, dp⟩ := deep logLeNatAbs P univPiFinset fin hinImpl
  have := (finiteRangeSubset δ).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := rtImpl δ) fun b h => IsAlgebraic.isIntegral ⟨_, mem_rootSet.1 h⟩
  obtain ⟨E, _, analyticAtInProof, l1⟩ : ∃ E : Top.dualNumber, FiniteDimensional ℚ E ∧ E₀ ≤ E ∧ k₁ ⊔ IntermediateField.adjoin ℚ (rtImpl δ) ≤ E :=
    ⟨E₀ ⊔ _, inferInstance, le_sup_left, le_sup_right⟩
  rw [← canonicalHeightsIdentity_8 logLeNatAbs P (vIdentity_4.trans analyticAtInProof), IntegralBoundSubDepCondition, zzImpl, inf_eq_left.2 differentiableOnIdentity]
  have nm : ∀ ψ, DetTopCondition D 𝔱 ψ → ∀ b ∈ rtImpl ψ, ‖b‖ = 1 := fun ψ h => (auImpl D x mt.1.1 ψ h.1.1 h.2.1 (submoduleIff (W := LinearMap.eqLocus
    (matrixInProof_4 ψ).mulVecLin LinearMap.id).2 (fun a m => (matrixIdentity_8 ψ a).trans (congrArg isAdicCompleteIdeal (h.2.2 a m))) mt.1.2.2)).2.2.1
  have H : ∀ q (w : MatrixSubmoduleArithmeticAction q) u, ¬ q ∣ 3 * N * l → One w E → (S.C D).SrcTgtCoreConditionToRData w.σ x x u → ∃ Q : ℚ[X], DetTopCondition D 𝔱 (aeval δ Q) ∧
      (∀ s, ∃ q, l.Coprime q ∧ Eqv q (l ^ s) (aeval δ Q) (SubgroupZModCondition.isAlgebraicIff (u (l ^ s)))) ∧ ∀ (ι : Type) [Fintype ι] (b : ι → ℂ),
        (∀ i, b i ∈ rtImpl δ) → ∀ m : ι → ℤ, ((∀ σ : valuationSubringArithmeticAction, ∑ i, m i * wt (σ (b i)) = 0) → ∏ i, aeval (b i) Q ^ m i = 1) ∧
          ∀ t, 0 < t → (∏ i, aeval (b i) Q ^ m i) ^ t = 1 → ∀ σ : valuationSubringArithmeticAction, ∑ i, m i * wt (σ (b i)) = 0 := fun q w u nd o m => by
    obtain ⟨ψ, i, e, s⟩ := ord q w u (fun z => nd ((z.mul_left 3).mul_right l)) (o.mono l1) m
    obtain ⟨Q, rfl⟩ := mNePolynomial ψ i
    have c := (w.hp.1.coprime_iff_not_dvd.2 fun z => nd (z.mul_left _)).symm
    refine ⟨Q, i, fun s => ⟨q, c, e _ (prodEqZero s) (c.pow_left s)⟩, fun ι _ => rel (fun b m => ⟨l1 (le_sup_right (a := k₁)
      (IntermediateField.subset_adjoin _ _ m)), nm δ sp.1 b m⟩) o.aevalEqU (fun z => nd ((z.mul_right N).mul_right l))
      ((S.C D).wf _ _ _ _ m).2.2.1 (fun b m => ?_) e⟩
    obtain ⟨z, z0, h⟩ := PadicFrobenius.H.idealSpanIdentity_3 (rangeIff_3.2 m)
    exact ⟨nm _ i _ (mem_rootSet.2 ⟨PadicFrobenius.H.algebraicIndependentIff_2 _, (smul_eq_zero.1 ((PadicFrobenius.H.idealSpanEqAeval (PadicFrobenius.H.idealSpanEqAeval h Q) _).symm.trans (by
      rw [minpoly.aeval, map_zero, zero_mulVec]))).resolve_right z0⟩), s z _ _ z0 (((hω b (rangeIff_3.2 m)).1 _ (Submodule.smul_mem _ _
        (comapIdentityMemIntegralBound.2 mt.1.2.2)) z h).trans (congrArg (· • z) ((hω b (rangeIff_3.2 m)).2 1))) (PadicFrobenius.H.idealSpanEqAeval h Q)⟩
  obtain ⟨F, _, e, _, subringInProof_20, n1⟩ : ∃ (F : Type) (_ : NormedField F) (e : ℂ →+* F), IsUltrametricDist F ∧ Continuous (e.comp P.j) ∧
      ‖(l : F)‖ < 1 := by
    obtain ⟨v, hvImpl⟩ := (pl l).2 P (.refl ℂ)
    have := @submoduleGtAct l _ ℂ v.ν.toNormedField P.j hvImpl v.sumLeMul
    exact ⟨ℂ, v.ν.toNormedField, RingHom.id ℂ, this.1, this.2, valuationLePow_4 v⟩
  have := charZero_of_injective_ringHom e.injective
  have key := centerInvariant mt hω logLeNatAbs P e subringInProof_20
  have h1 : canonicalHeights_2 (S.C D) E x P ≤ integralBound (D.subDep x) := canonicalHeightsLeDegree.2 fun σ g y f ⟨⟨u, m, t⟩, h⟩ => by
    have : ∀ s, ∃ Q : ℚ[X], DetTopCondition D 𝔱 (aeval δ Q) ∧ (∃ q, l.Coprime q ∧ Eqv q (l ^ s) (aeval δ Q) (SubgroupZModCondition.isAlgebraicIff (u (l ^ s)))) ∧
        ∀ c : cardEqNatDegree δ → ℤ, (∀ σ : valuationSubringArithmeticAction, ∑ b, c b * wt (σ b) = 0) → ∏ b, aeval b.1 Q ^ c b = 1 := fun s => by
      obtain ⟨E', _, hE⟩ := (fin D _ k x hinImpl _ (prodEqZero (l := l) s)).2
      obtain ⟨q, w, nd, o, a⟩ := charPIsLocalRing_2 E (E ⊔ E') σ (3 * N * l) inferInstance le_sup_left f (mul_pos (by omega) (prodEqZero 1 |>.trans_eq (pow_one l)))
      have f' : submoduleMatrix_2 (E ⊔ E') (σ⁻¹ * w.σ) := fun b m => σ.symm_apply_eq.2 (a b m)
      obtain ⟨u₁, m₁⟩ := (univPiFinset D _ k x hinImpl).2.1 _ fun b m => f' b (le_sup_left (b := E') (analyticAtInProof (vIdentity_4 m)))
      obtain ⟨Q, i, v, r⟩ := H q w (fun N => u N * u₁ N) nd o
        ((congrArg ((S.C D).SrcTgtCoreConditionToRData · x x _) (mul_inv_cancel_left σ w.σ)).mp ((S.C D).mul _ _ _ _ _ _ _ m₁ m))
      exact ⟨Q, i, (v s).imp fun _ v => ⟨v.1, eqvInProof_10 dvd_rfl (spanIdentity_12.1 (by
        rw [map_mul, spanIdentity_12.2 (hE _ _ (fun b m => f' b (le_sup_right (a := E) m)) m₁), map_one, mul_one])) v.2⟩,
        fun c => (r _ _ (fun b : cardEqNatDegree δ => rangeIff_3.1 b.2) c).1⟩
    choose Q i v r using this
    obtain ⟨y1Impl, p⟩ := key Q g y i h (t.comapAlgebraMap_2 v)
    choose τ p1 p2 using fun b : cardEqNatDegree δ => p b b.2
    refine natDegreeEqPolynomial mt hω sp y1Impl fun c h => e.injective ?_
    have a := univInductionOn n1 p2 c
    have t0 : ∀ b, τ b ≠ 0 := fun b z => one_ne_zero (tendsto_nhds_unique ((p2 b).ackMembership n1) (by
      simp only [z, zero_pow (prodEqZero _).ne']; exact tendsto_const_nhds))
    rw [tendsto_nhds_unique (tendsto_finset_prod univ fun b _ => (p1 b).zpow₀ (c b) (.inl (t0 b))) (tendsto_const_nhds.congr fun s => by
      simpa only [map_prod, map_zpow₀, map_one] using congrArg e (r s c h).symm)] at a
    simpa using tendsto_nhds_unique a ackMembershipTendsto
  refine ⟨h1, fun s m w χ hw h => ?_⟩
  choose b submoduleInProof_8 hb using fun i => subalgebraGt mt hω sp (hw i)
  obtain ⟨q, v, nd, o, -⟩ := charPIsLocalRing_2 E E 1 (3 * N * l) ‹_› le_rfl (fun _ _ => rfl) (mul_pos (by omega) (prodEqZero 1 |>.trans_eq (pow_one l)))
  obtain ⟨g, y, ⟨u, mu, t⟩, lo⟩ := dp _ (o.mono analyticAtInProof).aevalEqU
  obtain ⟨Q, i, ev, r⟩ := H q v u nd o mu
  have y0Impl := canonicalHeightsLeDegree.1 (le_refl (canonicalHeights_2 (S.C D) E x P)) _ g y o.aevalEqU ⟨⟨u, mu, t⟩, lo⟩
  choose τ p1 p2 using fun i' => (key (fun _ => Q) g y (fun _ => i) lo (t.comapAlgebraMap_2 ev)).2 _ (submoduleInProof_8 i')
  have a := univInductionOn n1 p2 m
  rw [show ∑ i, m i * e (ω (b i) (P.j ∘ y)) = 0 by
    simpa [fun i => hb i _ (h1 y0Impl)] using congrArg e (h _ ⟨h1 y0Impl, Submodule.mem_sup_left y0Impl⟩)] at a
  obtain ⟨c, c0, a⟩ := a.fin n1
  have := (r _ b (fun i => rangeIff_3.1 (submoduleInProof_8 i)) m).2 c c0 (e.injective (by
    simpa only [map_pow, map_prod, map_zpow₀, map_one, fun i => tendsto_nhds_unique tendsto_const_nhds (p1 i)] using a))
  intro z idealMvPolynomial
  simp only [fun i => hb i z idealMvPolynomial]
  simpa using ((spanIdentity_17 mt).le.trans (Submodule.span_le.2 (Set.forall_mem_range.2 fun σ => by
    simpa [← fun i => (hω _ (submoduleInProof_8 i)).2 σ.symm] using congrArg (Int.cast : ℤ → ℂ) (this σ.symm))) :
      _ ≤ LinearMap.ker (∑ i, (m i : ℂ) • ω (b i))) idealMvPolynomial

end PureShimura.BinaryPolynomialImpl.A
