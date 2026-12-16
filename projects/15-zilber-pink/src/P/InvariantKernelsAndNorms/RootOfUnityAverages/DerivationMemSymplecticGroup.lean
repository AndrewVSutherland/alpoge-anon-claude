import P.InvariantKernelsAndNorms.RootOfUnityAverages.PosSemidefPosDef
import P.InvariantKernelsAndNorms.RootOfUnityAverages.NormSubLeNormSubAddNormSubBallSubsetBall
import P.InvariantKernelsAndNorms.RootOfUnityAverages.LinearIndependentMemSubmodule

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.submoduleInProof_47
open Matrix Complex Metric Filter Topology PureShimura PureShimura.SupportMonomialCondition_2
open W (subgroupInProof_4 subgroupRingAut)
open InvariantKernel (instValuationSubringMax derivLogDeriv matrixZMod mvPolynomialInProof_22 FlipClosedCondition ModelClosedConditionCondition IsHomogeneousAevalCondition artinLSeriesFilter)
open AutomorphicForms (cardEqT kroneckerMapEqTrace BasisAevalIdentityCondition)
open AutomorphicForms.P (castGtMembership castGtEqOne)
open FixedLocusForms.Std (subringMatrixIdentityEq)
variable {D : Dt}

theorem mulIdentityCard {t : Fin 2 → FlipCondition D.n ℝ} (h : artinLSeriesFilter D t) (w : MatrixMvPolynomialCondition D.n ℝ) (e : (1 + t 0 + (1 + t 1)) *ᵥ ad D.L ℝ D.y₀ *ᵥ w = 0) :
    ad D.L ℝ D.y₀ *ᵥ w = 0 := h.2 _ ⟨w, rfl⟩ (by
  simp only [add_mulVec, one_mulVec] at e
  generalize ad D.L ℝ D.y₀ *ᵥ w = v at e
  have n : ∀ i, instValuationSubringMax D D.y₀ (t i *ᵥ v) = instValuationSubringMax D D.y₀ v := fun i => by
    have := subringMatrixIdentityEq (h.1 i).1.1 D.y₀ v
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
    by linear_combination (norm := module) (2⁻¹ : ℝ) • e1 - (2⁻¹ : ℝ) • e3Impl⟩)
theorem addEqOfReal {t : Fin 2 → FlipCondition D.n ℝ} (h : artinLSeriesFilter D t) {R e : ℕ} (am : matrixInProof_19 R (1 + t 0 + (1 + t 1))) {β : (Fin e → ℂ) →L[ℂ] MatrixMvPolynomialCondition D.n ℂ}
    {μ : MatrixMvPolynomialCondition D.n ℂ →L[ℂ] (Fin e → ℂ)} (μβ : ∀ a, μ (β a) = a) (p : ∀ a, D.pm D.y₀ *ᵥ β a = β a)
    (k : ∀ i a, R * ‖a‖ < 1 → ∃ a', β a' = (t i).map ofReal *ᵥ β a ∧ ‖a'‖ ≤ R * ‖a‖) (a : Fin e → ℂ) :
    ∃ z : Fin 2 → Fin e → ℂ, z 0 + z 1 = a ∧ ∀ i, (t i).map ofReal *ᵥ β (z i) = β (z i) ∧ R * ‖z i‖ ≤ (2 + 2 * R) ^ (R + 5) * ‖a‖ := by
  have intermediateFieldFrame : (0 : ℝ) ≤ R := R.cast_nonneg
  obtain ⟨τ, k1Impl, k2Impl⟩ : ∃ τ : Fin 2 → Module.End ℂ (Fin e → ℂ), (∀ i a, β (τ i a) = (t i).map ofReal *ᵥ β a) ∧
      ∀ i a, ‖τ i a‖ ≤ R * ‖a‖ := by
    let A := fun i => (LinearMap.toContinuousLinearMap ((t i).map ofReal).mulVecLin).comp β
    refine ⟨fun i => (μ.comp (A i)).toLinearMap, fun i a => sub_eq_zero.1 (norm_le_zero_iff.1 ((linearIndependentGtSubmodule (β.comp (μ.comp (A i)) - A i) β
      (K := R) (M := 0) (fun a l => ?_) a).trans_eq (zero_mul _))), fun i => linearIndependentGtSubmodule (μ.comp (A i)) (.id ℂ _) (K := R) fun a l => ?_⟩
    all_goals obtain ⟨a', (e : β a' = A i a), n⟩ := k i a l
    · simp [← e, μβ]
    · simpa [← e, μβ] using n
  have hT : ∀ w, β ((1 + τ 0 + (1 + τ 1)) w) = (1 + t 0 + (1 + t 1)).map ofReal *ᵥ β w := fun w => by
    simp only [LinearMap.add_apply, Module.End.one_apply, map_add, k1Impl, Matrix.map_add _ ofReal_add, add_mulVec,
      Matrix.map_one _ ofReal_zero ofReal_one, one_mulVec]
  have z : ∀ w, β w = 0 → w = 0 := fun w e => by rw [← μβ w, e, map_zero]
  have i : ∀ w, (1 + τ 0 + (1 + τ 1)) w = 0 → w = 0 := fun w e => z w (by
    have q : (ad D.L ℝ D.y₀).map ofReal *ᵥ ((2 : ℂ)⁻¹ • (I • β w - D.ofRealIdentity_2 D.y₀ *ᵥ β w)) = β w := by
      rw [← N.AddEqOfEqSubTransposePowTheory.comapIdentityEqOfRealHom_2, mulVec_smul, mulVec_sub, mulVec_smul, mulVec_mulVec, ← pow_two, ← smul_mulVec, ← sub_mulVec, ← smul_mulVec]
      exact p w
    rw [← q]
    exact ofRealEqZero (mulIdentityCard h) (by rw [q, ← hT, e, map_zero]))
  have n : ∀ i w, ‖w + τ i w‖ ≤ (1 + R) * ‖w‖ := fun i w => by linarith [norm_add_le w (τ i w), k2Impl i w]
  obtain ⟨P, p1, p2, p3Impl, primrecGtPair⟩ := am
  have b := aevalEqNorm_2 i (M := 2 + 2 * R) (by linarith) (fun w => (norm_add_le_of_le (n 0 w) (n 1 w)).trans_eq (by ring)) R (R + 1) P p1
    (by omega) p3Impl (LinearMap.ext fun w => z _ (by
      rw [polynomialIdentity_3 β.map_add β.map_smul hT, primrecGtPair, Matrix.map_zero _ ofReal_zero, zero_mulVec]))
  obtain ⟨w, rfl⟩ := LinearMap.surjective_of_injective ((injective_iff_map_eq_zero _).2 i) a
  refine ⟨fun i => w + τ i w, rfl, fun i => ⟨?_, (mul_le_mul_of_nonneg_left ((n i w).trans (mul_le_mul_of_nonneg_left (b w)
    (by positivity))) intermediateFieldFrame).trans ?_⟩⟩
  · rw [map_add, k1Impl, mulVec_add, mulVec_mulVec, show (t i).map ofReal * (t i).map ofReal = (t i * t i).map ofReal from
      (Matrix.map_mul (f := ofRealHom)).symm, (h.1 i).2.1, Matrix.map_one _ ofReal_zero ofReal_one, one_mulVec, add_comm]
  rw [show ∀ M x : ℝ, M ^ (R + 5) * x = M * (M * (M * (M * M ^ (R + 1)) * x)) from fun M x => by ring, Nat.cast_succ]
  exact mul_le_mul (by linarith) (mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right (mul_le_mul (by linarith)
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity) (by positivity)) (norm_nonneg _)) (by positivity)
      (by positivity)) (by positivity) (by positivity)

theorem derivationMemSymplecticGroup (tr : FlipClosedCondition) (topEquivFin : ModelClosedConditionCondition) (gp : IsHomogeneousAevalCondition) (cn : BasisAevalIdentityCondition) (hn : SubmoduleFiniteDimensionalCondition) {t : Fin 2 → FlipCondition D.n ℝ} (h : artinLSeriesFilter D t) {R : ℕ} (notBallCountable : SubfieldExplicitInequalities R D.n)
    (am : matrixInProof_19 R (1 + t 0 + (1 + t 1))) {C : ℝ} (hC : (2 + 2 * R) ^ (R + 5) ≤ C) {ν : Seminorm ℝ (MatrixMvPolynomialCondition D.n ℝ)}
    (hν : ∀ v, ν v ^ 2 = instValuationSubringMax D D.y₀ v) :
    ∃ (e : ℕ) (d : Fin 2 → ℕ) (S : submoduleAddSubmonoid (submonoidInProof_9 gp D) D.X e d) (μ : MatrixMvPolynomialCondition D.n ℂ →L[ℂ] (Fin e → ℂ)), S.y = y0Impl D ∧ S.c = C ∧
      (∀ x z, S.q x z = √(derivLogDeriv D x z)) ∧ (∀ r u, u ∈ S.N r ↔ ∀ v, ν ((u.1 - 1) *ᵥ v) ≤ r * ν v) ∧
      (∀ i x, x ∈ S.Λ i ↔ x.1 ∈ subgroupRingAut D (t i)) ∧ (∀ x, S.A x = μ (D.co D.y₀ x)) ∧ (∀ f, D.OpensDifferentiableAtToMulData f → S.DifferentiableAtInlIdentityCondition fun x => f x) ∧
      S.LstSubgroupCondition (fun g x => mvPolynomialInProof_22 D g x) (fun x => cardEqT D x) ∧ subalgebraInProof_3 S C⁻¹ ((4 * (D.n + 1) * C ^ 9) ^ (D.n ^ 2 + 1)) := by
  obtain ⟨MatrixMvPolynomialCondition_3, nR, c, matrixInProof_11, c', hMatrixIdentity_22, -, notBallCountable⟩ := notBallCountable
  obtain ⟨nu, cl⟩ := notBallCountable D le_rfl
  have R1Impl : (4 : ℝ) ≤ R := by exact_mod_cast le_trans (by omega) MatrixMvPolynomialCondition_3
  have c1 : (c : ℝ) ≤ R := Nat.cast_le.2 matrixInProof_11
  have matrixLeSubmodule : 2 ^ c * (2 + 2 * R) ≤ C := le_trans (by
    rw [pow_succ]; gcongr; exact (pow_le_pow_left₀ two_pos.le (by linarith) c).trans (pow_le_pow_right₀ (by linarith) (by omega))) hC
  have v2 : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ one_le_two
  have logHeightDistinct : 2 * 2 ^ c ≤ C := by nlinarith
  have C2Impl : R ≤ C := by nlinarith
  have C1 : 1 ≤ C := by linarith
  have up : ∀ {a x : ℝ}, a ≤ R * x → 0 ≤ x → a ≤ C * x := fun l z => l.trans (mul_le_mul_of_nonneg_right C2Impl z)
  have totalDegreeIffEval : ∀ {x : ℝ}, C * √x < 1 → R * √x < 1 := (up le_rfl (Real.sqrt_nonneg _)).trans_lt
  obtain ⟨k1Impl, k2Impl, k3, -⟩ := (gp D).2.2.2.2 _ (y0Impl D).2
  have cm : Continuous fun g : FlipCondition D.n ℝ => g *ᵥ D.y₀ := continuous_id.matrix_mulVec continuous_const
  obtain ⟨e, mvPolynomialInProof_20, -, β, χ₀, hχ⟩ := cl 1 D.y₀ ⟨aevalMemSubmodule (1 : submonoidInProof_9 gp D), mul_one _, one_mulVec _, (y0Impl D).2⟩
  choose d _ _ B matrixInProof_953 hψ using fun i => cl (t i) D.y₀ (h.1 i)
  obtain ⟨χ, x0, x1, x2Impl, powBoundInProof_2⟩ := chartImpl hχ (C := R) (by linarith) (Nat.cast_le.2 hMatrixIdentity_22)
  choose ψ p0 p1 p2 p3Impl using fun i => chartImpl (hψ i) (C := R) (by linarith) (Nat.cast_le.2 hMatrixIdentity_22)
  have b0Impl : ∀ {e}, (0 : Fin e → ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  have submoduleInProof_8 : ∀ {e} {a : Fin e → ℂ}, R * ‖a‖ < 1 → a ∈ ball 0 1 := fun l => mem_ball_zero_iff.2
    ((le_mul_of_one_le_left (norm_nonneg _) (by linarith)).trans_lt l)
  have powBoundInProof_8 : ∀ a ∈ ball 0 1, ‖a‖ ≤ R * √(derivLogDeriv D D.y₀ (χ a)) ∧ √(derivLogDeriv D D.y₀ (χ a)) ≤ ‖a‖ := fun a m => by
    simpa only [x0, zero_sub, norm_neg, y0Impl] using (x1 0 b0Impl).2.2 a m
  have primrecGtPair : ∀ i, ∀ a ∈ ball 0 1, ‖a‖ ≤ R * √(derivLogDeriv D D.y₀ (ψ i a)) ∧ √(derivLogDeriv D D.y₀ (ψ i a)) ≤ ‖a‖ := fun i a m => by
    simpa only [p0, zero_sub, norm_neg, y0Impl] using (p1 i 0 b0Impl).2.2 a m
  have valuePos_6 : ∀ (x : D.X) r, √(derivLogDeriv D D.y₀ x) ≤ r → R * r < 1 → ∃ a, β a = D.co D.y₀ x ∧ ‖a‖ ≤ R * r ∧ √(derivLogDeriv D D.y₀ x) ≤ ‖a‖ := fun x r l l' => by
    have k := mul_le_mul_of_nonneg_left l R.cast_nonneg
    obtain ⟨a, m, rfl⟩ := x2Impl x ⟨x.2, one_mulVec _⟩ (k.trans_lt l')
    exact ⟨a, (x1 a m).2.1.symm, (powBoundInProof_8 a m).1.trans k, (powBoundInProof_8 a m).2⟩
  obtain ⟨μ₀, hμ⟩ := (β : (Fin e → ℂ) →ₗ[ℂ] MatrixMvPolynomialCondition D.n ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun a ha => by
    obtain ⟨s, s1, (s0 : 0 < s)⟩ := ((small ‖a‖ one_pos).and self_mem_nhdsWithin).exists
    have m : (s : ℂ) • a ∈ ball 0 1 := by rwa [mem_ball_zero_iff, norm_smul, Complex.norm_of_nonneg s0.le, mul_comm]
    have := ((x1 _ m).2.2 0 b0Impl).1
    rw [injOnInProof ((x1 _ m).2.1.trans (Eq.trans (by rw [map_smul, map_zero, show β a = 0 from ha, smul_zero])
      (x1 0 b0Impl).2.1.symm))] at this
    simpa [derivLogDeriv, instValuationSubringMax, s0.ne'] using this)
  obtain ⟨μ, μβ⟩ : ∃ μ : _ →L[ℂ] _, ∀ a, μ (β a) = a := ⟨LinearMap.toContinuousLinearMap μ₀, LinearMap.congr_fun hμ⟩
  have powBoundInProof_14 : ∀ i b, R * ‖b‖ < 1 → ‖μ (B i b)‖ ≤ R * ‖b‖ ∧ ‖b‖ ≤ R * ‖μ (B i b)‖ := fun i b l => by
    obtain ⟨a, a1, a2, a3⟩ := valuePos_6 _ _ (primrecGtPair i b (submoduleInProof_8 l)).2 l
    rw [← (p1 i b (submoduleInProof_8 l)).2.1, ← a1, μβ]
    exact ⟨a2, (primrecGtPair i b (submoduleInProof_8 l)).1.trans (mul_le_mul_of_nonneg_left a3 R.cast_nonneg)⟩
  have pβ := fun a => ((hχ.mulMemLinearMap (β a)).1 ⟨a, rfl⟩).1
  have injectiveIdentity : ∀ a, ∃ b : ∀ i, Fin (d i) → ℂ, μ (B 0 (b 0)) + μ (B 1 (b 1)) = a ∧ ∀ i, ‖b i‖ ≤ C * ‖a‖ := fun a => by
    obtain ⟨z, z1Impl, z2Impl⟩ := addEqOfReal h am μβ pβ (fun i a l => by
      have k := (tr D D _ (relIndexNeZero (h.1 i).1)).2.2.1 D.y₀ (χ a)
      have k' := subringMatrixIdentityEq (h.1 i).1.1 D.y₀ (χ a - D.y₀)
      rw [(h.1 i).2.2.1, (x1 a (submoduleInProof_8 l)).2.1] at k
      rw [mulVec_sub, (h.1 i).2.2.1] at k'
      exact (valuePos_6 ⟨_, (h.1 i).1.2 _ (χ a).2⟩ _ ((congrArg _ k').trans_le (powBoundInProof_8 a (submoduleInProof_8 l)).2) l).imp fun _ o => ⟨o.1.trans k, o.2.1⟩) a
    choose b hb using fun i => ((hψ i).mulMemLinearMap (β (z i))).2 ⟨pβ _, (z2Impl i).1⟩
    refine ⟨b, by rw [hb, hb, μβ, μβ, z1Impl], fun i => (linearIndependentGtSubmodule (.id ℂ _) (μ.comp (B i)) (fun b l => (powBoundInProof_14 i b l).2) _).trans ?_⟩
    rw [ContinuousLinearMap.comp_apply, hb, μβ]
    exact (z2Impl i).2.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg a))
  have subIsSymm : ∀ x z : D.X, derivLogDeriv D x z = derivLogDeriv D z x := fun x z => ((topEquivFin D _ x.2).2.2.1 _ z.2).2.2.1
  have toSubringMatrix_2 : ∀ (x z : D.X) r, √(derivLogDeriv D z x) ≤ r → ∀ v, instValuationSubringMax D x v ≤ (1 + r) ^ c * instValuationSubringMax D z v := fun x z r l v =>
    ((nu _ x.2 _ z.2).2.2.2.1 v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) c) (valueNonneg_169 z v))
  have cmp := fun x z => toSubringMatrix_2 x z 1
  rw [one_add_one_eq_two] at cmp
  have hl : ∀ f, D.OpensDifferentiableAtToMulData f → ∀ (g : submonoidInProof_9 gp D) i, DifferentiableOn ℂ (fun a => f (g • ψ i a).1) (ball 0 1) := fun f hf g i =>
    p3Impl i _ (((tr D D _ (relIndexNeZero (aevalMemSubmodule g))).2.2.2.1 f).1 hf)
  have n0 := apply_nonneg ν
  have sl : ∀ {r} {a b}, 0 ≤ r → instValuationSubringMax D D.y₀ a ≤ r ^ 2 * instValuationSubringMax D D.y₀ b → ν a ≤ r * ν b := fun tendstoGtAtTop l =>
    (abs_le_of_sq_le_sq' (by rwa [mul_pow, hν, hν]) (mul_nonneg tendstoGtAtTop (n0 _))).2
  have is : ∀ {g}, g ∈ subgroupInProof_4 D → g *ᵥ D.y₀ = D.y₀ → ∀ v, instValuationSubringMax D D.y₀ (g *ᵥ v) = instValuationSubringMax D D.y₀ v := fun m e v => by
    have := subringMatrixIdentityEq ((gp D).2.2.1 _ m).1.1 D.y₀ v
    rwa [e] at this
  have is' : ∀ κ : submonoidInProof_9 gp D, κ • y0Impl D = y0Impl D → ∀ v, ν (κ.1 *ᵥ v) = ν v := fun κ e v =>
    (sq_eq_sq₀ (n0 _) (n0 _)).1 (by rw [hν, hν, is κ.2 (congrArg Subtype.val e)])
  refine ⟨e, d, {
    y := y0Impl D, q := fun x z => √(derivLogDeriv D x z), N := fun r => {u | ∀ v, ν ((u.1 - 1) *ᵥ v) ≤ r * ν v}, Λ := fun i => {x | x.1 ∈ subgroupRingAut D (t i)}
    A := fun x => μ (D.co D.y₀ x), χ := χ, ψ := ψ, B := fun i => μ.comp (B i), c := C, c1 := C1
    q0 := fun _ _ => Real.sqrt_nonneg _, castIdentity := fun x z => ?_, qs := fun x z => congrArg _ (subIsSymm x z), submoduleMatrix_20 := fun g x z => ?_
    cardLeIntermediateField := fun x z w l => ?_, qc := ?_, cp := ?_, cn := ?_, nb := linearIndependentMemSubmodule (y0Impl D).2 hν _
    tr := fun x => let ⟨v, _, e, _⟩ := k3 _ x.2; ⟨⟨_, (gp D).2.1 v⟩, Subtype.ext e.symm⟩
    nm := fun _ _ l u hu v => (hu v).trans (mul_le_mul_of_nonneg_right l (n0 v)), instValuationSubringMax := fun r tendstoGtAtTop u hu x l => ?_, hYIdentity := x0
    hBallIdentity := fun a ha => ⟨by rw [(x1 a ha).2.1, μβ], fun b hb => ((x1 a ha).2.2 b hb).imp_left (up · (Real.sqrt_nonneg _))⟩
    hXMemBall_2 := fun x l => x2Impl x ⟨x.2, one_mulVec _⟩ (totalDegreeIffEval l), castAddEqEval := p0
    hBallEqNorm := fun i a ha => ⟨(p1 i a ha).1, congrArg μ (p1 i a ha).2.1, (primrecGtPair i a ha).imp_left (up · (Real.sqrt_nonneg _))⟩
    hXMemBall := fun i x m l => p2 i x m (totalDegreeIffEval l)
    hA := fun g i => μ.differentiable.comp_differentiableOn (differentiableOn_pi.2 fun k => hl (fun y => D.co D.y₀ y k)
      ⟨fun ξ => ξ k, (differentiable_apply k).differentiableOn, fun _ _ => rfl⟩ g i)
    surjectiveMulVec := fun a => let ⟨b, e, _⟩ := injectiveIdentity a; ⟨b 0, b 1, e⟩ }, μ, rfl, rfl, fun _ _ => rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
    fun _ => rfl, hl, ?_, R1Impl.trans C2Impl, (Nat.cast_le.2 (mvPolynomialInProof_20.trans (((Nat.div_le_self _ _).trans (rank_le_width _)).trans nR))).trans C2Impl,
    (mul_inv_cancel₀ (show C ≠ 0 by positivity)).ge, by positivity, fun v => by simp, fun r s tendstoGtAtTop r1 s0 u hu v hvImpl w => ?_,
    fun s x s0 s1 l => ?_, fun r u hu κ e v => ?_, fun v ε hvImpl p hp => ?_, injectiveIdentity,
    fun i b => up (linearIndependentGtSubmodule (μ.comp (B i)) (.id ℂ _) (fun b l => (powBoundInProof_14 i b l).1) b) (norm_nonneg b)⟩
  · refine ⟨fun l => Subtype.ext (sub_eq_zero.1 (by_contra fun n => (Real.sqrt_pos.2 (valuePos_135 x n)).not_ge l)), ?_⟩
    rintro rfl
    simp [derivLogDeriv, instValuationSubringMax]
  · exact congrArg _ ((congrArg _ (mulVec_sub _ _ _).symm).trans (subringMatrixIdentityEq (aevalMemSubmodule g).1 _ _))
  · have a : √(derivLogDeriv D x z) ^ 2 = instValuationSubringMax D x (z - x) := Real.sq_sqrt (valueNonneg_169 x _)
    have b : √(derivLogDeriv D z w) ^ 2 = instValuationSubringMax D z (w - z) := Real.sq_sqrt (valueNonneg_169 z _)
    have p := evalIffAeval x.1 (w - z) (z - x)
    rw [sub_add_sub_cancel] at p
    have u := cmp x z (subIsSymm x z ▸ l) (w - z)
    refine mulBoundInProof_93 C1 (by positivity) (le_trans ?_ (mul_le_mul_of_nonneg_right logHeightDistinct (sq_nonneg _)))
    have m : 0 ≤ 2 ^ c * (√(derivLogDeriv D x z) * √(derivLogDeriv D z w)) := by positivity
    rw [add_sq, a, b, derivLogDeriv]
    linarith [valueNonneg_169 x (w - z - (z - x)), mul_le_mul_of_nonneg_right v2 (valueNonneg_169 x (z - x))]
  · have := (cm.comp (continuous_subtype_val (p := (· ∈ submonoidInProof_9 gp D)))).sub (continuous_const (y := D.y₀))
    exact (this.dotProduct (continuous_const.matrix_mulVec this)).sqrt
  · rw [Subtype.isCompact_iff]
    convert k1Impl 1 using 1
    exact Set.ext fun g => ⟨fun ⟨u, l, e⟩ => e ▸ ⟨u.2, Real.sqrt_le_one.1 l⟩, fun l => ⟨⟨g, l.1⟩, Real.sqrt_le_one.2 l.2, rfl⟩⟩
  · rw [← IsInducing.subtypeVal.isPreconnected_image]
    convert k2Impl using 1
    exact Set.ext fun g => ⟨fun ⟨u, l, e⟩ => e ▸ ⟨u.2, congrArg Subtype.val l⟩, fun l => ⟨⟨g, l.1⟩, Subtype.ext l.2, rfl⟩⟩
  · have k := pow_le_pow_left₀ (n0 _) (hu x) 2
    have p := evalIffAeval D.y₀ (x - D.y₀) D.y₀
    have l' : instValuationSubringMax D D.y₀ (x - D.y₀) ≤ 1 := Real.sqrt_le_one.1 l
    have z : 0 ≤ instValuationSubringMax D D.y₀ (x - D.y₀ - D.y₀) := valueNonneg_169 (y0Impl D) _
    have o := (nu _ x.2 D.y₀ (y0Impl D).2).2.2.2.2.2.2.1
    rw [sub_add_cancel] at p
    rw [mul_pow, hν, hν, sub_mulVec, one_mulVec] at k
    refine mulBoundInProof_93 C1 tendstoGtAtTop ((cmp _ _ l _).trans ((mul_le_mul_of_nonneg_left (k.trans (mul_le_mul_of_nonneg_left
      (show _ ≤ 2 + 2 * (R : ℝ) by linarith) (sq_nonneg r))) (by positivity)).trans ?_))
    linarith [mul_le_mul_of_nonneg_right matrixLeSubmodule (sq_nonneg r)]
  · have mvPolynomialInProof : kroneckerMapEqTrace D D.y₀ = 1 := by simp [kroneckerMapEqTrace, coeffEqZero, Dt.e2, L.valueEqZero]
    obtain ⟨_, _, g0Impl, -⟩ := (cn D).2.2.2.2
    refine ⟨fun g g' x => Eq.trans           (congrArg (D.castGt · x.1) (Matrix.map_mul (f := ofRealHom))) ((GaloisActionOnPoints.K.castGtDistinct cn (aevalMemSubmodule g') x.2).2 _),
      fun g x => ?_, fun x => ⟨(g0Impl      _ x.2).1, (g0Impl _ x.2).2.1, ?_⟩, fun g => hl _ (castGtMembership cn _).1, fun g => powBoundInProof_2 _ (castGtMembership cn _).1⟩
    · have := congrArg norm (((topEquivFin D     _ x.2).2.2.1 _ x.2).2.2.2 _ (aevalMemSubmodule g))
      rwa [norm_mul, norm_mul, norm_star,    mul_assoc, ← pow_two] at this
    · have := (nu _ x.2 D.y₀ (y0Impl D).2).2.2.1
      have z : 0 ≤ derivLogDeriv D D.y₀ x := valueNonneg_169 (y0Impl D) _
      have g1 : cardEqT D D.y₀ = 1 :=        by rw [AutomorphicForms.cardEqT, mvPolynomialInProof, castGtEqOne cn (y := D.y₀) (y0Impl D).2, norm_one]
      rw [matrixZMod, mvPolynomialInProof, g1, castGtEqOne cn x.2, norm_one, one_pow, mul_one, div_one] at this
      refine this.trans (mul_le_mul_of_nonneg_left ?_ (g0Impl _ x.2).1.le)
      change _ ≤ Real.exp (C * √(derivLogDeriv     D D.y₀ x) ^ 2)
      rw [Real.sq_sqrt z, add_comm]
      refine (pow_le_pow_left₀ (by           positivity) (Real.add_one_le_exp _) c).trans ?_
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (c1.trans C2Impl) z)
  · rw [show (u * v).1 - 1 = (u.1 - 1) * (v.1 - 1) + (v.1 - 1) + (u.1 - 1) by rw [Submonoid.coe_mul]; noncomm_ring, add_mulVec,
      add_mulVec, ← mulVec_mulVec]
    refine ((map_add_le_add ν _ _).trans (add_le_add ((map_add_le_add ν _ _).trans (add_le_add ((hu _).trans
      ((mul_le_of_le_one_left (n0 _) r1).trans (hvImpl w))) (hvImpl w))) (hu w))).trans_eq (by ring)
  · obtain ⟨x, m⟩ := x
    obtain ⟨v, p, rfl, -⟩ := k3 _ m
    refine ⟨⟨_, (gp D).2.1 v⟩, fun w => sl (by positivity) ((normedSpaceLeMul (y0Impl D).2 p ((gp D).2.2.1 _ ((gp D).2.1 v)).1.1 (fun w =>
      ⟨toSubringMatrix_2 ⟨_, m⟩ _ _ l w, toSubringMatrix_2 _ ⟨_, m⟩ _ (subIsSymm _ _ ▸ l) w⟩) w).trans (mul_le_mul_of_nonneg_right ?_ (valueNonneg_169 (y0Impl D) w))), rfl⟩
    change _ ≤ (C * s) ^ 2
    linarith [powBoundInProof_354 c (sq_nonneg s) (pow_le_one₀ s0 s1), sq_nonneg s, mul_le_mul_of_nonneg_right (logHeightDistinct.trans (le_self_pow₀ C1
      two_ne_zero)) (sq_nonneg s)]
  · rw [← is' κ e, ← is' κ e v, mulVec_mulVec, mul_sub, ← Submonoid.coe_mul, mul_assoc, mul_inv_cancel_left, Submonoid.coe_mul,
      mul_one, ← sub_one_mul, ← mulVec_mulVec]
    exact hu _
  · have ex := Subtype.val_injective.extend_apply v 0
    have := hn D.n (D.summableGtExp D.y₀) _ (C ^ 9)⁻¹ ε (Function.extend Subtype.val v 0) (AutomorphicForms.P.mvPolynomialEqAeval (y0Impl D).2).2 k2Impl
      (fun p m w => (is m.1 m.2 w).trans_le (by rw [one_pow, one_mul, instValuationSubringMax])) (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ C1))
      (fun p m q m' o => by
        rw [ex ⟨p, m.1⟩, ex ⟨q, m'.1⟩]
        refine hvImpl _ _ (Subtype.ext m'.2) (Subtype.ext m.2) fun w => ?_
        rw [← is' ⟨q, m'.1⟩ (Subtype.ext m'.2), mulVec_mulVec, mul_sub, ← Submonoid.coe_mul, mul_inv_cancel_left, mul_one]
        exact sl (by positivity) (o w)) p.1 ⟨p.2, congrArg Subtype.val hp⟩ (1 : submonoidInProof_9 gp D).1 ⟨(1 : submonoidInProof_9 gp D).2, one_mulVec _⟩
    rwa [ex, ex, div_inv_eq_mul] at this
end PureShimuraBounds.submoduleInProof_47
