import P.SiegelModularVarieties.ThetaSeriesAnalysis.ExpSym

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds.P
open SiegelModularVarieties Matrix Complex Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 matrixInProof_34 sym isTranscendenceBasisEqTrdeg submoduleInProof_11)
variable {g : ℕ}

theorem symIdentity_12 (v : submoduleInProof_9 g) (i j : Fin g) : sym v j i = sym v i j := by
  simp only [sym, of_apply]
  split_ifs with h1 h2 h2
  · obtain rfl := le_antisymm h1 h2; rfl
  · rfl
  · rfl
  · exact absurd (le_of_not_ge h1) h2
theorem symEqTop (v : submoduleInProof_9 g) : (sym v)ᵀ = sym v := by ext i j; exact symIdentity_12 v i j
theorem symIdentity_2 {X : Pt g} (h : Xᵀ = X) : sym (isTranscendenceBasisEqTrdeg X) = X := by
  ext i j; simp only [sym, isTranscendenceBasisEqTrdeg, of_apply]; split_ifs
  · rfl
  · exact congrFun (congrFun h i) j
theorem analyticAtGtSym (i j : Fin g) (v : submoduleInProof_9 g) : AnalyticAt ℂ (fun u => sym u i j) v := by
  simp only [sym, of_apply]; split_ifs <;> exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : matrixInProof_34 g => ℂ) _).analyticAt v

def AnalyticAtFderivCondition_3 (v Δ : submoduleInProof_9 g) (f : submoduleInProof_9 g → ℂ) (f' : ℂ) : Prop := AnalyticAt ℂ f v ∧ fderiv ℂ f v Δ = f'
namespace AnalyticAtFderivCondition_3
variable {v Δ : submoduleInProof_9 g} {f h : submoduleInProof_9 g → ℂ} {f' h' : ℂ}
theorem const (z : ℂ) : AnalyticAtFderivCondition_3 v Δ (fun _ => z) 0 := ⟨analyticAt_const, by simp⟩
theorem eq (a : AnalyticAtFderivCondition_3 v Δ f f') (e : f' = h') : AnalyticAtFderivCondition_3 v Δ f h' := e ▸ a
theorem congr (a : AnalyticAtFderivCondition_3 v Δ f f') (e : f =ᶠ[𝓝 v] h) : AnalyticAtFderivCondition_3 v Δ h f' := ⟨a.1.congr e, by rw [← e.fderiv_eq]; exact a.2⟩
theorem add (a : AnalyticAtFderivCondition_3 v Δ f f') (b : AnalyticAtFderivCondition_3 v Δ h h') : AnalyticAtFderivCondition_3 v Δ (fun u => f u + h u) (f' + h') :=
  ⟨a.1.fun_add b.1, by rw [fderiv_fun_add a.1.differentiableAt b.1.differentiableAt]; simp [a.2, b.2]⟩
theorem mul (a : AnalyticAtFderivCondition_3 v Δ f f') (b : AnalyticAtFderivCondition_3 v Δ h h') : AnalyticAtFderivCondition_3 v Δ (fun u => f u * h u) (f' * h v + f v * h') :=
  ⟨a.1.fun_mul b.1, by rw [fderiv_fun_mul a.1.differentiableAt b.1.differentiableAt]; simp [a.2, b.2]; ring⟩
theorem mprInProof {ι : Type} (s : Finset ι) {F : ι → submoduleInProof_9 g → ℂ} {F' : ι → ℂ} (a : ∀ i, AnalyticAtFderivCondition_3 v Δ (F i) (F' i)) :
    AnalyticAtFderivCondition_3 v Δ (fun u => ∑ i ∈ s, F i u) (∑ i ∈ s, F' i) :=
  ⟨Finset.analyticAt_fun_sum _ fun i _ => (a i).1, by
    rw [fderiv_fun_sum fun i _ => (a i).1.differentiableAt]; simp [fun i => (a i).2]⟩
theorem comp (a : AnalyticAtFderivCondition_3 v Δ f f') {k : ℂ → ℂ} {k' : ℂ} (hk : AnalyticAt ℂ k (f v)) (d : HasDerivAt k k' (f v)) :
    AnalyticAtFderivCondition_3 v Δ (fun u => k (f u)) (k' * f') :=
  ⟨hk.comp a.1, by
    have := (d.comp_hasFDerivAt v a.1.differentiableAt.hasFDerivAt).fderiv
    rw [show (fun u => k (f u)) = k ∘ f from rfl, this]; simp [a.2]⟩
theorem evalLePow (a : AnalyticAtFderivCondition_3 v Δ f f') (b : AnalyticAtFderivCondition_3 v Δ h h') (n : h v ≠ 0) :
    AnalyticAtFderivCondition_3 v Δ (fun u => f u / h u) (f' / h v - f v / h v * (h' / h v)) := by
  simp only [div_eq_mul_inv]
  exact (a.mul (b.comp (analyticAt_inv n) (hasDerivAt_inv n))).eq (by ring)
end AnalyticAtFderivCondition_3
def matrixInProof_3 {m n : Type} (v Δ : submoduleInProof_9 g) (F : submoduleInProof_9 g → Matrix m n ℂ) (F' : Matrix m n ℂ) : Prop :=
  ∀ i j, AnalyticAtFderivCondition_3 v Δ (fun u => F u i j) (F' i j)
theorem matrixInProof_3.mul {m n k : Type} [Fintype n] {v Δ : submoduleInProof_9 g} {F : submoduleInProof_9 g → Matrix m n ℂ} {H : submoduleInProof_9 g → Matrix n k ℂ} {F' H'}
    (a : matrixInProof_3 v Δ F F') (b : matrixInProof_3 v Δ H H') : matrixInProof_3 v Δ (fun u => F u * H u) (F' * H v + F v * H') := fun i j =>
  (AnalyticAtFderivCondition_3.mprInProof _ fun l => (a i l).mul (b l j)).eq (by simp [Matrix.mul_apply, Finset.sum_add_distrib])
theorem matrixInProof_3.const {m n : Type} {v Δ : submoduleInProof_9 g} (A : Matrix m n ℂ) : matrixInProof_3 v Δ (fun _ => A) 0 := fun _ _ => AnalyticAtFderivCondition_3.const _
theorem matrixInProof_3.detGtFromBlocks {v Δ : submoduleInProof_9 g} {A B C D : submoduleInProof_9 g → Pt g} {A' B' C' D'} (a : matrixInProof_3 v Δ A A') (b : matrixInProof_3 v Δ B B') (c : matrixInProof_3 v Δ C C')
    (d : matrixInProof_3 v Δ D D') : matrixInProof_3 v Δ (fun u => fromBlocks (A u) (B u) (C u) (D u)) (fromBlocks A' B' C' D') := by
  rintro (i | i) (j | j)
  exacts [a i j, b i j, c i j, d i j]
theorem analyticAtGtDet_4 {n : Type} [Fintype n] [DecidableEq n] {v : submoduleInProof_9 g} {F : submoduleInProof_9 g → Matrix n n ℂ}
    (a : ∀ i j, AnalyticAt ℂ (fun u => F u i j) v) : AnalyticAt ℂ (fun u => (F u).det) v := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul (Finset.analyticAt_fun_prod _ fun i _ => a _ _)
theorem detIdentity_12 {n : Type} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) (i j : n) :
    B⁻¹ i j = B.det⁻¹ * (B.updateRow j (Pi.single i 1)).det := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
theorem matrixInProof_3.fderivIdentity {v Δ : submoduleInProof_9 g} {B : submoduleInProof_9 g → Pt g} {B'} (b : matrixInProof_3 v Δ B B') (n : (B v).det ≠ 0) :
    matrixInProof_3 v Δ (fun u => (B u)⁻¹) (-((B v)⁻¹ * B' * (B v)⁻¹)) := by
  have d := analyticAtGtDet_4 fun i j => (b i j).1
  have a : matrixInProof_3 v Δ (fun u => (B u)⁻¹) (of fun i j => fderiv ℂ (fun u => (B u)⁻¹ i j) v Δ) := fun i j => ⟨by
    refine ((d.fun_inv n).fun_mul (analyticAtGtDet_4 (F := fun u => (B u).updateRow j (Pi.single i 1)) fun k l => ?_)).congr
      (Eventually.of_forall fun u => (detIdentity_12 (B u) i j).symm)
    simp only [updateRow_apply]; split_ifs
    exacts [analyticAt_const, (b k l).1], rfl⟩
  have e : _ = (0 : Pt g) := Matrix.ext fun i j => ((a.mul b i j).congr (h := fun _ => (1 : Pt g) i j)
    ((d.continuousAt.eventually_ne n).mono fun u hu => by simp only [nonsing_inv_mul _ hu.isUnit])).2.symm.trans (AnalyticAtFderivCondition_3.const _).2
  convert a using 1
  rw [← neg_mul, ← eq_neg_of_add_eq_zero_left e, Matrix.mul_assoc, mul_nonsing_inv _ n.isUnit, Matrix.mul_one]

theorem fromBlocksIdentity_15 {τ A B A' B' h E ρ ρ' β : Pt g} (h1 : A * B = 1) (h2 : B * A = 1) (h3 : A' * B' = 1) :
    ((fromBlocks 0 (A * E * A') 0 0 : matrixSymplecticGroup g ℂ) * (fromBlocks 1 0 (B' * h * B) 1 : matrixSymplecticGroup g ℂ) + (fromBlocks 1 τ 0 1 : matrixSymplecticGroup g ℂ) *
      (fromBlocks 0 0 (B' * (β + h * E * h) * B) 0 : matrixSymplecticGroup g ℂ)) * (fromBlocks A 0 0 B' : matrixSymplecticGroup g ℂ) +
      (fromBlocks 1 τ 0 1 : matrixSymplecticGroup g ℂ) * (fromBlocks 1 0 (B' * h * B) 1 : matrixSymplecticGroup g ℂ) *
        (fromBlocks (-(A * (ρ + E * h))) 0 0 (B' * (ρ' + h * E)) : matrixSymplecticGroup g ℂ) =
    (fromBlocks 1 τ 0 1 : matrixSymplecticGroup g ℂ) * (fromBlocks 1 0 (B' * h * B) 1 : matrixSymplecticGroup g ℂ) * (fromBlocks A 0 0 B' : matrixSymplecticGroup g ℂ) *
      (fromBlocks (-ρ) E β ρ' : matrixSymplecticGroup g ℂ) := by
  have k2Impl : ∀ X : Pt g, B * (A * X) = X := fun X => by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  have k3 : ∀ X : Pt g, A' * (B' * X) = X := fun X => by rw [← Matrix.mul_assoc, h3, Matrix.one_mul]
  simp only [fromBlocks_multiply, fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero,
    zero_add, mul_add, add_mul, mul_neg, neg_add, Matrix.mul_assoc, k2Impl, k3, h2, h3, fromBlocks_inj]
  refine ⟨by abel, by abel, by abel, by abel⟩

variable {M : ℕ}
structure ExpSymSubmoduleValuationSubringData (M : ℕ) (μ : (expSym g → ℂ) → submoduleInProof_9 g → ℂ) : Prop where
  f : ExpSymSmulAnalyticOnNhdSymData μ
  j1Impl : ∀ i, valuationSubringInProof (primrecGtUnpair_2 M) 1 fun v => μ (unitsEqMul M v i) v / powerSeries M v
  j2Impl : ∀ i j, valuationSubringInProof (primrecGtUnpair_2 M) 90 fun v => μ (w2Impl M v i j) v / powerSeries M v
  hValuationSubringGtPowerSeries : ∀ i j k, valuationSubringInProof (primrecGtUnpair_2 M) 90 fun v => μ (submoduleExpSym M v i j k) v / powerSeries M v
  hPowerSeriesGt : ∀ i j k l, valuationSubringInProof (primrecGtUnpair_2 M) 90 fun v => μ (submoduleInProof_20 M v i j k l) v / powerSeries M v
section
variable (schemeSetting : ExpSymExpCondition)
include schemeSetting
theorem subGtSchemeSetting (v : submoduleInProof_9 g) (i j : Fin g) : ExpExpSymCondition (w2Impl M v i j) :=
  subGt_14 schemeSetting (mulEqHasAntidiagonal_2 schemeSetting (inrInlSubmodule schemeSetting M v i) (inrInlSubmodule schemeSetting M v j)) (expSymGtZ schemeSetting _)
theorem schemeSettingSubGt (v : submoduleInProof_9 g) (i j k : Fin g) : ExpExpSymCondition (submoduleExpSym M v i j k) :=
  have c := fun z i => mulEqHasAntidiagonal_2 schemeSetting (expSymGtZ schemeSetting z) (inrInlSubmodule schemeSetting M v i)
  subGt_14 schemeSetting (mulEqHasAntidiagonal_2 schemeSetting (mulEqHasAntidiagonal_2 schemeSetting (inrInlSubmodule schemeSetting M v i) (inrInlSubmodule schemeSetting M v j)) (inrInlSubmodule schemeSetting M v k))
    (addGt_5 schemeSetting (addGt_5 schemeSetting (c _ _) (c _ _)) (c _ _))
theorem schemeSettingSubGt_2 (v : submoduleInProof_9 g) (i j k l : Fin g) : ExpExpSymCondition (submoduleInProof_20 M v i j k l) :=
  have c := fun z i j => mulEqHasAntidiagonal_2 schemeSetting (expSymGtZ schemeSetting z) (subGtSchemeSetting (M := M) schemeSetting v i j)
  subGt_14 schemeSetting (subGt_14 schemeSetting (mulEqHasAntidiagonal_2 schemeSetting (subGtSchemeSetting schemeSetting v i j) (subGtSchemeSetting schemeSetting v k l))
    (addGt_5 schemeSetting (addGt_5 schemeSetting (addGt_5 schemeSetting (c _ _ _) (c _ _ _)) (c _ _ _)) (c _ _ _))) (expSymGtZ schemeSetting _)
theorem inrInl_40 (jt : SubmoduleInrInlCondition) (hM : submoduleInProof_23 g M) (c : toLexInProof g M) : ExpSymSubmoduleValuationSubringData M (inrInl M c) :=
  ⟨inrInl_12 schemeSetting M c, fun i => valuationSubringInProof.existsArithmeticAbelianHeights (φ := primrecGtUnpair_2 M) (.inr (.inl (c, i))), fun i j => (jt g M hM c i j i i).1,
    fun i j k => (jt g M hM c i j k i).2.1, fun i j k l => (jt g M hM c i j k l).2.2⟩
theorem intermediateFieldInProof_67 (elimEqMonomial : IntermediateFieldInrInlCondition) (jt : SubmoduleInrInlCondition) (hM : submoduleInProof_23 g M) (k : Fin g → ℤ) (c : idealMvPowerSeries_2 g → ℕ) : ExpSymSubmoduleValuationSubringData M (intermediateFieldInProof M k c) := by
  obtain ⟨z, -, hz⟩ := elimEqMonomial g M k c hM.aIdentity hM.starIdentity
  have t : ∀ {b} {F : submoduleInProof_9 g → expSym g → ℂ}, (∀ v, ExpExpSymCondition (F v)) → (∀ d, valuationSubringInProof (primrecGtUnpair_2 M) b fun v => inrInl M d (F v) v / powerSeries M v) →
      valuationSubringInProof (primrecGtUnpair_2 M) b fun v => intermediateFieldInProof M k c (F v) v / powerSeries M v := fun h1 h2 =>
    (valuationSubringInProof.mprInProof Finset.univ fun d => (h2 d).coeffMemW (z d)).congr fun v hvImpl => by
      rw [hz _ (h1 v) v (vMembership_6 schemeSetting hvImpl), Finset.sum_div]; simp only [mul_div_assoc]
  have J := inrInl_40 schemeSetting jt hM
  exact ⟨intermediateFieldInProof_35 schemeSetting hM k c, fun i => t (fun v => inrInlSubmodule schemeSetting M v i) fun d => (J d).j1Impl i,
    fun i j => t (fun v => subGtSchemeSetting schemeSetting v i j) fun d => (J d).j2Impl i j,
    fun i j k => t (fun v => schemeSettingSubGt schemeSetting v i j k) fun d => (J d).hValuationSubringGtPowerSeries i j k,
    fun i j k l => t (fun v => schemeSettingSubGt_2 schemeSetting v i j k l) fun d => (J d).hPowerSeriesGt i j k l⟩

variable {μ : (expSym g → ℂ) → submoduleInProof_9 g → ℂ} (f : ExpSymSmulAnalyticOnNhdSymData μ) {v : submoduleInProof_9 g} (hvImpl : v ∈ mvPowerSeries g)
include f hvImpl
theorem normLeAdd {F : expSym g → ℂ} (hF : ExpExpSymCondition F) (k : Fin g) :
    μ (fun u => F u * unitsEqMul M v k u) v = ∑ j, μ (fun u => F u * u j) v * (intermediateFieldPowerSeries M v)⁻¹ j k := by
  simp only [mul_comm (μ _ v)]
  rw [← f.mprInProof schemeSetting (vMembership_6 schemeSetting hvImpl) _ _ fun j => mulEqHasAntidiagonal_2 schemeSetting hF (expSymGt schemeSetting j)]
  congr 1; funext u
  simp only [unitsEqMul, vecMul, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring
omit f in
theorem intermediateFieldEqZero_3 (mvPolynomialSubring : SubmoduleNonnegativeCondition) (hM : submoduleInProof_23 g M) (i j : Fin g) : intermediateFieldInProof M 0 0 (w2Impl M v i j) v = 0 := by
  have := (intermediateFieldInProof_35 schemeSetting hM 0 0).mprInProof schemeSetting (vMembership_6 schemeSetting hvImpl) Finset.univ ![1 / 4, -1 / 4]
    fun r => expSym_28 (M := M) schemeSetting (![Pi.single i 1 + Pi.single j 1, Pi.single i 1 - Pi.single j 1] r) v 2
  simp only [intermediateFieldEqZero schemeSetting mvPolynomialSubring hM _ hvImpl, mul_zero, Finset.sum_const_zero] at this
  rw [← this]; congr 1; funext u
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cons_val_zero, cons_val_succ, expSym_6, sumIdentity_326, affineHeightGt, w2Impl, mulVec_add, mulVec_sub,
    dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, Pi.add_apply, Pi.sub_apply, add_mul, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp [Pi.single_apply, mulCommTransposeMulEq M v i j]; ring
theorem powerSeriesGt_6 (mvPolynomialSubring : SubmoduleNonnegativeCondition) (hM : submoduleInProof_23 g M) (p : matrixInProof_34 g) {F : expSym g → ℂ} (hF : ExpExpSymCondition F) :
    AnalyticAtFderivCondition_3 v (XXImpl M p v) (fun u => μ F u / powerSeries M u) (∑ q : Fin g × Fin g, Real.pi * I * sym (Pi.single p 1) q.1 q.2 *
      (μ (fun u => w2Impl M v q.1 q.2 u * F u) v / powerSeries M v)) := by
  have hH := vMembership_6 schemeSetting hvImpl
  have e : ∀ u : expSym g, u ⬝ᵥ sym (XXImpl M p v) *ᵥ u = ∑ q : Fin g × Fin g, sym (Pi.single p 1) q.1 q.2 * w2Impl M v q.1 q.2 u +
      ∑ q : Fin g × Fin g, sym (Pi.single p 1) q.1 q.2 * prodMemF M v q.1 q.2 := fun u => by
    rw [XXImpl, symIdentity_2 (by simp [transpose_mul, symEqTop, Matrix.mul_assoc]), ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec u, mulVec_transpose, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
    simp only [dotProduct, mulVec, Finset.mul_sum, w2Impl, unitsEqMul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have d : ∀ {μ}, ExpSymSmulAnalyticOnNhdSymData μ → ∀ {F}, ExpExpSymCondition F → AnalyticAtFderivCondition_3 v (XXImpl M p v) (μ F) (Real.pi * I * (∑ q : Fin g × Fin g,
      sym (Pi.single p 1) q.1 q.2 * μ (fun u => w2Impl M v q.1 q.2 u * F u) v +
      (∑ q : Fin g × Fin g, sym (Pi.single p 1) q.1 q.2 * prodMemF M v q.1 q.2) * μ F v)) := fun f F hF =>
    ⟨f.analyticAtGtPolynomial F hF v hH, by
      have t := fun q : Fin g × Fin g => mulEqHasAntidiagonal_2 schemeSetting (subGtSchemeSetting (M := M) schemeSetting v q.1 q.2) hF
      rw [f.matrixDim_3 F hF v hH, ← f.mprInProof schemeSetting hH _ _ t, ← f.coeffMemW _ F,
        ← f.add' hH (sumGt_10 schemeSetting _ fun q => mulEqHasAntidiagonal_2 schemeSetting (expSymGtZ schemeSetting _) (t q)) (mulEqHasAntidiagonal_2 schemeSetting (expSymGtZ schemeSetting _) hF)]
      simp only [e, add_mul, Finset.sum_mul _ _ (F _), mul_assoc]⟩
  have h0 : powerSeries M v ≠ 0 := intermediateFieldNeZero_3 mvPolynomialSubring hM hvImpl 0
  refine ((d f hF).evalLePow (d (intermediateFieldInProof_35 schemeSetting hM 0 0) (expSym_11 schemeSetting)) h0).eq ?_
  have z := intermediateFieldEqZero_3 schemeSetting hvImpl mvPolynomialSubring hM
  simp only [Pi.one_apply, mul_one, z, mul_zero, Finset.sum_const_zero, zero_add, mul_assoc, ← Finset.mul_sum,
    ← mul_div_assoc, ← Finset.sum_div]
  change _ / powerSeries M v - _ * (_ * (_ * (_ * powerSeries M v))) / powerSeries M v = _
  change _ - _ / powerSeries M v * _ / _ = _
  field_simp; ring
end

end SiegelOptimalBounds.P
