import P.SiegelModularVarieties.ThetaSeriesAnalysis.Const

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds.P
open SiegelModularVarieties Matrix Complex Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 matrixInProof_34 sym isTranscendenceBasisEqTrdeg submoduleInProof_11)
variable {g M : ℕ}

abbrev EEImpl (p : matrixInProof_34 g) : Pt g := sym (Pi.single p 1)
def subalgebraMatrixOfReal (p : matrixInProof_34 g) (f : Fin g → Fin g → ℂ) : ℂ := ∑ q : Fin g × Fin g, Real.pi * I * EEImpl p q.1 q.2 * f q.1 q.2
theorem valuationSubringGt_4 {ν : Type} {φ : ν → submoduleInProof_9 g → ℂ} {b : ℕ} (p : matrixInProof_34 g) {f : Fin g → Fin g → submoduleInProof_9 g → ℂ} (h : ∀ i j, valuationSubringInProof φ b (f i j)) :
    valuationSubringInProof φ b fun v => subalgebraMatrixOfReal p fun i j => f i j v := valuationSubringInProof.mprInProof _ fun q => (h q.1 q.2).coeffMemW _
theorem addIdentity_768 (p : matrixInProof_34 g) (f f' : Fin g → Fin g → ℂ) : subalgebraMatrixOfReal p (fun i j => f i j + f' i j) = subalgebraMatrixOfReal p f + subalgebraMatrixOfReal p f' := by
  simp only [subalgebraMatrixOfReal, mul_add, Finset.sum_add_distrib]
theorem sumIdentity_518 (p : matrixInProof_34 g) (f : Fin g → Fin g → Fin g → ℂ) (a : Fin g → ℂ) :
    ∑ k, subalgebraMatrixOfReal p (f k) * a k = subalgebraMatrixOfReal p fun i j => ∑ k, f k i j * a k := by
  simp only [subalgebraMatrixOfReal, Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
theorem addEqMul_87 (p : matrixInProof_34 g) (x y : Fin g → ℂ) :
    subalgebraMatrixOfReal p (fun i j => y i * x j + y j * x i) = 2 * Real.pi * I * (x ⬝ᵥ EEImpl p *ᵥ y) := by
  have h : ∀ x y : Fin g → ℂ, subalgebraMatrixOfReal p (fun i j => y j * x i) = Real.pi * I * (x ⬝ᵥ EEImpl p *ᵥ y) := fun x y => by
    simp only [subalgebraMatrixOfReal, Fintype.sum_prod_type, dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [addIdentity_768, h]
  simp only [mul_comm (y _)]
  rw [h, dotProduct_mulVec y, ← mulVec_transpose, symEqTop, dotProduct_comm]; ring

section
variable (schemeSetting : ExpSymExpCondition) (mvPolynomialSubring : SubmoduleNonnegativeCondition) (hM : submoduleInProof_23 g M) (p : matrixInProof_34 g) {μ : (expSym g → ℂ) → submoduleInProof_9 g → ℂ} (f : ExpSymSmulAnalyticOnNhdSymData μ) {v : submoduleInProof_9 g} (hvImpl : v ∈ mvPowerSeries g)
include schemeSetting mvPolynomialSubring hM f hvImpl
theorem hd0Impl : AnalyticAtFderivCondition_3 v (XXImpl M p v) (fun u => μ 1 u / powerSeries M u) (subalgebraMatrixOfReal p fun i j => μ (w2Impl M v i j) v / powerSeries M v) := by
  simpa only [Pi.one_apply, mul_one, subalgebraMatrixOfReal] using powerSeriesGt_6 schemeSetting f hvImpl mvPolynomialSubring hM p (expSym_11 schemeSetting)
theorem hd1Impl : ∃ d : Fin g → ℂ, (∀ j, AnalyticAtFderivCondition_3 v (XXImpl M p v) (fun u => μ (fun x => x j) u / powerSeries M u) (d j)) ∧
    ∀ k, (d ᵥ* (intermediateFieldPowerSeries M v)⁻¹) k = subalgebraMatrixOfReal p (fun i j => μ (submoduleExpSym M v i j k) v / powerSeries M v) +
      ((fun l => μ (unitsEqMul M v l) v / powerSeries M v) ᵥ* (EEImpl p * (2 * Real.pi * I : ℂ) • prodMemF M v)) k := by
  refine ⟨fun l => subalgebraMatrixOfReal p fun i j => μ (fun u => w2Impl M v i j u * u l) v / powerSeries M v,
    fun j => powerSeriesGt_6 schemeSetting f hvImpl mvPolynomialSubring hM p (expSymGt schemeSetting j), fun k => ?_⟩
  have c := fun z i => mulEqHasAntidiagonal_2 schemeSetting (expSymGtZ schemeSetting z) (inrInlSubmodule schemeSetting M v i)
  have e : ∀ i j, ∑ l, μ (fun u => w2Impl M v i j u * u l) v / powerSeries M v * (intermediateFieldPowerSeries M v)⁻¹ l k = μ (submoduleExpSym M v i j k) v / powerSeries M v +
      (prodMemF M v i k * (μ (unitsEqMul M v j) v / powerSeries M v) + prodMemF M v j k * (μ (unitsEqMul M v i) v / powerSeries M v)) := fun i j => by
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← mul_div_assoc, ← add_div]
    rw [← normLeAdd schemeSetting f hvImpl (subGtSchemeSetting schemeSetting v i j), ← f.coeffMemW, ← f.coeffMemW, ← f.add' (vMembership_6 schemeSetting hvImpl) (c _ _) (c _ _),
      ← f.add' (vMembership_6 schemeSetting hvImpl) (schemeSettingSubGt schemeSetting v i j k) (addGt_5 schemeSetting (c _ _) (c _ _))]
    congr 2; funext u; simp only [w2Impl, submoduleExpSym]; ring
  refine (sumIdentity_518 p (fun l i j => μ (fun u => w2Impl M v i j u * u l) v / powerSeries M v) _).trans ?_
  simp only [e]
  rw [addIdentity_768, addEqMul_87 p _ fun i => prodMemF M v i k, Matrix.mul_smul, vecMul_smul]
  rfl
end

theorem schemeSettingMemNhds : ValuationConditionMvPolynomial_2 := by
  intro schemeSetting elimEqMonomial mvPolynomialSubring jt g M hM
  have SubmoduleInrInlCondition := intermediateFieldInProof_67 schemeSetting elimEqMonomial jt hM
  have SubringSubfieldCondition := inrInl_40 schemeSetting jt hM
  have nb : ∀ v ∈ mvPowerSeries g, ∀ᶠ u in 𝓝 v, u ∈ mvPowerSeries g := fun v hvImpl => (schemeSetting g).2.2.2.2.1.mem_nhds hvImpl
  have ne : ∀ v ∈ mvPowerSeries g, ∀ i j c, intermediateFieldInProof M (eeImpl i + eeImpl j) c 1 v ≠ 0 := fun v hvImpl => ((mvPolynomialSubring g M hM).2.2 v hvImpl).1
  have n1 : ∀ v ∈ mvPowerSeries g, ∀ i, intermediateFieldInProof M (eeImpl (some i)) 0 1 v ≠ 0 := fun v hvImpl i => by simpa [eeImpl] using ne v hvImpl (some i) none 0
  have n0 : ∀ v ∈ mvPowerSeries g, powerSeries M v ≠ 0 := fun v hvImpl => intermediateFieldNeZero_3 mvPolynomialSubring hM hvImpl 0
  have powBoundInProof_14 : ∀ v ∈ mvPowerSeries g, (intermediateFieldPowerSeries M v).det ≠ 0 := fun v hvImpl => ((mvPolynomialSubring g M hM).2.2 v hvImpl).2.1
  let o : toLexInProof g M := fun _ => ⟨0, hM.aIdentity⟩
  have lieLeNorm : ∀ i j, valuationSubringInProof (primrecGtUnpair_2 M) 1 fun v => powerSeries M v / intermediateFieldInProof M (eeImpl i + eeImpl j) 0 1 v := fun i j =>
    valuationSubringInProof.existsArithmeticAbelianHeights (φ := primrecGtUnpair_2 M) (.inr (.inr ((i, j), o)))
  have i1Impl : ∀ i, valuationSubringInProof (primrecGtUnpair_2 M) 1 fun v => powerSeries M v / intermediateFieldInProof M (eeImpl (some i)) 0 1 v := fun i => by simpa [eeImpl] using lieLeNorm (some i) none
  have hPowerSeriesIdentity_26 : ∀ {μ}, ExpSymSmulAnalyticOnNhdSymData μ → ∀ v ∈ mvPowerSeries g, ∀ k, μ (unitsEqMul M v k) v / powerSeries M v =
      ∑ j, μ (fun x => x j) v / powerSeries M v * (intermediateFieldPowerSeries M v)⁻¹ j k := fun f v hvImpl k => by
    have := normLeAdd (M := M) schemeSetting f hvImpl (expSym_11 schemeSetting) k
    simp only [Pi.one_apply, one_mul] at this
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← this]
  let d2 := fun (p : matrixInProof_34 g) (μ : (expSym g → ℂ) → submoduleInProof_9 g → ℂ) v => subalgebraMatrixOfReal p fun i j => μ (w2Impl M v i j) v / powerSeries M v
  let d3 := fun (p : matrixInProof_34 g) (μ : (expSym g → ℂ) → submoduleInProof_9 g → ℂ) k v => subalgebraMatrixOfReal p fun i j => μ (submoduleExpSym M v i j k) v / powerSeries M v
  let ρ : matrixInProof_34 g → submoduleInProof_9 g → Pt g := fun p v => of fun l k => (d3 p (intermediateFieldInProof M (eeImpl (some l)) 0) k v -
    (1 : Pt g) l k * d2 p (intermediateFieldInProof M (eeImpl (some l)) 0) v) * (powerSeries M v / intermediateFieldInProof M (eeImpl (some l)) 0 1 v)
  have hValuationSubringIdentity_10 : ∀ p l k, valuationSubringInProof (primrecGtUnpair_2 M) 91 fun v => ρ p v l k := fun p l k =>
    ((valuationSubringGt_4 p fun i j => (SubmoduleInrInlCondition _ _).hValuationSubringGtPowerSeries i j k).intermediateFieldGt ((valuationSubringGt_4 p (SubmoduleInrInlCondition _ _).j2Impl).coeffMemW _)).mul (i1Impl l)
  let h : submoduleInProof_9 g → Pt g := fun v => (2 * Real.pi * I : ℂ) • prodMemF M v
  have dBImpl : ∀ p, ∀ v ∈ mvPowerSeries g, matrixInProof_3 v (XXImpl M p v) (intermediateFieldPowerSeries M) ((ρ p v + EEImpl p * h v) * intermediateFieldPowerSeries M v) := fun p v hvImpl => by
    have hB := mul_nonsing_inv _ (powBoundInProof_14 v hvImpl).isUnit
    choose d hd e using fun l => hd1Impl schemeSetting mvPolynomialSubring hM p (SubmoduleInrInlCondition (eeImpl (some l)) 0).f hvImpl
    have k : matrixInProof_3 v (XXImpl M p v) (intermediateFieldPowerSeries M) (of fun l j => (d l j - intermediateFieldPowerSeries M v l j * d2 p (intermediateFieldInProof M (eeImpl (some l)) 0) v) *
        (powerSeries M v / intermediateFieldInProof M (eeImpl (some l)) 0 1 v)) := fun l j => by
      have a := n1 v hvImpl l
      have b := n0 v hvImpl
      refine (((hd l j).evalLePow (hd0Impl schemeSetting mvPolynomialSubring hM p (SubmoduleInrInlCondition _ _).f hvImpl) (div_ne_zero a b)).congr
        ((nb v hvImpl).mono fun u hu => div_div_div_cancel_right₀ (n0 u hu) _ _)).eq ?_
      simp only [intermediateFieldPowerSeries, of_apply, d2]; field_simp
    convert k using 1
    refine Eq.trans (congrArg (· * intermediateFieldPowerSeries M v) (Eq.symm ?_)) (nonsing_inv_mul_cancel_right _ _ (powBoundInProof_14 v hvImpl).isUnit)
    ext l k
    have a := n1 v hvImpl l
    have b := n0 v hvImpl
    have q : (fun i => intermediateFieldInProof M (eeImpl (some l)) 0 (unitsEqMul M v i) v / powerSeries M v) =
        (intermediateFieldInProof M (eeImpl (some l)) 0 1 v / powerSeries M v) • Pi.single l 1 := by
      funext i
      rw [hPowerSeriesIdentity_26 (SubmoduleInrInlCondition _ _).f v hvImpl, Pi.smul_apply, Pi.single_apply, smul_eq_mul, if_congr eq_comm rfl rfl, ← Matrix.one_apply,
        ← hB, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [intermediateFieldPowerSeries, of_apply]; field_simp
    have e' := e l k
    rw [q, smul_vecMul, single_one_vecMul, Pi.smul_apply, smul_eq_mul] at e'
    have : (of (fun l j => (d l j - intermediateFieldPowerSeries M v l j * d2 p (intermediateFieldInProof M (eeImpl (some l)) 0) v) * (powerSeries M v / intermediateFieldInProof M (eeImpl (some l)) 0 1 v)) *
        (intermediateFieldPowerSeries M v)⁻¹) l k = ((d l ᵥ* (intermediateFieldPowerSeries M v)⁻¹) k - (intermediateFieldPowerSeries M v * (intermediateFieldPowerSeries M v)⁻¹) l k * d2 p (intermediateFieldInProof M (eeImpl (some l)) 0) v) *
          (powerSeries M v / intermediateFieldInProof M (eeImpl (some l)) 0 1 v) := by
      simp only [Matrix.mul_apply, of_apply, vecMul, dotProduct, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hB, e']
    simp only [Matrix.add_apply, ρ, of_apply, d3, h, Matrix.row]; field_simp; ring
  have dA : ∀ p, ∀ v ∈ mvPowerSeries g, matrixInProof_3 v (XXImpl M p v) (fun u => (intermediateFieldPowerSeries M u)⁻¹) (-((intermediateFieldPowerSeries M v)⁻¹ * (ρ p v + EEImpl p * h v))) := fun p v hvImpl => by
    simpa only [Matrix.mul_assoc, mul_nonsing_inv _ (powBoundInProof_14 v hvImpl).isUnit, Matrix.mul_one] using (dBImpl p v hvImpl).fderivIdentity (powBoundInProof_14 v hvImpl)
  have polynomialDerivative_8 : ∀ p a, ∃ D, valuationSubringInProof (primrecGtUnpair_2 M) 200 D ∧ ∀ v ∈ mvPowerSeries g, AnalyticAtFderivCondition_3 v (XXImpl M p v) (primrecGtUnpair_2 M a) (D v) := by
    rintro p (c | ⟨c, k⟩ | ⟨⟨i, j⟩, c⟩)
    · exact ⟨_, (valuationSubringGt_4 p (SubringSubfieldCondition c).j2Impl).mono, fun v hvImpl => hd0Impl schemeSetting mvPolynomialSubring hM p (SubringSubfieldCondition c).f hvImpl⟩
    · refine ⟨_, ((valuationSubringGt_4 p fun i j => (SubringSubfieldCondition c).hValuationSubringGtPowerSeries i j k).mono.intermediateFieldGt (valuationSubringInProof.mprInProof Finset.univ fun l => ((SubringSubfieldCondition c).j1Impl l).mul (hValuationSubringIdentity_10 p l k))).mono,
        fun v hvImpl => ?_⟩
      obtain ⟨d, hd, e⟩ := hd1Impl schemeSetting mvPolynomialSubring hM p (SubringSubfieldCondition c).f hvImpl
      refine ((AnalyticAtFderivCondition_3.mprInProof Finset.univ fun j => (hd j).mul (dA p v hvImpl j k)).congr
        ((nb v hvImpl).mono fun u hu => (hPowerSeriesIdentity_26 (SubringSubfieldCondition c).f u hu k).symm)).eq ?_
      have q : (fun l => inrInl M c (unitsEqMul M v l) v / powerSeries M v) = (fun j => inrInl M c (fun x => x j) v / powerSeries M v) ᵥ* (intermediateFieldPowerSeries M v)⁻¹ :=
        funext (hPowerSeriesIdentity_26 (SubringSubfieldCondition c).f v hvImpl)
      rw [Finset.sum_add_distrib]
      change (d ᵥ* _) k + ((fun j => inrInl M c (fun x => x j) v / powerSeries M v) ᵥ* _) k =
        _ - ((fun l => inrInl M c (unitsEqMul M v l) v / powerSeries M v) ᵥ* ρ p v) k
      rw [vecMul_neg, ← vecMul_vecMul, ← q, vecMul_add, e]
      simp only [Pi.neg_apply, Pi.add_apply, h]; ring
    · let a : inlInr_2 g M := .inr (.inr ((i, j), c))
      refine ⟨_, (((valuationSubringGt_4 p (SubmoduleInrInlCondition (eeImpl i + eeImpl j) fun i => c i).j2Impl).mul ((valuationSubringInProof.existsArithmeticAbelianHeights a).mul (valuationSubringInProof.existsArithmeticAbelianHeights a))).existsCharZeroIsAlgClosed).mono, fun v hvImpl => ?_⟩
      have a1 := ne v hvImpl i j fun i => c i
      have b := n0 v hvImpl
      refine (((AnalyticAtFderivCondition_3.const 1).evalLePow (hd0Impl schemeSetting mvPolynomialSubring hM p (SubmoduleInrInlCondition _ _).f hvImpl) (div_ne_zero a1 b)).congr
        (Eventually.of_forall fun u => one_div_div _ _)).eq ?_
      simp only [a, primrecGtUnpair_2]; field_simp; ring
  refine ⟨fun a v hvImpl => ?_, fun p => ⟨fun a => ?_, fun k => ?_, ?_⟩⟩
  · rcases a with c | ⟨c, k⟩ | ⟨⟨i, j⟩, c⟩
    · exact ((SubringSubfieldCondition c).f.analyticAtGtPolynomial _ (expSym_11 schemeSetting) v (vMembership_6 schemeSetting hvImpl)).fun_div ((SubmoduleInrInlCondition 0 0).f.analyticAtGtPolynomial _ (expSym_11 schemeSetting) v (vMembership_6 schemeSetting hvImpl)) (n0 v hvImpl)
    · obtain ⟨D, -, hD⟩ := polynomialDerivative_8 ⟨(k, k), le_rfl⟩ (.inr (.inl (c, k)))
      exact (hD v hvImpl).1
    · exact ((SubmoduleInrInlCondition 0 0).f.analyticAtGtPolynomial _ (expSym_11 schemeSetting) v (vMembership_6 schemeSetting hvImpl)).fun_div ((SubmoduleInrInlCondition _ _).f.analyticAtGtPolynomial _ (expSym_11 schemeSetting) v (vMembership_6 schemeSetting hvImpl))
        (ne v hvImpl i j _)
  · obtain ⟨D, h1, h2⟩ := polynomialDerivative_8 p a
    exact h1.congr fun v hvImpl => (h2 v hvImpl).2
  · refine (((((valuationSubringGt_4 p (SubmoduleInrInlCondition (eeImpl (some k.1.1) + eeImpl (some k.1.2)) 0).j2Impl).mul (lieLeNorm (some k.1.1) (some k.1.2))).intermediateFieldGt
      ((valuationSubringGt_4 p (SubmoduleInrInlCondition (eeImpl (some k.1.1)) 0).j2Impl).mul (i1Impl k.1.1))).intermediateFieldGt
      ((valuationSubringGt_4 p (SubmoduleInrInlCondition (eeImpl (some k.1.2)) 0).j2Impl).mul (i1Impl k.1.2))).coeffMemW (2 * Real.pi * I)⁻¹).mono.congr fun v hvImpl => ?_
    have analyticAtGtPolynomial := fun q => ((mvPolynomialSubring g M hM).1 q v hvImpl).1
    have s : AnalyticAtFderivCondition_3 v (XXImpl M p v) (fun u => u k + maxLeRange M u k) (matrixInProof_32 M v p k) := (AnalyticAtFderivCondition_3.add
      ⟨(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : matrixInProof_34 g => ℂ) k).analyticAt v, rfl⟩ ⟨analyticAtGtPolynomial k, rfl⟩).eq (by
        rw [ContinuousLinearMap.fderiv, matrixInProof_32, of_apply, Pi.add_apply,
          fderiv_pi (φ := fun q u => maxLeRange M u q) fun q => (analyticAtGtPolynomial q).differentiableAt]
        rfl)
    have x := ((AnalyticAtFderivCondition_3.const (2 * Real.pi * I)).mul s).comp analyticAt_cexp (hasDerivAt_exp _)
    have H := fun k => hd0Impl schemeSetting mvPolynomialSubring hM p (SubmoduleInrInlCondition k 0).f hvImpl
    have a1 := n1 v hvImpl k.1.1
    have a2 := n1 v hvImpl k.1.2
    have a3 := ne v hvImpl (some k.1.1) (some k.1.2) 0
    have b := n0 v hvImpl
    have y := ((H (eeImpl (some k.1.1) + eeImpl (some k.1.2))).evalLePow ((H _).mul (H _))
      (mul_ne_zero (div_ne_zero a1 b) (div_ne_zero a2 b))).congr (h := fun u => ex (u k + maxLeRange M u k))
      ((nb v hvImpl).mono fun u hu => by
        have := n0 u hu; have := n1 u hu k.1.1; have := n1 u hu k.1.2
        simp only [((mvPolynomialSubring g M hM).2.2 u hu).2.2.2 k]; field_simp)
    have z := x.2.symm.trans y.2
    have w : exp (2 * Real.pi * I * (v k + maxLeRange M v k)) = _ := ((mvPolynomialSubring g M hM).2.2 v hvImpl).2.2.2 k
    rw [w, zero_mul, zero_add] at z
    have t := two_pi_I_ne_zero
    generalize 2 * (Real.pi : ℂ) * I = κ at t z ⊢
    field_simp at z ⊢
    linear_combination z
  · let β : submoduleInProof_9 g → Pt g := fun v => of fun k l => 2 * Real.pi * I * subalgebraMatrixOfReal p fun i j => intermediateFieldInProof M 0 0 (submoduleInProof_20 M v i j k l) v / powerSeries M v
    refine ⟨fun v => fromBlocks (-ρ p v) (EEImpl p) (β v) (ρ p v)ᵀ, ?_, fun v hvImpl i j => ?_⟩
    · rintro (i | i) (j | j)
      exacts [(hValuationSubringIdentity_10 p i j).existsCharZeroIsAlgClosed.mono, valuationSubringInProof.const _, ((valuationSubringGt_4 p fun a b => (SubmoduleInrInlCondition 0 0).hPowerSeriesGt a b i j).coeffMemW _).mono, (hValuationSubringIdentity_10 p j i).mono]
    have h1 := nonsing_inv_mul _ (powBoundInProof_14 v hvImpl).isUnit
    have h2 := mul_nonsing_inv _ (powBoundInProof_14 v hvImpl).isUnit
    have h3 : (intermediateFieldPowerSeries M v)⁻¹ᵀ * (intermediateFieldPowerSeries M v)ᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
    have h4 : (intermediateFieldPowerSeries M v)ᵀ * (intermediateFieldPowerSeries M v)⁻¹ᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
    have un : ∀ X : Pt g, (intermediateFieldPowerSeries M v)ᵀ * ((intermediateFieldPowerSeries M v)⁻¹ᵀ * X * (intermediateFieldPowerSeries M v)⁻¹) * intermediateFieldPowerSeries M v = X := fun X => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h4, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
    have logInProof_5 : (2 * Real.pi * I : ℂ) • ofRealIdentity_4 M v = (intermediateFieldPowerSeries M v)ᵀ * h v * intermediateFieldPowerSeries M v := by
      simp only [h, prodMemF, Matrix.mul_smul, Matrix.smul_mul, un]
    have hT : (h v)ᵀ = h v := by ext i j; simp only [h, transpose_apply, Matrix.smul_apply, mulCommTransposeMulEq M v i j]
    have differentiableOnInProof : matrixInProof_3 v (XXImpl M p v) sym ((intermediateFieldPowerSeries M v)⁻¹ * EEImpl p * (intermediateFieldPowerSeries M v)⁻¹ᵀ) := fun i j => ⟨analyticAtGtSym i j v, by
      rw [← symIdentity_2 (X := _ * _ * _) (by simp [transpose_mul, symEqTop, Matrix.mul_assoc])]
      change _ = sym (XXImpl M p v) i j
      generalize XXImpl M p v = Δ
      simp only [sym, of_apply]
      split_ifs <;> exact DFunLike.congr_fun (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : matrixInProof_34 g => ℂ) _).fderiv Δ⟩
    have memPowIdealOfVarsIff : matrixInProof_3 v (XXImpl M p v) (fun u => (2 * Real.pi * I : ℂ) • ofRealIdentity_4 M u) ((intermediateFieldPowerSeries M v)ᵀ * (β v + h v * EEImpl p * h v) * intermediateFieldPowerSeries M v) := by
      have f := (SubmoduleInrInlCondition 0 0).f
      have hH := vMembership_6 schemeSetting hvImpl
      let D : Pt g := of fun k l => subalgebraMatrixOfReal p fun i j => intermediateFieldInProof M 0 0 (fun u => w2Impl M v i j u * (u k * u l)) v / powerSeries M v
      have e : (2 * Real.pi * I : ℂ) • ((intermediateFieldPowerSeries M v)⁻¹ᵀ * D * (intermediateFieldPowerSeries M v)⁻¹) = β v + h v * EEImpl p * h v := by
        ext k l
        have c := fun z i j => mulEqHasAntidiagonal_2 schemeSetting (expSymGtZ schemeSetting z) (subGtSchemeSetting (M := M) schemeSetting v i j)
        have e1 : ∀ i j, ∑ b, (∑ a, intermediateFieldInProof M 0 0 (fun u => w2Impl M v i j u * (u a * u b)) v / powerSeries M v * (intermediateFieldPowerSeries M v)⁻¹ a k) *
            (intermediateFieldPowerSeries M v)⁻¹ b l = intermediateFieldInProof M 0 0 (submoduleInProof_20 M v i j k l) v / powerSeries M v + (prodMemF M v i l * prodMemF M v k j + prodMemF M v j l * prodMemF M v k i) := by
          intro i j
          have b := n0 v hvImpl
          have r : ∀ b, ∑ a, intermediateFieldInProof M 0 0 (fun u => w2Impl M v i j u * (u a * u b)) v * (intermediateFieldPowerSeries M v)⁻¹ a k =
              intermediateFieldInProof M 0 0 (fun u => w2Impl M v i j u * unitsEqMul M v k u * u b) v := fun b => by
            have := normLeAdd (M := M) schemeSetting f hvImpl (mulEqHasAntidiagonal_2 schemeSetting (subGtSchemeSetting (M := M) schemeSetting v i j) (expSymGt schemeSetting b)) k
            refine (Finset.sum_congr rfl fun a _ => ?_).trans (this.symm.trans ?_)
            · congr 2; funext u; ring
            · congr 1; funext u; ring
          simp only [div_mul_eq_mul_div, ← Finset.sum_div, r]
          rw [← normLeAdd schemeSetting f hvImpl (mulEqHasAntidiagonal_2 schemeSetting (subGtSchemeSetting schemeSetting v i j) (inrInlSubmodule schemeSetting M v k)), div_add' _ _ _ b]
          have s := f.mprInProof schemeSetting hH Finset.univ ![1, prodMemF M v i k, prodMemF M v i l, prodMemF M v j k, prodMemF M v j l, prodMemF M v k l,
            prodMemF M v i l * prodMemF M v k j + prodMemF M v j l * prodMemF M v k i]
            (F := ![submoduleInProof_20 M v i j k l, w2Impl M v j l, w2Impl M v j k, w2Impl M v i l, w2Impl M v i k, w2Impl M v i j, 1]) fun r => by
              fin_cases r
              exacts [schemeSettingSubGt_2 schemeSetting v _ _ _ _, subGtSchemeSetting schemeSetting v _ _, subGtSchemeSetting schemeSetting v _ _, subGtSchemeSetting schemeSetting v _ _, subGtSchemeSetting schemeSetting v _ _, subGtSchemeSetting schemeSetting v _ _,
                expSym_11 schemeSetting]
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cons_val_zero, cons_val_succ, intermediateFieldEqZero_3 schemeSetting hvImpl mvPolynomialSubring hM, mul_zero,
            zero_add, add_zero, one_mul] at s
          rw [powerSeries, ← s]; congr 2; funext u
          simp only [submoduleInProof_20, w2Impl, Pi.one_apply, mulCommTransposeMulEq M v j k, mulCommTransposeMulEq M v i k]; ring
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply (M := _ * D), Matrix.mul_apply (N := D), transpose_apply, D,
          of_apply, mul_comm ((intermediateFieldPowerSeries M v)⁻¹ _ k), sumIdentity_518, e1]
        rw [addIdentity_768, addEqMul_87 p (fun j => prodMemF M v k j) fun i => prodMemF M v i l, mul_add, Matrix.mul_assoc]
        simp only [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        rfl
      rw [← e, Matrix.mul_smul, Matrix.smul_mul, un]
      exact fun k l => ((AnalyticAtFderivCondition_3.const _).mul (powerSeriesGt_6 schemeSetting f hvImpl mvPolynomialSubring hM p (mulEqHasAntidiagonal_2 schemeSetting (expSymGt schemeSetting k) (expSymGt schemeSetting l)))).eq (by
        rw [zero_mul, zero_add]; rfl)
    have natDegreeLeIffCoeffEqZeroCoeffEq : matrixInProof_3 v (XXImpl M p v) (fun u => (intermediateFieldPowerSeries M u)ᵀ) ((intermediateFieldPowerSeries M v)ᵀ * ((ρ p v)ᵀ + h v * EEImpl p)) := fun i j =>
      (dBImpl p v hvImpl j i).eq (by
        rw [← transpose_apply (_ * _), transpose_mul, transpose_add, transpose_mul, hT, symEqTop])
    have := ((((matrixInProof_3.const 1).detGtFromBlocks differentiableOnInProof (matrixInProof_3.const 0) (matrixInProof_3.const 1)).mul ((matrixInProof_3.const 1).detGtFromBlocks (matrixInProof_3.const 0) memPowIdealOfVarsIff (matrixInProof_3.const 1))).mul
      ((dA p v hvImpl).detGtFromBlocks (matrixInProof_3.const 0) (matrixInProof_3.const 0) natDegreeLeIffCoeffEqZeroCoeffEq) i j).2
    rw [logInProof_5, fromBlocksIdentity_15 h1 h2 h3, ← logInProof_5] at this
    exact this

end SiegelOptimalBounds.P
