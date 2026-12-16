module

public import P.ResidueGeometry.ScaleRegimes.LamIsRat
public import P.ResidueGeometry.TowerStepDistances.SubmoduleBound3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition
open RadialMetricAction

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n C₀ : ℕ}

theorem arithmeticInProof_23 {s : Sc} {𝒮 : FamImpl A n C₀ s} {x} {z ε ε' D D' : ℝ}
    (h : IsRatValuationIdentityCondition d 𝒮 x z ε D) (hε : ε ≤ ε') (hD : D ≤ D') : IsRatValuationIdentityCondition d 𝒮 x z ε' D' := fun L hL => by
  obtain ⟨y, hy, hl⟩ := h L hL
  exact ⟨y, hy.mono le_rfl hD, hl.mono hε hε⟩

theorem oneLeLog {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ expSubIff z ∧ z / 2 - 1 ≤ Real.log (expSubIff z) ∧ Real.log (expSubIff z) ≤ z / 2 := by
  have h1 : (1 : ℝ) ≤ Real.exp (z / 2) := Real.one_le_exp (by linarith)
  have hQ : (1 : ℝ) ≤ expSubIff z :=
    by exact_mod_cast Nat.le_floor (by exact_mod_cast h1 : ((1 : ℕ) : ℝ) ≤ _)
  have below : Real.exp (z / 2) < expSubIff z + 1 := Nat.lt_floor_add_one _
  have e2 := Real.add_one_le_exp (1 : ℝ)
  refine ⟨by exact_mod_cast hQ, ?_, ?_⟩
  · rw [Real.le_log_iff_exp_le (by linarith), Real.exp_sub, div_le_iff₀ (Real.exp_pos 1)]
    nlinarith
  · exact (Real.log_le_log (one_pos.trans_le hQ) (Nat.floor_le (by linarith))).trans_eq
      (Real.log_exp _)

variable (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀)
include hA h₀

theorem injectiveIdentity_2 : ∀ᶠ s : Sc in subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) x (y : A.M.F) (L : MixedSampleSpace → ℤ)
    (z ς e ε D : ℝ), (∀ p, Eqv (x p) ∧ Le (x p) (entropyFiltration (𝒮 p).W)) → s.logSubIff n C₀ ≤ z →
    MeasureUniformOnCondition s.J z L → IsRat d y (s.t + 1) D → RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ς e y x L → ς ≤ ε → e + s.tiImpl 1 ≤ ε →
    IsRatValuationIdentityCondition d 𝒮 x z ε D := by
  filter_upwards [MeasureUniformOnCondition.mulEqCard n (C₀ := C₀) (by omega), arithmeticSubIff_8 (A := A) (n := n) h₀ 1]
    with s mulEqCard isOpenMemTarget 𝒮 x y L z ς e ε D hx hz hL hy lift renamingInProof_10 he L' hL'
  obtain ⟨g, hg⟩ := hL.conj hL'
  exact ⟨g • y, hy.g hA g, (isOpenMemTarget 𝒮 ς e _ x _ L' hx (mulEqCard z L' hz hL') hg
    (lift.g (fun p => (hx p).1) hL.detLog g)).mono renamingInProof_10 he⟩

theorem lamBound_28 (C₁ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) (j : ℕ)
    (α z ς e ε D : ℝ) (L : MixedSampleSpace → ℤ) (w : A.M.F) (u : ∀ p, (𝒮 p).W.M.F), j < n →
    α ∈ Set.Icc (0 : ℝ) 1 → s.logSubIff n C₀ ≤ z → MeasureUniformOnCondition s.J z L → IsRat d w (s.lam ^ C₁) D →
    D ≤ 2 * s.J ^ 2 → (EvalGtNcardCondition ς fun p => dist (A.reduceFiltration p.1 w) ((𝒮 p).evalEqZero_2 (u p)) ≤ e) →
    (∀ p E, FilterPrimesPrimesCondition s E L → dist (projFixedByStabilizer L (u p)) ((𝒮 p).T.ValuationMvPolynomialCondition j α E) ≤ s.tiImpl 1) →
    ς + s.tiImpl 1 ≤ ε → e + 4 * s.tiImpl 1 ≤ ε → ε ≤ 1 / 2 →
    IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.ValuationMvPolynomialCondition j α) z ε (D + s.lam ^ C') := by
  obtain ⟨C', hC'⟩ := bLeIsRat (n := n) hA h₀ (C₁ + 1)
  refine ⟨C', ?_⟩
  filter_upwards [hC', arithmeticSubIff_3 (n := n) hA h₀ 1, injectiveIdentity_2 (n := n) hA h₀,
    MeasureUniformOnCondition.mulEqCard n (C₀ := C₀) (by omega), antitoneStrictBound, cLeLam 1, arithmeticSubIff_2, evalEqDep (n + 1)]
    with s proj clip move mulEqCard ⟨_, _, tpos, anti⟩ hl subInProof ht 𝒮 j α z ς e ε D L w u hj hα hz hL hw hD
      isOpenMemTarget hpr renamingInProof_10 he hε
  obtain ⟨w', hw', -, red⟩ := proj 𝒮 L w _ D u hL.detLog hw (pow_le_pow_right₀ hl C₁.le_succ) hD
  have small : s.tiImpl (C₁ + 1) ≤ s.tiImpl 1 := anti (by omega)
  have lift : RedAlgebraMapMapAlgebraMapOnFunData 𝒮 (ς + s.tiImpl (C₁ + 1)) (e + s.tiImpl (C₁ + 1) + s.tiImpl 1) w'
      (fun p => (𝒮 p).T.ValuationMvPolynomialCondition j α) L := EvalGtNcardCondition.mono (isOpenMemTarget.depGt red) le_rfl fun p ⟨h₁, h₂⟩ E hE => by
    have h₃ := hpr p E hE
    rw [← (𝒮 p).distIdentity_8] at h₃
    linarith [dist_triangle (A.reduceFiltration p.1 w') ((𝒮 p).evalEqZero_2 (projFixedByStabilizer L (u p)))
      ((𝒮 p).evalEqZero_2 ((𝒮 p).T.ValuationMvPolynomialCondition j α E))]
  have one : √(n * windowMass s.subringMembership) ≤ 1 := by
    have hu : s.t⁻¹ * s.t = 1 := inv_mul_cancel₀ (by linarith)
    have : (n : ℝ) * s.t⁻¹ ^ 2 ≤ 1 := by nlinarith [inv_pos.2 (by linarith : 0 < s.t)]
    exact Real.sqrt_le_one.2 ((mul_le_mul_of_nonneg_left subInProof.expBound_2 n.cast_nonneg).trans this)
  obtain ⟨y, hy, uniformPoints_2⟩ := clip 𝒮 _ _ _ _ w' _ L (fun p E hE => ⟨((𝒮 p).T.toNNRealEqPow j hj α hα E hE).1,
    (mulBoundInProof_12 _ hj hα (by linarith [subInProof.hLe_7, subInProof.pos]) hE).trans one,
    ((icc_5 _ hj hα).isCentered E hE).eNNRealLeBall⟩) (mulEqCard z L hz hL) (by linarith) (by linarith [tpos 1]) hw' lift
  exact move 𝒮 _ y L z _ _ ε _ (fun p => ⟨(icc_5 _ hj hα).eqv, loLe _ hj hα⟩) hz hL hy uniformPoints_2
    (by linarith) (by linarith)

set_option maxHeartbeats 400000 in
theorem adjoinIdentity_2 (C₁ : ℝ) (κ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) (j k : ℕ),
    j < n → 5 ≤ k → k ≤ 2 * s.t ^ κ → ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.logSubIff n C₀ ≤ z →
    z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.ValuationMvPolynomialCondition j α) (z / 2 + s.logSubIff n C₀) ε₁ D₁ →
    IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (expSubIff z)) ε₂ D₂ →
    k * (ε₁ + ε₂) ≤ √(windowMass s.subringMembership) / (16 * √n * √s.t) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.ValuationMvPolynomialCondition j (α - 1 / k)) z
      (ε₁ + ε₂ + 2 * s.subringMembership * √(windowMass s.subringMembership) / k + s.erImpl (κ + 5))
      (D₁ + D₂ + s.valuationIdentity_5 * Real.log (expSubIff z) + s.lam ^ C') := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, Filter.Eventually.of_forall fun s 𝒮 j k hj => absurd hj j.not_lt_zero⟩
  obtain ⟨C₂, fibre⟩ := polynomialEqIdeal hA h₀ C₁ κ
  obtain ⟨C₃, differentiableIdentity⟩ := lamBound_28 (n := n) hA h₀ 4
  refine ⟨C₂ + C₃ + 1, ?_⟩
  filter_upwards [fibre, differentiableIdentity, addNeLog n (C₀ := C₀) (by omega), submoduleBound_5 n h₀ 1,
    MeasureUniformOnCondition.mulEqCard n (C₀ := C₀) (by omega), mulLeLam_3 hn κ, arithmeticSubIff_2, arithmeticSubIff_5, lamNonneg, antitoneStrictBound,
    mulBoundInProof_7 16 (κ + 5), evalEqDep 4, aevalIdentity_9 2 κ, cLeLam 2, lamBound (2 * C₁) 1, lamBound 2 C₂, cBound 4,
    mulLePow_2 n (C₀ := C₀) (by omega)]
    with s fibre differentiableIdentity vars loc mulEqCard ⟨b₁, _, _⟩ subInProof hMulMemAdjoin sl ⟨_, _, fibreVars, _⟩ fibreVars_2 ht hlt hl hJC hJ2
      hJImpl hMulEqBy_2 𝒮 j k hj hk zeroLeCardDistinct α z ε₁ ε₂ D₁ D₂ hz hzJ hα hα' hAlgebraMapResidueField tposInProof hε hPowBound_73 hPowBound_75
  have hz0Impl : 0 ≤ z := by linarith [hMulEqBy_2.1]
  obtain ⟨hQ1Impl, -, hLogIdentity_16⟩ := oneLeLog hz0Impl
  have hLogLePow_12 : 0 ≤ Real.log (expSubIff z) := Real.log_nonneg (by exact_mod_cast hQ1Impl)
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : 1 / (k : ℝ) ≤ 1 / 5 := by gcongr
  have hk₁ : 1 / (k : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  have hα₁ : α - 1 / k ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hk₁.1]⟩
  obtain ⟨l', hl'⟩ := iNotMem (2 * ⌊Real.exp (z - Real.log (expSubIff z))⌋₊ + 1)
    {expInProof_36 (z / 2 + s.logSubIff n C₀) 0}
  have V := vars z 0 l' hz fun e => hl' (Finset.mem_singleton.2 e.symm)
  dsimp only at V
  obtain ⟨hL, shift, hat⟩ := V
  have nonnegativeStarIdentity := submoduleInProof_83 (J := s.J) (z := z / 2 + s.logSubIff n C₀) (by linarith) (by linarith) 0
  have sY := submoduleInProof_83 (J := s.J) (z := z - Real.log (expSubIff z)) (by linarith) (by linarith) l'
  obtain ⟨y₁, r₁, l₁⟩ := hAlgebraMapResidueField _ nonnegativeStarIdentity
  obtain ⟨y₂, r₂, l₂⟩ := tposInProof _ sY
  generalize submoduleInProof_60 (z / 2 + s.logSubIff n C₀) 0 = X at *
  generalize submoduleInProof_60 (z - Real.log (expSubIff z)) l' = Y at *
  choose g hg using fun v : Fin k => shift (existsIdealMvPolynomial k v) (by
    rw [existsIdealMvPolynomial, Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg v.1.cast_nonneg]
    exact (show ((v : ℕ) : ℝ) ≤ k by exact_mod_cast v.2.le).trans (zeroLeCardDistinct.trans hlt))
  choose E' eInProof hElim_2 hSubmoduleDistinct_2 using hat
  choose E₁ E₂ u₁₂ isOpenMemTarget proj using fun p : submoduleInProof_12 C₀ s.J => loc p (𝒮 p).W ((𝒮 p).T.ValuationMvPolynomialCondition j (α - 1 / k))
    ((𝒮 p).T.ValuationMvPolynomialCondition j (1 / k)) _ _ _ (E' p) (icc_5 _ hj hα₁) (icc_5 _ hj hk₁) (loLe _ hj hα₁)
    (loLe _ hj hk₁) nonnegativeStarIdentity.detLog sY.detLog (mulEqCard z _ (by linarith) hL) (eInProof p) (hElim_2 p) (hSubmoduleDistinct_2 p)
  let U : IndepCondition d 𝒮 j k α ε₁ ε₂ D₁ D₂ := ⟨X, Y, nonnegativeStarIdentity.detLog, sY.detLog, y₁, y₂, r₁, r₂, l₁, l₂, g, E₁, E₂,
    u₁₂, fun p v => locInProof_15 (by linarith) (u₁₂ p) (isOpenMemTarget p) (hg v)⟩
  obtain ⟨w, hw, red⟩ := fibre 𝒮 j k (expSubIff z) α ε₁ ε₂ D₁ D₂ U hj hk zeroLeCardDistinct hQ1Impl (by linarith) hα hα'
    hε hPowBound_73 hPowBound_75
  have hε₀ : ε₁ + ε₂ ≤ 1 / 80 := by
    by_contra h
    nlinarith [hε.trans b₁]
  have hN : 0 ≤ 2 * s.subringMembership * √(windowMass s.subringMembership) / k := by have := subInProof.pos; positivity
  have univPiFinset : s.t⁻¹ ≤ 1 / 4 := by rw [one_div]; gcongr
  have hN' : 2 * s.subringMembership * √(windowMass s.subringMembership) / k ≤ 1 / 8 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [subInProof.small, subInProof.pos, hMulMemAdjoin.2, Real.sqrt_nonneg (windowMass s.subringMembership)]
  have torsionPoints_2 : s.erImpl (κ + 5) ≤ 1 / 4 :=
    (pow_le_of_le_one (by positivity) (by linarith) (by omega)).trans univPiFinset
  have hD : D₁ + D₂ + s.valuationIdentity_5 * Real.log (expSubIff z) + s.lam ^ C₂ ≤ 2 * s.J ^ 2 := by
    have h₁ := mul_le_mul (show s.valuationIdentity_5 ≤ s.lam from sl.2) (show Real.log (expSubIff z) ≤ C₁ * s.J by
      linarith) hLogLePow_12 (by linarith)
    rw [pow_one] at hJC
    nlinarith
  change EvalGtNcardCondition _ (fun p => dist (A.reduceFiltration p.1 w) ((𝒮 p).evalEqZero_2 ((𝒮 p).T.ValuationMvPolynomialCondition j (α - 1 / k)
    (isHomogeneousMemAlgebraMap (E₁ p) (E₂ p) (expSubIff z)) ⊞₂ (𝒮 p).T.ValuationMvPolynomialCondition j (1 / k) (E₂ p))) ≤ _) at red
  have isIntegralInProof_181 := differentiableIdentity 𝒮 j (α - 1 / k) z (ε₁ + ε₂ + 3 * s.tiImpl 1)
    (ε₁ + ε₂ + 12 * s.tiImpl 1 + 2 * s.subringMembership * √(windowMass s.subringMembership) / k)
    (ε₁ + ε₂ + 2 * s.subringMembership * √(windowMass s.subringMembership) / k + s.erImpl (κ + 5)) _ _ w _ hj hα₁ (by linarith) hL hw hD red
    proj (by linarith only [fibreVars_2, fibreVars 1, hN]) (by linarith only [fibreVars_2, hN])
    (by linarith only [hε₀, hN', torsionPoints_2])
  exact arithmeticInProof_23 isIntegralInProof_181 le_rfl (by linarith [powBoundInProof_35 hl C₂ C₃])

end ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition
