module
public import P.ResidueGeometry.ScaleRegimes.LamIsRat
public import P.ResidueGeometry.TowerStepDistances.SubmoduleBound3
public import P.ResidueGeometry.ScaleRegimes.SitesLam2
public import P.ResidueGeometry.TowerStepDistances.SubmoduleBound2
public import P.ResidueGeometry.ScaleRegimes.LamIsRat2
public import P.ResidueGeometry.ScaleRegimes.AdjoinIdentity

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition
variable [Arithmetic.ScaleRegime.subringInProof]
open RadialMetricAction
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n C₀ : ℕ}
theorem _root_.Arithmetic.ScaleRegime.arithmeticInProof_23 {s : Sc} {𝒮 : Arithmetic.ScaleRegime.FamImpl A n C₀ s} {x} {z ε ε' D D' : ℝ} (h : Arithmetic.ScaleRegime.IsRatValuationIdentityCondition d 𝒮 x z ε D) (hε : ε ≤ ε')
    (hD : D ≤ D') : Arithmetic.ScaleRegime.IsRatValuationIdentityCondition d 𝒮 x z ε' D' := fun L hL =>
  let ⟨y, hy, hl⟩ := h L hL
  ⟨y, hy.mono le_rfl hD, hl.mono hε hε⟩
variable (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.Arithmetic.ScaleRegime.injectiveIdentity_2
    [Arithmetic.ScaleRegime.Bd (n : ℝ)] [Arithmetic.ScaleRegime.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ (𝒮 : Arithmetic.ScaleRegime.FamImpl A n C₀ s) x (y : A.M.F) (L : MixedSampleSpace → ℤ) (z ς e ε D : ℝ),
    (∀ p, Eqv (x p) ∧ Le (x p) (entropyFiltration (𝒮 p).W)) → s.logSubIff n C₀ ≤ z → MeasureUniformOnCondition s.J z L → IsRat d y ((Arithmetic.ScaleRegime.sumIffAeval s) + 1) D →
    Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ς e y x L → ς ≤ ε → e + s.tiImpl 1 ≤ ε → Arithmetic.ScaleRegime.IsRatValuationIdentityCondition d 𝒮 x z ε D := by
  filter_upwards [Arithmetic.ScaleRegime.arithmeticSubIff_8 (A := A) (n := n) h₀ 1 (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.arithmeticSubIff_7 n (C₀ := C₀) (by omega)]
    with s isOpenMemTarget mulEqCard 𝒮 x y L z ς e ε D hx hz hL hy hl renamingInProof_10 he L' hL'
  obtain ⟨g, hg⟩ := hL.conj hL'
  exact ⟨g • y, hy.g hA g,
    (isOpenMemTarget 𝒮 ς e _ x _ L' hx (mulEqCard z L' hz hL') hg (hl.g (fun p => (hx p).1) hL.detLog g)).mono renamingInProof_10 he⟩
theorem _root_.Arithmetic.ScaleRegime.lamBound_28 (C₁ : ℕ)
    [Arithmetic.ScaleRegime.Bd (n : ℝ)] [Arithmetic.ScaleRegime.Bd (C₀ : ℝ)] [Arithmetic.ScaleRegime.Bd (C : ℝ)] (hAddLeArithmetic : 30 * C₁ + 79 ≤ Arithmetic.ScaleRegime.subringInProof.be) : ∃ C' : ℕ, C' = 30 * C₁ + 77 ∧ (∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ (𝒮 : Arithmetic.ScaleRegime.FamImpl A n C₀ s) (j : ℕ) (α z ς e ε D : ℝ) (L : MixedSampleSpace → ℤ)
    (w : A.M.F) (u : ∀ p, (𝒮 p).W.M.F), j < n → α ∈ Set.Icc (0 : ℝ) 1 → s.logSubIff n C₀ ≤ z → MeasureUniformOnCondition s.J z L →
    IsRat d w (s.lam ^ C₁) D → D ≤ 2 * s.J ^ 2 → (EvalGtNcardCondition ς fun p => dist (A.reduceFiltration p.1 w) ((𝒮 p).evalEqZero_2 (u p)) ≤ e) →
    (∀ p E, FilterPrimesPrimesCondition s E L → dist (projFixedByStabilizer L (u p)) ((𝒮 p).T.ValuationMvPolynomialCondition j α E) ≤ s.tiImpl 1) →
    ς + s.tiImpl 1 ≤ ε → e + 4 * s.tiImpl 1 ≤ ε → ε ≤ 1 / 2 →
    Arithmetic.ScaleRegime.IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.ValuationMvPolynomialCondition j α) z ε (D + s.lam ^ C')) := by
  obtain ⟨C', hArithmetic_2, hproj⟩ := Arithmetic.ScaleRegime.bLeIsRat (n := n) hA h₀ (C₁ + 1) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hproj,
    Arithmetic.ScaleRegime.arithmeticSubIff_3 (n := n) hA h₀ 1 (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.injectiveIdentity_2 (n := n) hA h₀,
    Arithmetic.ScaleRegime.arithmeticSubIff_7 n (C₀ := C₀) (by omega),
    Arithmetic.ScaleRegime.antitoneStrictBound,
    Arithmetic.ScaleRegime.arithmeticSubIff_2,
    Arithmetic.ScaleRegime.powBoundInProof_19 n 0 1 (Arithmetic.ScaleRegime.xLeSubring_2 (n : ℝ)),
    Arithmetic.ScaleRegime.cLeLam 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))]
    with s hproj hSupIdentity htrImpl mulEqCard ⟨_, erImpl, pos, anti⟩ hw hn hl 𝒮 j α z ς e ε D L w u hj hα hz hL logHeightLeNum hD isOpenMemTarget hu renamingInProof_10 he hε
  clear hAddLeArithmetic hArithmetic_2
  have tiImpl : s.tiImpl (C₁ + 1) ≤ s.tiImpl 1 := anti (by omega)
  have hw₀ : 0 ≤ windowMass (Arithmetic.ScaleRegime.subringMembership s) := by linarith [hw.hLe_7, hw.pos]
  obtain ⟨w', hRationalPointUnivCard, -, hred⟩ := hproj 𝒮 L w _ D u hL.detLog logHeightLeNum (pow_le_pow_right₀ hl (by omega)) hD
  have lift : Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData 𝒮 (ς + s.tiImpl 1) (e + 2 * s.tiImpl 1) w' (fun p => (𝒮 p).T.ValuationMvPolynomialCondition j α) L :=
    (isOpenMemTarget.depGt hred).mono (by linarith) fun p ⟨h₁, h₂⟩ E hE => by
      have h₃ := hu p E hE
      rw [← (𝒮 p).distIdentity_8] at h₃
      linarith [dist_triangle (A.reduceFiltration p.1 w') ((𝒮 p).evalEqZero_2 (projFixedByStabilizer L (u p))) ((𝒮 p).evalEqZero_2 ((𝒮 p).T.ValuationMvPolynomialCondition j α E))]
  have unit : √(n * windowMass (Arithmetic.ScaleRegime.subringMembership s)) ≤ 1 := by
    have h₁ : (Arithmetic.ScaleRegime.erImpl s) 1 ≤ 1 := by simpa [Arithmetic.ScaleRegime.erImpl] using erImpl (Nat.zero_le 1)
    have h₂ : n * windowMass (Arithmetic.ScaleRegime.subringMembership s) ≤ n * (Arithmetic.ScaleRegime.erImpl s) 2 := by gcongr; exact hw.expBound_2
    rw [pow_zero, mul_one] at hn
    exact Real.sqrt_le_one.2 (by linarith)
  obtain ⟨y, hy, hlift⟩ := hSupIdentity 𝒮 _ _ _ _ w' _ L (fun p E hE => ⟨((𝒮 p).T.toNNRealEqPow j hj α hα E hE).1,
    (mulBoundInProof_12 _ hj hα hw₀ hE).trans unit, ((icc_5 _ hj hα).isCentered E hE).eNNRealLeBall⟩) (mulEqCard z L hz hL) (by linarith)
    (by linarith [pos 1]) hRationalPointUnivCard lift
  exact htrImpl 𝒮 _ y L z _ _ ε _ (fun p => ⟨(icc_5 _ hj hα).eqv, loLe _ hj hα⟩) hz hL hy hlift renamingInProof_10 (by linarith)
theorem _root_.Arithmetic.ScaleRegime.adjoinIdentity_2 (C₁ : ℝ) (κ : ℕ)
    [Arithmetic.ScaleRegime.Bd (n : ℝ)] [Arithmetic.ScaleRegime.Bd (C₀ : ℝ)] [Arithmetic.ScaleRegime.Bd (C₁ : ℝ)] [Arithmetic.ScaleRegime.Bd (C : ℝ)] (hAddLeArithmetic_2 : κ + 6 ≤ Arithmetic.ScaleRegime.subringInProof.al) : ∃ C' : ℕ, C' = 219 ∧ (∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ (𝒮 : Arithmetic.ScaleRegime.FamImpl A n C₀ s) (j k : ℕ), j < n → 5 ≤ k →
    k ≤ 2 * (Arithmetic.ScaleRegime.sumIffAeval s) ^ κ → ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    Arithmetic.ScaleRegime.IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.ValuationMvPolynomialCondition j α) (z / 2 + s.logSubIff n C₀) ε₁ D₁ →
    Arithmetic.ScaleRegime.IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (expSubIff z)) ε₂ D₂ →
    k * (ε₁ + ε₂) ≤ √(windowMass (Arithmetic.ScaleRegime.subringMembership s)) / (16 * √n * √(Arithmetic.ScaleRegime.sumIffAeval s)) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    Arithmetic.ScaleRegime.IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.ValuationMvPolynomialCondition j (α - 1 / k)) z (ε₁ + ε₂ + 2 * (Arithmetic.ScaleRegime.subringMembership s) * √(windowMass (Arithmetic.ScaleRegime.subringMembership s)) / k + (Arithmetic.ScaleRegime.erImpl s) (κ + 5))
      (D₁ + D₂ + (Arithmetic.ScaleRegime.valuationIdentity_5 s) * Real.log (expSubIff z) + s.lam ^ C')) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨_, rfl, .of_forall fun _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨c₁, hArithmetic_2, hSLeUniv⟩ := Arithmetic.ScaleRegime.polynomialEqIdeal (n := n) hA h₀ C₁ κ (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
  obtain ⟨c₂, hArithmeticLogBound, hrem⟩ := Arithmetic.ScaleRegime.lamBound_28 (n := n) hA h₀ 4 (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
  refine ⟨c₁ + c₂ + 1, by omega, ?_⟩
  filter_upwards [hSLeUniv,
    hrem,
    Arithmetic.ScaleRegime.addNeLog n (C₀ := C₀) (by omega),
    Arithmetic.ScaleRegime.submoduleBound_5 n h₀ 1 (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.arithmeticSubIff_7 n (C₀ := C₀) (by omega),
    Arithmetic.ScaleRegime.mulLePow_2 n (C₀ := C₀) (by omega),
    Arithmetic.ScaleRegime.mulLeLam_3 (n := n) hn κ (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.arithmeticSubIff_5,
    Arithmetic.ScaleRegime.arithmeticSubIff_2,
    Arithmetic.ScaleRegime.lamNonneg,
    Arithmetic.ScaleRegime.mulBoundInProof_7 16 (κ + 5) (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.antitoneStrictBound,
    Arithmetic.ScaleRegime.aevalIdentity_9 2 κ (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.lamBound 2 c₁ (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.lamBound (2 * C₁) 1 (Arithmetic.ScaleRegime.mulLeSubring_2 C₁) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.lamBound_2,
    Arithmetic.ScaleRegime.evalEqDep 8 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.valuePos_13 h₀]
    with s hSLeUniv hrem hVarsSubsetUniv hloc mulEqCard ⟨hΔ, _⟩ ⟨sqrtLeAdd, _⟩ ⟨_, hMulMemAdjoin⟩ hw ⟨_, slope⟩ hti ⟨_, erImpl, pos, _⟩ hκ hc₁ hC₁
      ⟨_, htlImpl, hLamEqDivEqMulInv⟩ ht hnPImpl 𝒮 j k hj hk zeroLeCardDistinct α z ε₁ ε₂ D₁ D₂ hz hzJ hα hα' h₁ h₂ hε hPowBound_73 hPowBound_75
  clear hAddLeArithmetic_2 hArithmetic_2 hArithmeticLogBound
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hJImpl : 8 ≤ s.J := ht.trans (htlImpl.trans hLamEqDivEqMulInv)
  obtain ⟨hQ, -, differentiableOnEqExp⟩ := oneLeLog (show 0 ≤ z by linarith)
  have hk₀ : (0 : ℝ) ≤ 1 / k := by positivity
  have hk₁ : (1 : ℝ) / k ≤ 1 / 5 := by gcongr
  have m₁ : α - 1 / k ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have m₂ : (1 : ℝ) / k ∈ Set.Icc (0 : ℝ) 1 := ⟨hk₀, by linarith⟩
  have nonnegativeStarIdentity := submoduleInProof_83 (J := s.J) (z := z / 2 + s.logSubIff n C₀) (by linarith) (by linarith) 0
  have sY := submoduleInProof_83 (J := s.J) (z := z - Real.log (expSubIff z)) (by linarith) (by linarith) 1
  obtain ⟨linearMapFstAdd, hg, hEImpl⟩ := hVarsSubsetUniv z 0 1 hz fun h => zero_ne_one (congrArg Prod.snd h)
  choose g hg using fun v : Fin k => hg (existsIdealMvPolynomial k v) (by
    simpa [existsIdealMvPolynomial] using (Nat.cast_le.2 v.2.le).trans (zeroLeCardDistinct.trans hκ))
  choose E' hEImpl using hEImpl
  choose E₁ E₂ valuationIdentity_2 isOpenMemTarget hu using fun p => hloc p (𝒮 p).W ((𝒮 p).T.ValuationMvPolynomialCondition j (α - 1 / k)) ((𝒮 p).T.ValuationMvPolynomialCondition j (1 / k)) _ _
    (expSubIff z) (E' p) (icc_5 _ hj m₁) (icc_5 _ hj m₂) (loLe _ hj m₁) (loLe _ hj m₂) nonnegativeStarIdentity.detLog sY.detLog
    (mulEqCard z _ (by linarith) linearMapFstAdd) (hEImpl p).1 (hEImpl p).2.1 (hEImpl p).2.2
  obtain ⟨y₁, r₁, l₁⟩ := h₁ _ nonnegativeStarIdentity
  obtain ⟨y₂, r₂, l₂⟩ := h₂ _ sY
  obtain ⟨w, logHeightLeNum, hred⟩ := hSLeUniv 𝒮 j k (expSubIff z) α ε₁ ε₂ D₁ D₂ ⟨_, _, nonnegativeStarIdentity.detLog, sY.detLog, y₁, y₂, r₁, r₂, l₁, l₂, g, E₁, E₂,
    valuationIdentity_2, fun p v => locInProof_15 (by linarith) (valuationIdentity_2 p) (isOpenMemTarget p) (hg v)⟩ hj hk zeroLeCardDistinct hQ (by linarith) hα hα' hε hPowBound_73 hPowBound_75
  have hw₁ : 0 ≤ 2 * (Arithmetic.ScaleRegime.subringMembership s) * √(windowMass (Arithmetic.ScaleRegime.subringMembership s)) / k := by have := hw.pos; positivity
  refine Arithmetic.ScaleRegime.arithmeticInProof_23 (hrem 𝒮 j _ z _ _ _ _ _ w _ hj m₁ (by linarith) linearMapFstAdd logHeightLeNum ?_ hred hu (by linarith [pos 1])
    (by linarith) ?_) le_rfl (by linarith [powBoundInProof_35 (show 2 ≤ s.lam by linarith) c₁ c₂])
  · have h₃ : (Arithmetic.ScaleRegime.valuationIdentity_5 s) * Real.log (expSubIff z) ≤ s.lam * (C₁ * s.J) :=
      mul_le_mul slope (by linarith) (Real.log_natCast_nonneg _) (by linarith)
    have h₄ : 2 * C₁ * s.lam ^ 1 * s.J ≤ s.J * s.J := by gcongr
    nlinarith
  · have inv : (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ ≤ 8⁻¹ := by gcongr
    have h₃ : (Arithmetic.ScaleRegime.erImpl s) (κ + 5) ≤ (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ := by simpa [Arithmetic.ScaleRegime.erImpl] using erImpl (show 1 ≤ κ + 5 by omega)
    have h₄ := le_mul_of_one_le_left (add_nonneg          (powNonneg l₁ hnPImpl) (powNonneg l₂ hnPImpl))
      (show (1 : ℝ) ≤ k by linarith)
    have h₅ : 2 * (Arithmetic.ScaleRegime.subringMembership s) * √(windowMass (Arithmetic.ScaleRegime.subringMembership s)) / k ≤ 2 * (1 / 4) * 8⁻¹ / 1 := by
      gcongr
      exacts [hw.small.le, hMulMemAdjoin.trans inv, by linarith]
    linarith
end ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition
