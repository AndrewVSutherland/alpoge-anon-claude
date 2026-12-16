module

public import P.ResidueGeometry.SplittingSteps.Split
import P.ResidueGeometry.SplittingSteps.DifferentialEqAevalAeval
import P.ResidueGeometry.SplittingSteps.FibClip
import P.ResidueGeometry.SplittingSteps.Push

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction InjInjectivePadicValNatData

private theorem injectiveGt_9 (A : Type) [Ring A] (p : ℕ) [CharP A p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v : Fin k => (((v : ℕ) : ℤ) : A) := by
  intro a b h
  simp only [Int.cast_natCast] at h
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt ((CharP.natCast_eq_natCast A p).1 h)
    (a.2.trans_le hk) (b.2.trans_le hk))

theorem stepConditionNeToReal (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff_2, ∀ (p : submoduleInProof_12 C₀ s.J)
    (W : ResidueGaussianGeometry p.1) [W.IsDense] (T : TowerConstantsImpl W n s.lam s.subringMembership) (L : SubBoundedLatticeHomData W.M W.mass) (j : ℕ),
    j < n → ∀ E₁ E₂, IsUniformLocal (pairVariables E₁ E₂) →
    ∃ χ : L2Filtration L.S, StepCondition χ (s.lam ^ 2) ∧ L.stepSub_2 χ ≠ ∞ ∧ (L.stepSub_2 χ).toReal ≤ s.lam ^ 4 ∧ ∀ i : ℤ,
      dist (L.evalIdentity_14 (i : AlgebraicClosure (ZMod (p.1 : ℕ))) χ)
        (T.q j (isHomogeneousMemAlgebraMap E₁ E₂ i) ⊞₂ hiN s.subringMembership s.lam • T.G j E₂) ≤ 3 := by
  filter_upwards [distBound_64 n C₀, aevalIdentity_9 2 2, lamBound_2, lamBound_16] with s hSupIdentity hl hpos hIcoInclusion
  intro p W _ T L j hj E₁ E₂ hE
  obtain ⟨ht, htlImpl, hLamEqDivEqMulInv⟩ := hpos
  have l1 : 1 ≤ s.lam := by linarith
  set k := ⌈s.lam⌉₊
  set R := ⌈s.lam * s.t⌉₊
  have mvPolynomialIff : k ≤ (p.1 : ℕ) :=
    Nat.ceil_le.2 (hLamEqDivEqMulInv.trans ((le_self_pow₀ (by linarith) (by omega)).trans p.2.1))
  have k3 : 3 ≤ k := by exact_mod_cast (show (3 : ℝ) ≤ s.lam by nlinarith).trans (Nat.le_ceil _)
  have addBound_81 : (k : ℝ) ≤ 2 * s.lam := by linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam by linarith)]
  have hLamEqBy_19 : (R : ℝ) ≤ 2 * (s.lam * s.t) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam * s.t by nlinarith),
      show 1 ≤ s.lam * s.t by nlinarith]
  have R2Impl : (R : ℝ) ≤ s.lam ^ 2 := by nlinarith
  have hw : √(windowMass s.subringMembership) ≤ 1 / 10 := (Real.sqrt_le_sqrt hIcoInclusion.1).trans_eq (by
    rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  obtain ⟨χ, hHahnSeries_32, hHasFDerivAtEqDifferentiableAt, hInjectiveGt_3, hDifferentiableAtIdentity_2⟩ := existsRootLam L (p.1 : ℕ) (k := k) (by omega) (injectiveGt_9 _ _ mvPolynomialIff)
    (fun i : ℤ => T.q j (isHomogeneousMemAlgebraMap E₁ E₂ i) ⊞₂ hiN s.subringMembership s.lam • T.G j E₂) R (τ := s.tiImpl 17) (β := 7 / 10)
    (fun i => hSupIdentity p W T j hj R (by simpa using Nat.le_ceil _)
      (by simpa using R2Impl.trans (pow_le_pow_right₀ l1 (by norm_num))) E₁ E₂ i hE)
    (fun i => (T.distLeMul_6 j hj k _ i E₁ E₂ k3 (injectiveGt_9 _ _ mvPolynomialIff) hE).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hw (show 0 ≤ s.lam by linarith), Nat.le_ceil s.lam]))
  have ti1 : s.tiImpl 17 ≤ 1 := pow_le_one₀ (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ l1)
  refine ⟨χ, hHahnSeries_32.mono R2Impl, hHasFDerivAtEqDifferentiableAt, hInjectiveGt_3.trans ?_, fun i => (hDifferentiableAtIdentity_2 i).trans (by linarith)⟩
  have := mul_le_mul addBound_81 (pow_le_pow_left₀ (Nat.cast_nonneg R) hLamEqBy_19 2) (by positivity) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hl (pow_nonneg (show 0 ≤ s.lam by linarith) 3)]

private theorem submoduleMatrixLeFinrankBound (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ) : ∀ᶠ s : Sc in subIff_2,
    ∀ (p : submoduleInProof_12 C₀ s.J) (W : ResidueGaussianGeometry p.1) [W.IsDense] (T : TowerConstantsImpl W n s.lam s.subringMembership)
    (L : SubBoundedLatticeHomData W.M W.mass) (j : ℕ), j < n →
    ∀ {q' : ℕ} (X : MixedSampleSpace → ZMod (s.logHeightLeFinrank_2 n C₀ (ex n j + 1))) (Y : MixedSampleSpace → ZMod q')
    (E : MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n)) yo (δ : ℝ)
    (y : W.M.F) (ξ : L2Filtration L.S), submoduleInProof_7 T j δ yo → IsUniformLocal X → IsUniformLocal E → Indep X (pairVariables Y E) → IsFixedByStabilizer E y →
    dist y (hiN s.subringMembership s.lam • T.G j E) ≤ s.tiImpl 17 →
    (∀ v ≤ s.boxSubmoduleZMod C₀ + 1, eventProbability (fun ω => finrankBound p.1 n (X ω) + ((v : ℤ) : ZMod _) * E ω ≠
      finrankBound p.1 n (mvPolynomialPolynomial_2 X (fun ω => v * lieLeNorm Y ω) ω)) ≤ s.J⁻¹ ^ 3) →
    let z := fun i : Fin (s.boxSubmoduleZMod C₀ + 1) => yo (mvPolynomialPolynomial_2 X fun ω => ((i : ℕ) + 1 : ℕ) * lieLeNorm Y ω) ⊞₂ y
    (∀ i, StepCondition (z i) (s.lam ^ 5) ∧ radius (z i) ≤ 2 * s.t ^ 2 * s.lam) →
    L.StepSubSubalgebraEndCondition (boxSubmoduleZMod_2 _) (s.tiImpl 16) z ξ →
    StepCondition ξ (s.lam ^ 5) → submoduleInProof_7 T j (δ + s.erImpl a * s.lam) (locInProof_3 X (projFixedByStabilizer X (L.evalIdentity_14 0 ξ))) := by
  filter_upwards [arithmeticSubIff_11, subIffAlgebraicClosure h₀, stepConditionNeToReal n h₀, distBound_64 n C₀, distBound_63 n C₀,
      lamBound_24, logBound_57 n h₀ (ex n 0 + 1), lamBound_16, powLeMul_2, lamBound_23 a, lamPos_2, lamBound_2,
      aevalIdentity_9 2 2]
    with s hspImpl derivationInProof_135 hInjBound hclImpl hmodImpl hhi differentiableOnEqExp hIcoInclusion realInProof_63 hHjIdentity hLe_96 hpos hl2Impl
  intro p W _ T L j hj q' X Y E yo δ y ξ hsh hX hE singleInProof_50 hfy hy hwr z hz hminImpl hrgImpl
  obtain ⟨-, hToNNRealEqCoeToNNReal_3⟩ := hIcoInclusion
  obtain ⟨-, hdegImpl, -, depInProof_132, -⟩ := realInProof_63
  obtain ⟨expInProof_148, -, -⟩ := hLe_96
  have l1 : 1 ≤ s.lam := by linarith [hpos.1, hpos.2.1]
  have hLamEqPowLePowRight_7 : ∀ {b c : ℕ}, b ≤ c → s.lam ^ b ≤ s.lam ^ c := fun h => pow_le_pow_right₀ l1 h
  let f : Fin (s.boxSubmoduleZMod C₀ + 1) → ZMod q' × ZMod ((p.1 : ℕ) ^ n) → ℤ :=
    fun i c => ((i : ℕ) + 1 : ℕ) * (c.1.val : ℤ)
  have hSubmoduleMatrixEqMono_12 : IsFixedByStabilizer (pairVariables Y E) y := hfy.mono submoduleInjective_2
  have subringInProof_8 : ∀ i, IsFixedByStabilizer (pairVariables X (pairVariables Y E)) (z i) := fun i =>
    submoduleMatrixGt ((hsh.eqv.aevalEqU (indepGt_7 hX singleInProof_50 (f i)).1).mono (injGt (f i))) (hSubmoduleMatrixEqMono_12.mono submoduleInjective_2)
  have hsplit : LowOrbitRangeActionData L _ _ _ _ _ _ z _ :=
    hspImpl W L _ _ _ z ξ (derivationInProof_135 p) (fun i => ⟨subringInProof_8 i, hz i⟩) hminImpl hrgImpl
  have hu : IsFixedByStabilizer (pairVariables X (pairVariables Y E)) (L.evalIdentity_14 0 ξ) := submoduleMatrix_47 L expInProof_148.le subringInProof_8 hminImpl 0
  have lt : s.lam * s.t ≤ s.lam ^ 2 := by nlinarith [hpos.2.1]
  have isAdicCompleteIdeal_2 : ((s.lam * s.t).toNNReal : ℝ) = s.lam * s.t :=
    Real.coe_toNNReal _ (by nlinarith [hpos.1])
  have cBImpl : ((s.t ^ 2).toNNReal : ℝ) = s.t ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  refine ⟨(eqvEqY hX (submoduleMatrix_11 X _)).1, fun X' hX' F hF fractionRingMvPolynomial_13 => ?_, fun F F' hF => ?_⟩
  · have bound := finrankBoundLoc (ε := Prod.snd) hj hsh hX singleInProof_50 hE
      (fun i : Fin (s.boxSubmoduleZMod C₀ + 1) => ((i : ℕ) + 1 : ℕ)) f
      (fun i => (Int.cast_natCast _).symm) hu hsplit hy (a := (s.lam * s.t).toNNReal)
      (isAdicCompleteIdeal_2.trans_le (lt.trans (hLamEqPowLePowRight_7 (by norm_num))))
      (fun E₁ E₂ c => hclImpl p W T j hj _ isAdicCompleteIdeal_2.ge (isAdicCompleteIdeal_2.trans_le (lt.trans (hLamEqPowLePowRight_7 (by norm_num)))) E₁ E₂ c)
      (fun E₁ E₂ hEImpl => by
        obtain ⟨χ, hχ, hfin, torsionPoints, valuationAlgebraMap_5⟩ := hInjBound p W T L j hj E₁ E₂ hEImpl
        exact ⟨χ, hχ.mono (hLamEqPowLePowRight_7 (by norm_num)), hfin,
          (mul_le_mul_of_nonneg_left torsionPoints expInProof_148.le).trans hdegImpl, valuationAlgebraMap_5⟩)
      (fun i => hwr _ i.2) (hmodImpl p W T j hj) X' hX' F hF fractionRingMvPolynomial_13
    linarith
  · have valueNeZero_26 : (hiN s.subringMembership s.lam : ℝ) * ((s.t ^ 2).toNNReal : ℝ) ≤ s.lam ^ 5 := by
      rw [cBImpl]
      nlinarith [mul_le_mul_of_nonneg_right hToNNRealEqCoeToNNReal_3 (sq_nonneg s.t), hLamEqPowLePowRight_7 (show 2 ≤ 5 by norm_num)]
    have bound := locGtLam hsh hX singleInProof_50 f hSubmoduleMatrixEqMono_12 hu hsplit valueNeZero_26 (by linarith) (fun X' hX' => by
      refine hhi _ _ (submoduleSizeSubmoduleCondition hX'.1) (by rw [cBImpl]; nlinarith [hpos.2.1, hpos.1]) ?_
      have hq := differentiableOnEqExp (ex n j + 1) (by unfold ex; omega)
      rw [radius_sq_entropyFiltration_eq_entropy hX'.1, hX'.H, ZMod.card, cBImpl]
      nlinarith [mul_le_mul_of_nonneg_left hq (show 0 ≤ s.t by linarith [hpos.1])]) F F' hF
    linarith

theorem arithmeticSubIff_12 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ) : ∀ᶠ s : Sc in subIff_2,
    ∀ (p : submoduleInProof_12 C₀ s.J) (submoduleInProof_29 : ResidueGaussianGeometry p.1) (S : LamDenseIsDenseLamData submoduleInProof_29 n s.lam s.subringMembership) (j : ℕ), j < n →
    ∀ (B : Box (s.logHeightLeFinrank_2 n C₀ (ex n j + 1)) (s.logHeightLeFinrank_2 n C₀ (ex n j)))
    (yo : (MixedSampleSpace → ZMod (s.logHeightLeFinrank_2 n C₀ (ex n j + 1))) → S.W.M.F) (δ R e : ℝ) (r : ℕ) (subringInProof_19 : submoduleInProof_29.M.F),
    submoduleInProof_7 S.T j δ yo → StepCondition (yo B.X) R → radius (yo B.X) ≤ s.t ^ 2 * s.lam →
    R + 3 * s.lam * s.t ≤ r * s.polynomialMvPolynomial 16 →
    (r : ℝ) * s.polynomialMvPolynomial 16 ≤ s.lam ^ 4 → StepStepConditionCondition subringInProof_19 (s.polynomialMvPolynomial 16) (r * s.polynomialMvPolynomial 16) →
    (∀ E, FilterPrimesPrimesCondition s E (lieLeNorm B.Y) → dist subringInProof_19 (S.evalEqZero_2 (yo B.X ⊞₂ hiN s.subringMembership s.lam • S.T.G j E)) ≤ e) →
    ∃ (u : S.W.M.F) (err : (Fin (2 * r) → Fin (s.boxSubmoduleZMod C₀ + 1)) → ℝ), (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 5 * r * (s.polynomialMvPolynomial 16 : ℝ) ^ 2 ∧ StepCondition u (R + 2 * s.lam * s.t) ∧
      submoduleInProof_7 S.T j (δ + s.erImpl a * s.lam) (locInProof_3 B.X (projFixedByStabilizer B.X u)) ∧
      ∀ σ, Function.Injective (boxSubmoduleZMod_2 (AlgebraicClosure (ZMod (p.1 : ℕ))) ∘ σ) →
        dist (injectiveData submoduleInProof_29.mass (boxSubmoduleZMod_2 _) (s.polynomialMvPolynomial 16) r (fun i => B.g (i + 1) • subringInProof_19) σ 0) (S.evalEqZero_2 u) ≤
          √(err σ) + e + 1 := by
  filter_upwards [submoduleMatrixLeFinrankBound n h₀ a, zModLeFinrankBound n h₀, subIffAlgebraicClosure h₀, lamBound_24, lamBound_16, powLeMul_2,
      lamPos_2, lamBound_2, evalEqDep n]
    with s subIff_91 submoduleZMod_124 derivationInProof_135 hhi hIcoInclusion realInProof_63 hLe_96 hpos subIff_4
  intro p submoduleInProof_29 S j hj B yo δ R e r subringInProof_19 hsh hR sqrtLog_7 sqrtCard_3 hr4 hzb valuationAlgebraMap_5
  have := S.dense
  obtain ⟨hw, hToNNRealEqCoeToNNReal_3⟩ := hIcoInclusion
  obtain ⟨intermediateFieldAdjoin_53, -, hLam_45, depInProof_132, hMLeR_2⟩ := realInProof_63
  obtain ⟨expInProof_148, -, hπ⟩ := hLe_96
  obtain ⟨ht2Impl, htlImpl, htJ⟩ := hpos
  rw [intermediateFieldAdjoin_53] at sqrtCard_3 hr4
  obtain ⟨hLam_44, hPowEqMul_7⟩ := hMLeR_2 r hr4
  obtain ⟨E, hE, hXE, hgEImpl, hwr⟩ := submoduleZMod_124 p (ex n j) (by unfold ex; omega) B
  obtain ⟨L⟩ := submonoidEndAckMembership S.W.M S.W.mass
  have hX := (indepIff.1 (B.valuationIdentity_2 (s.leAddLeftLamIdentityLe _ _ _) (s.leAddLeftLamIdentityLe _ _ _))).1
  have intermediateFieldFrame : 0 ≤ R := (valueNonneg _).trans (hR.filterLeB S.W.mass).1
  have valuationLtOne_10 : 1 ≤ s.lam * s.t := by nlinarith
  have addBound_2 : (s.t.toNNReal : ℝ) = s.t := Real.coe_toNNReal _ (by linarith)
  set y := hiN s.subringMembership s.lam • (S.T.G j E).truncate s.t.toNNReal
  have xEqZero : IsFixedByStabilizer E y :=
    submoduleMatrix_7 (fun g hg => by rw [actStepConditionEq, (S.T.eqvReflSubmoduleMatrix j hj.le).eqv.aevalEqU hE.1 g hg]) _
  have ry : StepCondition y (2 * s.lam * s.t) := by
    refine ((stepCondition_2 _ _).smul _).mono ?_
    rw [addBound_2]
    exact mul_le_mul_of_nonneg_right hToNNRealEqCoeToNNReal_3 (by linarith)
  have valueEqZero_14 : dist y (hiN s.subringMembership s.lam • S.T.G j E) ≤ s.tiImpl 17 := by
    rw [RadialMetricAction.distIdentity, dist_comm]
    have hG := S.T.hPowEqMul j hj.le E hE.1
    refine hhi _ _ hG.2 (by rw [addBound_2]; nlinarith) ?_
    have hjn : (j : ℝ) ≤ n := Nat.cast_le.2 hj.le
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) j))
      (show (0 : ℝ) ≤ 100 * s.t by linarith)
    rw [hG.1, addBound_2]
    nlinarith
  set w := yo B.X ⊞₂ y with algebraMapInProof_188
  have subringInProof_507 : StepCondition w (R + 2 * s.lam * s.t) := hR.box ry
  have hboundaryEq : R + 2 * s.lam * s.t ≤ s.lam ^ 5 := by
    have := pow_le_pow_right₀ (show 1 ≤ s.lam by linarith) (show 4 ≤ 5 by norm_num)
    nlinarith
  have algebraMapEqSingle : ∀ i : Fin (s.boxSubmoduleZMod C₀ + 1), StepCondition (B.g (i + 1) • w) (R + 2 * s.lam * s.t) :=
    fun i => (stepCondition_3 (δ := 0) _).1 subringInProof_507
  have mvPolynomialDvdAeval : (fun i : Fin (s.boxSubmoduleZMod C₀ + 1) => B.g (i + 1) • w) =
      fun i : Fin (s.boxSubmoduleZMod C₀ + 1) => yo (mvPolynomialPolynomial_2 B.X fun ω => ((i : ℕ) + 1 : ℕ) * lieLeNorm B.Y ω) ⊞₂ y := by
    funext i
    rw [algebraMapInProof_188, isometrySmulLipschitzWithEq, hsh.eqv _ _ hX, B.mvPolynomialInl, xEqZero _ (hgEImpl _)]
  obtain ⟨ξ, hξ, rationalPoint_11⟩ := L.existsMatrixIsUnit (derivationInProof_135 p) expInProof_148 (by linarith)
    (by
      have : 0 ≤ s.J⁻¹ := inv_nonneg.2 (by linarith)
      nlinarith [pow_nonneg (show 0 ≤ s.lam by linarith) 5]) _ algebraMapEqSingle
  obtain ⟨err, e0, e1, e2⟩ := differentialEqAevalAeval S L (ϑ := s.polynomialMvPolynomial 16) (r := r)
    (by rw [← NNReal.coe_pos, intermediateFieldAdjoin_53]; exact expInProof_148)
    (derivationInProof_135 p) (inv_nonneg.2 (by linarith)) hLam_44 (by linarith)
    (by rw [intermediateFieldAdjoin_53]; linarith) (fun i => B.g (i + 1)) subringInProof_507 hzb (intermediateFieldAdjoin_53 ▸ hξ)
  refine ⟨L.evalIdentity_14 0 ξ, err, e0, e1, (L.stepConditionIff 0).2 rationalPoint_11, ?_, fun σ hσ => (e2 σ hσ).trans ?_⟩
  · rw [mvPolynomialDvdAeval] at hξ
    refine subIff_91 p S.W S.T L j hj B.X B.Y E yo δ y ξ hsh hX hE.1 hXE xEqZero valueEqZero_14 hwr (fun i => ?_) hξ
      (rationalPoint_11.mono hboundaryEq)
    dsimp only
    rw [← congrFun mvPolynomialDvdAeval i, radius, ← valueEqZero_4 (B.g (i + 1)), _root_.dist_smul, ← radius]
    exact ⟨(algebraMapEqSingle i).mono hboundaryEq, by nlinarith [spanLeCard (yo B.X) y, (ry.filterLeB S.W.mass).1]⟩
  · have d1 := distBound (yo B.X) (hiN s.subringMembership s.lam • S.T.G j E) (yo B.X) y
    rw [dist_self, dist_comm _ y, ← S.distIdentity_8] at d1
    rw [intermediateFieldAdjoin_53]
    linarith [dist_triangle subringInProof_19 (S.evalEqZero_2 (yo B.X ⊞₂ hiN s.subringMembership s.lam • S.T.G j E)) (S.evalEqZero_2 w),
      valuationAlgebraMap_5 E hE]

end ArithmeticProofFramework.ResidueGeometry
