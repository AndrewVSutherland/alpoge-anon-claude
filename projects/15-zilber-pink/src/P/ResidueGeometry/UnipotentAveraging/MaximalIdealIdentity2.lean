module
public import P.ResidueGeometry.UnipotentAveraging.AckMembership
public import P.ResidueGeometry.TowerStepDistances.SubmoduleBound3
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases
open RadialMetricAction

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n C₀ : ℕ} (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀)
include hA h₀

theorem aevalIdentity_8 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, KeepKeepData d n C₀ j a c → SubIffFamCondition_2 d n C₀ j a' C' := by
  obtain ⟨r, b, hloc⟩ := existsSubIffIsDense n h₀ (a' + 1)
  refine ⟨b + a' + 3 + r, fun c => ?_⟩
  obtain ⟨C₁, rangeInProof_117⟩ := isRatGtDist_2 (n := n) hA h₀ r 3 c (by norm_num)
  refine ⟨C₁, fun h => ?_⟩
  filter_upwards [subIff_6, h, rangeInProof_117, isRelPrimeBind (n := n) hA h₀ 4, hloc, arithmeticSubIff_13 n h₀, arithmeticBound_2 n h₀,
    oneLeLam_2 (b + a' + 3), oneLeLam_2 (b + 1), mulBoundInProof_7 3 (a' + 1), lamBound 1 C₁]
    with s hs h rangeInProof_117 hcop hloc hper small one one' tiImpl hJImpl 𝒮
  set q := s.logHeightLeFinrank_2 n C₀ (ex n j + 1)
  set q' := s.logHeightLeFinrank_2 n C₀ (ex n (j + 1) + 1)
  set e := s.erImpl (b + a' + 3)
  have hl := hs.lamStrictBound
  obtain ⟨l, y, hy, algebraMapGt⟩ := h 𝒮
  obtain ⟨yo, hyo⟩ := existsEpsilonMono algebraMapGt
  obtain ⟨l', hl'⟩ := mDistinct q' (coordIndex q l)
  obtain ⟨B, hBX, matrixInProof_88⟩ := jStrictBound (s.leAddLeftLamIdentityLe n C₀ _) (s.leAddLeftLamIdentityLe n C₀ _) hl'
  have hu : IsUniformLocal (pairVariables (coordVar q l) (coordVar q' l')) :=
    hBX ▸ matrixInProof_88 ▸ B.valuationIdentity_2 (s.leAddLeftLamIdentityLe n C₀ _) (s.leAddLeftLamIdentityLe n C₀ _)
  obtain ⟨hX, hX', hi⟩ := indepIff.1 hu
  have hW : IsUniformLocal (mvPolynomialPolynomial_2 (coordVar q l) (lieLeNorm (coordVar q' l'))) :=
    indepEquiv hX (hi.mono (fun _ _ e => e) fun _ _ e => by simp only [lieLeNorm, e])
  obtain ⟨w, hw, isOpenMemTarget⟩ := rangeInProof_117 𝒮 (coordVar q' l') (mvPolynomialPolynomial_2 (coordVar q l) (lieLeNorm (coordVar q' l'))) y
    (fun p => yo p (coordVar q l)) hX'.1 hW (small _ (sumLeCard n j)) hy
  have hcop := hcop 𝒮 w _ _ (fun p => projFixedByStabilizer (coordVar q' l') (s.matrixZMod r • yo p (coordVar q l) ⊞₂
    s.lamIdentity • entropyFiltration (𝒮 p).W (mvPolynomialPolynomial_2 (coordVar q l) (lieLeNorm (coordVar q' l')))))
    hw le_rfl (by linarith [hs.powBoundInProof_72])
  refine ⟨l', w, hw, ((hyo.depGt isOpenMemTarget).depGt hcop).mono ?_ fun p hp => ?_⟩
  · linarith [hs.powLePowOfLeOneInvPosLe (show a' + 1 ≤ b + a' + 3 + r by omega), hs.addBound_26 a', hs.valuePos_4 (a' + 1),
      hs.powLePowOfLeOneInvPosLe_2 (show 1 ≤ 4 by omega)]
  obtain ⟨⟨⟨hsh, hLogEmbeddingIdentity, valueEqZero_14⟩, mulIdentity_9⟩, hpr⟩ := hp
  have tr : s.t ^ r * dist (A.reduceFiltration p.1 y) ((𝒮 p).evalEqZero_2 (yo p (coordVar q l))) ≤ e * s.lam := by
    refine (mul_le_mul_of_nonneg_left valueEqZero_14 (pow_nonneg hs.valuePos_5.le r)).trans_eq ?_
    rw [← mul_assoc, hs.powIdentity_20]
  have singleIdentity := mul_le_mul_of_nonneg_right (hs.powLePowOfLeOneInvPosLe (show b ≤ b + a' + 3 + r by omega)) hl.le
  have ea' := mul_le_mul_of_nonneg_right (hs.powLePowOfLeOneInvPosLe (show b + 1 ≤ b + a' + 3 + r by omega)) hl.le
  have evalIdentity := mul_le_mul_of_nonneg_right (hs.addBound_26 b) hl.le
  have eb' := mul_le_mul_of_nonneg_right (hs.mulBoundInProof_8 (show b < b + a' + 3 by omega)) hl.le
  have polynomialEqMvPolynomial := mul_le_mul_of_nonneg_right (hs.mulBoundInProof_8 (show a' + 1 < b + a' + 3 by omega)) hl.le
  have mvPolynomialInProof_20 := mul_le_mul_of_nonneg_right (hs.addBound_26 a') hl.le
  have univPiFinset := hs.oneBound_14 4
  obtain ⟨yh, mid, hd⟩ := hloc p (𝒮 p).W (𝒮 p).T j hj (yo p) (coordVar q l) (coordVar q' l')
    (hsh.mono singleIdentity)
    ((hper p (𝒮 p).W (𝒮 p).T j hj _ _ hsh hLogEmbeddingIdentity).mono (by linarith)) hu (by linarith)
  refine ⟨yh, mid.mono (by linarith), fun E hE => ?_⟩
  have := dist_triangle (A.reduceFiltration p.1 w) ((𝒮 p).evalEqZero_2 (projFixedByStabilizer (coordVar q' l') (s.matrixZMod r • yo p (coordVar q l) ⊞₂
    s.lamIdentity • entropyFiltration (𝒮 p).W (mvPolynomialPolynomial_2 (coordVar q l) (lieLeNorm (coordVar q' l')))))) ((𝒮 p).evalEqZero_2 (yh E))
  rw [(𝒮 p).distIdentity_8] at this
  linarith [hd E hE]

theorem castAddEqV {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, SubIffFamCondition_2 d n C₀ j a c → SubIffFamCondition_3 d n C₀ j a c → SubIffFamCondition d n C₀ j a' C' := by
  obtain ⟨b, h4⟩ := polynomialIffLeLam n h₀ (a' + 1)
  refine ⟨b + a' + 3, fun c => ?_⟩
  obtain ⟨C₁, prodMulDistribHprod⟩ := isRatBound hA h₀ 5
  obtain ⟨C₂, injectiveWord⟩ := submoduleMatrixLeLam_2 (n := n) hA h₀ 5 (c + C₁ + 2) (by norm_num)
  refine ⟨C₂, fun h3 hslImpl => ?_⟩
  filter_upwards [subIff_6, h3, hslImpl, prodMulDistribHprod, injectiveWord, h4, arithmeticBound_2 n h₀,
    arithmeticSubIff_4 n h₀, coordBound n h₀,
    oneBound_58 n (C₀ := C₀) (by omega), oneLeLam_2 (b + a' + 3), mulBoundInProof_7 2 (a' + 1), lamBound 1 (c + 1)]
    with s hs h3 hslImpl prodMulDistribHprod injectiveWord h4 small hat elimSym_2 hb one tiImpl hJImpl 𝒮
  set q' := s.logHeightLeFinrank_2 n C₀ (ex n (j + 1) + 1)
  set a := b + a' + 3
  have hl := hs.lamStrictBound
  obtain ⟨l, y, hy, algebraMapGt⟩ := h3 𝒮
  obtain ⟨l₂, hl₂⟩ := mDistinct (s.logHeightLeFinrank_2 n C₀ 1) (coordIndex q' l)
  obtain ⟨B, rfl, rfl⟩ := jStrictBound (s.leAddLeftLamIdentityLe n C₀ _) (s.leAddLeftLamIdentityLe n C₀ 1) hl₂
  obtain ⟨G, hG, subgroupInProof_125⟩ := hslImpl 𝒮 (lieLeNorm B.Y) (elimSym_2 1 B.naturalInProof_2 le_rfl) fun ω =>
    (qBound B.Y ω).trans (by exact_mod_cast prodLeDegree hb (oneBound_19 n j))
  have hPowLeG_3 := hG.smul hA s.lamIdentity
  rw [hs.lamIdentity] at hPowLeG_3
  have h₁ : s.lam * (100 * s.t) ≤ s.lam * s.t ^ 2 := mul_le_mul_of_nonneg_left hs.mulLePow_10 hl.le
  have h₂ : 100 * s.lam ≤ s.lam * s.lam := mul_le_mul_of_nonneg_right hs.factorialBound hl.le
  have hc : s.lam ^ c ≤ s.lam ^ (c + 1) := hs.derivIdealSheafIterate_pow_le c.le_succ
  obtain ⟨mvPolynomialInProof_7, hzt, -, hRedEqVerts⟩ := prodMulDistribHprod y (s.lamIdentity • G) _ _ _ _ hy hPowLeG_3 (hs.derivIdealSheafIterate_pow_le (by norm_num))
    (by linarith [hs.lamBound_10, hs.derivIdealSheafIterate_pow_le (show 2 ≤ 5 by norm_num)]) (by linarith [hs.powBoundInProof_52])
    (by rw [← pow_succ']; linarith [hs.powBoundInProof_52])
  have hQ : EvalGtNcardCondition (s.erImpl a) fun p => ∃ z : {z : (𝒮 p).W.M.F // IsFixedByStabilizer (pairVariables B.X B.Y) z},
      (∃ yh : (MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F,
        (∀ E, FilterPrimesPrimesCondition s E (lieLeNorm B.X) → dist (A.reduceFiltration p.1 y) ((𝒮 p).evalEqZero_2 (yh E)) ≤ s.erImpl a * s.lam) ∧
        ∀ E₁ E₂, FilterPrimesPrimesCondition s E₁ (lieLeNorm B.X) → FilterPrimesPrimesCondition s E₂ (lieLeNorm B.Y) →
          dist z.1 (yh E₁ ⊞₂ s.lamIdentity • (𝒮 p).T.G j E₂) ≤ 4 * (s.erImpl a * s.lam) + 1) ∧
      (s.erImpl a * s.lam ≤ s.erImpl b * s.lam → radius (polynomialIff (countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B z.1)) ≤ s.erImpl b * s.lam →
        radius (polynomialIff (projFixedByStabilizer B.submoduleZMod_5 (countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B z.1))) ≤ s.erImpl b * s.lam →
        ∀ E, FilterPrimesPrimesCondition s E (lieLeNorm B.submoduleZMod_5) → dist (projFixedByStabilizer B.submoduleZMod_5 (countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B z.1)) ((𝒮 p).T.q j E) ≤
          s.erImpl (a' + 1) * s.lam) :=
    algebraMapGt.mono le_rfl fun p ⟨yh, mid, isOpenMemTarget⟩ => by
      obtain ⟨z, subringInProof_8, nz, fin⟩ := h4 p (𝒮 p).W (𝒮 p).T j hj B _ yh mid
      exact ⟨⟨z, subringInProof_8⟩, ⟨yh, isOpenMemTarget, nz⟩, fin⟩
  have : ∀ p : submoduleInProof_12 C₀ s.J, Nonempty {z : (𝒮 p).W.M.F // IsFixedByStabilizer (pairVariables B.X B.Y) z} :=
    fun _ => ⟨⟨0, submoduleMatrix_12 _⟩⟩
  obtain ⟨valueNonpos, hzo⟩ := existsEpsilonMono hQ
  have ht : s.lam ^ c + s.lam * s.lam ^ c + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 2) := by
    rw [← pow_succ']
    linarith [hs.lamBound_7 (show c < c + C₁ + 2 by omega),
      hs.lamBound_7 (show c + 1 < c + C₁ + 2 by omega),
      hs.lamBound_7 (show C₁ < c + C₁ + 2 by omega), hs.oneLeLam (c + C₁ + 2)]
  have hR : 4 * (s.lam ^ 4 + s.lam * (s.t + 1) + 1) ≤ s.lam ^ 5 := by
    linarith [hs.lamBound_7 (show 4 < 5 by omega), hs.derivIdealSheafIterate_pow_le (show 2 ≤ 4 by omega), hs.oneLeLam 4,
      hs.lamBound_10, h₁, h₂]
  obtain ⟨w, hw, -, -, hSmall_7⟩ := injectiveWord 𝒮 B mvPolynomialInProof_7 _ (fun p => (valueNonpos p).1)
    (s.leAddLeftLamIdentityLe n C₀ _) (s.leAddLeftLamIdentityLe n C₀ 1)
    (small _ (sumLeCard n (j + 1))) (small 1 (by omega)) (hzt.mono le_rfl ht) hR fun p => (valueNonpos p).2
  refine ⟨B.naturalInProof_3, w, hw, (((hzo.depGt subgroupInProof_125).depGt hRedEqVerts).depGt hSmall_7).mono ?_ fun p hp E hE => ?_⟩
  · linarith [hs.mulBoundInProof_8 (show a' + 1 < a by omega), hs.addBound_26 a',
      hs.valuePos_4 a, hs.powLePowOfLeOneInvPosLe_2 (show 1 ≤ 5 by omega)]
  obtain ⟨⟨⟨⟨⟨yh, hy3Impl, nz⟩, fin⟩, inlInProof_58⟩, hPowEqPolynomial_2⟩, w₁, w₂, w₃⟩ := hp
  obtain ⟨E₁, hCoeffMemExpBound⟩ := hat (ex n (j + 1) + 1) B.naturalInProof_3 (by omega) p
  obtain ⟨E₂, monicInProof_35⟩ := hat 1 B.naturalInProof_2 le_rfl p
  rw [ArithmeticGaussianGeometry.resIdentity] at hPowEqPolynomial_2
  have d₁ := distBound (A.reduceFiltration p.1 y) (s.lamIdentity • A.reduceFiltration p.1 G) ((𝒮 p).evalEqZero_2 (yh E₁))
    (s.lamIdentity • (𝒮 p).evalEqZero_2 ((𝒮 p).T.G j E₂))
  rw [RadialMetricAction.distIdentity, hs.lamIdentity] at d₁
  have d₂ := nz E₁ E₂ hCoeffMemExpBound monicInProof_35
  rw [← (𝒮 p).distIdentity_8, LamDenseIsDenseLamData.coneIdentityMatrixEq, LamDenseIsDenseLamData.isometryDistEqEq, dist_comm] at d₂
  have d₃ := dist_triangle4 (A.reduceFiltration p.1 mvPolynomialInProof_7) (A.reduceFiltration p.1 y ⊞₂ s.lamIdentity • A.reduceFiltration p.1 G)
    ((𝒮 p).evalEqZero_2 (yh E₁) ⊞₂ s.lamIdentity • (𝒮 p).evalEqZero_2 ((𝒮 p).T.G j E₂)) ((𝒮 p).evalEqZero_2 (valueNonpos p).1)
  have hD := mul_le_mul_of_nonneg_left (inlInProof_58 E₂ monicInProof_35) hl.le
  have singleIdentity := mul_le_mul_of_nonneg_right (hs.mulBoundInProof_8 (show b < a by omega)) hl.le
  have ea' := mul_le_mul_of_nonneg_right (hs.mulBoundInProof_8 (show a' + 1 < a by omega)) hl.le
  have e₀ : 3 * dist (A.reduceFiltration p.1 mvPolynomialInProof_7) ((𝒮 p).evalEqZero_2 (valueNonpos p).1) + 20 ≤ 44 * (s.erImpl a * s.lam) := by
    linarith [hy3Impl E₁ hCoeffMemExpBound, hs.oneBound_14 5]
  have algebraMapIdentity_5 := fin (mul_le_mul_of_nonneg_right (hs.powLePowOfLeOneInvPosLe (show b ≤ a by omega)) hl.le)
    (w₂.trans (by linarith))
    (w₃.trans (by linarith)) _ (hE.locInProof (locInProof_13 (coordInProof_3 (s.leAddLeftLamIdentityLe n C₀ _) B.naturalInProof_3).1) (B.g 6))
  rw [← ((𝒮 p).T.hLtInProof_2 j hj).eqv (B.g 6) E hE.1, ← (𝒮 p).distIdentity_8, LamDenseIsDenseLamData.appMapTopEq] at algebraMapIdentity_5
  rw [← _root_.dist_smul (B.g 6)]
  linarith [dist_triangle (B.g 6 • A.reduceFiltration p.1 w)
    ((𝒮 p).evalEqZero_2 (projFixedByStabilizer B.submoduleZMod_5 (countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B (valueNonpos p).1)))
    (B.g 6 • (𝒮 p).evalEqZero_2 ((𝒮 p).T.q j E)), mul_le_mul_of_nonneg_right (hs.addBound_26 a') hl.le]

theorem maximalIdealIdentity_2 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, SubIffFamCondition d n C₀ j a c → SubIffFamCondition_3 d n C₀ (j + 1) a' C' := by
  obtain ⟨r, hloc⟩ := distLeLam_4 n h₀ (a' + 1)
  refine ⟨a' + 2 + r, fun c => ?_⟩
  obtain ⟨C₁, rangeInProof_117⟩ := isRatGtDist_2 (n := n) hA h₀ r 5 c (by norm_num)
  refine ⟨C₁, fun h => ?_⟩
  filter_upwards [subIff_6, h, rangeInProof_117, hloc, arithmeticSubIff_3 (n := n) hA h₀ 1, oneBound_15 n, arithmeticBound_2 n h₀,
    mulBoundInProof_7 6 (a' + 1)] with s hs h rangeInProof_117 hloc hSupIdentity hG small tiImpl 𝒮 V elimSym_2 hV
  set q' := s.logHeightLeFinrank_2 n C₀ (ex n (j + 1) + 1)
  have hl := hs.lamStrictBound
  have hj' : j + 1 ≤ n := hj
  obtain ⟨l, y, hy, hlift⟩ := h 𝒮
  obtain ⟨I, hI⟩ := elimSym_2.1
  obtain ⟨g, l', hl', hg⟩ := locEqCoord q' l I
  have hX := coordInProof_3 (s.leAddLeftLamIdentityLe n C₀ (ex n (j + 1) + 1)) l'
  have hi : Indep (coordVar q' l') V :=
    indepInProof (dependsOnCoord q' l') hI (Finset.disjoint_singleton_left.2 hl')
  have hlift' := hlift.g (fun p => ((𝒮 p).T.hLtInProof_2 j hj).eqv)
    (locInProof_13 (coordInProof_3 (s.leAddLeftLamIdentityLe n C₀ _) l).1) g
  have hV' : moveVar g (lieLeNorm (coordVar q' l)) = lieLeNorm (coordVar q' l') := by rw [← hg]; rfl
  rw [hV'] at hlift'
  choose E₀ distInProof_12 hd using fun p : submoduleInProof_12 C₀ s.J =>
    hloc p (𝒮 p).W (𝒮 p).T j hj (coordVar q' l') V hX hi elimSym_2 hV
  obtain ⟨w, hw, isOpenMemTarget⟩ := rangeInProof_117 𝒮 V (mvPolynomialPolynomial_2 (coordVar q' l') V) (g • y)
    (fun p => (𝒮 p).T.q j (E₀ p)) elimSym_2.1
    (indepEquiv hX hi) (small _ (sumLeCard n (j + 1))) (hy.g hA g)
  set k := (s.lam⁻¹).toNNReal
  have hk : (k : ℝ) = s.lam⁻¹ := Real.coe_toNNReal _ (inv_nonneg.2 hl.le)
  have existsDenCast : k * s.lamIdentity = 1 := NNReal.eq
    (by rw [NNReal.coe_mul, hk, hs.lamIdentity, NNReal.coe_one, inv_mul_cancel₀ hl.ne'])
  have lift : RedAlgebraMapMapAlgebraMapOnFunData 𝒮 (s.erImpl (a' + 2 + r) + 2 * s.tiImpl 1)
      (s.erImpl (a' + 2) + 3 * s.tiImpl 1 + s.erImpl (a' + 1)) (k • w)
      (fun p => (𝒮 p).T.G (j + 1)) V := (hlift'.depGt isOpenMemTarget).mono le_rfl fun p ⟨h₁, h₂⟩ E hE => by
    have e₁ : (𝒮 p).evalEqZero_2 ((𝒮 p).T.G (j + 1) E) = k • (𝒮 p).evalEqZero_2 (s.lamIdentity • (𝒮 p).T.G (j + 1) E) := by
      rw [LamDenseIsDenseLamData.isometryDistEqEq, smul_smul, existsDenCast, one_smul]
    rw [ArithmeticGaussianGeometry.resIdentity, e₁, RadialMetricAction.distIdentity, hk, inv_mul_le_iff₀ hl]
    have tr : s.t ^ r * dist (A.reduceFiltration p.1 (g • y)) ((𝒮 p).evalEqZero_2 ((𝒮 p).T.q j (E₀ p))) ≤
        s.erImpl (a' + 2) * s.lam := by
      refine (mul_le_mul_of_nonneg_left (h₁ _ (distInProof_12 p)) (pow_nonneg hs.valuePos_5.le r)).trans_eq ?_
      rw [← mul_assoc, hs.powIdentity_20]
    have h₃ := hd p E hE
    rw [← (𝒮 p).distIdentity_8] at h₃
    linarith [dist_triangle (A.reduceFiltration p.1 w) ((𝒮 p).evalEqZero_2 (projFixedByStabilizer V (s.matrixZMod r • (𝒮 p).T.q j (E₀ p) ⊞₂
      s.lamIdentity • entropyFiltration (𝒮 p).W (mvPolynomialPolynomial_2 (coordVar q' l') V))))
      ((𝒮 p).evalEqZero_2 (s.lamIdentity • (𝒮 p).T.G (j + 1) E)), hs.lamEqOne]
  have e₂ := hs.powLePowOfLeOneInvPosLe (show a' + 1 ≤ a' + 2 by omega)
  have e₃ := hs.powLePowOfLeOneInvPosLe (show a' + 1 ≤ a' + 2 + r by omega)
  have e₄ := hs.mulLeOne_2 (show 0 < a' + 1 by omega)
  have e₅ := hs.addBound_26 a'
  have t₁ := hs.valuePos_21 1
  obtain ⟨y', hy', hl'⟩ := hSupIdentity 𝒮 _ _ _ _ (k • w) _ V
    (fun p E hE => ⟨((𝒮 p).T.hPowEqMul (j + 1) hj' E hE).2,
    hG (𝒮 p).T (j + 1) hj' E hE, (((𝒮 p).T.eqvReflSubmoduleMatrix (j + 1) hj').isCentered E hE).eNNRealLeBall⟩) elimSym_2 (by linarith)
    (by linarith) (hw.smul hA k) lift
  refine ⟨y', hy'.mono le_rfl ?_, hl'.mono (by linarith) (by linarith)⟩
  rw [hk]
  exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hs.logBound_2)

end ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases
