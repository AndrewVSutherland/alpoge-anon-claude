import P.SiegelModularVarieties.LieNormalizers.TU
import P.MumfordTateHeights.SymplecticBlockEmbeddings.BlockDiagonalCoordinateEmbedding
import P.PureShimuraVarieties.SymplecticEmbeddings.FromBlocksCondition
set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.G
open Matrix Complex SiegelModularVarieties
open SiegelModularVarieties.ThetaGaloisAction (intermediateFieldInProof_2 L SSImpl subalgebraInProof_6 onePoint_2 MatrixDetCondition MvPolynomialIdealCondition OfFunCondition_2 M3Impl zeroLocusGt fderivEqZero matrixInProof_8 idealMvPolynomial addSubgroupInProof_5 subalgebraIffIdeal idealIff_2 subgroupGtArithmeticAction iffPosOfDvdOfPosCastNeZero subringInProof_5 Bd matrixInProof_154 matrixInProof_157 jTransposeJSquared)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {σ : ℂ ≃+* ℂ} {T T' : Pt (g + r)} {u : ℕ → matrixSymplecticGroup (g + r) ℤ}

def s3Impl {R : Type} (A : matrixSymplecticGroup (g + r) R) : M3Impl (idealMvPowerSeries_2 g) (Fin r) R := A.submatrix (e3Impl g r) (e3Impl g r)
theorem reindexEqA {R : Type} (A : M3Impl (idealMvPowerSeries_2 g) (Fin r) R) : s3Impl (reindex (e3Impl g r) (e3Impl g r) A) = A := by ext; simp [s3Impl]
theorem mulIdentity_492 {R : Type} [CommRing R] (A B : matrixSymplecticGroup (g + r) R) : s3Impl (A * B) = s3Impl A * s3Impl B :=
  (submatrix_mul_equiv _ _ _ _ _).symm
theorem coeffMembershipEqToBlocks {R : Type} (A : matrixSymplecticGroup (g + r) R) : coeffMembership A = (s3Impl A).toBlocks₁₁ := by ext (i | i) (j | j) <;> rfl
theorem inlIdentity_61 (i : Fin g) : e3Impl g r (.inl (.inl i)) = .inl (Fin.castAdd r i) := rfl
theorem inlEqInr_2 (i : Fin g) : e3Impl g r (.inl (.inr i)) = .inr (Fin.castAdd r i) := rfl
theorem inrEqInl_4 (i : Fin r) : e3Impl g r (.inr (.inl i)) = .inl (Fin.natAdd g i) := rfl
theorem inrIdentity_64 (i : Fin r) : e3Impl g r (.inr (.inr i)) = .inr (Fin.natAdd g i) := rfl
theorem addIdentity_404 : s3Impl (J (Fin (g + r)) ℤ) = OfFunCondition_2 (Fin r) (J (Fin g) ℤ) := by
  ext ((i | i) | i | i) ((j | j) | j | j) <;> simp [s3Impl, J, OfFunCondition_2, inlIdentity_61, inlEqInr_2, inrEqInl_4, inrIdentity_64, one_apply, Fin.ext_iff] <;> omega
theorem expSymIffCoreCondition {N : ℕ} {A B : matrixSymplecticGroup (g + r) ℤ} : ThetaGaloisAction.expSym N (s3Impl A) (s3Impl B) ↔ CoreCondition N A B :=
  ⟨fun h i j => by simpa [s3Impl] using h ((e3Impl g r).symm i) ((e3Impl g r).symm j), fun h _ _ => h _ _⟩
theorem inrIff_15 {A : matrixSymplecticGroup (g + r) ℤ} :
    ThetaGaloisAction.ElimRowCondition (s3Impl A) ↔ ∀ j, A (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1 := by
  refine forall_congr' fun j => ⟨fun h => funext fun a => ?_, fun h => funext fun a => (congrFun h (e3Impl g r a)).trans ?_⟩
  · obtain ⟨a, rfl⟩ := (e3Impl g r).surjective a
    exact (congrFun h a).trans (by simp [← inrIdentity_64, Pi.single_apply])
  · simp [← inrIdentity_64, Pi.single_apply]
theorem intermediateFieldIdentity_9 (τ : Pt g) (y : idealMvPowerSeries_2 g → ℝ) : intermediateFieldInProof_9 τ y = intermediateFieldInProof_2 τ (fderivEqZero y) := by
  unfold intermediateFieldInProof_9 intermediateFieldInProof_2 ThetaGaloisAction.term
  congr 1; ext n; congr 1
  simp [dotProduct, mulVec, ThetaGaloisAction.matrixMatrixEq, sub_eq_add_neg, neg_div, fderivEqZero]
theorem intermediateFieldIdentity_44 (τ : Pt g) (x y : idealMvPowerSeries_2 g → ℝ) : valuationStrictBound_2 τ x y = L (J (Fin g) ℤ) (fderivEqZero x) (intermediateFieldInProof_2 τ) (fderivEqZero y) := by
  rw [valuationStrictBound_2, ThetaGaloisAction.subringIdentityIdentity_4, intermediateFieldIdentity_9, ThetaGaloisAction.subringIdentity, ← ThetaGaloisAction.matrixIdentity_55, ThetaGaloisAction.matrixIdentity_257, ThetaGaloisAction.matrixIdentity_122]
  congr 2
  · simp [dotProduct, fderivEqZero]
  · ext; simp [fderivEqZero, add_comm]
abbrev numberFieldInProof (T : Pt (g + r)) := SSImpl (J (Fin g) ℤ) (intermediateFieldInProof_2 (rankLeMinpoly T)) (matrixInProof_12 (morGt T)) (ssImpl T)
abbrev OfAddZModCondition (σ : ℂ ≃+* ℂ) (T T' : Pt (g + r)) (U : ℕ → M3Impl (idealMvPowerSeries_2 g) (Fin r) ℤ) : Prop :=
  subalgebraInProof_6 (J (Fin g) ℤ) σ (intermediateFieldInProof_2 (rankLeMinpoly T)) (intermediateFieldInProof_2 (rankLeMinpoly T')) (matrixInProof_12 (morGt T)) (matrixInProof_12 (morGt T')) (ssImpl T) (ssImpl T') U
theorem numberFieldIdentity_4 (b1Impl : B1Impl) (hT : T ∈ detEqUniv g r) (y : idealMvPowerSeries_2 (g + r) → ℚ) : linearIndependentEqInl T y = numberFieldInProof T fun a => (y (e3Impl g r a) : ℂ) := by
  obtain ⟨x, t, m, rfl⟩ : ∃ (x : idealMvPowerSeries_2 g → ℚ) (t m : Fin r → ℚ), y = Sum.elim x (Sum.elim t (-m)) ∘ (e3Impl g r).symm :=
    ⟨fun i => y (e3Impl g r (.inl i)), fun i => y (e3Impl g r (.inr (.inl i))), fun i => -y (e3Impl g r (.inr (.inr i))), by
      ext a; obtain ⟨a | a | a, rfl⟩ := (e3Impl g r).surjective a <;> simp⟩
  have e : (fun a => (((Sum.elim x (Sum.elim t (-m)) ∘ (e3Impl g r).symm) (e3Impl g r a) : ℚ) : ℂ)) =
      ThetaGaloisAction.powLtOne_2 (fderivEqZero fun i => x i) (fun i => t i) (-fun i => (m i : ℂ)) := by ext (a | a | a) <;> simp [fderivEqZero]
  rw [((b1Impl g r).1 T hT).1, e, numberFieldInProof, ThetaGaloisAction.addIdentity_405, intermediateFieldIdentity_44, show fderivEqZero (morGt T *ᵥ fun j => (m j : ℝ)) = matrixInProof_12 (morGt T) *ᵥ fun i => (m i : ℂ) by
    ext; simp [fderivEqZero, matrixInProof_12, mulVec, dotProduct]]
theorem numberFieldIdentity_5 (b1Impl : B1Impl) (hT : T ∈ detEqUniv g r) (y : idealMvPowerSeries_2 (g + r) → ℤ) (N : ℕ) :
    (linearIndependentEqInl T fun i => (y i : ℚ) / N) = numberFieldInProof T ((N : ℂ)⁻¹ • zeroLocusGt (y ∘ e3Impl g r)) := by
  rw [numberFieldIdentity_4 b1Impl hT]; congr 1; ext a; simp [ThetaGaloisAction.matrixMatrixEq, div_eq_inv_mul]
theorem submatrixMulVecEquivValuationIffEq (A : matrixSymplecticGroup (g + r) ℤ) (y : idealMvPowerSeries_2 (g + r) → ℤ) : (A *ᵥ y) ∘ e3Impl g r = s3Impl A *ᵥ (y ∘ e3Impl g r) := by
  rw [s3Impl, submatrix_mulVec_equiv]; congr 2; ext; simp
theorem valuationIff_34 (b1Impl : B1Impl) (hT : T ∈ detEqUniv g r) (hT' : T' ∈ detEqUniv g r) {κ : ℂ} {N N' : ℕ} (a : 0 < N') (b : 2 * N ^ 2 ∣ N')
    {A : matrixSymplecticGroup (g + r) ℤ} : (∀ y : idealMvPowerSeries_2 (g + r) → ℤ, σ (linearIndependentEqInl T fun i => (y i : ℚ) / N) = κ * linearIndependentEqInl T' fun i => ((A *ᵥ y) i : ℚ) / N) ↔
      ∀ y, (N : ℂ) • y ∈ addSubgroupInProof_5 _ → σ (numberFieldInProof T y) = κ * numberFieldInProof T' (matrixInProof_8 (s3Impl A) *ᵥ y) := by
  have h0 : (N : ℂ) ≠ 0 := by rw [Nat.cast_ne_zero]; rintro rfl; simp at b; omega
  simp only [numberFieldIdentity_5 b1Impl hT, numberFieldIdentity_5 b1Impl hT', submatrixMulVecEquivValuationIffEq, ← ThetaGaloisAction.matrixIdentity_73, ← mulVec_smul]
  refine ⟨fun h y ⟨m, hm⟩ => ?_, fun h y => h _ (by rw [smul_inv_smul₀ h0]; exact ThetaGaloisAction.addSubgroupMembership_2 _)⟩
  have := h (m ∘ (e3Impl g r).symm)
  rwa [show (m ∘ (e3Impl g r).symm) ∘ e3Impl g r = m by ext; simp, hm, inv_smul_smul₀ h0] at this
theorem coreConditionIffExpSym {N : ℕ} {A : matrixSymplecticGroup (g + r) ℤ} {k : ℤ} : CoreCondition N (Aᵀ * J (Fin (g + r)) ℤ * A) (k • J (Fin (g + r)) ℤ) ↔
    ThetaGaloisAction.expSym N ((s3Impl A)ᵀ * OfFunCondition_2 (Fin r) (J (Fin g) ℤ) * s3Impl A) (k • OfFunCondition_2 (Fin r) (J (Fin g) ℤ)) := by
  rw [← expSymIffCoreCondition, mulIdentity_492, mulIdentity_492, ← addIdentity_404]; rfl
theorem ofAddIdentity (b1Impl : B1Impl) (hT : T ∈ detEqUniv g r) (hT' : T' ∈ detEqUniv g r) (zModIdentity : ∀ N N', 0 < N' → N ∣ N' → CoreCondition N (u N) (u N'))
    (row : ∀ N j, u N (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1)
    (mul : ∀ N : ℕ, 0 < N → ∃ k : ℤ, σ (ex (1 / N)) = ex (k / N) ∧
      CoreCondition N ((u N)ᵀ * J (Fin (g + r)) ℤ * u N) (k • J (Fin (g + r)) ℤ))
    (val : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y : idealMvPowerSeries_2 (g + r) → ℤ,
      σ (linearIndependentEqInl T fun i => (y i : ℚ) / N) = κ * linearIndependentEqInl T' fun i => ((u N' *ᵥ y) i : ℚ) / N) : OfAddZModCondition σ T T' fun N => s3Impl (u N) :=
  ⟨⟨fun N N' a b => expSymIffCoreCondition.2 (zModIdentity N N' a b), fun N h => (mul N h).imp fun _ a => ⟨a.1, coreConditionIffExpSym.1 a.2⟩,
    val.imp fun _ h => ⟨h.1, fun N N' a b => (valuationIff_34 b1Impl hT hT' a b).1 (h.2 N N' a b)⟩⟩, fun N => inrIff_15.2 (row N)⟩
theorem valuationBound (b1Impl : B1Impl) (m : SrcTgtPureClsData σ T T' u) : OfAddZModCondition σ T T' fun N => s3Impl (u N) := ofAddIdentity b1Impl m.src m.tgt m.zModIdentity m.row m.mul m.val
theorem hTInrIff (l1 : coefficientNormImpl) (b1Impl : B1Impl) (hT : T ∈ detEqUniv g r) (hT' : T' ∈ detEqUniv g r) (m : OfAddZModCondition σ T T' fun N => s3Impl (u N)) :
    SrcTgtPureClsData σ T T' u := by
  obtain ⟨κ, V⟩ := m.am.val
  refine ⟨hT, hT', iffPosOfDvdOfPosCastNeZero.2 ⟨hT.2, hT'.2, ?_⟩, fun N N' a b => expSymIffCoreCondition.1 (m.am.zModIdentity N N' a b), fun N => inrIff_15.1 (m.row N),
    fun N h => (m.am.mul N h).imp fun _ a => ⟨a.1, coreConditionIffExpSym.2 a.2⟩, κ, V.1,
    fun N N' a b => (valuationIff_34 b1Impl hT hT' a b).2 (V.2 N N' a b)⟩
  simp only [coeffMembershipEqToBlocks]; exact (m.valGt (subgroupGtArithmeticAction l1 hT'.2) V).2.1
theorem reindexGt (l1 : coefficientNormImpl) (b1Impl : B1Impl) (hT : T ∈ detEqUniv g r) (hT' : T' ∈ detEqUniv g r) {U : ℕ → M3Impl (idealMvPowerSeries_2 g) (Fin r) ℤ}
    (m : OfAddZModCondition σ T T' U) : SrcTgtPureClsData σ T T' fun N => reindex (e3Impl g r) (e3Impl g r) (U N) :=
  hTInrIff l1 b1Impl hT hT' (by simpa only [reindexEqA] using m)
theorem univIdentity_5 (M : ℕ) (τ : Pt g) (y : idealMvPowerSeries_2 g → ℝ) : ringHomBound M τ y = ThetaGaloisAction.subMembershipMatrix_2 (J (Fin g) ℤ) (intermediateFieldInProof_2 τ) M (fderivEqZero y) := by
  ext c
  rw [ringHomBound, intermediateFieldIdentity_44, ThetaGaloisAction.subMembershipMatrix_2, show (fderivEqZero fun i => ((c i : ℕ) : ℝ) / M) = ThetaGaloisAction.subMembership M c by
    ext; simp [fderivEqZero, ThetaGaloisAction.subMembership, ThetaGaloisAction.matrixMatrixEq, div_eq_inv_mul]]
theorem arithmeticAllDegreesForm_2 (h : IdealMvPolynomialCondition_3) {τ : Pt g} (hτ : τ ∈ pNeEval g) : ThetaGaloisAction.MatrixInjAddSubgroupFromBlocksData (J (Fin g) ℤ) (intermediateFieldInProof_2 τ) := by
  refine ⟨fun y hy => ?_, fun N hN y y' hy hy' p => ?_, fun N hN x h0 hx => ?_⟩
  · rw [hy.eq, ← univIdentity_5]; exact (h g 2 two_pos dvd_rfl τ hτ).1 _
  · rw [hy.eq, hy'.eq, ← univIdentity_5, ← univIdentity_5] at p
    obtain ⟨l, e⟩ := (h g _ (by omega) (Dvd.intro _ rfl) τ hτ).2.1 _ _ p
    refine ⟨_, ThetaGaloisAction.addSubgroupMembership_2 l, ?_⟩
    rw [hy'.eq, e]; ext i; apply Complex.ext <;> simp [fderivEqZero, ThetaGaloisAction.matrixMatrixEq, hy i]
  · obtain ⟨y, p⟩ := (h g _ (by omega) (Dvd.intro _ rfl) τ hτ).2.2.2 x h0 fun k P a b => hx k P a fun y hy => by
      rw [hy.eq, ← univIdentity_5]; exact b _
    exact ⟨_, ThetaGaloisAction.rangeCastDen y, univIdentity_5 _ τ y ▸ p⟩
theorem subringMatrix_12 {a b : Type} (X : Matrix a b ℝ) : ThetaGaloisAction.subringInProof_28 (matrixInProof_12 X) := fun _ _ => ofReal_im _

theorem castGtNeSec (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) : ProbabilityMeasureMeasureCondition := by
  intro g γ
  obtain ⟨τ₀, h0⟩ := (l1 g).2.2.2
  have hs := SymplecticGroup.mem_iff'.1 γ.2
  obtain ⟨e, h1, h2⟩ := ThetaGaloisAction.eEqSubringIdentity (subgroupGtArithmeticAction l1 h0) hs
  refine ⟨e, fun h => h1 (ThetaGaloisAction.aevalIdentityIdentity_15 l1 (N := 1) (Or.inl h)), fun τ hτ => ?_⟩
  obtain ⟨c, hc, h⟩ := ThetaGaloisAction.cNeMatrix (subgroupGtArithmeticAction l1 hτ) (subgroupGtArithmeticAction l1 (ThetaGaloisAction.arithmeticActionIdentity_16 l2Impl γ hτ).1) hs (ThetaGaloisAction.arithmeticActionIdentity_16 l2Impl γ hτ).2 h2
  refine ⟨c, hc, fun y => ?_⟩
  rw [intermediateFieldIdentity_9, ThetaGaloisAction.toRCast, ← ThetaGaloisAction.matrixIdentity_257, ThetaGaloisAction.matrixIdentity_55, h, intermediateFieldIdentity_44, show (fderivEqZero fun i => (e i : ℝ) / 2) = (2 : ℂ)⁻¹ • zeroLocusGt e by
    ext; simp [fderivEqZero, ThetaGaloisAction.matrixMatrixEq, div_eq_inv_mul]]
theorem ackBoundLift (l1 : coefficientNormImpl) (maxLeMaxRightMap : MorGtIsSymmCondition) (hF : IdealMvPolynomialCondition_3) (b1Impl : B1Impl) : CoeffMembershipSingleCondition := by
  intro g r σ T τ' u₀ hT m L₀ hL
  have h := (iffPosOfDvdOfPosCastNeZero.1 m).2.2
  obtain ⟨κ, V⟩ := h.val
  obtain ⟨v', s', B, C, a1, a2, a3, a4Impl, ackBound_2, ackBound_3, a7⟩ := ThetaGaloisAction.MatrixValFromBlocksData.lift ⟨⟨_, _, subgroupGtArithmeticAction l1 m.src⟩, ⟨_, _, subgroupGtArithmeticAction l1 m.tgt⟩, h, V,
    arithmeticAllDegreesForm_2 hF m.src, arithmeticAllDegreesForm_2 hF m.tgt⟩ (subringMatrix_12 (morGt T)) (ssImpl T) hL
  obtain ⟨k, M⟩ := ThetaGaloisAction.subalgebraGtOnePoint h (subgroupGtArithmeticAction l1 m.tgt) V.1 ackBound_2 (fun N hN => idealIff_2.2 (by rw [ackBound_3 N hN])) a7
  obtain ⟨c1, c2, c3Impl, ofNatCond, -⟩ := (maxLeMaxRightMap g r).2.1 τ' m.tgt (v'.map re) s' a2
  have e : matrixInProof_12 (v'.map re) = v' := by ext i j; apply Complex.ext <;> simp [matrixInProof_12, a1 i j]
  refine ⟨_, _, reindexGt l1 b1Impl hT c1 (by rw [OfAddZModCondition, c2, c3Impl, ofNatCond, e]; exact M), c2, fun N => by rw [coeffMembershipEqToBlocks, reindexEqA]; rfl,
    fun j => funext fun a => ?_⟩
  obtain ⟨a | a | a, rfl⟩ := (e3Impl g r).surjective a <;> simp [← inrIdentity_64, onePoint_2, MatrixDetCondition, a3, a4Impl, Pi.single_apply, one_apply]
theorem submoduleCompletionEval (l1 : coefficientNormImpl) (b1Impl : B1Impl) (h : CoeffMembershipSingleCondition) : MvPolynomialCondition := by
  intro g r M hM G σ hσ T hT
  obtain ⟨τ', u₀, m, k, e, hk⟩ := G σ _ hT.2
  have h2 : 0 < 2 * M ^ 2 := by positivity
  obtain ⟨T', u, m', -, p, q⟩ := h g r σ T τ' u₀ hT m _ h2
  have X := valuationBound b1Impl m'
  obtain ⟨k', hk', n, -⟩ := X.existsNumberFieldFinrank jTransposeJSquared h2
  have z : σ (ex (1 / (2 * M ^ 2 : ℕ))) = ex ((1 : ℤ) / (2 * M ^ 2 : ℕ)) := by push_cast; exact hσ
  have e1 := idealIff_2.1 (ThetaGaloisAction.expSym_20 (g := g) (ThetaGaloisAction.zModEqB h2 (a := k) (Eq.trans (by push_cast; exact hk.symm) z)))
  have e2 := ThetaGaloisAction.zModEqB h2 (hk'.symm.trans z)
  have e3Impl : matrixInProof_154 (s3Impl (u (2 * M ^ 2))) = 0 := by
    ext i j; simpa [← inrIdentity_64, Pi.single_apply, matrixInProof_154, s3Impl] using congrFun (q j) (e3Impl g r (.inl i))
  have e4 : matrixInProof_157 (s3Impl (u (2 * M ^ 2))) = 0 := by
    ext i j; simpa [← inrIdentity_64, Pi.single_apply, matrixInProof_157, s3Impl] using congrFun (q j) (OptimalSubvarieties.e3Impl g r (.inr (.inl i)))
  have e5 : onePoint_2 (J (Fin g) ℤ) (ThetaGaloisAction.ringHomEqSupport g 1) (0 : subringInProof_9 g r ℤ) 1 0 = 1 := by simp [onePoint_2, MatrixDetCondition, ThetaGaloisAction.singleEqDiagonal_2]
  have c : ThetaGaloisAction.expSym (2 * M ^ 2) (s3Impl (u (2 * M ^ 2))) 1 := subalgebraIffIdeal.2 ((subalgebraIffIdeal.1 n).trans (by
    rw [← e5, e3Impl, e4, ← coeffMembershipEqToBlocks, p, e, ← ThetaGaloisAction.ringHomEqSupport]
    simp only [onePoint_2, ThetaGaloisAction.matrixZModEqCastRingHom, ThetaGaloisAction.oneApplyApplyIteEq_2, ThetaGaloisAction.mulIdentity_581, eq_intCast, e1, e2]))
  obtain ⟨κ, hκ, V⟩ := X.am.val
  have f : ∀ y : idealMvPowerSeries_2 (g + r) → ℚ, (∀ a, ∃ n : ℤ, (n : ℚ) = M * y a) → σ (linearIndependentEqInl T y) = κ * linearIndependentEqInl T' y := fun y hy => by
    choose n hn using hy
    have hz : (M : ℂ) • (fun a => (y (OptimalSubvarieties.e3Impl g r a) : ℂ)) ∈ addSubgroupInProof_5 _ :=
      ⟨n ∘ OptimalSubvarieties.e3Impl g r, funext fun a => show ((n _ : ℤ) : ℂ) = M * (y _ : ℂ) by exact_mod_cast hn _⟩
    rw [numberFieldIdentity_4 b1Impl hT, numberFieldIdentity_4 b1Impl m'.tgt, V M _ h2 dvd_rfl _ hz, ThetaGaloisAction.matrixIdentity_771 (subgroupGtArithmeticAction l1 m'.pure.tgt) (X.row _)
      (e5 ▸ ThetaGaloisAction.oneApplySingleApply _ _ _ _ _) c dvd_rfl hz, map_one, one_mulVec]
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨T', u, m', hT, m'.tgt, κ⁻¹, inv_ne_zero hκ, funext fun c => ?_⟩
  rw [Pi.smul_apply, co, co, f, smul_eq_mul, inv_mul_cancel_left₀ hκ]
  rintro (a | a) <;> refine Fin.addCases (fun i => ?_) (fun j => ?_) a
  · exact ⟨(c.2 (.inl i) : ℕ), by simp [mul_div_cancel₀ _ hM']⟩
  · exact ⟨0, by simp⟩
  · exact ⟨(c.2 (.inr i) : ℕ), by simp [mul_div_cancel₀ _ hM']⟩
  · obtain ⟨_ | p, c⟩ := c
    · exact ⟨0, by simp⟩
    · exact ⟨if j = p.1.1 ∨ j = p.1.2 then -M else 0, by simp⟩

end OptimalSubvarieties.G
