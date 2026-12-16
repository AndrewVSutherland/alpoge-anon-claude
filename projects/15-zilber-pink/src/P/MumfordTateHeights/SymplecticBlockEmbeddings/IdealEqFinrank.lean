import P.MumfordTateHeights.SymplecticBlockEmbeddings.TgtHT
set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.G
open Matrix Complex SiegelModularVarieties
open SiegelModularVarieties.ThetaGaloisAction (intermediateFieldInProof_2 L SSImpl subalgebraInProof_6 onePoint_2 MatrixDetCondition MvPolynomialIdealCondition OfFunCondition_2 M3Impl zeroLocusGt fderivEqZero matrixInProof_8 idealMvPolynomial addSubgroupInProof_5 subalgebraIffIdeal idealIff_2 subgroupGtArithmeticAction iffPosOfDvdOfPosCastNeZero subringInProof_5 Bd matrixInProof_154 matrixInProof_157 jTransposeJSquared)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {σ : ℂ ≃+* ℂ} {T T' : Pt (g + r)} {u : ℕ → matrixSymplecticGroup (g + r) ℤ}

def idealEqFinrank {a b : Type} (X : Matrix a b ℚ) : Matrix a b ℂ := X.map (Rat.castHom ℂ)
theorem matrixCast_2 {a b : Type} (X : Matrix a b ℚ) : matrixInProof_12 (matrixInProof_4 X) = idealEqFinrank X := by ext; simp [matrixInProof_12, matrixInProof_4, idealEqFinrank]
theorem castIdentity_21 {a b : Type} (X : Matrix a b ℤ) : idealEqFinrank (X.map Int.cast) = idealMvPolynomial X := by ext; simp [idealMvPolynomial, idealEqFinrank]
theorem castEqMatrix {a b c : Type} [Fintype b] (X : Matrix a b ℚ) (Y : Matrix b c ℚ) : idealEqFinrank (X * Y) = idealEqFinrank X * idealEqFinrank Y := Matrix.map_mul
theorem matrixIdentity_25 {a b c : Type} [Fintype b] (X : Matrix a b ℝ) (Y : Matrix b c ℝ) : matrixInProof_12 (X * Y) = matrixInProof_12 X * matrixInProof_12 Y :=
  Matrix.map_mul (f := ofRealHom)
theorem matrixSubIdentityEq {a b : Type} (q : ℚ) (X : Matrix a b ℚ) : idealEqFinrank (q • X) = (q : ℂ) • idealEqFinrank X := by ext; simp [idealEqFinrank]
theorem addIdentity_227 {a b : Type} (X Y : Matrix a b ℚ) : idealEqFinrank (X + Y) = idealEqFinrank X + idealEqFinrank Y := by ext; simp [idealEqFinrank]
theorem subIdentity_18 {a b : Type} (X Y : Matrix a b ℚ) : idealEqFinrank (X - Y) = idealEqFinrank X - idealEqFinrank Y := by ext; simp [idealEqFinrank]
theorem injectiveInProof_12 {a b : Type} {X Y : Matrix a b ℚ} (h : idealEqFinrank X = idealEqFinrank Y) : X = Y := by
  ext i j; exact (Rat.castHom ℂ).injective (congrFun (congrFun h i) j)
theorem injectiveMatrix_5 {a b : Type} {X Y : Matrix a b ℝ} (h : matrixInProof_12 X = matrixInProof_12 Y) : X = Y := by
  ext i j; exact ofReal_injective (congrFun (congrFun h i) j)
theorem matrixIdentity_587 : idealEqFinrank (J (Fin g) ℚ) = matrixInProof_8 (J (Fin g) ℤ) := by rw [← ThetaGaloisAction.oneApplyCastInjectiveEq]; exact castIdentity_21 _
theorem matrixIdentity_1169 : matrixInProof_12 (J (Fin g) ℝ) = matrixInProof_8 (J (Fin g) ℤ) := by rw [← ThetaGaloisAction.matrixIdentity_122]; exact ThetaGaloisAction.matrixIdentity_55 _
theorem matrixGt_34 {a b : Type} [Fintype a] [Fintype b] (X : Matrix a b ℚ) : Bd fun _ => idealEqFinrank X := by
  obtain ⟨N, hN, m, h⟩ := ThetaGaloisAction.rangeCastGt fun p : a × b => X p.1 p.2
  exact ⟨N, hN, fun _ => ⟨Matrix.of fun i j => m (i, j), by ext i j; exact (congrFun h (i, j)).symm⟩⟩
theorem xIdentity_47 {a b : Type} {X : Matrix a b ℂ} (h : Bd fun _ => X) : ∃ Y, X = idealEqFinrank Y := by
  obtain ⟨D, hD, h⟩ := h
  obtain ⟨Z, e⟩ := h 0
  exact ⟨(D : ℚ)⁻¹ • Z.map Int.cast, by
    rw [matrixSubIdentityEq, castIdentity_21, ← e, Rat.cast_inv, Rat.cast_natCast, inv_smul_smul₀ (by exact_mod_cast hD.ne')]⟩
theorem mulMembershipIdentity_5 (γ : matrixSymplecticGroup g ℚ) (b : subringInProof_9 g r ℚ) (c : subalgebraInProof_3 r ℚ) : s3Impl (idealEqFinrank (mulMembership γ b c)) = MvPolynomialIdealCondition (J (Fin g) ℤ) (idealEqFinrank γ) (idealEqFinrank b) (idealEqFinrank c) := by
  have : s3Impl (mulMembership γ b c) = MatrixDetCondition γ b (-(bᵀ * J (Fin g) ℚ * γ)) 1 (c - (2 : ℚ)⁻¹ • (bᵀ * J (Fin g) ℚ * b)) := by
    rw [mulMembership, detEqFromCols, reindexEqA, MatrixDetCondition, one_smul]
  refine (congrArg idealEqFinrank this).trans ((ThetaGaloisAction.oneApplyApplyIteEq_2 _ _ _ _ _ _).trans ?_)
  rw [MvPolynomialIdealCondition, map_one, ← matrixIdentity_587]
  congr 1 <;> (ext; simp [idealEqFinrank, mul_apply])
theorem mulMembershipEqMorGt (l2Impl : TendstoFilterCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (hT : T ∈ detEqUniv g r) {γ : matrixSymplecticGroup g ℚ} (hγ : γ ∈ symplecticGroup (Fin g) ℚ) (b : subringInProof_9 g r ℚ)
    {c : subalgebraInProof_3 r ℚ} (hc : c.IsSymm) : castToBlocks (mulMembership γ b c) T ∈ detEqUniv g r ∧ rankLeMinpoly (castToBlocks (mulMembership γ b c) T) = castToBlocks γ (rankLeMinpoly T) ∧
      matrixInProof_12 (morGt (castToBlocks (mulMembership γ b c) T)) = idealEqFinrank γ * matrixInProof_12 (morGt T) + idealEqFinrank b ∧ ssImpl (castToBlocks (mulMembership γ b c) T) = ssImpl T + (idealEqFinrank c + (2 : ℂ)⁻¹ •
        ((idealEqFinrank γ * matrixInProof_12 (morGt T))ᵀ * matrixInProof_8 (J (Fin g) ℤ) * idealEqFinrank b - (idealEqFinrank b)ᵀ * matrixInProof_8 (J (Fin g) ℤ) * (idealEqFinrank γ * matrixInProof_12 (morGt T)))) := by
  obtain ⟨a1, a2, -⟩ := (maxLeMaxRightMap g r).1 T hT
  have e := ((maxLeMaxRightMap g r).2.1 (rankLeMinpoly T) hT.2 (morGt T) _ a2).2.2.2.2 γ hγ b c hc
  rw [a1] at e
  have subIsSymm : (matrixInProof_4 c + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b) (toR γ * morGt T)).IsSymm := (hc.map _).add (IsSymm.smul (by
    generalize toR γ * morGt T = q
    simp [IsSymm, bkImpl, J_transpose, Matrix.mul_assoc, sub_eq_add_neg, add_comm]) _)
  obtain ⟨c1, c2, c3Impl, ofNatCond, -⟩ := (maxLeMaxRightMap g r).2.1 _ (ThetaGaloisAction.toRIdentity l2Impl hγ hT.2).1 (toR γ * morGt T + matrixInProof_4 b) _ (a2.add (subIsSymm.map ofReal))
  have x : idealEqFinrank γ * matrixInProof_12 (morGt T) = matrixInProof_12 (toR γ * morGt T) := by rw [matrixIdentity_25, ← matrixCast_2]; rfl
  rw [e, x]
  refine ⟨c1, c2, (congrArg matrixInProof_12 c3Impl).trans ?_, ofNatCond.trans (congrArg _ ?_)⟩
  · ext; simp [matrixInProof_12, matrixInProof_4, idealEqFinrank]
  · rw [← matrixIdentity_1169]
    generalize toR γ * morGt T = q
    ext; simp [matrixInProof_12, matrixInProof_4, idealEqFinrank, bkImpl, mul_apply]
theorem tIdentity_33 (maxLeMaxRightMap : MorGtIsSymmCondition) (hT : T ∈ detEqUniv g r) (hT' : T' ∈ detEqUniv g r) (a : rankLeMinpoly T = rankLeMinpoly T') (b : matrixInProof_12 (morGt T) = matrixInProof_12 (morGt T'))
    (c : ssImpl T = ssImpl T') : T = T' := by
  rw [← ((maxLeMaxRightMap g r).1 T hT).1, a, injectiveMatrix_5 b, c, ((maxLeMaxRightMap g r).1 T' hT').1]
theorem aevalIdentitySmulSmul {G : ℕ} {u u' : ℕ → matrixSymplecticGroup G ℤ} (c : ∀ N N', 0 < N' → N ∣ N' → CoreCondition N (u N) (u N'))
    (c' : ∀ N N', 0 < N' → N ∣ N' → CoreCondition N (u' N) (u' N')) {α β : matrixSymplecticGroup G ℚ}
    (h : subringInProof_5 fun K => matrixInProof_8 (u' K) * idealEqFinrank α - idealEqFinrank β * matrixInProof_8 (u K)) : SrcSubMembershipConstSrcData u u' α β := by
  obtain ⟨D, A, hD, hA⟩ := ThetaGaloisAction.aevalIdentity_34 α
  obtain ⟨E, B, hE, hB⟩ := ThetaGaloisAction.aevalIdentity_34 β
  refine ⟨E * D, (E : ℤ) • A, (D : ℤ) • B, by positivity, by rw [ThetaGaloisAction.mapApplyMatrixEq, hA, smul_smul]; norm_cast,
    by rw [ThetaGaloisAction.mapApplyMatrixEq, hB, smul_smul, mul_comm]; norm_cast, fun N hN => ?_⟩
  obtain ⟨K, hK, h⟩ := h N hN
  have p : 0 < K * N := by positivity
  obtain ⟨Z, e⟩ := h (K * N) p (Dvd.intro _ rfl)
  have a : idealMvPolynomial A = (D : ℂ) • idealEqFinrank α := by rw [← castIdentity_21]; exact (congrArg idealEqFinrank hA).trans (matrixSubIdentityEq _ _)
  have b : idealMvPolynomial B = (E : ℂ) • idealEqFinrank β := by rw [← castIdentity_21]; exact (congrArg idealEqFinrank hB).trans (matrixSubIdentityEq _ _)
  have := subalgebraIffIdeal.1 (ThetaGaloisAction.castInjectiveSubring (A := u' (K * N) * (E : ℤ) • A) (B := (D : ℤ) • B * u (K * N)) (N := N)
    (Z := (E * D : ℤ) • Z) (by
      simp only [ThetaGaloisAction.mulMemEvalCondition, ThetaGaloisAction.zsmulEqMulMatrixEq, a, b, smul_comm (N : ℂ), ← e, mul_smul_comm, smul_mul_assoc]
      change _ • _ • (matrixInProof_8 _ * _) - _ • _ • (_ * matrixInProof_8 _) = _
      push_cast; module))
  rw [map_mul, map_mul, ← subalgebraIffIdeal.1 (c N _ p (Dvd.intro_left _ rfl)), ← subalgebraIffIdeal.1 (c' N _ p (Dvd.intro_left _ rfl)),
    ← map_mul, ← map_mul] at this
  exact subalgebraIffIdeal.2 this
theorem mulIdentity_739 (A B C D : matrixSymplecticGroup (g + r) ℂ) : s3Impl (A * B - C * D) = s3Impl A * s3Impl B - s3Impl C * s3Impl D := by
  rw [← mulIdentity_492, ← mulIdentity_492]; rfl
theorem idealIffMatrix {a b : Type} [Fintype a] {N : ℕ} {X Y : Matrix a a ℤ} (h : ThetaGaloisAction.MatrixAddSubgroupCondition_5 N X Y) (D : Matrix a b ℤ) :
    ThetaGaloisAction.MatrixAddSubgroupCondition_5 N (Dᵀ * X * D) (Dᵀ * Y * D) := idealIff_2.2 (by simp only [Matrix.map_mul]; rw [idealIff_2.1 h])
theorem subringInProof_326 {X : ℕ → matrixSymplecticGroup (g + r) ℂ} (h : subringInProof_5 fun K => s3Impl (X K)) : subringInProof_5 X :=
  (h.smImpl (fun i _ => (e3Impl g r).symm i) fun _ j => (e3Impl g r).symm j).congr fun K _ => by ext; simp [s3Impl]
theorem mulEqMatrix_9 {α : matrixSymplecticGroup g ℚ} (hα : α ∈ symplecticGroup (Fin g) ℚ) {D : ℕ} (hD : 0 < D) {A : matrixSymplecticGroup g ℤ}
    (hA : derivationInProof A = (D : ℚ) • α) : Aᵀ * J (Fin g) ℤ * A = ((D : ℤ) ^ 2) • J (Fin g) ℤ ∧ idealEqFinrank α = (D : ℂ)⁻¹ • matrixInProof_8 A :=
  ⟨ThetaGaloisAction.injectiveInProof_6 (by
    rw [ThetaGaloisAction.mulIdentity_12, ThetaGaloisAction.mulIdentity_12, ThetaGaloisAction.oneApplyCastInjectiveEq_2, ThetaGaloisAction.mapApplyMatrixEq, ThetaGaloisAction.oneApplyCastInjectiveEq, hA, transpose_smul, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, SymplecticGroup.mem_iff'.1 hα, smul_smul, ← sq]; norm_cast), by
    rw [show matrixInProof_8 A = (D : ℂ) • idealEqFinrank α from (castIdentity_21 A).symm.trans ((congrArg idealEqFinrank hA).trans (matrixSubIdentityEq _ _)),
      inv_smul_smul₀ (by exact_mod_cast hD.ne')]⟩
theorem tUCondition (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (hF : IdealMvPolynomialCondition_3) (b1Impl : B1Impl) : TUCondition := by
  intro g r σ T T' T'' u u'' α hα m m''
  obtain ⟨γ, hγ, b, c, hc, rfl⟩ := (((prodEqMul g r).1 ℚ).1 α).1 hα
  obtain ⟨a1, a2, a3, a4Impl⟩ := mulMembershipEqMorGt l2Impl maxLeMaxRightMap m.src hγ b hc
  obtain ⟨β, hβ, ⟨D, A, B, hD, hA, hB, prodEqZero⟩, e⟩ := ThetaGaloisAction.uAevalIdentity l1 l2Impl g σ _ _ _ _ _ γ hγ m.pure (a2 ▸ m''.pure)
  obtain ⟨b', hb'⟩ : ∃ b', matrixInProof_12 (morGt T'') = idealEqFinrank β * matrixInProof_12 (morGt T') + b' := ⟨_, (add_sub_cancel _ _).symm⟩
  obtain ⟨c', hc'⟩ : ∃ c', ssImpl T'' = ssImpl T' + (c' + (2 : ℂ)⁻¹ • ((idealEqFinrank β * matrixInProof_12 (morGt T'))ᵀ * matrixInProof_8 (J (Fin g) ℤ) * b' -
    b'ᵀ * matrixInProof_8 (J (Fin g) ℤ) * (idealEqFinrank β * matrixInProof_12 (morGt T')))) := ⟨ssImpl T'' - ssImpl T' - _, by rw [sub_add_cancel, add_sub_cancel]⟩
  have sc : c'.IsSymm := by
    have hO : (matrixInProof_8 (J (Fin g) ℤ))ᵀ = -matrixInProof_8 (J (Fin g) ℤ) := by rw [← ThetaGaloisAction.matrixIdentity_75, J_transpose, map_neg]
    rw [← add_assoc, ← sub_eq_iff_eq_add, ← sub_eq_iff_eq_add'] at hc'
    rw [← hc']
    refine (((maxLeMaxRightMap g r).1 _ m''.tgt).2.1.sub (IsSymm.smul ?_ _)).sub ((maxLeMaxRightMap g r).1 _ m.tgt).2.1
    generalize idealEqFinrank β * matrixInProof_12 (morGt T') = q
    simp [IsSymm, hO, Matrix.mul_assoc, sub_eq_add_neg, add_comm]
  obtain ⟨p1, p2, p3Impl⟩ := ThetaGaloisAction.subringGtMatrix_2 (subgroupGtArithmeticAction l1 m.pure.src) (subgroupGtArithmeticAction l1 m''.pure.src) (subgroupGtArithmeticAction l1 m.pure.tgt) (subgroupGtArithmeticAction l1 m''.pure.tgt)
    (arithmeticAllDegreesForm_2 hF m''.pure.src) (arithmeticAllDegreesForm_2 hF m''.pure.tgt) (valuationBound b1Impl m) (valuationBound b1Impl m'') hD (mulEqMatrix_9 hγ hD hA).1
    (by rw [a2, ← ThetaGaloisAction.toRCast, hA, ThetaGaloisAction.toRIdentity_3, smul_mul_assoc, mul_smul_comm, (ThetaGaloisAction.toRIdentity l2Impl hγ m.pure.src).2])
    (mulEqMatrix_9 hβ hD hB).1 (by simp only [← coeffMembershipEqToBlocks]; exact prodEqZero) (mulEqMatrix_9 hγ hD hA).2 (mulEqMatrix_9 hβ hD hB).2 (subringMatrix_12 _) (subringMatrix_12 _)
    (subringMatrix_12 _) (matrixGt_34 b) (matrixGt_34 c) (hc.map _) sc a3 a4Impl hb' hc'
  obtain ⟨b', rfl⟩ := xIdentity_47 p1
  obtain ⟨c', rfl⟩ := xIdentity_47 p2
  have sc' : c'.IsSymm := injectiveInProof_12 sc
  obtain ⟨d1, d2, d3, mulLePow⟩ := mulMembershipEqMorGt l2Impl maxLeMaxRightMap m.tgt hβ b' sc'
  exact ⟨_, (((prodEqMul g r).1 ℚ).1 _).2 ⟨β, hβ, b', c', sc', rfl⟩, aevalIdentitySmulSmul m.zModIdentity m''.zModIdentity (subringInProof_326 (p3Impl.congr fun K _ =>
      (mulIdentity_739 _ _ _ _).trans (by rw [mulMembershipIdentity_5, mulMembershipIdentity_5]; rfl))),
    tIdentity_33 maxLeMaxRightMap m''.tgt d1 (e.trans d2.symm) (hb'.trans d3.symm) (hc'.trans mulLePow.symm)⟩
theorem ringEquivGt_3 (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (b1Impl : B1Impl) (γ : submoduleAddSubmonoid (g + r)) (hγ : baseVarInProof γ) (h4 : CoreCondition 4 (coeffMembership γ.1) 1)
    (hT : T ∈ detEqUniv g r) : SrcTgtPureClsData (RingEquiv.refl ℂ) T (arithmeticActionImpl γ.1 T) fun _ => γ.1 := by
  obtain ⟨natDegreeEqEval, γ₀, -, -, e0, -⟩ := (prodEqMul g r).2.2.1 γ hγ
  obtain ⟨δ, hδ, b, c, hc, e⟩ := (((prodEqMul g r).1 ℚ).1 _).1 natDegreeEqEval
  obtain rfl : derivationInProof γ₀.1 = δ := by rw [← (((prodEqMul g r).1 ℚ).2.2 δ hδ b c).1, ← e, e0]; rfl
  obtain ⟨a1, a2, a3, a4Impl⟩ := mulMembershipEqMorGt l2Impl maxLeMaxRightMap hT hδ b hc
  rw [← e, ← (l2Impl _).1] at a1 a2 a3 a4Impl
  obtain ⟨κ, hκ, h⟩ := ThetaGaloisAction.arithmeticActionDistinct l1 l2Impl γ₀ (τ := rankLeMinpoly T) hT.2 (ThetaGaloisAction.aevalIdentityIdentity_15 l1 (N := 2) (Or.inl (e0 ▸ h4)))
  have q0 : idealEqFinrank (derivationInProof γ₀.1) = matrixInProof_8 γ₀.1 := castIdentity_21 _
  have e1 : matrixInProof_8 (s3Impl γ.1) = MvPolynomialIdealCondition (J (Fin g) ℤ) (matrixInProof_8 γ₀.1) (idealEqFinrank b) (idealEqFinrank c) := by
    rw [← q0, ← mulMembershipIdentity_5, ← e]; exact congrArg s3Impl (castIdentity_21 γ.1).symm
  refine hTInrIff l1 b1Impl hT a1 ⟨ThetaGaloisAction.ringEquivGt_2 ?_ ⟨κ, hκ, fun y => ?_⟩, fun _ j => funext fun a => ?_⟩
  · have := congrArg s3Impl (SymplecticGroup.mem_iff'.1 γ.2)
    rwa [mulIdentity_492, mulIdentity_492, addIdentity_404] at this
  · rw [a2, a3, a4Impl, e1, q0, MvPolynomialIdealCondition, ThetaGaloisAction.matrixIdentity_820 jTransposeJSquared (by
      rw [← ThetaGaloisAction.matrixIdentity_75, ← map_mul, ← map_mul, SymplecticGroup.mem_iff'.1 γ₀.2]), ← (l2Impl _).1, SSImpl, SSImpl, ThetaGaloisAction.subringIdentityIdentity_4,
      ThetaGaloisAction.subringIdentityIdentity_4, h]
    ring
  · refine Int.cast_injective (α := ℂ) ((congrFun (congrFun e1 _) a).trans ((congrFun (ThetaGaloisAction.oneApplySingleApply _ _ _ _ _ j) a).trans ?_))
    simp [Pi.single_apply]
theorem pullEqCoeffMembership (l1 : coefficientNormImpl) (maxLeMaxRightMap : MorGtIsSymmCondition) (b1Impl : B1Impl) (m : SrcTgtPureClsData σ T T' u) {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℤ) :
    ∃ u', SrcTgtPureClsData σ (pull (D.map Int.cast) T) (pull (D.map Int.cast) T') u' ∧
      ∀ N, coeffMembership (u' N) = coeffMembership (u N) ∧ (u' N).submatrix (e3Impl g r' ∘ .inl) (e3Impl g r' ∘ .inr ∘ .inr) =
        (u N).submatrix (e3Impl g r ∘ .inl) (e3Impl g r ∘ .inr ∘ .inr) * D := by
  have X := valuationBound b1Impl m
  obtain ⟨κ, V⟩ := X.am.val
  obtain ⟨-, h, l⟩ := X.valGt (subgroupGtArithmeticAction l1 m.pure.tgt) V
  have p : ∀ T ∈ detEqUniv g r, _ := fun T hT => (maxLeMaxRightMap g r').2.1 (rankLeMinpoly T) hT.2 (morGt T * matrixInProof_4 (D.map Int.cast))
    ((matrixInProof_12 (matrixInProof_4 (D.map Int.cast)))ᵀ * ssImpl T * matrixInProof_12 (matrixInProof_4 (D.map Int.cast))) (by
      simp [IsSymm, ((maxLeMaxRightMap g r).1 T hT).2.1.eq, Matrix.mul_assoc])
  obtain ⟨a1, a2, a3, a4Impl, -⟩ := p T m.src
  obtain ⟨c1, c2, c3Impl, ofNatCond, -⟩ := p T' m.tgt
  obtain ⟨k, M⟩ := ThetaGaloisAction.subalgebraGtOnePoint h (subgroupGtArithmeticAction l1 m.pure.tgt) V.1 (fun N N' a b => by
      have x : ThetaGaloisAction.MatrixAddSubgroupCondition_5 N (matrixInProof_154 (s3Impl (u N))) (matrixInProof_154 (s3Impl (u N'))) := fun i j => X.am.zModIdentity N N' a b _ _
      have y : ThetaGaloisAction.MatrixAddSubgroupCondition_5 N (matrixInProof_157 (s3Impl (u N))) (matrixInProof_157 (s3Impl (u N'))) := fun i j => X.am.zModIdentity N N' a b _ _
      simp only [idealIff_2, Matrix.map_mul, idealIff_2.1 x, idealIff_2.1 y, and_self])
    (fun N hN => by
      obtain ⟨-, -, -, -, x⟩ := X.existsNumberFieldFinrank jTransposeJSquared hN
      have := idealIffMatrix x D
      simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, transpose_mul, transpose_transpose,
        Matrix.mul_assoc] using this) (l.pull D)
  refine ⟨_, reindexGt l1 b1Impl a1 c1 (by rw [OfAddZModCondition, a2, a3, a4Impl, c2, c3Impl, ofNatCond, matrixIdentity_25, matrixIdentity_25, matrixCast_2, castIdentity_21]; exact M),
    fun N => ⟨by rw [coeffMembershipEqToBlocks, coeffMembershipEqToBlocks, reindexEqA]; rfl, ?_⟩⟩
  exact (congrArg matrixInProof_154 (reindexEqA _)).trans rfl

end OptimalSubvarieties.G
