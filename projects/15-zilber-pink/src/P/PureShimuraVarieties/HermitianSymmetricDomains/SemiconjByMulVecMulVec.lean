import P.PureShimuraVarieties.HermitianSymmetricDomains.Shift
import P.PureShimuraVarieties.HermitianSymmetricDomains.ExpIsCompact
import P.PureShimuraVarieties.HermitianSymmetricDomains.LieEqW

set_option autoImplicit false
noncomputable section
namespace PureShimura.N.endInProof
open Matrix Complex Filter Topology PureShimura.L
open NormedSpace (exp)
variable (D : Dt)

scoped instance mulMemToSubmodule : LieRing (MatrixMvPolynomialCondition D.n ℝ) where
  toAddCommGroup := Pi.addCommGroup
  bracket x y := ad D.L ℝ x *ᵥ y
  add_lie x y z := (congrArg (· *ᵥ z) (addIdentity_2 x y)).trans (add_mulVec _ _ _)
  lie_add _ _ _ := mulVec_add _ _ _
  lie_self := valueEqZero_5
  leibniz_lie := arithmeticEqMvPolynomial
scoped instance la : LieAlgebra ℝ (MatrixMvPolynomialCondition D.n ℝ) where
  toModule := Pi.Function.module (Fin D.n) ℝ ℝ
  lie_smul _ _ _ := mulVec_smul _ _ _
def mvPolynomialIff : MatrixMvPolynomialCondition D.n ℝ →ₗ[ℝ] MatrixMvPolynomialCondition D.n ℝ →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x y => x ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ y)
  (fun _ _ _ => add_dotProduct _ _ _) (fun _ _ _ => smul_dotProduct _ _ _)
  (fun _ _ _ => by simp only [mulVec_add, dotProduct_add]) fun _ _ _ => by simp only [mulVec_smul, dotProduct_smul]
def matrixGtEval (y : MatrixMvPolynomialCondition D.n ℝ) : MatrixMvPolynomialCondition D.n ℝ →ₗ[ℝ] MatrixMvPolynomialCondition D.n ℝ := (matrixInProof_21 D.L y).mulVecLin
def inlInProof (Z : MatrixMvPolynomialCondition D.n ℝ) : MatrixMvPolynomialCondition D.n ℝ →ₗ[ℝ] MatrixMvPolynomialCondition D.n ℝ := (exp (ad D.L ℝ Z)).mulVecLin
abbrev DifferentiableAtMatrixCondition : Prop := A.SubmoduleMvPolynomialCondition (mvPolynomialIff D) (matrixGtEval D) (inlInProof D) D.X (fun y _ e => ColIdentityBallData D y e) fun Y => D.subringInProof_7 (I • comapIdentity Y)
def matrixZMod (φ : ℝ →ₗ[ℚ] ℚ) : MatrixMvPolynomialCondition D.n ℝ →+ MatrixMvPolynomialCondition D.n ℝ := .mk' (fun x => isAdicCompleteIdeal (φ ∘ x)) fun x y => funext fun i => by simp [isAdicCompleteIdeal]
variable {D}
def constantCoeffEqAdd (S : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ)) : CoeffConstantZeroCondition D.n := (S.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft _)

theorem submoduleEqS_2 {S : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ)} (h : A.recInl (matrixZMod D) S) : submoduleInProof_2 (constantCoeffEqAdd S) = S :=
  le_antisymm (submoduleIff.2 fun _ => id) fun x m => toRMemSubmodule.2 fun φ => h φ x m
theorem rtImpl : ∃ φ, A.SubmoduleMatrixCondition (matrixZMod D) φ := by
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  refine ⟨φ, fun S x h => (submoduleIff (U := constantCoeffEqAdd S)).2 (fun _ => id) (toRMemSubmodule.2 h), fun φ ψ u x => ?_,
    fun ψ u => congrArg isAdicCompleteIdeal (funext fun i => LinearMap.congr_fun e (ψ (u i)))⟩
  show isAdicCompleteIdeal (φ ∘ (ad D.L ℝ (isAdicCompleteIdeal (ψ ∘ u)) *ᵥ x)) = ad D.L ℝ (isAdicCompleteIdeal (ψ ∘ u)) *ᵥ isAdicCompleteIdeal (φ ∘ x)
  rw [matrixIdentityMapNegEq_2, matrixIdentity_12, matrixIdentity_24]

theorem idealIdentity_4 (y u v : MatrixMvPolynomialCondition D.n ℝ) : A.matrixInProof_56 (mvPolynomialIff D) (matrixGtEval D y) u v = u ⬝ᵥ D.summableGtExp y *ᵥ v := by
  rw [Dt.summableGtExp, neg_mulVec, dotProduct_neg, ← mulVec_mulVec]
  rfl
theorem detNeSingle {y : MatrixMvPolynomialCondition D.n ℝ} (h : y ∈ pts D.L) : A.AddSubgroupIsOpenDifferentiableOn (mvPolynomialIff D) (matrixGtEval D y) where
  tr x z := (traceIdentity x z).trans ((trace_toLin'_eq _).symm.trans
    (congrArg _ (LinearMap.ext fun v => (mulVec_mulVec v _ _).symm)))
  sq := sumIffAeval h
  lie := (matrixInProof_71 h.1).colIdentity
  iso x z := by
    show (matrixInProof_21 D.L y *ᵥ x) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ z = x ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ matrixInProof_21 D.L y *ᵥ z
    rw [← vecMul_transpose _ x, ← dotProduct_mulVec, mulVec_mulVec, matrixIdentity_114 h, mulVec_mulVec]
  pos x n := neg_pos.1 (((matrixPosDef h).dotProduct_mulVec_pos n).trans_eq (idealIdentity_4 y x x).symm)

theorem heightConjectureIffRoot (Z x : MatrixMvPolynomialCondition D.n ℝ) : SemiconjBy ((exp (ad D.L ℝ Z)).map ofReal) (D.ofRealIdentity_2 x) (D.ofRealIdentity_2 (exp (ad D.L ℝ Z) *ᵥ x)) := by
  rw [Dt.ofRealIdentity_2, Dt.ofRealIdentity_2, comapIdentityEqOfRealHom, comapIdentityEqOfRealHom]
  exact (Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (·.map ofReal) (rangeEqExp Z x)).trans
    (Matrix.map_mul (f := ofRealHom)))
theorem expOfReal {g : FlipCondition D.n ℂ} {x y : MatrixMvPolynomialCondition D.n ℝ} (h : ComapIdentitySubmoduleCondition D g x y) (Z : MatrixMvPolynomialCondition D.n ℝ) :
    ComapIdentitySubmoduleCondition D ((exp (ad D.L ℝ Z)).map ofReal * g) x (exp (ad D.L ℝ Z) *ᵥ y) :=
  ⟨expMembership Z h.1, (iffMvPolynomialComapIdentity (yMemPts (expMembership Z h.1))).2 (by
    rw [comapIdentityEqOfReal, ← mulVec_mulVec, ← mulVec_sub, mulVec_mulVec, ← (heightConjectureIffRoot Z y).eq, ← mulVec_mulVec, (iffMvPolynomialComapIdentity (yMemPts h.1)).1 h.2,
      mulVec_smul])⟩

theorem existsFiniteDimensionalFinrank (sp : IsDomainFiniteTypeCondition) {y : MatrixMvPolynomialCondition D.n ℝ} (h : y ∈ D.X) : A.SubfieldIntermediateFieldCondition (mvPolynomialIff D) (matrixGtEval D y) y fun _ e => ColIdentityBallData D y e := by
  refine ⟨detNeSingle (yMemPts h), matrixEqY, fun _ => valueEqZero_359 (yMemPts h), fun H m => ?_⟩
  obtain ⟨r, e, l, a, b, o, k⟩ := sp D y h H ((iffMulVecLinApplyMulVecNeg (yMemPts h)).2 m)
  refine ⟨r, e, fun i => l i / 2, fun _ _ u => div_lt_div_of_pos_right (a u) two_pos, fun i => ⟨half_pos (b i).1, (b i).2⟩, o,
    ⟨fun i j => (o.mvPolynomialNeAeval i j).1, fun i j => (o.mvPolynomialNeAeval i j).2, o.sumMemSubmodule_2, fun i => (smul_lie _ _ _).trans
      ((congrArg ((-4 : ℝ) • ·) (o.sl2 i)).trans ?_)⟩, k.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  · exact (smul_smul _ _ _).trans (congrArg (· • e i) (by norm_num))
  · exact (congrArg (· • colIdentity D ℝ (e i) (polynomialMvPolynomial D y *ᵥ e i)) (by ring)).trans (smul_smul (l i / 2) (-4 : ℝ) _).symm

theorem matrixEqExp (Z Y x y : MatrixMvPolynomialCondition D.n ℝ) (h : D.subringInProof_7 (I • comapIdentity Y) x y) : D.subringInProof_7 (I • comapIdentity (inlInProof D Z Y)) (inlInProof D Z x) (inlInProof D Z y) := by
  have s : SemiconjBy ((exp (ad D.L ℝ Z)).map ofReal) (ad D.L ℂ (I • comapIdentity Y)) (ad D.L ℂ (I • comapIdentity (inlInProof D Z Y))) := by
    rw [matrixMapSmulEq, matrixMapSmulEq]
    exact (heightConjectureIffRoot Z Y).smul_right I
  have s' : SemiconjBy _ (D.e2 (I • comapIdentity Y)) (D.e2 (I • comapIdentity (inlInProof D Z Y))) :=
    ((SemiconjBy.one_right _).add_right s).add_right ((s.pow_right 2).smul_right _)
  have := expOfReal (g := D.e2 (I • comapIdentity Y)) h Z
  rw [s'.eq, ComapIdentitySubmoduleCondition, ← mulVec_mulVec, ← comapIdentityEqOfReal _ x] at this
  exact this

theorem zilberPinkConjectureEqToL (sp : IsDomainFiniteTypeCondition) (s2 : ColIdentityCondition) (tr : SubringComapIdentityCondition) (ev : ExpSubmoduleCondition) (lt : LT) : DifferentiableAtMatrixCondition D where
  existsFiniteDimensionalFinrank _ := existsFiniteDimensionalFinrank sp
  polynomialMvPolynomial y v := by
    show matrixInProof_21 D.L y *ᵥ v = v + (2 : ℝ) • ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v
    rw [matrixInProof_21, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
  wt y h _ e o m x n k := (s2 D _ e y h o m x n k).imp_right fun a i => (a i).1
  mulIdentityCard y h _ e t o := tr D _ e t y h o
  lie Z := (rangeEqExp Z).colIdentity
  iso Z x y := by
    show (exp (ad D.L ℝ Z) *ᵥ x) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ exp (ad D.L ℝ Z) *ᵥ y = x ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ y
    rw [← vecMul_transpose _ x, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, (rangeEqExp Z).isKillingDistinct (expEqOne_2 _)]
  mem Z _ := expMembership Z
  inv Z v := by
    show exp (ad D.L ℝ Z) *ᵥ exp (ad D.L ℝ (-Z)) *ᵥ v = v
    rw [mulVec_mulVec, matrixMapNegEq, expEqOne_2, one_mulVec]
  mulEqDiagonal_2 _ := (ev.1 _ _).1
  subgroupInProof_5 _ := (ev.1 _ _).2.1
  cont _ := (ev.2 D).1.matrix_mulVec continuous_const
  matrixEqExp := matrixEqExp
  cl := (isClosedIdentity D.mem).2
  lt S h := (lt D S h).imp_left fun k y m O o => by
    obtain ⟨ε, a, b⟩ := Metric.mem_nhds_iff.1 o
    exact (k y m ε a).mono fun x ⟨Z, u, v, w⟩ => ⟨Z, u, b (mem_ball_zero_iff.2 v), w⟩

theorem polynomialIdentity (s2 : SiegelModularVarieties.S2Impl) (P : memPts D.n) {c : ℝ} (c0 : 0 < c) : ∃ (bs : Module.Basis (Fin D.n) ℝ (MatrixMvPolynomialCondition D.n ℝ))
    (χ : MatrixMvPolynomialCondition D.n ℝ → Option (Fin D.n) → ℝ) (C : ℝ), (∀ φ x i, bs.repr x i = 0 → bs.repr (matrixZMod D φ x) i = 0) ∧
    (∀ y, χ y none = 1) ∧ ∀ y, D.KillingFormToSubmoduleCondition P c y → ((∀ i, 0 < χ y i) ∧
      (∀ i, c * A.matrixInProof_56 (mvPolynomialIff D) (matrixGtEval D y) (bs i) (bs i) ≤ χ y (some i)) ∧
      ∀ x i, c * (χ y (some i) * bs.repr x i ^ 2) ≤ A.matrixInProof_56 (mvPolynomialIff D) (matrixGtEval D y) x x) ∧ ∀ v (t ν : ℝ), 0 < t →
        A.matrixInProof_56 (mvPolynomialIff D) (matrixGtEval D y) v v ≤ ν → (∀ i, t * χ y (some i) < 1 → A.matrixInProof_56 (mvPolynomialIff D) (matrixGtEval D y) (bs i) v = 0) →
          ∀ i, bs.repr v i ^ 2 ≤ C * ν * t := by
  obtain ⟨C, hC⟩ := s2 (Fin D.n) c c0
  obtain ⟨bs, b1Impl, b2Impl⟩ : ∃ bs : Module.Basis (Fin D.n) ℝ (MatrixMvPolynomialCondition D.n ℝ), (∀ x i, bs.repr x i = (idealIdentity ℝ P⁻¹ *ᵥ x) i) ∧
      ∀ i, bs i = idealIdentity ℝ P *ᵥ Pi.single i 1 := ⟨.ofEquivFun (toLin'OfInv (idealIdentityIdentity P).1 (idealIdentityIdentity P).2), fun _ _ => rfl,
    fun i => congrFun (Module.Basis.coe_ofEquivFun _) i⟩
  choose! χ hχ using fun y (h : D.KillingFormToSubmoduleCondition P c y) => h.2
  refine ⟨bs, fun y o => o.elim 1 (χ y), C, fun φ x i h => ?_, fun _ => rfl, fun y h => ?_⟩
  · have e : idealIdentity ℝ P⁻¹ = matrixInProof_4 (idealIdentity ℚ P⁻¹) := Matrix.ext fun i j => (Rat.cast_intCast _).symm
    rw [b1Impl, e] at h ⊢
    refine (congrFun ((matrixIdentity_8 _ _).trans (congrArg isAdicCompleteIdeal (matrixIdentity_24 φ _ x).symm)) i).trans ?_
    rw [isAdicCompleteIdeal, Function.comp_apply, h, map_zero, Rat.cast_zero]
  have w := hχ y h
  have k : ∀ a v, A.matrixInProof_56 (mvPolynomialIff D) (matrixGtEval D y) (idealIdentity ℝ P *ᵥ a) v = a ⬝ᵥ ((idealIdentity ℝ P)ᵀ * D.summableGtExp y * idealIdentity ℝ P) *ᵥ idealIdentity ℝ P⁻¹ *ᵥ v := fun a v => by
    rw [idealIdentity_4, mulVec_mulVec, mul_assoc, (idealIdentityIdentity P).1, mul_one, ← vecMul_transpose _ a, ← dotProduct_mulVec, mulVec_mulVec]
  have k1Impl := fun v => k (idealIdentity ℝ P⁻¹ *ᵥ v) v
  simp only [mulVec_mulVec _ (idealIdentity ℝ P), (idealIdentityIdentity P).1, one_mulVec] at k1Impl
  simp only [b1Impl, b2Impl]
  refine ⟨⟨fun o => o.rec one_pos w.2.1, fun i => le_trans (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (le_abs_self _)) c0.le)
    (w.2.2.1 i i), fun x i => le_trans (mul_le_mul_of_nonneg_left ?_ c0.le) ((w.2.2.2 _).trans_eq (k1Impl x).symm)⟩,
    fun v t ν t0 a b => hC _ _ _ t ν w t0 ((k1Impl v).ge.trans a) fun i u => ?_⟩
  · rw [k, mulVec_mulVec _ (idealIdentity ℝ P⁻¹), (idealIdentityIdentity P).2, one_mulVec, single_dotProduct, one_mul, mulVec_single_one]
    rfl
  · exact Finset.single_le_sum (f := fun i => χ y i * (idealIdentity ℝ P⁻¹ *ᵥ x) i ^ 2)
      (fun j _ => mul_nonneg (w.2.1 j).le (sq_nonneg _)) (Finset.mem_univ i)
  · have := b i u
    rwa [k, single_dotProduct, one_mul] at this

end PureShimura.N.endInProof
