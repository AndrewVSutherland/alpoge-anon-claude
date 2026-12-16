import P.InvariantKernelsAndNorms.TraceFormEmbeddings.ToLinAlgEquivMulVecInjective
import P.InvariantKernelsAndNorms.FixedLocusForms.NormOfNatSubgroup
import P.InvariantKernelsAndNorms.FixedLocusForms.AddRevCastChooseLeChoose
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.SubringMvPolynomial
import P.PureShimuraVarieties.HermitianSymmetricDomains.CanonicalHeights
import P.PureShimuraVarieties.HermitianSymmetricDomains.HasSubstOfConstantCoeffZeroLeOrderMul
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.ModCastBetaReduceTheory
open Matrix PureShimura.L PureShimura.InvariantKernel PureShimura.AutomorphicForms.P PureShimura.FixedLocusForms.Bc SiegelModularVarieties.IntegralClosureBounds MvPolynomial
open W (TrdegOverCondition_2 matrixInProof_6 aevalIff_2 IsStarProjectionCondition PrimeMatrixCondition DenMatrixCondition matrixInProof_7 SecNilIsNilpotentSecData submoduleAddSubmonoid subgroupRingAut idealEqLog subgroupInProof_4 existsFderivContDiff Int AlgebraicIndependentIntermediate CardCondition PowLePowRightOneLeTwoCondition)
open AutomorphicForms (adjoinEqA cardEqT BasisAevalIdentityCondition)
variable {D : Dt} {Γ : Subgroup (memPts D.n)} {γ : memPts D.n} {l t : FlipCondition D.n ℚ} {y : MatrixMvPolynomialCondition D.n ℝ} {B k Y : ℕ} {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ}

theorem arithmeticActionIff : mvPowerSeries_2 D Γ 1 k f ↔ f ∈ D.castGtDet ∧ ∀ γ ∈ Γ, ∀ y ∈ D.X, f (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ k * f y := by
  simp only [mvPowerSeries_2, InvariantKernel.distLeAdd, matrixIff_7, mul_one, one_mul, forall_const]; rfl
theorem subgroupEquiv_2 (h : γ ∈ D.subMembership 3) : ArithmeticActionCondition_2 D.L D.y₀ γ := (((canonicalHeights D 3).1 γ).1 h).1
theorem existsEqNegOfNatSmul (h : γ ∈ D.subMembership 3) : D.subsemiringDep D (isAlgebraicIff γ) := (canonicalHeights D 3).2 γ (subgroupEquiv_2 h)
theorem aevalIffEqArithmeticAction (γ : memPts D.n) (y : MatrixMvPolynomialCondition D.n ℝ) : aevalIff_2 (isAlgebraicIff γ) y = arithmeticAction γ y := congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem mulIdentity_7 (γ δ : memPts D.n) : isAlgebraicIff (γ * δ) = isAlgebraicIff γ * isAlgebraicIff δ := idealIdentityIdentity_2 γ δ
theorem invEqRightInvSubMembershipEq (γ : memPts D.n) : isAlgebraicIff γ * isAlgebraicIff γ⁻¹ = 1 ∧ isAlgebraicIff γ⁻¹ * isAlgebraicIff γ = 1 := idealIdentityIdentity γ
theorem aevalIffIdentity {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (y : MatrixMvPolynomialCondition c ℝ) : aevalIff_2 (α * β) y = aevalIff_2 α (aevalIff_2 β y) :=
  (congrArg (· *ᵥ y) (mulIdentity_4 α β)).trans (mulVec_mulVec y _ _).symm
theorem arithmeticActionMemMatrix (h : γ ∈ D.subMembership 3) (m : y ∈ subgroupRingAut D (matrixInProof_6 l)) : arithmeticAction γ y ∈ subgroupRingAut D (matrixInProof_6 (isAlgebraicIff γ * l * isAlgebraicIff γ⁻¹)) := ⟨arithmeticActionMembership (subgroupEquiv_2 h) m.1, by
  change aevalIff_2 _ _ = _
  rw [← aevalIffEqArithmeticAction, ← aevalIffIdentity, mul_assoc, (invEqRightInvSubMembershipEq γ).2, mul_one, aevalIffIdentity, show aevalIff_2 l y = y from m.2]⟩
theorem arithmeticActionInProof (h : γ ∈ D.subMembership 3) (m : submoduleAddSubmonoid D B y) : submoduleAddSubmonoid D B (arithmeticAction γ y) := by
  simpa only [one_pow, mul_one, aevalIffEqArithmeticAction] using aevalIff_21 (existsEqNegOfNatSmul h) (mvPolynomialMemCastRingHom _) ((congrArg (DenMatrixCondition 1) (inv_eq_right_inv (invEqRightInvSubMembershipEq γ).1)).mpr (mvPolynomialMemCastRingHom γ⁻¹.1)) m
theorem matrixMulIdentity (gp : IsHomogeneousAevalCondition) (withLpEqStar : SubsemiringDepCoprimeCondition) (s : IsStarProjectionCondition D) (h : γ ∈ D.subMembership 3) (m : KInProof D B t l) : KInProof D B t (isAlgebraicIff γ * l * isAlgebraicIff γ⁻¹) := by
  obtain ⟨α, ⟨a1, a2, a3⟩, e⟩ := m
  choose A hA using (((canonicalHeights D 3).1 γ).1 h).2
  have := withLpEqStar D _ 1 s (existsEqNegOfNatSmul h) (Nat.coprime_one_left 3) (by
    convert (IsIntegral.of_finite ℤ (of A)).map (Int.castRingHom ℚ).mapMatrix.toIntAlgHom using 1
    ext i j
    have := congrArg (Int.cast : ℤ → ℚ) (hA i j)
    simp only [Matrix.sub_apply, Matrix.one_apply] at this
    push_cast at this
    simp [isAlgebraicIff, Matrix.one_apply, this])
  exact ⟨isAlgebraicIff γ * α, ⟨subsemiringDep_2 (existsEqNegOfNatSmul h) a1, (congrArg (· ∈ subgroupInProof_4 D) (mulIdentity_4 (isAlgebraicIff γ) α)).mpr (((gp D).2.2.1 _ this).2.2 _ a2),
     one_mul B ▸ denIdentity (mvPolynomialMemCastRingHom _) a3⟩, by
    rw [mul_assoc, ← mul_assoc (isAlgebraicIff γ⁻¹), (invEqRightInvSubMembershipEq γ).2, one_mul, mul_assoc, e, mul_assoc]⟩
theorem infLeInfFilterIdentityLe {B' : ℕ} (m : KInProof D B t l) (h : B ≤ B') : KInProof D B' t l := m.imp fun _ a => ⟨⟨a.1.1, a.1.2.1, impDenIdentity a.1.2.2 h⟩, a.2⟩
def NumberFieldSubmoduleCondition : Prop := FinrankConditionDimCondition fun c D X _ t => ∀ Γ Y B, MatrixZModCondition D Γ Y → ∃ s : Finset (FlipCondition D.n ℚ), s.card ≤ (X + Y + B + 2) ^ c ∧
  ∀ i l, KInProof D B (t i) l → (subgroupRingAut D (matrixInProof_6 l)).Nonempty ∧ (∃ γ ∈ Γ, isAlgebraicIff γ * l * isAlgebraicIff γ⁻¹ ∈ s) ∧ ∀ γ ∈ Γ, KInProof D B (t i) (isAlgebraicIff γ * l * isAlgebraicIff γ⁻¹)
theorem fixedFieldMemIcc (gp : IsHomogeneousAevalCondition) (withLpEqStar : SubsemiringDepCoprimeCondition) (logLeFinrank : BinaryPolynomialTopCondition) (addBoundMinpolyIdentity_2 : SubsemiringDepMatrixCondition) (mapMapEvalEq : ContainsSpecialLinearAevalIff) : NumberFieldSubmoduleCondition := fun D₀ y₀ t₀ C n => by
  classical
  obtain ⟨c₁, _, -, h1⟩ := mapMapEvalEq D₀ y₀ t₀ C n
  obtain ⟨⟨c₂, h2⟩, c₃, h3⟩ := addBoundMinpolyIdentity_2 n, logLeFinrank n
  obtain ⟨c, hc⟩ : PbImpl fun W => (W + (W ^ c₁ + (W + W ^ c₁) ^ c₂)) ^ c₃ := by pb
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y B L => ?_⟩
  obtain ⟨S, s1, s2⟩ := h3 D X hn s b.2.2.2.2.1 Γ Y ((X + B + 2) ^ c₁ + (X + (X + B + 2) ^ c₁ + 2) ^ c₂) L
  have p : (X + B + 2) ^ c₁ ≤ (X + Y + B + 2) ^ c₁ := Nat.pow_le_pow_left (by omega) _
  have p' := Nat.pow_le_pow_left (show X + (X + B + 2) ^ c₁ + 2 ≤ X + Y + B + 2 + (X + Y + B + 2) ^ c₁ by omega) c₂
  refine ⟨S.image (·.1), Finset.card_image_le.trans (s1.trans ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))),
    fun i l m => ?_⟩
  obtain ⟨-, polynomialMvPolynomial, -, k⟩ := h1 D ι X t s hn b E
  obtain ⟨-, -, k1Impl, -, k⟩ := k i
  obtain ⟨i1Impl, -, i2Impl⟩ := k B l m
  have x : ∃ x, x ∈ subgroupRingAut D (matrixInProof_6 l) := m.elim fun α a => ⟨aevalIff_2 α (aevalIff_2 ι y₀), a.1.1.2.2.2 _ polynomialMvPolynomial.1, by
    change aevalIff_2 _ _ = _
    rw [← aevalIffIdentity l, a.2, aevalIffIdentity, k1Impl]⟩
  obtain ⟨y₁, y1Impl, y2, -⟩ := h2 D X hn s b.2.2.2.2.1 _ l _ i1Impl i2Impl x.choose_spec
  obtain ⟨γ, g, q, q1Impl, q2Impl, -⟩ := s2 l y₁ i1Impl (impDenIdentity i2Impl (by omega)) y1Impl.2 (mulLeMulOfNonnegRightCastLe y2 (by omega))
  exact ⟨x, ⟨γ, g, Finset.mem_image.2 ⟨q, q1Impl, by rw [← q2Impl, mul_assoc, (invEqRightInvSubMembershipEq γ).1, mul_one]⟩⟩,
    fun γ g => matrixMulIdentity gp withLpEqStar s (L.1 g) m⟩
theorem arithmeticActionIdentity_17 (cn : BasisAevalIdentityCondition) (h : γ ∈ D.subMembership 3) (m : y ∈ D.X) (e : g (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ k * f y) :
    idealEqLog D k g (arithmeticAction γ y) = idealEqLog D k f y := by
  rw [idealEqLog, idealEqLog, e, ← (valuationSubringValuation cn (subgroupEquiv_2 h) m).2.2, mul_pow, pow_right_comm, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity),
    norm_mul, norm_pow]
  ring
theorem vanishingIdealEqIdeal (addBound_3 : F.LieSubmoduleCondition) (D : Dt) : D.MvPolynomialEvalCondition_6 D.X := (Set.sep_eq_self_iff_mem_true.2 fun _ _ => yMemSubmodule : D.submoduleSubmodule ⊤ D.y₀ = D.X) ▸
  (addBound_3 D ⊤ _ ⟨mvPolynomialEqSum, fun _ _ _ _ => trivial, fun _ _ => yMemSubmodule⟩).2.2.2.2.2.2.2.1
theorem addIdentity_236 (s : IsStarProjectionCondition D) : ∃ e, existsFderivContDiff D = e + 1 := Nat.exists_eq_succ_of_ne_zero fun z => s.1 (xEqZero_2 D.mem (by
  have := finrankEqMinpolyIdentity (D := D) (U := ⊤) ⟨mvPolynomialEqSum, fun _ _ _ _ => trivial, fun _ _ => yMemSubmodule⟩
  rw [Dt.minpolyIdentity, (eq_top_iff.2 fun _ _ => yMemSubmodule : submoduleInProof_2 ⊤ = ⊤), top_inf_eq, show Module.finrank ℝ (D.pp D.y₀) / 2 = 0 from z] at this
  exact toLin'.map_eq_zero_iff.1 (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 this))))
theorem finrankDivLeSelfLe : existsFderivContDiff D ≤ D.n := (Nat.div_le_self _ _).trans (rank_le_width _)
theorem aevalIdentity_116 {κ A : Type} (s : A → κ → ℂ) (P : MvPolynomial κ ℂ) (y : A) : aeval (fun i y => s y i) P y = eval (s y) P :=
  comp_aeval_apply _ (Pi.evalAlgHom ℂ (fun _ => ℂ) y) P
theorem evalMemCard {κ A : Type} (S : Subalgebra ℂ (A → ℂ)) {s : A → κ → ℂ} (h : ∀ i, (s · i) ∈ S) (P : MvPolynomial κ ℂ) :
    (fun y => eval (s y) P) ∈ S := funext (aevalIdentity_116 s P) ▸ eval₂_mem (fun _ _ => S.algebraMap_mem _) h

variable (D Γ)
def finrankBound : (MatrixMvPolynomialCondition D.n ℝ → ℂ) →ₐ[ℂ] (D.X → ℂ) := Pi.algHom ℂ _ fun y => Pi.evalAlgHom ℂ (fun _ => ℂ) y.1
def subringInProof_32 : Subalgebra ℂ (D.X → ℂ) := (subalgebraInProof_6 D).map (finrankBound D)
def EEImpl (k : ℕ) : Submodule ℂ (subringInProof_32 D) where
  carrier := {g | ∀ γ ∈ Γ, ∀ y y' : D.X, y'.1 = arithmeticAction γ y → g.1 y' = D.castGt (adjoinEqA D γ) y ^ k * g.1 y}
  add_mem' a b γ m y y' e := (congrArg₂ (· + ·) (a γ m y y' e) (b γ m y y' e)).trans (mul_add _ _ _).symm
  zero_mem' _ _ _ _ _ := (mul_zero _).symm
  smul_mem' c _ a γ m y y' e := (congrArg (c * ·) (a γ m y y' e)).trans (mul_left_comm _ _ _)
instance : AddCommGroup (EEImpl D Γ k) := (EEImpl D Γ k).addCommGroup
instance : Module.Free ℂ (EEImpl D Γ k) := Module.Free.of_divisionRing ℂ _
variable {D Γ}
def mk (h : mvPowerSeries_2 D Γ 1 k f) : subringInProof_32 D := ⟨finrankBound D f, f, (arithmeticActionIff.1 h).1, rfl⟩
theorem adjoinRootMembership (h : mvPowerSeries_2 D Γ 1 k f) : mk h ∈ EEImpl D Γ k := fun γ m y y' e => (congrArg f e).trans ((arithmeticActionIff.1 h).2 γ m y y.2)
theorem gIdentity_5 (L : Γ ≤ D.subMembership 3) {g : subringInProof_32 D} (h : g ∈ EEImpl D Γ k) : ∃ (f : _) (s : mvPowerSeries_2 D Γ 1 k f), g = mk s := by
  obtain ⟨_, f, m, rfl⟩ := g
  exact ⟨f, arithmeticActionIff.2 ⟨m, fun γ a y b => h γ a ⟨y, b⟩ ⟨_, arithmeticActionMembership (subgroupEquiv_2 (L a)) b⟩ rfl⟩, rfl⟩
theorem mulMemAdd_6 {a b : ℕ} {x z : subringInProof_32 D} (p : x ∈ EEImpl D Γ a) (q : z ∈ EEImpl D Γ b) : x * z ∈ EEImpl D Γ (a + b) := fun γ m y y' e =>
  (congrArg₂ (· * ·) (p γ m y y' e) (q γ m y y' e)).trans (by rw [pow_add]; exact mul_mul_mul_comm _ _ _ _)
theorem mvPolynomialEqAdjoin (i : D.MvPolynomialEvalCondition_6 D.X) : IsDomain (subringInProof_32 D) := by
  haveI : Nonempty D.X := ⟨⟨_, mvPolynomialEqSum⟩⟩
  haveI : NoZeroDivisors (subringInProof_32 D) := ⟨by
    rintro ⟨_, f, a, rfl⟩ ⟨_, g, b, rfl⟩ h
    exact (i f g a.1 b.1 fun y m => congrFun (congrArg Subtype.val h) ⟨y, m⟩).imp
      (fun z => Subtype.ext (funext fun y => z y y.2)) fun z => Subtype.ext (funext fun y => z y y.2)⟩
  exact NoZeroDivisors.to_isDomain _
theorem finrankLeN (L : Γ ≤ D.subMembership 3) {N : ℕ} (h : ∀ j (f : Fin j → MatrixMvPolynomialCondition D.n ℝ → ℂ), (∀ i, mvPowerSeries_2 D Γ 1 k (f i)) →
    LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ≤ N) : Module.Finite ℂ (EEImpl D Γ k) ∧ Module.finrank ℂ (EEImpl D Γ k) ≤ N := by
  have : Module.rank ℂ (EEImpl D Γ k) ≤ N := rank_le fun s i => by
    choose f p q using fun j => gIdentity_5 L (s.equivFin.symm j).1.2
    refine h _ f p ?_
    convert (i.comp _ s.equivFin.symm.injective).map' ((subringInProof_32 D).val.toLinearMap ∘ₗ (EEImpl D Γ k).subtype)
      (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp Subtype.val_injective)) using 1
    exact funext fun j => (congrArg Subtype.val (q j)).symm
  exact ⟨Module.rank_lt_aleph0_iff.1 (this.trans_lt (Cardinal.natCast_lt_aleph0)), Module.finrank_le_of_rank_le this⟩
theorem spanIdentity_55 (L : Γ ≤ D.subMembership 3) {r : ℕ} (b : Module.Basis (Fin r) ℂ (EEImpl D Γ k)) : ∃ z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ,
    Span D D.X (mvPowerSeries_2 D Γ 1 k) z ∧ LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ ∀ i (y : D.X), z y i = (b i).1.1 y := by
  choose f p q using fun j => gIdentity_5 L (b j).2
  have e : ∀ i (y : D.X), f i y = (b i).1.1 y := fun i y => (congrFun (congrArg Subtype.val (q i)) y).symm
  refine ⟨fun y i => f i y, ⟨p, fun g m => ⟨b.repr ⟨_, adjoinRootMembership m⟩, fun y a => ?_⟩⟩, ?_, e⟩
  · have := congrArg (fun x : EEImpl D Γ k => x.1.1 ⟨y, a⟩) (b.sum_repr ⟨_, adjoinRootMembership m⟩)
    simp only [AddSubmonoidClass.coe_finset_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, ← e] at this
    exact this.symm
  · convert b.linearIndependent.map' ((subringInProof_32 D).val.toLinearMap ∘ₗ (EEImpl D Γ k).subtype)
      (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp Subtype.val_injective)) using 1
    exact funext fun j => funext (e j)
def evalIdentity_24 (y : D.X) : subringInProof_32 D →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ => ℂ) y).comp (subringInProof_32 D).val
theorem evalIdentityEqEval {κ : Type} {s : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} (h : ∀ i, mvPowerSeries_2 D Γ 1 k (s · i)) (y : D.X) :
    (evalIdentity_24 y).toRingHom.comp (aeval fun i => mk (h i)).toRingHom = eval (s y) :=
  RingHom.ext fun P => comp_aeval_apply _ (evalIdentity_24 y) P
theorem valuationLtOne {e w Δ : ℕ} {s : MatrixMvPolynomialCondition D.n ℝ → Fin (e + 1) → ℂ} (L : Γ ≤ D.subMembership 3) (finsuppStrictBound : 0 < w) (h : ∀ i, mvPowerSeries_2 D Γ 1 w (s · i)) (i1Impl : AlgebraicIndependentIntermediate D.X s)
    (i2Impl : ∀ k f, mvPowerSeries_2 D Γ 1 (w * k) f → Int D.X Set.univ k f s) (d : ∀ k j (f : Fin j → MatrixMvPolynomialCondition D.n ℝ → ℂ), (∀ i, mvPowerSeries_2 D Γ 1 k (f i)) →
      LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ≤ Δ * (k + 1) ^ e) : TwoFamGenSymData (EEImpl D Γ) (fun i => mk (h i)) w Δ where
  one _ _ _ _ _ := by simp
  mul := mulMemAdd_6
  mem := ⟨finsuppStrictBound, fun i => adjoinRootMembership (h i)⟩
  ind j P p z := i1Impl j P p fun y m => (RingHom.congr_fun (evalIdentityEqEval h ⟨y, m⟩) P).symm.trans ((congrArg (evalIdentity_24 _) z).trans (map_zero _))
  dim k := finrankLeN L (d k)
  int k g m := by
    obtain ⟨f, q, rfl⟩ := gIdentity_5 L m
    obtain ⟨P, p1, p2, p3Impl⟩ := i2Impl k f q
    exact ⟨P, p1, fun m => (p2 m).1, Subtype.ext (funext fun y => (Polynomial.hom_eval₂ P _ (evalIdentity_24 y).toRingHom _).trans
      (by rw [evalIdentityEqEval]; exact p3Impl y y.2))⟩
end PureShimura.FixedLocusForms.ModCastBetaReduceTheory
