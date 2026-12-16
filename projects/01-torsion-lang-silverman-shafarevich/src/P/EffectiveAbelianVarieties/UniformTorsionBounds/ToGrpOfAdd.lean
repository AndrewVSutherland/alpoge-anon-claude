import P.EffectiveAbelianVarieties.UniformTorsionBounds.ComplexToGrp
import P.EffectiveAbelianVarieties.UniformTorsionBounds.MvPolynomialEqAeval

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.MonObjPullbackTheory
open AbelianSetting CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative
open ExplicitAbelianVarieties (AlgebraicNumbersChartOpensComplex ComplexCarrier AllDataCondition)

section
variable {α β κ : Type}

theorem mulIdentity_25 [Fintype β] (n : ℕ+) (x : Matrix α β subringZMod) (y : Matrix β κ subringZMod) : fractionRingAlgebraMap n (x * y) = fractionRingAlgebraMap n x * fractionRingAlgebraMap n y :=
  Matrix.map_mul (f := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp subringZMod.subtype)

theorem zModIdentity_71 (n : ℕ+) (a : Matrix α β ℤ) : fractionRingAlgebraMap n (adjoinEqA subringZMod a) = adjoinEqA (ZMod n) a := by
  ext i j
  exact map_intCast ((Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp subringZMod.subtype) _

theorem xEqY_32 [Fintype β] [DecidableEq β] {x y : Matrix α β subringZMod} (h : ∀ n p, fractionRingAlgebraMap n x *ᵥ p = fractionRingAlgebraMap n y *ᵥ p) : x = y := by
  ext i j n
  exact congrFun (congrFun (Matrix.ext_iff_mulVec.2 (h n)) i) j

theorem zModGt_8 (R : Type) [Ring R] [Fintype β] (a : Matrix α β ℤ) (m : β → ℤ) :
    (adjoinEqA R a *ᵥ fun i => (m i : R)) = fun i => ((a *ᵥ m) i : R) := by
  funext i
  simp [mulVec, dotProduct]

theorem smulEqMatrix [Fintype α] [Fintype β] [DecidableEq β] {a : Matrix α β ℤ} {a' : Matrix β α ℤ} {δ : ℕ} (h : a' * a = δ • 1)
    {x : β → ℝ} {m : α → ℤ} (k : adjoinEqA ℝ a *ᵥ x = fun i => (m i : ℝ)) : δ • x = fun i => ((a' *ᵥ m) i : ℝ) := by
  have o : adjoinEqA ℝ (δ • (1 : Matrix β β ℤ)) = δ • (1 : Matrix β β ℝ) :=
    (map_nsmul (Int.castRingHom ℝ).mapMatrix δ 1).trans (congrArg (δ • ·) (map_one (Int.castRingHom ℝ).mapMatrix))
  rw [← zModGt_8, ← k, mulVec_mulVec, ← mulIdentity_14, h, o, smul_mulVec, one_mulVec]

theorem mulVecDotProductGt_5 [Fintype β] (a : Matrix α β ℤ) (m : β → ℤ) (n : ℕ+) :
    (fun i => (((adjoinEqA ℝ a *ᵥ fun i => (((m i / n : ℚ)) : ℝ)) i : ℝ) : ℂ)) = fun i => ((((a *ᵥ m) i / n : ℚ)) : ℂ) := by
  funext i
  simp [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

end

variable {K : Ground} {A B : AbelianVariety K} {g g' : ℕ} {e : Algebraic →+* ℂ}

def ad (P : GeometricPoint A) : GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus (avImpl A) := Additive.ofMul P

def addMonoidHomMk_12 (f : A.toGrp ⟶ B.toGrp) : GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus (avImpl A) →+ GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus (avImpl B) :=
  AddMonoidHom.mk' (fun P => ad (A := B) (P.hom ≫ f.hom.hom)) fun P Q => mulIdentity_513 f P.hom Q.hom

theorem limitsPullback_2 (f : A.toGrp ⟶ B.toGrp) : AllDataCondition (addMonoidHomMk_12 f) :=
  ⟨Limits.pullback.fst _ _ ≫ f.hom.hom.left, ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (CategoryTheory.Over.w f.hom.hom))).trans Limits.pullback.condition, fun P s h _ => by
      rw [← Category.assoc, h]
      rfl⟩

theorem categoryAssocEq (f : A.toGrp ⟶ B.toGrp) (s : GaloisIsCommMonObjOfIsProperOfTheory.DualCondition K) (P : GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus (avImpl A)) :
    addMonoidHomMk_12 f (s • P) = s • addMonoidHomMk_12 f P :=
  Category.assoc (GaloisIsCommMonObjOfIsProperOfTheory.specInProof_8 _ (GaloisIsCommMonObjOfIsProperOfTheory.algebraicNumbersEqAlgebraMap s)) P.hom f.hom.hom

theorem inj : Function.Injective (GaloisIsCommMonObjOfIsProperOfTheory.Pt.map (avImpl A) e rfl : GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus (avImpl A) →+ _) :=
  AllData.injectiveInProof_3 (ThetaConstants.repEqZero.comapIffValuation (avImpl A)) e rfl

variable {Φ : frameInProof A g} {Φ' : frameInProof B g'} {F : AlgebraicNumbersChartOpensComplex (avImpl A) e g} {F' : AlgebraicNumbersChartOpensComplex (avImpl B) e g'}
  {φ ψ : GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus (avImpl A) →+ GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus (avImpl B)} {a : Matrix (ComplexCarrier g') (ComplexCarrier g) ℤ}

variable (Φ Φ' φ a) in
def OfAddZModCondition : Prop := ∀ n p, φ (ad (Φ.t n (ofAdd p))) = ad (Φ'.t n (ofAdd (adjoinEqA (ZMod n) a *ᵥ p)))

theorem ofAddIdentity (h : subringInProof_28 F F' φ a)
    (t : ∀ (n : ℕ+) (m : ComplexCarrier g → ℤ), Φ.t n (ofAdd fun i => (m i : ZMod n)) = (F.torsion fun i => m i / n).hom)
    (t' : ∀ (n : ℕ+) (m : ComplexCarrier g' → ℤ), Φ'.t n (ofAdd fun i => (m i : ZMod n)) = (F'.torsion fun i => m i / n).hom) :
    OfAddZModCondition Φ Φ' φ a := fun n p => by
  choose m hm using fun i => ZMod.intCast_surjective (p i)
  obtain rfl : (fun i => (m i : ZMod n)) = p := funext hm
  have k : φ (F.torsion fun i => m i / n) = F'.torsion fun i => (a *ᵥ m) i / n := inj (e := e) (by
    rw [h _ (fun i => ((m i / n : ℚ) : ℝ)) ((F.map_torsion _).trans (by simp only [Complex.ofReal_ratCast])),
      F'.map_torsion, mulVecDotProductGt_5])
  exact (congrArg (fun P => φ (ad P)) (t n m)).trans (k.trans (congrArg ad ((congrArg (fun q => Φ'.t n (ofAdd q))
    (zModGt_8 (ZMod n) a m)).trans (t' n _))).symm)

theorem castGtNeSec (Φ : frameInProof A g) (s : DualCondition K) (n : ℕ+) (p) :
    overSpec s • ad (Φ.t n (ofAdd p)) = ad (Φ.t n (ofAdd (fractionRingAlgebraMap n (Φ.L.ρ s) *ᵥ p))) := Φ.law s n p

theorem natAddIdentity_4 (h : OfAddZModCondition Φ Φ' φ a) (s : DualCondition K) (k : ∀ P, φ (overSpec s • P) = overSpec s • φ P) :
    adjoinEqA subringZMod a * Φ.L.ρ s = Φ'.L.ρ s * adjoinEqA subringZMod a := xEqY_32 fun n p => by
  have := k (ad (Φ.t n (ofAdd p)))
  rw [castGtNeSec, h, h, castGtNeSec] at this
  have : adjoinEqA (ZMod n) a *ᵥ fractionRingAlgebraMap n (Φ.L.ρ s) *ᵥ p = fractionRingAlgebraMap n (Φ'.L.ρ s) *ᵥ adjoinEqA (ZMod n) a *ᵥ p := (Φ'.mulEqIsOfFinOrder n).1 this
  rw [mulIdentity_25, mulIdentity_25, zModIdentity_71, ← mulVec_mulVec, ← mulVec_mulVec, this]

theorem existsNsmulEqZeroToAddEq (Φ : frameInProof A g) (h : AllDataCondition φ) (k : AllDataCondition ψ)
    (z : ∀ n p, φ (ad (Φ.t n (ofAdd p))) = ψ (ad (Φ.t n (ofAdd p)))) : φ = ψ :=
  ExplicitAbelianVarieties.addNegEqZeroIsAlgebraicEq h k fun P t => by
    obtain ⟨n, n₀, hn⟩ := t.exists_nsmul_eq_zero
    obtain ⟨p, hp⟩ := ((Φ.mulEqIsOfFinOrder ⟨n, n₀⟩).2 P).2 hn
    have := z ⟨n, n₀⟩ p.toAdd
    rw [ofAdd_toAdd, hp] at this
    exact this

theorem overSpecCommutesEq (p : AllDataCondition φ) (h : OfAddZModCondition Φ Φ' φ a) (c : ∀ s, adjoinEqA subringZMod a * Φ.L.ρ s = Φ'.L.ρ s * adjoinEqA subringZMod a)
    (s : GaloisIsCommMonObjOfIsProperOfTheory.DualCondition K) (P : GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus (avImpl A)) : φ (s • P) = s • φ P := by
  obtain ⟨s, rfl⟩ : ∃ s', overSpec s' = s := ⟨{ s.1 with commutes' := fun z => s.2 z z.2 }, rfl⟩
  have := existsNsmulEqZeroToAddEq Φ (AllData.MvPolynomialCondition_2.distribSMulToAddMonoidHom p (overSpec s)⁻¹) p fun n q => by
    change (overSpec s)⁻¹ • φ ((overSpec s)⁻¹⁻¹ • _) = φ _
    rw [inv_inv, inv_smul_eq_iff, castGtNeSec, h, h, castGtNeSec, mulVec_mulVec, mulVec_mulVec, ← zModIdentity_71, ← mulIdentity_25, ← mulIdentity_25, c]
  have : (overSpec s)⁻¹ • φ ((overSpec s)⁻¹⁻¹ • P) = φ P := DFunLike.congr_fun this P
  rw [← this, inv_inv, smul_inv_smul]

theorem gEqAlgebraMap (h : subringInProof_28 F F' φ a) {δ : ℕ} (i : IsHomogeneousEvalCondition_4 a δ) {P : GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus (avImpl A)} (z : φ P = 0) : δ • P = 0 := by
  obtain ⟨-, a', ha⟩ := i
  obtain ⟨w, hw⟩ := F.parameterExp.surj (GaloisIsCommMonObjOfIsProperOfTheory.Pt.map (avImpl A) e rfl P)
  obtain ⟨x, rfl⟩ := F.periodComplex.2.2 w
  have k := h P x hw.symm
  rw [z, map_zero] at k
  obtain ⟨m, hm⟩ := (F'.kernel _).1 k.symm
  have hx : adjoinEqA ℝ a *ᵥ x = fun i => (m i : ℝ) := F'.periodComplex.2.1 (hm.trans (by simp only [Complex.ofReal_intCast]))
  refine inj (e := e) ?_
  rw [map_nsmul, ← hw, ← map_nsmul, map_zero]
  refine (F.kernel _).2 ⟨a' *ᵥ m, ?_⟩
  beta_reduce
  rw [← mulVec_smul]
  congr 1
  funext l
  have := congrArg Complex.ofReal (congrFun (smulEqMatrix ha hx) l)
  simpa only [Pi.smul_apply, nsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_intCast] using this

end TorsionPoints.P.MonObjPullbackTheory

open TorsionPoints.P.MonObjPullbackTheory CategoryTheory in
theorem TorsionPoints.P.torsionPoints_18 (_ : TorsionPoints.EvalDetLogCondition) (lin : TorsionPoints.CardCondition_2) : TorsionPoints.ElimInrFrameCondition_6 := by
  intro K _ A B e g g' Φ Φ' ⟨F, j, _, t⟩ ⟨F', j', _, t'⟩
  have := A.proper
  have := A.integral
  have := B.proper
  have := B.integral
  obtain ⟨l₁, l₂⟩ := lin K A B e g g' F F'
  refine ⟨fun f => ?_, fun a ha => ?_, fun f f' a h h' => ?_, addIdentity_34 AbelianSetting.Algebraic⟩
  · obtain ⟨a, c, r⟩ := l₂ _ (limitsPullback_2 f)
    have m := ofAddIdentity r t t'
    refine ⟨a, ⟨by rw [j, j']; exact c, fun s _ => natAddIdentity_4 m s (categoryAssocEq f _)⟩, m, fun δ i P hP => ?_⟩
    exact gEqAlgebraMap r i (P := ad P) hP
  · obtain ⟨φ, p, r⟩ := l₁ a (by rw [← j, ← j']; exact ha.1)
    have m := ofAddIdentity r t t'
    obtain ⟨f, hf⟩ := AllData.ZXCondition.existsPullbackSpecMap (A := ThetaConstants.repEqZero.comapIffValuation (avImpl A)) (B := ThetaConstants.repEqZero.comapIffValuation (avImpl B)) (φ := φ)
      ⟨p, overSpecCommutesEq p m fun s => ha.2 s trivial⟩
    obtain ⟨u, hu⟩ := toRingHomEqAlgebraMap AbelianSetting.Algebraic (G := A.toGrp) (H := B.toGrp) f fun P Q =>
      (hf (ad P + ad Q : GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus (avImpl A))).symm.trans ((congrArg GaloisIsCommMonObjOfIsProperOfTheory.Pt.hom (φ.map_add (ad P) (ad Q))).trans
        (congrArg₂ (fun x y : GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus (avImpl B) => (x + y).hom) (hf (ad P)) (hf (ad Q))))
    refine ⟨u, fun n q => ?_⟩
    rw [hu]
    exact (hf (ad _)).symm.trans (m n q)
  · have := existsNsmulEqZeroToAddEq Φ (limitsPullback_2 f) (limitsPullback_2 f') fun n q => (h n q).trans (h' n q).symm
    exact uEqV_7 (AllData.ZXCondition.hom_ext_of_comp_eq (A := ThetaConstants.repEqZero.comapIffValuation (avImpl A)) (B := ThetaConstants.repEqZero.comapIffValuation (avImpl B)) fun P => DFunLike.congr_fun this P)
