import P.PadicFrobeniusMethod.WeightSupportedMatrices.PDiagonal
import P.PadicFrobeniusMethod.FrobeniusDeformations.ToLocIsPrincipalOfFG
import P.PadicFrobeniusMethod.LocalFrobeniusData.SubmoduleSystem
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.SubgroupZModModelCondition
import P.PadicFrobeniusMethod.WeightSupportedMatrices.LeJacobsonBotPad

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.CommuteDiagonalDiagonalMapTheory
open Matrix PadicFrobenius PadicFrobenius.FrobeniusMatrices PadicFrobenius.K PadicFrobenius.X GMemOfEqOfMemTheory IsLocalRing
open Lie (IsUnitCondition)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank Over)
open ChevalleyGroups (G T)
open ChevalleyGroups.TwoValMulTheory (supLeMaxBoundMem)

variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {A : Type} [CommRing A] {L L' L'' M : ℕ} {a : MvPolynomialTotalDegreeCondition e L} {b : MvPolynomialTotalDegreeCondition e L'}
  {c : MvPolynomialTotalDegreeCondition e L''} {α β θ : FlipCondition D.n ℚ} {y : MatrixMvPolynomialCondition D.n ℝ} {E E' : subringInProof_4 e} {ξ : a.R →+* e.w.V}
variable (e) in
structure MatrixLogIsOfFinAddOrderCondition : Prop extends submoduleSubmonoidEnd e where
  mulIdentity_5 : ∃ c, IsUnit (c.factorial : e.W) ∧ polynomialInProof_3 e.H c
theorem mulLeCast (k : subringInProof_10 submoduleSubmonoidEnd) (aut : ChevalleyGroups.SubfieldCountableCondition) : subringInProof_10 MatrixLogIsOfFinAddOrderCondition := (k.depGt (subringGtTop (Q := fun H c _ => polynomialInProof_3 H c) fun _ _ _ σ =>
  (mulIdentity_5 aut σ).imp fun _ h => ⟨h.1, fun _ => h.2⟩)).mono fun _ ⟨κ, c, l, u⟩ => ⟨κ, c, isUnitFactorial_2 mvPolynomialIsHomogeneous l (GMemOfEqOfMemTheory.arithmeticEqMvPolynomial κ.pW), u⟩
variable (e) in
abbrev evalInProof : e.W →+* ℂ := e.w.V.subtype.comp e.ι
theorem injectiveEval : Function.Injective (evalInProof e) := e.w.V.subtype_injective.comp (injectiveInProof_4 e.toLoc)
theorem mulIdentity_33 {r s t : Type} [Fintype s] (g : Matrix r s e.W) (h : Matrix s t e.W) : padicIntDistinct e (g * h) = padicIntDistinct e g * padicIntDistinct e h :=
  Matrix.map_mul (f := evalInProof e)
theorem oneIdentity_28 : padicIntDistinct e (1 : submoduleSystemCoprime e) = 1 := oneIdentity_15 (evalInProof e)
theorem xIdentity_39 {R : Type} [CommRing R] {x x' : R →+* e.W} (h : e.ι.comp x = e.ι.comp x') : x = x' :=
  RingHom.ext fun r => injectiveInProof_4 e.toLoc (DFunLike.congr_fun h r)
theorem expLeNorm : 3 ∣ 3 * M := dvd_mul_right 3 M
namespace MatrixLogIsOfFinAddOrderCondition
variable (κ : MatrixLogIsOfFinAddOrderCondition e)
include κ
theorem mvPolynomialInProof_10 (j : e.W →+* A) : ChevalleyGroups.StdIsUnitSepData e.H A ∧ ChevalleyGroups.Decompositions.StdIsUnitSepKaData e.H A := let ⟨_, u, k⟩ := κ.mulIdentity_5; k.existsIsUnitFactorial A (isUnitFactorial_3 u j)
theorem subInProof_6 : ChevalleyGroups.TwoFamGenSymData e.H e.W := (κ.mvPolynomialInProof_10 (.id _)).1.toTwoFamGenSymData
theorem submoduleCompletionEval : ChevalleyGroups.TwoFamGenSymData e.H ℂ := (κ.mvPolynomialInProof_10 (evalInProof e)).1.toTwoFamGenSymData
theorem matrixFull {g : submoduleSystemCoprime e} (h : g ∈ G e.H ⊤ ⊤) : SubalgebraSubringCondition e.H g := ⟨κ.subInProof_6.lieInProof_4 h, fun _ _ f => supLeMaxBoundMem f κ.subInProof_6.two (fun _ _ => trivial) h⟩
theorem detLog {g : submoduleSystemCoprime e} (a : IsUnitCondition e.H.L g) (h : padicIntDistinct e g ∈ G e.H ⊤ ⊤) : g ∈ G e.H ⊤ ⊤ := let ⟨_, u, k⟩ := κ.mulIdentity_5; k.loc _ u g a ℂ (evalInProof e) h
theorem valuationBound : (idealValuationSubring p e.W).IsMaximal := show (Ideal.span _).IsMaximal from κ.maximalIdealEqIdeal ▸ maximalIdeal.isMaximal e.W
theorem matrixZMod : ∃ ρ : e.w.V →+* e.W ⧸ idealValuationSubring p e.W, ρ.comp e.ι = Ideal.Quotient.mk _ := by
  let ε := RingEquiv.ofBijective (Ideal.quotientMap (maximalIdeal e.w.V) e.ι κ.aevalIdentity_5.ge) ⟨Ideal.quotientMap_injective' κ.aevalIdentity_5.le, fun v => by
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
    obtain ⟨w, t⟩ := (κ.elimBound.2 p e.toLoc).2.2.2.2.2.2.1 v
    exact ⟨Ideal.Quotient.mk _ w, (Ideal.Quotient.eq.2 ((X.valuationBound _ _).2 t)).symm⟩⟩
  exact ⟨ε.symm.toRingHom.comp (Ideal.Quotient.mk _), RingHom.ext fun w => ε.symm_apply_apply (Ideal.Quotient.mk _ w)⟩
theorem comp (l : 3 ∣ L) (l' : 3 ∣ L') (hb : b ∈ e.𝒜 L') {η g η' g'} (o : Over a b η g α) (o' : Over b c η' g' β) :
    Over a c (η.comp η') (Units.map η.mapMatrix.toMonoidHom g' * g) (β * α) := by
  obtain ⟨φ, f⟩ := submoduleInProof_18.existsMatrixLift e hb
  have := a.tendstoGtCompletion
  refine ⟨fun i => ?_, (matrixIff_15 e.tosubmoduleInProof_7).2 (mulEqSubmodule (kerRange (matrixIffOver o') η) (matrixIffOver o)), fun v => (one_smul _ _).trans
    (e.hH.2.1 ▸ (addMemIsUnitNonsingInvIff (aevalIdentity_7 (isUnitOneSmul o') η) (isUnitOneSmul o)).1.2 v), fun x y E h => ?_⟩
  · have h := PureShimura.FrobeniusLifts.flatInProof_2 (prodIdentityMatrix o (.id _) φ i) ((PureShimura.FrobeniusLifts.valuationBound_17 (submoduleInProof_18.phiReplace e hb f)).flat_map (x := η)
      (Ideal.mem_span_singleton_self (p : a.R)) (prodIdentityMatrix o' φ (.id _)) (a.d i))
    rw [MvPowerSeriesLiftCondition, e.hH.2.1] at h
    simp only [padicAlgCl.subMemSubmodule, RingHom.id_apply, prodIdentity_3] at h
    exact h
  obtain ⟨E₁, u, v⟩ := subringEqSubtype κ.submoduleSubgroup l o h
  obtain ⟨E₂, u', v'⟩ := subringEqSubtype κ.submoduleSubgroup l' o' u
  refine ⟨E, E₂, h, mulIdentity_6 β α y ▸ u', ?_⟩
  rw [Nat.cast_one, one_smul, castEqMatrix, ← Matrix.mul_assoc, v', Matrix.mul_assoc, v, ← Matrix.mul_assoc]
  exact congrArg (· * E) (Matrix.map_mul (f := e.w.V.subtype.comp x) (L := g'.1.map η)).symm
theorem isUnitGtElim {a : MvPolynomialTotalDegreeCondition e (3 * M)} {ξ} (countableMvPolynomial : M.Coprime p) (ha : a ∈ e.𝒜 _) (o : a.subringInProof_3 ξ y E) (h : PIntegralAutomorphism D p θ) (f : algebraicIndependentEqZero θ y = y) :
    ∃ M', M'.Coprime p ∧ ∃ c ∈ e.𝒜 (3 * M'), ∃ η g η' g' ζ E', Over c a η g 1 ∧ Over c a η' g' θ ∧ RingHom.comp ζ η = ξ ∧
      RingHom.comp ζ η' = ξ ∧ c.subringInProof_3 ζ y E' := by
  obtain ⟨d, cd, h⟩ := h
  obtain ⟨a₁, m₁, x₁, η₁, g₁, E₁, u₁, v₁, o₁⟩ := subringEqOver ha (mul_assoc 3 M _).symm countableMvPolynomial cd (mulOneMatrix h.1) (yMembership o) ((adjoinIff y).symm ▸ o)
  obtain ⟨a₂, m₂, x₂, η₂, g₂, E₂, lamSubmodule, v₂, o₂⟩ := subringEqOver ha (mul_assoc 3 M _).symm countableMvPolynomial cd h (yMembership o) (f.symm ▸ o)
  obtain ⟨c, m, η, η', g, g', ζ, w₁, w₂, rfl, rfl, E', w⟩ := e.matrixInProof_50.meet _ _ m₁ _ m₂ _ _ _ _ _ u₁ lamSubmodule
  exact ⟨_, countableMvPolynomial.mul_left (cd.pow_left 2), c, m, _, _, _, _, ζ, E', mul_one (1 : FlipCondition D.n ℚ) ▸ κ.comp expLeNorm expLeNorm m₁ w₁ o₁,
    mul_one θ ▸ κ.comp expLeNorm expLeNorm m₂ w₂ o₂, v₁, v₂, w⟩
theorem algebraMapLeMul (l : 3 ∣ L) (l' : 3 ∣ L') {η g η' g'} (o : Over a b η g 1) (o' : Over a b η' g' θ) (u : a.subringInProof_3 ξ y E) (f : algebraicIndependentEqZero θ y = y)
    (h : ξ.comp η' = ξ.comp η) (v : b.subringInProof_3 (ξ.comp η) y E') : E' * idealEqFinrank θ = ((g'.1 * g⁻¹.1).map ξ).map e.w.V.subtype * E' := by
  obtain ⟨E₂, s, t⟩ := subringEqSubtype κ.submoduleSubgroup l o' u
  rw [f, h] at s
  rw [← eIdentity_6 κ.submoduleSubgroup l' v s, t, eIdentity_6 κ.submoduleSubgroup l' (subringSubtype_2 κ.submoduleSubgroup l o u) s, ← Matrix.mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul,
    Units.inv_mul_cancel_right]
omit κ in
theorem prodIdentity_5 (i) : i ∈ Set.range (fun j => (e.s.low j).1) ↔ e.H.wt i ⬝ᵥ e.μ = -1 := by
  have := e.hH.2.2 i
  refine ⟨fun ⟨j, h⟩ => ?_, fun h => ⟨e.s.low.symm ⟨i, Fin.ext (by show _ = 0; omega)⟩, by simp⟩⟩
  rw [show e.s.w i = 0 from h ▸ (e.s.low j).2] at this
  exact eq_neg_of_add_eq_zero_left this
omit κ in
theorem linearIndependentAdjoin : Function.Injective fun j => (e.s.low j).1 := Subtype.val_injective.comp e.s.low.injective
theorem matrixIdentityEqToP {η g} (o : Over a b η g α) : (of fun i j => a.d i (η (b.t j))) * (of fun i j => b.A i (e.s.low j).1).map η =
    (of fun i j => a.A i (e.s.low j).1) * (g.1.submatrix (fun j => (e.s.low j).1) fun j => (e.s.low j).1)ᵀ := Matrix.ext fun i j => by
  have : (∑ r, a.d i (η (b.t r)) • fun c => η (b.A r c)) _ = (g.1 *ᵥ ∑ r, a.d i (a.t r) • fun c => a.A r c) _ :=
    flipCondition (κ.valuationLtOne ⟨a.aevalMemSubmodule_2, a.tendstoGtCompletion⟩) (prodIdentityMatrix o (.id _) (.id _) i) (isUnitOneSmul o).1 (matrixIffOver o) ((prodIdentity_5 _).1 ⟨j, rfl⟩)
  rw [prodIdentity_3, Finset.sum_apply] at this
  exact this.trans ((lowIdentity_3 linearIndependentAdjoin (fun c => (abs_le.1 (finsuppLeN e.tosubmoduleInProof_7 c)).1) prodIdentity_5 (matrixIffOver o) _ j).trans
    (Finset.sum_congr rfl fun _ _ => mul_comm _ _))
end MatrixLogIsOfFinAddOrderCondition

theorem autDepGt (k : subringInProof_10 submoduleSubmonoidEnd) (aut : ChevalleyGroups.SubfieldCountableCondition) (lb : ChevalleyGroups.IsAlgClosedLamCondition) (reg : ChevalleyGroups.IsOfFinAddOrderLinearIndependent) (minAnalyticAt : SpecialPointFrobenius.IsUnitMatrixCondition) : SubringSubalgebraCondition_11 := ((mulLeCast k aut).depGt ((subringGtTop lb).depGt
    ((subringGtTop reg).depGt minAnalyticAt))).mono fun {D _ p _} e ⟨κ, ⟨_, l₁, lb⟩, ⟨_, l₂, reg⟩, minAnalyticAt⟩ M countableMvPolynomial a ha θ y E l ξ g hg o ⟨pp, fx, fr, dg, sp, oneMemPow, pm⟩ => by
  obtain ⟨M', -, c, hc, η, g₁, η', g₂, ζ, E', o₁, o₂, rfl, e₂, optionEquivLeftEqPolynomial⟩ := κ.isUnitGtElim countableMvPolynomial ha o pp fx
  obtain ⟨_, u₀, infinitePlaceInProof⟩ := κ.mulIdentity_5
  have v1 : ∀ i, e.H.wt i ≠ 0 → IsUnit (l i - 1) := fun i h => let ⟨j, z⟩ := valueEqZero_376 e.hH.1 h; oneMemPow j z ▸ sp i j (z ▸ h)
  have v2 : ∀ i, e.H.wt i ≠ 0 → IsUnit (e.ι (l i) - 1) := fun i h => by simpa using (v1 i h).map e.ι
  have auImpl := addMemIsUnitNonsingInvIff (isUnitOneSmul o₂) (inv_eq_right_inv g₁.mul_inv ▸ isAlgebraicValuation (isUnitOneSmul o₁))
  obtain ⟨t, ht, k, hk, e₃, e₄⟩ := subringEqDiagonal infinitePlaceInProof (isUnitFactorial_3 u₀ e.ι) (fun η h u g a k b f => by
    simpa using lb ℂ e.w.V (subringInProof_56 κ.elimBound l₁ (evalInProof e) fun w => (e.ι w).2) 1 (one_mem _) η h (fun i z _ => u i z) g a k b f) hg (aevalIdentity_7 auImpl ζ).1 v2
    (overEqLift o (by rw [Matrix.mul_assoc, Matrix.mul_assoc, ← κ.algebraMapLeMul expLeNorm expLeNorm o₁ o₂ optionEquivLeftEqPolynomial fx e₂ o, ← Matrix.mul_assoc g, dg, ← diagonal_map (map_zero _)]; rfl))
  have fg : ∀ t ∈ T e.H (⊤ : Subring ℂ), AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ (t * g) := fun t h => let ⟨_, z⟩ := ChevalleyGroups.tEqDiagonal h; mulEqSubmodule (z ▸ diagonalInProof _) ((matrixIff_15 e.tosubmoduleInProof_7).1
    (matrixInProof_416 e.tosubmoduleInProof_7 (a.fr _ _ _ o).2.1 ((adjoinIff y).symm ▸ fr) mvPowerSeriesIdentity_3 (c := 1) (by rw [one_smul, singleIdentity_4, Matrix.mul_one])))
  obtain ⟨z, rfl⟩ := minAnalyticAt _ c hc ζ (fun j => η' (a.t j) - η (a.t j)) (by
    have h₁ := congrArg ζ.mapMatrix (κ.matrixIdentityEqToP o₁)
    have h₂ := congrArg ζ.mapMatrix (κ.matrixIdentityEqToP o₂)
    simp only [map_mul, RingHom.mapMatrix_apply, Matrix.map_map, ← RingHom.coe_comp, e₂] at h₁ h₂
    have h := congrArg det (congrArg₂ (· - ·) h₂ h₁)
    simp only [← sub_mul, ← mul_sub, det_mul, transpose_map, ← transpose_sub, det_transpose] at h
    have u₁ := c.flipCondition.map ζ
    rw [RingHom.map_det] at u₁
    have u := (u₁.mul (isUnitSubmatrix MatrixLogIsOfFinAddOrderCondition.linearIndependentAdjoin (fun c => (abs_le.1 (finsuppLeN e.tosubmoduleInProof_7 c)).1) MatrixLogIsOfFinAddOrderCondition.prodIdentity_5
      (g' := g₂.1.map ζ) (fun i j h => Subtype.ext ((congrFun₂ e₃ i j).trans (fg t ht i j h))) (kerRange (matrixIffOver o₁) ζ)
      (((κ.mvPolynomialInProof_10 e.ι).1.lieInProof_4 hk).1.mul (g₁.isUnit.map ζ.mapMatrix)) v2 (by
        rw [← mul_assoc, e₄, mul_assoc, ← Matrix.map_mul, Units.inv_mul_cancel_right])))
    rw [RingHom.map_det]
    convert isUnit_of_mul_isUnit_left (h.symm ▸ u :) using 2
    ext; simp) fun j => ⟨0, by rw [map_zero, map_sub, ← RingHom.comp_apply, e₂, RingHom.comp_apply, sub_self]⟩
  obtain ⟨ρ, r⟩ := κ.matrixZMod
  have := κ.pW.2
  obtain ⟨natDegreeLeIffCoeffEqZeroCoeffEq, ε, hε, s, hs, e₅⟩ := diagonalEqMul infinitePlaceInProof u₀ κ.valuationBound (injectiveInProof_4 e.toLoc) r (fun t h u => (reg _ _ (subringInProof_56 κ.elimBound l₂ (.id _) fun _ => trivial)).1 t h
    fun i z _ => u i z) (aevalIdentity_7 auImpl z).1 v1 sp hk ((congrArg (· * k) (diagonal_map (map_zero _))).trans e₄)
  have hTMembership : s.map e.w.V.subtype * t ∈ T e.H ⊤ := mul_mem (tor (κ.mvPolynomialInProof_10 (evalInProof e)).2 (mapMatrixInProof_2 ((κ.mvPolynomialInProof_10 e.ι).1.lieInProof_4 (Λ := ⊤) (ChevalleyGroups.gMembership hs)) _) (by
    obtain ⟨_, rfl⟩ := ChevalleyGroups.tEqDiagonal hs
    rw [diagonal_map (map_zero _)]; exact cardPolynomialIdentity)) ht
  have e₆ : padicIntDistinct e ε = s.map e.w.V.subtype * t * g := by rw [mul_assoc, ← e₃, ← Matrix.map_mul, ← e₅]; rfl
  have hInjectiveEvalIdentity : AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ ε := fun i j h => injectiveEval (((congrFun₂ e₆ i j).trans (fg _ hTMembership i j h)).trans (map_zero _).symm)
  refine ⟨z.comp η, ε, _, hTMembership, rfl, κ.matrixFull hε, hInjectiveEvalIdentity, e₆, fun P hP => ?_⟩
  obtain ⟨d, cd, hθ⟩ := pp
  obtain ⟨Q, hQ⟩ := κ.existsSubmodulePhiReplace hc κ.pW κ.liftInProof z
  have cm := gInProof (mulNonsingInvCancelRightMulAssoc (mulEqOne_23 z) (κ.matrixNat hc κ.pW κ.liftInProof ha cd (mulOneMatrix hθ.1) o₁ hQ hP))
    (κ.matrixNat hc κ.pW κ.liftInProof ha cd hθ o₂ hQ ((xIdentity_39 e₂ : z.comp η' = z.comp η) ▸ hP))
  have e₇ : ε * (g₂.1.map z * g₁⁻¹.1.map z) = diagonal l * ε := Matrix.map_injective (injectiveInProof_4 e.toLoc) (by
    obtain ⟨_, rfl⟩ := ChevalleyGroups.tEqDiagonal hs
    simp only [← Matrix.map_mul (f := z), Matrix.map_mul (f := e.ι), e₅, diagonal_map (map_zero e.ι)]
    rw [← mul_assoc, commute_diagonal, mul_assoc, mul_assoc, e₄]; rfl)
  obtain ⟨g₀, a₀, rfl⟩ := κ.submoduleInProof_116 ha κ.pW κ.liftInProof hP
  have hDiagonalMap := lieSubmoduleIff κ.subInProof_6 hε
  have γ := κ.valuationLtOne κ.pW
  have sq := γ.mvPolynomialEq (p := p) (kerRange hInjectiveEvalIdentity e.toRingHomSubtype)
  have c₁ : CommuteIsHomogeneousCondition e.toRingHomSubtype (derivationSubmodule p e.H e.μ _ * g₀) (derivationSubmodule p e.H e.μ _ * (mvPolynomialPolynomial_2 p e.H e.μ (ε.map e.toRingHomSubtype) * g₀ * ε⁻¹)) ε := by
    rw [CommuteIsHomogeneousCondition, mul_assoc, nonsing_inv_mul_cancel_right _ _ (analyticAtGtDet hDiagonalMap), ← mul_assoc, ← sq, mul_assoc]
  have hInjectiveIffKerEqBot := addMemIsUnitNonsingInvIff (addMemIsUnitNonsingInvIff (γ.detDetMul κ.pW.1 (aevalIdentity_7 hDiagonalMap _) sq) a₀) (isAlgebraicValuation hDiagonalMap)
  generalize mvPolynomialPolynomial_2 p e.H e.μ _ * g₀ * ε⁻¹ = u at c₁ hInjectiveIffKerEqBot
  have e₈ : diagonal (e.toRingHomSubtype ∘ l) * u = u * diagonal l := gIdentity_3 (H := e.H) (μ := e.μ) κ.pW.1 (hDiagonalMap.1.1.mul_right_cancel (by
    have := gInProof cm c₁
    rw [e₇, CommuteIsHomogeneousCondition, Matrix.map_mul, mul_assoc _ _ (_ * g₀), ← c₁, diagonal_map (map_zero _)] at this
    rw [← mul_assoc, derivationSubmodule, commute_diagonal, ← derivationSubmodule, ← mul_assoc, mul_assoc _ _ ε, mul_assoc _ _ ε, this]
    simp only [mul_assoc]; rfl))
  refine ⟨u, ⟨hInjectiveIffKerEqBot.1, fun i j h => subalgebraIff.2 ?_⟩, c₁, e₈⟩
  obtain ⟨j', s₁, s₂⟩ := pm i
  have : e.H.wt j' = e.H.wt j := by_contra fun f => (sp _ _ f).ne_zero (sub_eq_zero.2 (mul_left_cancel₀ h (by
    simpa [s₁, mul_comm] using congrFun₂ e₈ i j)))
  have h₁ := e.hH.2.2 i
  rw [s₂, ← e.hH.2.2, this] at h₁
  rw [sub_dotProduct]; omega

end PureShimura.PadicEtaleCharts.CommuteDiagonalDiagonalMapTheory
