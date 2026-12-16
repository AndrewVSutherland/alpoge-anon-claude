import P.PureShimuraBounds.CanonicalModels.ArithmeticAction
import P.PureShimuraVarieties.HermitianSymmetricDomains.SurjectiveOfInjectiveSubMulVec

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.K
open PureShimura Matrix Complex
variable {s : Sc} {i j k l n m : ℕ} {K α E : Type} [Field K] [LstSubgroupCondition K E] {T : intermediateFieldInProof K} {L : LieLattice n} {D : Dt}
open AutomorphicForms (StarCastGtCondition kroneckerMapEqTrace)

theorem logDetGtMax_2 [IntermediateFieldLeAntisymmIffClass T] [FInProof T s] [Field E] [subringPadicAlgCl K E] [mulIdentity s (contDiffAtEqFderiv K E) i] [submoduleInProof_25 s D.L j] : logDet T s (fun _ (g : FlipCondition D.n E) => N.IsUnitCondition D g) (max i j + 16) :=
  have h := (inferInstance : logDet T s (fun _ (g : FlipCondition D.n E × Unit) => IsUnit g.1.det ∧ ∀ x, g.1 * ad D.L E x = ad D.L E (g.1 *ᵥ x) * g.1) _)
  (h.comp _ _ _ (h' := detNeAlgebraMap h.c)).up'
instance logDet.subgroupEquiv_2 [IntermediateFieldLeAntisymmIffClass T] [FInProof T s] [Field E] [subringPadicAlgCl K E] [mulIdentity s (contDiffAtEqFderiv K E) i] [submoduleInProof_25 s D.L j] [LstSubgroupCondition K α] {f : α → FlipCondition D.n E} [IsAlgebraicCoeffCondition T s f k] :
    logDet T s (fun _ a => N.IsUnitCondition D (f a)) (max (max i j + 16) k + 2) := logDetGtMax_2.prodGt α f k
variable [FInProof intermediateFieldInProof_9 s] [LstSubgroupCondition ℝ α]
theorem logDetGtPts [submoduleInProof_25 s D.L j] : logDet intermediateFieldInProof_9 s (fun _ y => y ∈ pts D.L) (j + 23) :=
  have h := (inferInstance : logDet intermediateFieldInProof_9 s (fun _ (y : MatrixMvPolynomialCondition D.n ℝ × Unit) => ad D.L ℝ y.1 ^ 3 = -ad D.L ℝ y.1 ∧ (D.summableGtExp y.1).PosDef) _)
  (h.comp _ _ _ (h' := detNeAlgebraMap h.c)).up'
instance logDet.pts [submoduleInProof_25 s D.L j] {f : α → MatrixMvPolynomialCondition D.n ℝ} [IsAlgebraicCoeffCondition intermediateFieldInProof_9 s f i] : logDet intermediateFieldInProof_9 s (fun _ a => f a ∈ pts D.L) (max (j + 23) i + 2) := logDetGtPts.prodGt α f i
instance logDet.pp [submoduleInProof_25 s D.L j] {f g : α → MatrixMvPolynomialCondition D.n ℝ} [IsAlgebraicCoeffCondition intermediateFieldInProof_9 s f i] [IsAlgebraicCoeffCondition intermediateFieldInProof_9 s g k] :
    logDet intermediateFieldInProof_9 s (fun _ a => f a ∈ D.pp (g a)) (max j (max i k) + 14) :=
  (logDet.logDetGtMax (S := fun _ v y => ∃ x, ad D.L ℝ y *ᵥ x = v) inferInstance α f g i k).up'
instance logDet.comapBound [submoduleInProof_25 s D.L j] {f : α → FlipCondition D.n ℂ} {g : α → MatrixMvPolynomialCondition D.n ℝ} [IsAlgebraicCoeffCondition intermediateFieldInProof_9 s f i] [IsAlgebraicCoeffCondition intermediateFieldInProof_9 s g k] :
    logDet intermediateFieldInProof_9 s (fun _ a => D.DifferentiableOnIccCondition (f a) (g a)) (max j (max i k) + 30) :=
  (logDet.logDetGtMax (S := fun _ v y => D.pm y * v * (1 - D.pm y) = 0 ∧ (1 - D.natDegreeNeEval_2 y) * v * D.natDegreeNeEval_2 y = 0) inferInstance α f g i k).up'
instance MatrixPderivGtNotAndCases.co [submoduleInProof_25 s D.L j] : MatrixPderivGtNotAndCases intermediateFieldInProof_9 s (fun p : MatrixMvPolynomialCondition D.n ℝ × MatrixMvPolynomialCondition D.n ℝ => D.co p.1 p.2) (j + 50) :=
  ⟨(inferInstance : submoduleInProof_4 intermediateFieldInProof_9 s (fun p : MatrixMvPolynomialCondition D.n ℝ × MatrixMvPolynomialCondition D.n ℝ =>
    I • ((D.pm p.2 * D.pm p.1 + (1 - D.pm p.2) * (1 - D.pm p.1))⁻¹ *ᵥ (D.pm p.2 *ᵥ comapIdentity p.1))) _).up'⟩
variable [Dd s D j]
omit [LstSubgroupCondition ℝ α] in
theorem logDetGtAdd : logDet intermediateFieldInProof_9 s (fun _ y => y ∈ D.X) (j + 45) :=
  (inferInstance : logDet intermediateFieldInProof_9 s (fun _ (y : MatrixMvPolynomialCondition D.n ℝ) => ∃ b : MatrixMvPolynomialCondition D.n ℝ, ((1 + ad D.L ℝ D.y₀ ^ 2) *ᵥ b = 0 ∧
    PosDef (D.summableGtExp D.y₀ * (1 - ad D.L ℝ b ^ 2) : FlipCondition D.n ℝ)) ∧
    ((1 - ad D.L ℝ b)⁻¹ * (1 + ad D.L ℝ b)) *ᵥ D.y₀ = y) _).up'.continuousAtGt fun _ y => by
      exact (Set.ext_iff.1 (L.lieInProof_3 _ D.L _ D.mem).1.image_eq y).symm
instance logDet.mvPolynomialEqAdjoin {f : α → MatrixMvPolynomialCondition D.n ℝ} [IsAlgebraicCoeffCondition intermediateFieldInProof_9 s f i] : logDet intermediateFieldInProof_9 s (fun _ a => f a ∈ D.X) (max (j + 45) i + 2) := logDetGtAdd.prodGt α f i
instance logDet.aevalMemSubmodule {f : α → FlipCondition D.n ℝ} [IsAlgebraicCoeffCondition intermediateFieldInProof_9 s f i] : logDet intermediateFieldInProof_9 s (fun _ a => StarCastGtCondition D (f a)) (max i j + 55) :=
  ((inferInstance : logDet intermediateFieldInProof_9 s (fun _ (g : FlipCondition D.n ℝ × Unit) => N.IsUnitCondition D g.1 ∧ ∀ y ∈ D.X, g.1 *ᵥ y ∈ D.X) _).logDetGtMax
    (S := fun _ g _ => StarCastGtCondition D g) α f (fun _ => ()) i i (v := ⟨⟨(logDet.const (h := ⟨Fintype.card_sum.trans_le
      (mulIdentity.submatrixIdentity (IsAlgebraicCoeffCondition.p (T := intermediateFieldInProof_9) (f := f)).g.c).le⟩)).continuousAtGt fun _ _ => iff_true_intro rfl⟩⟩)).up'
section
variable {x y : α → MatrixMvPolynomialCondition D.n ℝ} [u : IsAlgebraicCoeffCondition intermediateFieldInProof_9 s x k] [v : IsAlgebraicCoeffCondition intermediateFieldInProof_9 s y l]
instance logDet.expOfReal {g : α → FlipCondition D.n ℂ} [IsAlgebraicCoeffCondition intermediateFieldInProof_9 s g i] : logDet intermediateFieldInProof_9 s (fun _ a => N.ComapIdentitySubmoduleCondition D (g a) (x a) (y a)) (max (max i j) (max k l) + 55) :=
  (logDet.logDetGtMax (S := fun _ g (p : MatrixMvPolynomialCondition D.n ℝ × MatrixMvPolynomialCondition D.n ℝ) => p.2 ∈ D.X ∧ D.natDegreeNeEval_2 p.2 *ᵥ (comapIdentity p.2 - g *ᵥ comapIdentity p.1) = comapIdentity p.2 - g *ᵥ comapIdentity p.1)
    inferInstance α g (fun a => (x a, y a)) i _ (v := ⟨u.p.mk' v.p⟩)).up'
instance logDet.algebraicIndependentEqZero {g : α → MatrixMvPolynomialCondition D.n ℂ} [IsAlgebraicCoeffCondition intermediateFieldInProof_9 s g i] : logDet intermediateFieldInProof_9 s (fun _ a => D.subringInProof_7 (g a) (x a) (y a)) (max (max i j) (max k l) + 80) :=
  (logDet.expOfReal (g := fun a => D.e2 (g a))).up'
end
instance MatrixPderivGtNotAndCases.castGt : MatrixPderivGtNotAndCases intermediateFieldInProof_9 s (fun p : FlipCondition D.n ℂ × MatrixMvPolynomialCondition D.n ℝ => D.castGt p.1 p.2) (j + 70) :=
  ⟨(submoduleInProof_4.comp₂ (g := fun (g : FlipCondition D.n ℂ) ξ => (D.natDegreeNeEval_2 D.y₀ * g * D.e2 ξ * D.natDegreeNeEval_2 D.y₀ + (1 - D.natDegreeNeEval_2 D.y₀)).det) submoduleInProof_4.natDegreeEqEval _ Prod.fst
    (fun p : FlipCondition D.n ℂ × MatrixMvPolynomialCondition D.n ℝ => D.co D.y₀ p.2) _ _).up'⟩
instance MatrixPderivGtNotAndCases.coeffEqZero : MatrixPderivGtNotAndCases intermediateFieldInProof_9 s (D.co D.y₀) (j + 55) := ⟨(MatrixPderivGtNotAndCases.co.p.comp₂ _ (fun _ => D.y₀) (fun y => y) _ _).up'⟩
instance MatrixPderivGtNotAndCases.kroneckerMapEqTrace : MatrixPderivGtNotAndCases intermediateFieldInProof_9 s (kroneckerMapEqTrace D) (j + 62) :=
  ⟨(submoduleInProof_4.comp (g := fun ξ : MatrixMvPolynomialCondition D.n ℂ => D.e2 (-star ξ)) MatrixPderivGtNotAndCases.natDegreeNeEval_2.p _ (D.co D.y₀) _ (h' := ⟨MatrixPderivGtNotAndCases.coeffEqZero.p⟩)).up'⟩
instance MatrixPderivGtNotAndCases.cardEqT : MatrixPderivGtNotAndCases intermediateFieldInProof_9 s (AutomorphicForms.cardEqT D) (j + 85) :=
  ⟨(MatrixPderivGtNotAndCases.notBallCountable.p.comp _ _ _ (h' := ⟨MatrixPderivGtNotAndCases.castGt.p.comp₂ _ (AutomorphicForms.kroneckerMapEqTrace D) (fun y => y) _ _ (u := ⟨MatrixPderivGtNotAndCases.kroneckerMapEqTrace.p⟩)⟩)).up'⟩

example {R : ℕ} (coeffEqSign : SubringAddSubmonoidCondition_3) (h : mvPowerSeries_3 D R) : elimCard (A 150 R) fun b : ℝ => ∀ y ∈ D.X, ‖y‖ * AutomorphicForms.cardEqT D y ≤ b ∧ ‖D.co D.y₀ y‖ ≤ b := by
  have := coeffEqSign.sAImpl h.1
  have : Dd (sAImpl h.1) D 0 := ⟨h⟩
  exact mvPolynomialValuationSubring (sAImpl h.1) 150

end PureShimuraBounds.K
