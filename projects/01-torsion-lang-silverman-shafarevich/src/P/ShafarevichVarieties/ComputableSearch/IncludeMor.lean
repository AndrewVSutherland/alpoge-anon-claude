import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.ComputableSearch.SigmaNum

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.E.hscalarImpl
open MvPolynomial EffectiveDefinability EffectiveDefinability.subalgebraInProof_5 EffectiveDefinability.NotForallNotIffDefTheory SmoothHypersurfaces.EffectiveFormImpl.naturalInProof_43
section
variable (K : SchemeBranchSmoothCurveIntegralData) (P : MatrixMvPolynomialCondition_4) {Γ Δ : EncArrTopEncData} {V J : Γ.α → Type} [∀ a, subalgebraEnd_2 (V a)] [∀ a, subalgebraEnd_2 (J a)]
  {A B : ∀ a, MvPolynomial (V a) ℂ} {G : ∀ a, J a → MvPolynomial (V a) ℂ}

theorem finrankIdentityMvPolynomial (h : TotalDegreeMatrixCondition Γ A) (e : ∀ a, B a = A a) : TotalDegreeMatrixCondition Γ B := (funext e : B = A) ▸ h
theorem finrankIdentity_2 {σ τ : Type} (f : σ → τ) (p : MvPolynomial σ ℂ) : rename f p = aeval (fun i => (X (f i) : MvPolynomial τ ℂ)) p :=
  DFunLike.congr_fun (algHom_ext fun i => by rw [rename_X, aeval_X] : rename f = aeval fun i => (X (f i) : MvPolynomial τ ℂ)) p
include K in
theorem mulIdentity_5 (h : ∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ j : ∀ b, J (σ b), Dt Δ j → TotalDegreeMatrixCondition Δ fun b => G (σ b) (j b)) : filterInProof Γ G :=
  h _ _ (sigmaInProof_2 K Γ J) _ (morMatrixGt K Γ J)
include K in
theorem primrecEqAdd {σ : Δ.α → Γ.α} (m : EncPrimrecCondition Γ Δ σ) (h : filterInProof Γ G) {j : ∀ b, J (σ b)} (hj : Dt Δ j) : TotalDegreeMatrixCondition Δ fun b => G (σ b) (j b) :=
  (pPImpl K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)
variable [∀ a, Fintype (V a)] (t : PrimrecPrimrecRelCondition Γ V)
include P t
theorem mvPolynomialGt_2 {i : ∀ a, V a} (h : Dt Γ i) : TotalDegreeMatrixCondition Γ fun a => (X (i a) : MvPolynomial (V a) ℂ) := (P.1 Γ V t).1 i h
theorem mvPolynomialGt {F : Γ.α → ℂ} (h : matrixInProof_24 Γ F) : TotalDegreeMatrixCondition Γ fun a => (C (F a) : MvPolynomial (V a) ℂ) := (P.1 Γ V t).2.1 F h
theorem addGt_7 (h : TotalDegreeMatrixCondition Γ A) (h' : TotalDegreeMatrixCondition Γ B) : TotalDegreeMatrixCondition Γ fun a => A a + B a := ((P.1 Γ V t).2.2.1 A B h h').1
variable [∀ a, Fintype (J a)] (t' : PrimrecPrimrecRelCondition Γ J)
include t'
theorem sumGt_21 (h : filterInProof Γ G) : TotalDegreeMatrixCondition Γ fun a => ∑ j, G a j := ((P.1 Γ V t).2.2.2.2 J G t' h).1
theorem quotOfSizeAeval_2 (h : filterInProof Γ G) {f : ∀ a, MvPolynomial (J a) ℂ} (hf : TotalDegreeMatrixCondition Γ f) : TotalDegreeMatrixCondition Γ fun a => aeval (G a) (f a) :=
  ((P.1 Γ V t).2.2.2.2 J G t' h).2.2.1 f hf
end

variable (K : SchemeBranchSmoothCurveIntegralData) (P : MatrixMvPolynomialCondition_4) {Γ : EncArrTopEncData} {s N : Γ.α → ℕ} (hs : PrimrecPredEncCondition Γ s) (hN : PrimrecPredEncCondition Γ N)
include K hs hN
theorem elimInrGt : PrimrecPrimrecRelCondition Γ fun a => elimInr (s a) (N a) := submoduleZMod_12 K (fractionRingSubring K (addGt_3 K hs (coeffEqSupport 1))) (fractionRingSubring K hN)
include P

theorem inrGtGt {G : ∀ a, Fin (s a + 1) → AddSubmonoidSubmoduleCarrier (N a) ℂ} (hG : filterInProof Γ G) : TotalDegreeMatrixCondition Γ fun a => inrGt_2 (G a) :=
  (P.1 Γ _ (elimInrGt K hs hN)).2.2.2.1 (fun a => s a + 1) (fun a u => rename (fun i => (u.2, i)) (G a u.1)) (addGt_3 K hs (coeffEqSupport 1))
    (mulIdentity_5 K fun Δ σ m u hu => finrankIdentityMvPolynomial (quotOfSizeAeval_2 P (pYImpl K m (elimInrGt K hs hN)) (pYImpl K m (fractionRingSubring K hN)) (G := fun b i => X ((u b).2, i))
      (mulIdentity_5 K fun _ _ m' _ hi => mvPolynomialGt_2 P (pYImpl K (renameEqCoeff K m m') (elimInrGt K hs hN)) (derivationSubmodule K (sumInProof K m' (derivationMatrixGt K hu).2) hi))
      (primrecEqAdd K m hG (derivationMatrixGt K hu).1)) fun _ => finrankIdentity_2 _ _)

attribute [local irreducible] instMulActionInProof aevalInProof evalEqUniv TotalDegreeMatrixCondition matrixInProof_24 MatrixPderivGtNotAndCases Dt PrimrecPrimrecRelCondition
variable {F : ∀ a, LieSubmoduleSubmoduleCondition_2 (s a) (N a) ℂ} (hF : TotalDegreeMatrixCondition Γ F)
include hF

theorem mulIdentityLeZeroGt {z : ∀ a, elimInr (s a) (N a) → ℂ} (hz : MatrixMvPolynomialCondition Γ z) : TotalDegreeMatrixCondition Γ fun a => evalEqUniv (F a) (z a) := by
  refine finrankIdentityMvPolynomial (quotOfSizeAeval_2 P (fractionRingSubring K hN) (elimInrGt K hs hN) (G := fun a q => if q.1 = 0 then X q.2 else C (z a q)) (mulIdentity_5 K fun Δ σ m q hq => ?_) hF)
    fun a => by rw [evalEqUniv]
  have c : MatrixPderivGtNotAndCases Δ fun b => (q b).1 = 0 := continuousAtGt (normLeHouse K (natStarIdentityGt K (derivationMatrixGt K hq).1) (coeffEqSupport 0)) fun b => by
    rw [Nat.le_zero, Fin.ext_iff]
    rfl
  have t := pYImpl K m (fractionRingSubring K hN)
  refine finrankIdentityMvPolynomial (addGt_7 P t (mulGt_14 K (mvPolynomialGt P t ((K.matrixGtCoeff.1 Δ _ _ (linearIndependentIff K Δ) (tendstoAtTop K Δ)).2.2.2.2.2 _ c)) (mvPolynomialGt_2 P t (derivationMatrixGt K hq).2))
    (mvPolynomialGt P t ((K.matrixGtCoeff.1 Δ _ _ (tendstoAtTop K Δ) (pAImpl K m hz hq)).2.2.2.2.2 _ c))) fun b => ?_
  split_ifs <;> simp

variable {g : ∀ a, Matrix (Fin (N a)) (Fin (N a)) ℂ} (hg : MatrixMvPolynomialCondition Γ fun a (u : Fin (N a) × Fin (N a)) => g a u.1 u.2)
include hg

theorem aevalGt_19 : TotalDegreeMatrixCondition Γ fun a => aevalInProof (g a) (F a) := by
  refine finrankIdentityMvPolynomial (quotOfSizeAeval_2 P (elimInrGt K hs hN) (elimInrGt K hs hN) (G := fun a q => ∑ j, C (g a q.2 j) * X (q.1, j)) (mulIdentity_5 K fun Δ σ m q hq => ?_) hF)
    fun a => by rw [aevalInProof]
  refine sumGt_21 P (pYImpl K m (elimInrGt K hs hN)) (pYImpl K m (fractionRingSubring K hN)) (G := fun b j => C (g (σ b) (q b).2 j) * X ((q b).1, j))
    (mulIdentity_5 K fun Θ τ m' j hj => ?_)
  have t := pYImpl K (renameEqCoeff K m m') (elimInrGt K hs hN)
  have a := mvPolynomialGt P t (pAImpl K (renameEqCoeff K m m') hg (derivationSubmodule K (sumInProof K m' (derivationMatrixGt K hq).2) hj))
  have b := mvPolynomialGt_2 P t (derivationSubmodule K (sumInProof K m' (derivationMatrixGt K hq).1) hj)
  exact mulGt_14 K a b

theorem sumGtSubmoduleZModGt : TotalDegreeMatrixCondition Γ fun a => instMulActionInProof (g a) (F a) := by
  refine finrankIdentityMvPolynomial (sumGt_21 P (elimInrGt K hs hN) (submoduleZMod_12 K (elimInrGt K hs hN) (fractionRingSubring K hN))
    (G := fun a u => C (g a u.1.2 u.2) * (X (u.1.1, u.2) * pderiv u.1 (F a))) (mulIdentity_5 K fun Δ σ m u hu => ?_)) fun a => ?_
  · have t := pYImpl K m (elimInrGt K hs hN)
    have h1 := (derivationMatrixGt K hu).1
    have a := mvPolynomialGt P t (pAImpl K m hg (derivationSubmodule K (derivationMatrixGt K h1).2 (derivationMatrixGt K hu).2))
    have b := mvPolynomialGt_2 P t (derivationSubmodule K (derivationMatrixGt K h1).1 (derivationMatrixGt K hu).2)
    have c := pderivGt_5 K t (pPImpl K m hF) h1
    exact mulGt_14 K a (mulGt_14 K b c)
  · simp only [instMulActionInProof, Fintype.sum_prod_type]

omit hg in
theorem inj : MatrixPderivGtNotAndCases Γ fun a => ∀ Y, instMulActionInProof Y (F a) = 0 → Y = 0 := by
  have t := submoduleZMod_12 K (fractionRingSubring K hN) (fractionRingSubring K hN)
  refine continuousAtGt (avImpl K t (Φ := fun a y => (∀ x, eval x (instMulActionInProof (Matrix.of fun i j => y (i, j)) (F a)) = 0) → ∀ u, y u = 0)
    fun Δ σ m y hy => integrableGtNorm K ?_ ?_) fun a => ⟨fun h y e u => ?_, fun h Y e => ?_⟩
  · have q := sumGtSubmoduleZModGt K P (oneLtValuation K m hs) (oneLtValuation K m hN) (F := fun b => F (σ b)) (pPImpl K m hF) (g := fun b => Matrix.of fun i j => y b (i, j)) hy
    refine avImpl K (pYImpl K m (elimInrGt K hs hN)) (Φ := fun b x => eval x (instMulActionInProof (Matrix.of fun i j => y b (i, j)) (F (σ b))) = 0)
      fun Θ τ m' x hx => ?_
    exact eq K (aevalEqEval K (pYImpl K (renameEqCoeff K m m') (elimInrGt K hs hN)) (pPImpl K m' q) hx) (tendstoAtTop K Θ)
  · exact algebraicIndependentElim K (pYImpl K m t) (Φ := fun b u => y b u = 0) fun Θ τ m' u hu => eq K (pAImpl K m' hy hu) (tendstoAtTop K Θ)
  · exact congrFun (congrFun (h _ (MvPolynomial.funext fun x => (e x).trans (map_zero _).symm)) u.1) u.2
  · exact Matrix.ext fun i j => h (fun u => Y u.1 u.2) (fun x => (congrArg (eval x) e).trans (map_zero _)) (i, j)
end ProjectiveVarieties.E.hscalarImpl

namespace ProjectiveVarieties.E
theorem hscalarAevalGtMap : LogPairUnpairMoreSearchData → MatrixMvPolynomialCondition_4 → FilterInrGtCondition := fun f P _ _ _ hs hN =>
  ⟨fun _ h => hscalarImpl.inrGtGt f.toSchemeBranchSmoothCurveIntegralData P hs hN h, fun _ h => ⟨fun _ g => ⟨hscalarImpl.aevalGt_19 f.toSchemeBranchSmoothCurveIntegralData P hs hN h g, hscalarImpl.sumGtSubmoduleZModGt f.toSchemeBranchSmoothCurveIntegralData P hs hN h g⟩,
    fun _ z => hscalarImpl.mulIdentityLeZeroGt f.toSchemeBranchSmoothCurveIntegralData P hs hN h z, hscalarImpl.inj f.toSchemeBranchSmoothCurveIntegralData P hs hN h⟩⟩
end ProjectiveVarieties.E
