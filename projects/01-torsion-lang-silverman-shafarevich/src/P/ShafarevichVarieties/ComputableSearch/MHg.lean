import P.ShafarevichVarieties.ComputableSearch.SigmaNum

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.E.euclideanSpace
open MvPolynomial EffectiveDefinability.subalgebraInProof_5 EffectiveDefinability.NotForallNotIffDefTheory SmoothHypersurfaces.EffectiveFormImpl.naturalInProof_43

variable (K : SchemeBranchSmoothCurveIntegralData) {Γ Δ : EncArrTopEncData} {σ : Δ.α → Γ.α} {ι κ : Γ.α → Type} [∀ a, subalgebraEnd_2 (ι a)] [∀ a, subalgebraEnd_2 (κ a)] {Z : Γ.α → Set ℂ}
include K

theorem idealMvPolynomial (m : EncPrimrecCondition Γ Δ σ) (hZImpl : mvPolynomialInProof_2 Γ fun a => {u : Unit → ℂ | u () ∈ Z a}) {F : Δ.α → ℂ} (h : matrixInProof_24 Δ F) :
    MatrixPderivGtNotAndCases Δ fun b => F b ∈ Z (σ b) :=
  ((K.natInProof.2.2 Δ (fun _ => Unit) (unitGt K Δ)).2 (fun b x => x () ∈ Z (σ b)) (pS K m hZImpl :)).2 (fun b _ => F b)
    (idealMvPolynomial_4 K (sigmaInProof_2 K Δ fun _ => Unit) h :)

theorem aevalIdentity_14 (h : ∀ (Δ : EncArrTopEncData) (σ : Δ.α → Γ.α), EncPrimrecCondition Γ Δ σ → ∀ c : Δ.α → ℂ, matrixInProof_24 Δ c → MatrixPderivGtNotAndCases Δ fun b => c b ∈ Z (σ b)) :
    mvPolynomialInProof_2 Γ fun a => {u : Unit → ℂ | u () ∈ Z a} :=
  h (Γ.comapIffValuation_3 fun _ => Unit) Sigma.fst (sigmaInProof K Γ fun _ => Unit) (fun z => z.2 ()) (succPos K Γ)

theorem mulIdentity_5 {G : ∀ a, κ a → MvPolynomial (ι a) ℂ}
    (h : ∀ (Δ : EncArrTopEncData) (σ : Δ.α → Γ.α), EncPrimrecCondition Γ Δ σ → ∀ j : ∀ b, κ (σ b), Dt Δ j → TotalDegreeMatrixCondition Δ fun b => G (σ b) (j b)) :
    TotalDegreeMatrixCondition (Γ.ixImpl κ) fun z => G z.1 z.2 := h _ _ (sigmaInProof_2 K Γ κ) _ (morMatrixGt K Γ κ)

theorem e2 (m : EncPrimrecCondition Γ Δ σ) {g : ∀ a, κ a → ι a → ℂ} (hg : MatrixMvPolynomialCondition Γ fun a (u : κ a × ι a) => g a u.1 u.2) {i : ∀ b, κ (σ b)}
    {j : ∀ b, ι (σ b)} (hi : Dt Δ i) (hj : Dt Δ j) : matrixInProof_24 Δ fun b => g (σ b) (i b) (j b) := (pAImpl K m hg (derivationSubmodule K hi hj :) :)

theorem row (m : EncPrimrecCondition Γ Δ σ) {g : ∀ a, κ a → ι a → ℂ} (hg : MatrixMvPolynomialCondition Γ fun a (u : κ a × ι a) => g a u.1 u.2) {i : ∀ b, κ (σ b)}
    (hi : Dt Δ i) : MatrixMvPolynomialCondition Δ fun b => g (σ b) (i b) := (valuationBound_28 K (pV K m hg :) hi :)

variable [∀ a, Fintype (ι a)] (t : PrimrecPrimrecRelCondition Γ ι)
include t

theorem starIdentity_4 {x : ∀ a, ι a → ℂ} (h : ∀ (Δ : EncArrTopEncData) (σ : Δ.α → Γ.α), EncPrimrecCondition Γ Δ σ → ∀ i : ∀ b, ι (σ b), Dt Δ i → matrixInProof_24 Δ fun b => x (σ b) (i b)) :
    matrixInProof_24 Γ fun a => ∑ i, x a i := (K.matrixGtCoeff.2.2.2 Γ ι t x (derivationSubmoduleSum K h)).1

theorem valuationIdentity_13 [∀ a, DecidableEq (ι a)] {g g' : ∀ a, Matrix (ι a) (ι a) ℂ} (hg : MatrixMvPolynomialCondition Γ fun a (u : ι a × ι a) => g a u.1 u.2)
    (hg' : MatrixMvPolynomialCondition Γ fun a (u : ι a × ι a) => g' a u.1 u.2) : MatrixPderivGtNotAndCases Γ fun a => g a * g' a = 1 := by
  refine continuousAtGt (P := fun a => ∀ i j, (i = j → ∑ k, g a i k * g' a k j = 1) ∧ (¬ i = j → ∑ k, g a i k * g' a k j = 0))
    (algebraicIndependentElim K t fun Δ σ m i hi => algebraicIndependentElim K (pYImpl K m t :) fun Θ τ m' j hj => ?_) fun a => Matrix.ext_iff.symm.trans
      (forall₂_congr fun i j => by rw [Matrix.mul_apply, Matrix.one_apply]; by_cases e : i = j <;> simp [e])
  have M := renameEqCoeff K m m'
  have s : matrixInProof_24 Θ fun c => ∑ k, g (σ (τ c)) (i (τ c)) k * g' (σ (τ c)) k (j c) := starIdentity_4 K (pYImpl K M t :) fun Ξ ρ m'' k hk =>
    (evalGtIdentity K (e2 K (renameEqCoeff K M m'' :) hg (sumInProof K (renameEqCoeff K m' m'' :) hi :) hk :) (e2 K (renameEqCoeff K M m'' :) hg' hk (sumInProof K m'' hj :) :) :)
  have d := contDiffAtInProof K (sumInProof K m' hi :) hj
  exact (analyticAtGtPolynomial K (integrableGtNorm K d (eq K s (linearIndependentIff K Θ))) (integrableGtNorm K (notAevalOneNeZero K d) (eq K s (tendstoAtTop K Θ))) :)

variable [∀ a, Fintype (κ a)] (t' : PrimrecPrimrecRelCondition Γ κ) {Φ : ∀ a, (κ a → ι a → ℂ) → Prop}
  (h : ∀ (Δ : EncArrTopEncData) (σ : Δ.α → Γ.α), EncPrimrecCondition Γ Δ σ → ∀ x : ∀ b, κ (σ b) → ι (σ b) → ℂ,
    (MatrixMvPolynomialCondition Δ fun b (u : κ (σ b) × ι (σ b)) => x b u.1 u.2) → MatrixPderivGtNotAndCases Δ fun b => Φ (σ b) (x b))
include t' h

theorem inlInProof : MatrixPderivGtNotAndCases Γ fun a => ∃ x, Φ a x :=
  continuousAtGt (nodeInProof K (submoduleZMod_12 K t' t) (Φ := fun a x => Φ a fun i j => x (i, j)) fun Δ σ m x hx => h Δ σ m (fun b i j => x b (i, j)) hx)
    fun _ => ⟨fun ⟨x, e⟩ => ⟨fun u => x u.1 u.2, e⟩, fun ⟨_, e⟩ => ⟨_, e⟩⟩

theorem polynomialEqMatrix : MatrixPderivGtNotAndCases Γ fun a => ∀ x, Φ a x :=
  continuousAtGt (avImpl K (submoduleZMod_12 K t' t) (Φ := fun a x => Φ a fun i j => x (i, j)) fun Δ σ m x hx => h Δ σ m (fun b i j => x b (i, j)) hx)
    fun _ => ⟨fun e _ => e _, fun e x => e fun u => x u.1 u.2⟩

end ProjectiveVarieties.E.euclideanSpace
