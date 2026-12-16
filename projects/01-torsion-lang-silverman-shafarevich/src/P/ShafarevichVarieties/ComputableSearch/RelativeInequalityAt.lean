import P.ShafarevichVarieties.ComputableSearch.PropDecidableMore
import P.ShafarevichVarieties.ComputableSearch.MorHl
import P.ShafarevichVarieties.ComputableSearch.MHg

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.C.hscalarImpl
open MvPolynomial EffectiveDefinability.subalgebraInProof_5 EffectiveDefinability.NotForallNotIffDefTheory SmoothHypersurfaces SmoothHypersurfaces.EffectiveFormImpl SmoothHypersurfaces.EffectiveFormImpl.naturalInProof_43 ProjectiveVarieties.E

section
variable {N r : ℕ} {J : Type} (Z Z' : Set ℂ) (e k : ℕ) (G : J → AddSubmonoidSubmoduleCarrier N ℂ) (χ : AddSubmonoidSubmoduleCarrier r ℂ) (a₀ : AddSubmonoidSubmoduleCarrier N ℂ) (a : Fin r → AddSubmonoidSubmoduleCarrier N ℂ) (f : Fin N → AddSubmonoidSubmoduleCarrier r ℂ) (x : Fin N → ℂ) (t : Fin r → ℂ)
def RelativeInequalityAt : Prop := Pt G x ∧ eval x a₀ ≠ 0 ∧ ∀ o, eval x (a o) = eval x a₀ * t o
def MatrixGeneralPositionCondition : Prop := eval t χ = 0 ∧ ∀ u : Fin N × Fin N, x u.1 * eval t (f u.2) = x u.2 * eval t (f u.1)
def Bd : Prop := χ ≠ 0 ∧ subalgebraInProof Z k χ ∧ (a₀.IsHomogeneous e ∧ subalgebraInProof Z' k a₀) ∧ (∀ o, (a o).IsHomogeneous e ∧ subalgebraInProof Z' k (a o)) ∧ (∀ i, subalgebraInProof Z' k (f i)) ∧
  (∀ x t, RelativeInequalityAt G a₀ a x t → MatrixGeneralPositionCondition χ f x t) ∧ ∃ x t, RelativeInequalityAt G a₀ a x t ∧ ∃ i, eval t (f i) ≠ 0
def B2Impl : Prop := ∃ (a : Fin r → AddSubmonoidSubmoduleCarrier N ℂ) (f : Fin N → AddSubmonoidSubmoduleCarrier r ℂ), Bd Z Z' e k G χ a₀ a f
end

structure filterInProof_5 (Γ : EncArrTopEncData) {J : Γ.α → Type} [∀ z, subalgebraEnd_2 (J z)] {N : Γ.α → ℕ} (r e k : Γ.α → ℕ) (Z Z' : Γ.α → Set ℂ) (G : ∀ z, J z → AddSubmonoidSubmoduleCarrier (N z) ℂ) : Prop where
  t : PrimrecPrimrecRelCondition Γ J
  N : PrimrecPredEncCondition Γ N
  r : PrimrecPredEncCondition Γ r
  e : PrimrecPredEncCondition Γ e
  k : PrimrecPredEncCondition Γ k
  Z : TotalDegreeCondition Γ Z
  Z' : TotalDegreeCondition Γ Z'
  G : filterInProof Γ G

variable (K : SchemeBranchSmoothCurveIntegralData) (memSupportIffCoeffSum : MvPolynomialCoeffCondition) (pf : MatrixMvPolynomialCondition_4) {Γ Δ : EncArrTopEncData} {σ : Δ.α → Γ.α} {J : Γ.α → Type} [∀ z, subalgebraEnd_2 (J z)] {N r e k : Γ.α → ℕ} {Z Z' : Γ.α → Set ℂ} {G : ∀ z, J z → AddSubmonoidSubmoduleCarrier (N z) ℂ}
  {χ : ∀ z, AddSubmonoidSubmoduleCarrier (r z) ℂ} {a₀ : ∀ z, AddSubmonoidSubmoduleCarrier (N z) ℂ} {a : ∀ z, Fin (r z) → AddSubmonoidSubmoduleCarrier (N z) ℂ} {f : ∀ z, Fin (N z) → AddSubmonoidSubmoduleCarrier (r z) ℂ} {x : ∀ z, Fin (N z) → ℂ} {t : ∀ z, Fin (r z) → ℂ}
include K
theorem filterInProof_5.isPullbackSpec (h : filterInProof_5 Γ r e k Z Z' G) (w : EncPrimrecCondition Γ Δ σ) : filterInProof_5 Δ (fun b => r (σ b)) (fun b => e (σ b)) (fun b => k (σ b)) (fun b => Z (σ b)) (fun b => Z' (σ b)) fun b => G (σ b) :=
  ⟨pYImpl K w h.t, oneLtValuation K w h.N, oneLtValuation K w h.r, oneLtValuation K w h.e, oneLtValuation K w h.k, (pS K w h.Z :), (pS K w h.Z' :), (CardMvPolynomialCondition_2.morMvPolynomialGt K w h.G :)⟩
include memSupportIffCoeffSum in
theorem withLpEqStar (hN : PrimrecPredEncCondition Γ N) (hZImpl : TotalDegreeCondition Γ Z) (h : TotalDegreeMatrixCondition Γ a₀) (hk : PrimrecPredEncCondition Γ k) : (MatrixPderivGtNotAndCases Γ fun z => subalgebraInProof (Z z) (k z) (a₀ z)) ∧ (MatrixPderivGtNotAndCases Γ fun z => (a₀ z).IsHomogeneous (k z)) ∧ MatrixPderivGtNotAndCases Γ fun z => a₀ z = 0 :=
  ((memSupportIffCoeffSum.1 Γ _ (fractionRingSubring K hN)).2 Z a₀ k hZImpl h hk).2
include pf
theorem ev (hN : PrimrecPredEncCondition Γ N) (h : TotalDegreeMatrixCondition Γ a₀) (hx : MatrixMvPolynomialCondition Γ x) : matrixInProof_24 Γ fun z => eval (x z) (a₀ z) := ((pf.1 Γ _ (fractionRingSubring K hN)).2.2.1 a₀ a₀ h h).2.2.2.2 x hx
theorem evalNeZero_47 (h : filterInProof_5 Γ r e k Z Z' G) (hχ : TotalDegreeMatrixCondition Γ χ) (hf : filterInProof Γ f) (hx : MatrixMvPolynomialCondition Γ x) (ht : MatrixMvPolynomialCondition Γ t) : (MatrixPderivGtNotAndCases Γ fun z => MatrixGeneralPositionCondition (χ z) (f z) (x z) (t z)) ∧ MatrixPderivGtNotAndCases Γ fun z => ∃ i, eval (t z) (f z i) ≠ 0 := by
  have v : MatrixMvPolynomialCondition Γ fun z i => eval (t z) (f z i) := derivationSubmoduleSum K fun _ _ w _ hi => ev K pf (oneLtValuation K w h.r) (CardMvPolynomialCondition_2.natDegreeEqEval K w hf hi) (pV K w ht :)
  exact ⟨analyticAtGtPolynomial K (eq K (ev K pf h.r hχ ht) (tendstoAtTop K Γ)) (algebraicIndependentElim K (submoduleZMod_12 K (fractionRingSubring K h.N) (fractionRingSubring K h.N)) (Φ := fun z u => x z u.1 * eval (t z) (f z u.2) = x z u.2 * eval (t z) (f z u.1))
    fun _ _ w _ hu => eq K (evalGtIdentity K (pAImpl K w hx (derivationMatrixGt K hu).1 :) (pAImpl K w v (derivationMatrixGt K hu).2 :)) (evalGtIdentity K (pAImpl K w hx (derivationMatrixGt K hu).2 :) (pAImpl K w v (derivationMatrixGt K hu).1 :))),
    hFib.xiImpl K (fractionRingSubring K h.N) (Φ := fun z i => eval (t z) (f z i) ≠ 0) fun _ _ w _ hi => algebraMapNeZero K (pAImpl K w v hi :)⟩
variable [∀ z, Fintype (J z)]
theorem aevalIdentity_50 (h : filterInProof_5 Γ r e k Z Z' G) (h0 : TotalDegreeMatrixCondition Γ a₀) (ha : filterInProof Γ a) (hx : MatrixMvPolynomialCondition Γ x) (ht : MatrixMvPolynomialCondition Γ t) : MatrixPderivGtNotAndCases Γ fun z => RelativeInequalityAt (G z) (a₀ z) (a z) (x z) (t z) :=
  analyticAtGtPolynomial K (analyticAtGtPolynomial K (notAevalOneNeZero K (hFib.evalIff_4 K (fractionRingSubring K h.N) hx)) (algebraicIndependentElim K h.t (Φ := fun z j => eval (x z) (G z j) = 0) fun _ _ w _ hj =>
    eq K (ev K pf (oneLtValuation K w h.N) (CardMvPolynomialCondition_2.natDegreeEqEval K w h.G hj) (pV K w hx :)) (tendstoAtTop K _))) (analyticAtGtPolynomial K (algebraMapNeZero K (ev K pf h.N h0 hx))
      (algebraicIndependentElim K (fractionRingSubring K h.r) (Φ := fun z o => eval (x z) (a z o) = eval (x z) (a₀ z) * t z o) fun _ _ w _ ho =>
        eq K (ev K pf (oneLtValuation K w h.N) (CardMvPolynomialCondition_2.natDegreeEqEval K w ha ho) (pV K w hx :)) (evalGtIdentity K (idealMvPolynomial_4 K w (ev K pf h.N h0 hx) :) (pAImpl K w ht ho :))))
include memSupportIffCoeffSum
theorem valuationLePow (h : filterInProof_5 Γ r e k Z Z' G) (hχ : TotalDegreeMatrixCondition Γ χ) (h0 : TotalDegreeMatrixCondition Γ a₀) (ha : filterInProof Γ a) (hf : filterInProof Γ f) : MatrixPderivGtNotAndCases Γ fun z => Bd (Z z) (Z' z) (e z) (k z) (G z) (χ z) (a₀ z) (a z) (f z) := by
  have s4Impl := algebraicIndependentElim K (fractionRingSubring K h.r) (Φ := fun z o => (a z o).IsHomogeneous (e z) ∧ subalgebraInProof (Z' z) (k z) (a z o)) fun _ _ w _ ho =>
    analyticAtGtPolynomial K (withLpEqStar K memSupportIffCoeffSum (oneLtValuation K w h.N) (h.isPullbackSpec K w).Z' (CardMvPolynomialCondition_2.natDegreeEqEval K w ha ho) (oneLtValuation K w h.e)).2.1 (withLpEqStar K memSupportIffCoeffSum (oneLtValuation K w h.N) (h.isPullbackSpec K w).Z' (CardMvPolynomialCondition_2.natDegreeEqEval K w ha ho) (oneLtValuation K w h.k)).1
  have cardGt := algebraicIndependentElim K (fractionRingSubring K h.N) (Φ := fun z i => subalgebraInProof (Z' z) (k z) (f z i)) fun _ _ w _ hi => (withLpEqStar K memSupportIffCoeffSum (oneLtValuation K w h.r) (h.isPullbackSpec K w).Z' (CardMvPolynomialCondition_2.natDegreeEqEval K w hf hi) (oneLtValuation K w h.k)).1
  have synthInstanceCheckSynthOrder := avImpl K (fractionRingSubring K h.N) (Φ := fun z x => ∀ t, RelativeInequalityAt (G z) (a₀ z) (a z) x t → MatrixGeneralPositionCondition (χ z) (f z) x t) fun _ σ w x hx =>
    avImpl K (fractionRingSubring K (oneLtValuation K w h.r)) (Φ := fun b t => RelativeInequalityAt (G (σ b)) (a₀ (σ b)) (a (σ b)) (x b) t → MatrixGeneralPositionCondition (χ (σ b)) (f (σ b)) (x b) t) fun _ _ w' _ ht =>
      have m := renameEqCoeff K w w'
      integrableGtNorm K (aevalIdentity_50 K pf (h.isPullbackSpec K m) (pPImpl K m h0 :) (CardMvPolynomialCondition_2.morMvPolynomialGt K m ha :) (pV K w' hx :) ht) (evalNeZero_47 K pf (h.isPullbackSpec K m) (pPImpl K m hχ :) (CardMvPolynomialCondition_2.morMvPolynomialGt K m hf :) (pV K w' hx :) ht).1
  have valuationSubringMembership := nodeInProof K (fractionRingSubring K h.N) (Φ := fun z x => ∃ t, RelativeInequalityAt (G z) (a₀ z) (a z) x t ∧ ∃ i, eval t (f z i) ≠ 0) fun _ σ w x hx =>
    nodeInProof K (fractionRingSubring K (oneLtValuation K w h.r)) (Φ := fun b t => RelativeInequalityAt (G (σ b)) (a₀ (σ b)) (a (σ b)) (x b) t ∧ ∃ i, eval t (f (σ b) i) ≠ 0) fun _ _ w' _ ht =>
      have m := renameEqCoeff K w w'
      analyticAtGtPolynomial K (aevalIdentity_50 K pf (h.isPullbackSpec K m) (pPImpl K m h0 :) (CardMvPolynomialCondition_2.morMvPolynomialGt K m ha :) (pV K w' hx :) ht) (evalNeZero_47 K pf (h.isPullbackSpec K m) (pPImpl K m hχ :) (CardMvPolynomialCondition_2.morMvPolynomialGt K m hf :) (pV K w' hx :) ht).2
  have c := withLpEqStar K memSupportIffCoeffSum h.r h.Z hχ h.k
  have s := analyticAtGtPolynomial K (notAevalOneNeZero K c.2.2) (analyticAtGtPolynomial K c.1 (analyticAtGtPolynomial K (analyticAtGtPolynomial K (withLpEqStar K memSupportIffCoeffSum h.N h.Z' h0 h.e).2.1 (withLpEqStar K memSupportIffCoeffSum h.N h.Z' h0 h.k).1) (analyticAtGtPolynomial K s4Impl (analyticAtGtPolynomial K cardGt (analyticAtGtPolynomial K synthInstanceCheckSynthOrder valuationSubringMembership)))))
  exact s
theorem b2Impl (h : filterInProof_5 Γ r e k Z Z' G) (hχ : TotalDegreeMatrixCondition Γ χ) (h0 : TotalDegreeMatrixCondition Γ a₀) : MatrixPderivGtNotAndCases Γ fun z => B2Impl (Z z) (Z' z) (e z) (k z) (G z) (χ z) (a₀ z) := by
  have s := memSupportIffCoeffSum.2.2 Γ (fun z => Fin (r z)) (fractionRingSubring K h.r) N k (fun z a => ∃ f : Fin (N z) → AddSubmonoidSubmoduleCarrier (r z) ℂ, (∀ i, (f i).totalDegree ≤ k z) ∧
      Bd (Z z) (Z' z) (e z) (k z) (G z) (χ z) (a₀ z) a f) h.N h.k fun Δ σ a w ha =>
    memSupportIffCoeffSum.2.2 Δ (fun b => Fin (N (σ b))) (fractionRingSubring K (oneLtValuation K w h.N)) (fun b => r (σ b)) (fun b => k (σ b))
      (fun b f => Bd (Z (σ b)) (Z' (σ b)) (e (σ b)) (k (σ b)) (G (σ b)) (χ (σ b)) (a₀ (σ b)) (a b) f) (oneLtValuation K w h.r) (oneLtValuation K w h.k) fun _ _ _ w' hf =>
        valuationLePow K memSupportIffCoeffSum pf (h.isPullbackSpec K (renameEqCoeff K w w')) (pPImpl K (renameEqCoeff K w w') hχ :) (pPImpl K (renameEqCoeff K w w') h0 :) (CardMvPolynomialCondition_2.morMvPolynomialGt K w' ha :) hf
  exact continuousAtGt s fun z => ⟨fun ⟨a, f, u⟩ => ⟨a, fun o => (u.2.2.2.1 o).2.1, f, fun i => (u.2.2.2.2.1 i).1, u⟩, fun ⟨a, _, f, _, u⟩ => ⟨a, f, u⟩⟩
theorem b4Impl (h : filterInProof_5 Γ r e k Z Z' G) : MatrixPderivGtNotAndCases Γ fun z => ∃ (χ : AddSubmonoidSubmoduleCarrier (r z) ℂ) (a₀ : AddSubmonoidSubmoduleCarrier (N z) ℂ), B2Impl (Z z) (Z' z) (e z) (k z) (G z) χ a₀ := by
  have s := memSupportIffCoeffSum.2.2 Γ (fun _ => Unit) (unitGt K Γ) r k (fun z χ => ∃ a₀ : Unit → AddSubmonoidSubmoduleCarrier (N z) ℂ, (∀ i, (a₀ i).totalDegree ≤ k z) ∧
      B2Impl (Z z) (Z' z) (e z) (k z) (G z) (χ ()) (a₀ ())) h.r h.k fun Δ σ χ w hχ =>
    memSupportIffCoeffSum.2.2 Δ (fun _ => Unit) (unitGt K Δ) (fun b => N (σ b)) (fun b => k (σ b))
      (fun b a₀ => B2Impl (Z (σ b)) (Z' (σ b)) (e (σ b)) (k (σ b)) (G (σ b)) (χ b ()) (a₀ ())) (oneLtValuation K w h.N) (oneLtValuation K w h.k) fun Θ _ _ w' h0 =>
        b2Impl K memSupportIffCoeffSum pf (h.isPullbackSpec K (renameEqCoeff K w w')) (CardMvPolynomialCondition_2.natDegreeEqEval K w' hχ (supportEqUpdate Θ ()) :) (CardMvPolynomialCondition_2.morSelGt K h0 (supportEqUpdate Θ ()) :)
  exact continuousAtGt s fun z => ⟨fun ⟨χ, a₀, a, f, u⟩ => ⟨fun _ => χ, fun _ => u.2.1.1, fun _ => a₀, fun _ => u.2.2.1.2.1, a, f, u⟩, fun ⟨_, _, _, _, u⟩ => ⟨_, _, u⟩⟩
theorem rangeEqIdeal (mvPolynomialEqEval_2 : MatrixValCondition) {T p : Γ.α → ℕ} {y : ∀ z, Fin (T z) → ℂ} {τ : ∀ z, Fin (p z) → ℂ} (fromRowsEqMul : PrimrecPrimrecRelCondition Γ J) (hN : PrimrecPredEncCondition Γ N) (hr : PrimrecPredEncCondition Γ r) (hk : PrimrecPredEncCondition Γ k) (hT : PrimrecPredEncCondition Γ T) (hp : PrimrecPredEncCondition Γ p)
    (hG : filterInProof Γ G) (hy : MatrixMvPolynomialCondition Γ y) (hτ : MatrixMvPolynomialCondition Γ τ) : MatrixPderivGtNotAndCases Γ fun z => ∃ e ≤ k z, ∃ (χ : AddSubmonoidSubmoduleCarrier (r z) ℂ) (a₀ : AddSubmonoidSubmoduleCarrier (N z) ℂ),
      B2Impl {s | EffectiveFormImpl.Val (k z) (τ z) s} {s | AlgImpl (k z) (y z) s} e (k z) (G z) χ a₀ := by
  have h : filterInProof_5 Γ r k k (fun z => {s | EffectiveFormImpl.Val (k z) (τ z) s}) (fun z => {s | AlgImpl (k z) (y z) s}) G := ⟨fromRowsEqMul, hN, hr, hk, hk,
    euclideanSpace.aevalIdentity_14 K (Z := fun z => {s | EffectiveFormImpl.Val (k z) (τ z) s}) fun Δ _ w c hc => ((mvPolynomialEqEval_2 Δ _ (pYImpl K w (fractionRingSubring K hp) :) _ _ c (oneLtValuation K w hk :) (pV K w hτ :) hc).1 :),
    euclideanSpace.aevalIdentity_14 K (Z := fun z => {s | AlgImpl (k z) (y z) s}) fun Δ _ w c hc => ((mvPolynomialEqEval_2 Δ _ (pYImpl K w (fractionRingSubring K hT) :) _ _ c (oneLtValuation K w hk :) (pV K w hy :) hc).2.2 :), hG⟩
  exact bddSigmaLe K hk (Φ := fun z e => ∃ (χ : AddSubmonoidSubmoduleCarrier (r z) ℂ) (a₀ : AddSubmonoidSubmoduleCarrier (N z) ℂ), B2Impl {s | EffectiveFormImpl.Val (k z) (τ z) s} {s | AlgImpl (k z) (y z) s} e (k z) (G z) χ a₀) fun _ _ w _ he =>
    have h' := h.isPullbackSpec K w
    b4Impl K memSupportIffCoeffSum pf ⟨h'.t, h'.N, h'.r, he, h'.k, h'.Z, h'.Z', h'.G⟩

end ProjectiveVarieties.C.hscalarImpl
