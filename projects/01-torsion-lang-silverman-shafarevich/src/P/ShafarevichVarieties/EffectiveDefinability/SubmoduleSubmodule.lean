import P.ShafarevichVarieties.EffectiveDefinability.SubmonoidCondition
import P.ShafarevichVarieties.EffectiveDefinability.MorNotForallNot
set_option autoImplicit false
noncomputable section
namespace EffectiveDefinability.WMorTheory
open MvPolynomial DynamicalSetting ErgodicHeights.A EffectiveDefinability.subalgebraInProof_5 EffectiveDefinability.mvPolynomialDistBound
def submoduleSubmodule_2 (Γ : EncArrTopEncData) {ι κ : Γ.α → Type} [∀ a, subalgebraEnd_2 (ι a)] [∀ a, subalgebraEnd_2 (κ a)] (π : ∀ a, κ a → valuationSubringInProof (ι a)) : Prop := TotalDegreeMatrixCondition (Γ.ixImpl κ) fun z => π z.1 z.2
section
variable (K : SchemeBranchSmoothCurveIntegralData) {Γ Δ : EncArrTopEncData} {ι κ : Γ.α → Type} [∀ a, subalgebraEnd_2 (ι a)] [∀ a, subalgebraEnd_2 (κ a)] {F : Γ.α → ℂ} {n r : Γ.α → ℕ}
  {x : ∀ a, ι a → ℂ} {A : ∀ a, valuationSubringInProof (ι a)} {π : ∀ a, κ a → valuationSubringInProof (ι a)} {S U : ∀ a, Set (ι a → ℂ)}
include K

theorem submoduleSubmoduleGt_4 {σ : Δ.α → Γ.α} (m : EncPrimrecCondition Γ Δ σ) (h : submoduleSubmodule_2 Γ π) : submoduleSubmodule_2 Δ fun b => π (σ b) :=
  have h : TotalDegreeMatrixCondition (Γ.ixImpl κ) fun z => π z.1 z.2 := h
  (NotForallNotIffDefTheory.pPImpl K (((K.mor Γ κ).2.2.2.2.2 _ _ (NotForallNotIffDefTheory.matrixInProof_8 K m (NotForallNotIffDefTheory.sigmaInProof_2 K Δ fun b => κ (σ b)))).2.1 _ (NotForallNotIffDefTheory.morMatrixGt K Δ fun b => κ (σ b))) h :)
theorem succPos (Γ : EncArrTopEncData) : matrixInProof_24 (Γ.comapIffValuation_3 fun _ => Unit) fun z => z.2 () := (NotForallNotIffDefTheory.polynomialInProof K (NotForallNotIffDefTheory.valueEqZero_36 K Γ fun _ => Unit) (NotForallNotIffDefTheory.supportEqUpdate _ ()) :)
theorem matrixGt_24 {Φ : Γ.α → ℂ → Prop} (h : MatrixPderivGtNotAndCases (Γ.comapIffValuation_3 fun _ => Unit) fun z => Φ z.1 (z.2 ())) : MatrixPderivGtNotAndCases Γ fun a => ∀ c, Φ a c :=
  NotForallNotIffDefTheory.continuousAtGt (NotForallNotIffDefTheory.natNatGtGt K (NotForallNotIffDefTheory.unitGt K Γ) h) fun _ => ⟨fun o _ => o _, fun o c => o fun _ => c⟩
theorem inlGt_13 (h : matrixInProof_24 Γ F) (h' : MatrixMvPolynomialCondition Γ x) : MatrixMvPolynomialCondition Γ fun a => F a • x a := (NotForallNotIffDefTheory.evalGtIdentity K (NotForallNotIffDefTheory.idealMvPolynomial_4 K (NotForallNotIffDefTheory.sigmaInProof_2 K Γ ι) h) h' :)
theorem polynomialMvPolynomial_3 {p : ∀ a, ι a ⊕ κ a → ℂ} (h : MatrixMvPolynomialCondition Γ p) : MatrixMvPolynomialCondition Γ fun a => p a ∘ .inl :=
  (NotForallNotIffDefTheory.pAImpl K (NotForallNotIffDefTheory.sigmaInProof_2 K Γ ι) h ((K.mulEqPow_2 (Γ.ixImpl ι) (fun z => ι z.1) (fun z => κ z.1) fun _ => 0).2.2.2.2.2.2.1 _ (NotForallNotIffDefTheory.morMatrixGt K Γ ι)).2.1 :)
theorem inrGt_3 {p : ∀ a, ι a ⊕ κ a → ℂ} (h : MatrixMvPolynomialCondition Γ p) : MatrixMvPolynomialCondition Γ fun a => p a ∘ .inr :=
  (NotForallNotIffDefTheory.pAImpl K (NotForallNotIffDefTheory.sigmaInProof_2 K Γ κ) h ((K.mulEqPow_2 (Γ.ixImpl κ) (fun z => κ z.1) (fun z => ι z.1) fun _ => 0).2.2.2.2.2.2.1 _ (NotForallNotIffDefTheory.morMatrixGt K Γ κ)).2.2.1 :)
theorem derivationGtGt_2 (h : PrimrecPrimrecRelCondition Γ ι) (h' : PrimrecPrimrecRelCondition Γ κ) : PrimrecPrimrecRelCondition Γ fun a => ι a ⊕ κ a := (((K.mulEqPow_2 Γ ι κ fun _ => 0).2.2.1 h).2.2 h').2

variable [∀ a, Fintype (ι a)] (t : PrimrecPrimrecRelCondition Γ ι)
include t
theorem elimGt {y : ∀ a, κ a → ℂ} (h : MatrixMvPolynomialCondition Γ x) (h' : MatrixMvPolynomialCondition Γ y) : MatrixMvPolynomialCondition Γ fun a => Sum.elim (x a) (y a) := (K.matrixGtCoeff.2.2.2 Γ ι t x h).2.2.2.1 κ y h'
theorem valueNeZero_500 (h : MatrixMvPolynomialCondition Γ x) : MatrixPderivGtNotAndCases Γ fun a => x a ≠ 0 := NotForallNotIffDefTheory.notAevalOneNeZero K (NotForallNotIffDefTheory.comapIffValuation_10 K t h (y := fun _ => 0) (NotForallNotIffDefTheory.tendstoAtTop K _))
theorem aevalEqEval_4 (h : submoduleSubmodule_2 Γ π) (h' : MatrixMvPolynomialCondition Γ x) : MatrixMvPolynomialCondition Γ fun a => ev (π a) (x a) :=
  have h : TotalDegreeMatrixCondition (Γ.ixImpl κ) fun z => π z.1 z.2 := h
  (NotForallNotIffDefTheory.aevalEqEval K (NotForallNotIffDefTheory.pYImpl K (NotForallNotIffDefTheory.sigmaInProof_2 K Γ κ) t) h (NotForallNotIffDefTheory.pV K (NotForallNotIffDefTheory.sigmaInProof_2 K Γ κ) h') :)
theorem evalIffAeval_2 (h : submoduleSubmodule_2 Γ π) : MatrixMvPolynomialCondition (Γ.comapIffValuation_3 ι) fun z => ev (π z.1) z.2 :=
  aevalEqEval_4 K (π := fun z : (Γ.comapIffValuation_3 ι).α => π z.1) (NotForallNotIffDefTheory.pYImpl K (NotForallNotIffDefTheory.sigmaInProof K Γ ι) t) (submoduleSubmoduleGt_4 K (NotForallNotIffDefTheory.sigmaInProof K Γ ι) h) (NotForallNotIffDefTheory.valueEqZero_36 K Γ ι)
theorem valueNeZero_535 (h : TotalDegreeMatrixCondition Γ A) : MatrixPderivGtNotAndCases Γ fun a => A a ≠ 0 :=
  NotForallNotIffDefTheory.notAevalOneNeZero K (NotForallNotIffDefTheory.continuousAtGt (NotForallNotIffDefTheory.natNatGtGt K t (NotForallNotIffDefTheory.eq K h.2 (NotForallNotIffDefTheory.tendstoAtTop K _))) fun a => ⟨fun o y => by rw [o, map_zero], fun o => MvPolynomial.funext fun y => (o y).trans (map_zero _).symm⟩)
variable (E : SubalgebraEndCondition_3)
include E
theorem expBound_6 (hn : PrimrecPredEncCondition Γ n) (Φ : ∀ a, valuationSubringInProof (ι a) → Prop) (h : ∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ P : ∀ b, valuationSubringInProof (ι (σ b)), TotalDegreeMatrixCondition Δ P → MatrixPderivGtNotAndCases Δ fun b => Φ (σ b) (P b)) :
    MatrixPderivGtNotAndCases Γ fun a => ∃ P : valuationSubringInProof (ι a), P.totalDegree ≤ n a ∧ Φ a P :=
  NotForallNotIffDefTheory.continuousAtGt ((E K Γ ι t n hn).2.1 (fun _ => Unit) (fun a P => Φ a (P ())) (NotForallNotIffDefTheory.unitGt K Γ) fun Δ σ m P hP => h Δ σ m _
    (NotForallNotIffDefTheory.pPImpl K (((K.mor Δ fun _ => Unit).2.2.2.2.2 Δ id (K.mor Δ fun _ => Unit).1).2.1 (fun _ => ()) (NotForallNotIffDefTheory.supportEqUpdate Δ ())) hP :))
    fun _ => ⟨fun ⟨P, a, b⟩ => ⟨fun _ => P, fun _ => a, b⟩, fun ⟨P, a, b⟩ => ⟨P (), a (), b⟩⟩

theorem totalDegreeLeAeval (hn : PrimrecPredEncCondition Γ n) (hr : PrimrecPredEncCondition Γ r) (hS : mvPolynomialInProof_2 Γ S) : MatrixPderivGtNotAndCases Γ fun a => ValuationSubringTotalDegreeCondition_2 (n a) (r a) (S a) := by
  refine NotForallNotIffDefTheory.continuousAtGt (NotForallNotIffDefTheory.notAevalOneNeZero K ((E K Γ ι t _ (NotForallNotIffDefTheory.supportEqUpdate Γ 1)).2.1 (fun a => Fin (r a)) (fun a π => ¬ ∃ A : valuationSubringInProof (Fin (r a)), A.totalDegree ≤ n a ∧ A ≠ 0 ∧ ∀ x ∈ S a, eval (ev π x) A = 0)
    (NotForallNotIffDefTheory.fractionRingSubring K hr :) fun Δ σ m π hπ => NotForallNotIffDefTheory.notAevalOneNeZero K (expBound_6 K (NotForallNotIffDefTheory.pYImpl K m (NotForallNotIffDefTheory.fractionRingSubring K hr :) :) E (NotForallNotIffDefTheory.sumInProof K m hn :) (fun b A => A ≠ 0 ∧ ∀ x ∈ S (σ b), eval (ev (π b) x) A = 0) fun Θ τ m' A hA => ?_)))
    fun a => ⟨fun h ⟨π, a, b⟩ => b ((h π a).imp fun _ o => ⟨o.2.1, o.1, o.2.2⟩), fun h π a => by_contra fun b => h ⟨π, a, fun ⟨A, o⟩ => b ⟨A, o.2.1, o.1, o.2.2⟩⟩⟩
  replace hπ : submoduleSubmodule_2 Δ π := hπ
  have tFImpl := NotForallNotIffDefTheory.pYImpl K m' (NotForallNotIffDefTheory.pYImpl K m (NotForallNotIffDefTheory.fractionRingSubring K hr :) :)
  have basicOpenInProof := NotForallNotIffDefTheory.pYImpl K m' (NotForallNotIffDefTheory.pYImpl K m t :)
  have w := NotForallNotIffDefTheory.sigmaInProof K Θ fun c => ι (σ (τ c))
  exact (NotForallNotIffDefTheory.analyticAtGtPolynomial K (valueNeZero_535 K tFImpl hA) (NotForallNotIffDefTheory.natNatGtGt K basicOpenInProof (NotForallNotIffDefTheory.integrableGtNorm K (NotForallNotIffDefTheory.pS K m' (NotForallNotIffDefTheory.pS K m hS :) :) (NotForallNotIffDefTheory.eq K (NotForallNotIffDefTheory.aevalEqEval K (NotForallNotIffDefTheory.pYImpl K w tFImpl :) (NotForallNotIffDefTheory.pPImpl K w hA :) (evalIffAeval_2 K basicOpenInProof (submoduleSubmoduleGt_4 K m' hπ :) :) :) (NotForallNotIffDefTheory.tendstoAtTop K _)))) :)

theorem tIdentity_13 (hn : PrimrecPredEncCondition Γ n) (hr : PrimrecPredEncCondition Γ r) (hS : mvPolynomialInProof_2 Γ S) : MatrixPderivGtNotAndCases Γ fun a => ValuationSubringTotalDegreeCondition (n a) (r a) (S a) := by
  refine NotForallNotIffDefTheory.continuousAtGt ((E K Γ ι t _ (NotForallNotIffDefTheory.supportEqUpdate Γ 1)).2.1 (fun a => Fin (r a)) (fun a π => ∃ A : valuationSubringInProof (Fin (r a)), A.totalDegree ≤ n a ∧ A ≠ 0 ∧ ∀ u, eval u A ≠ 0 → ∃ x ∈ S a, ev π x = u)
    (NotForallNotIffDefTheory.fractionRingSubring K hr :) fun Δ σ m π hπ => expBound_6 K (NotForallNotIffDefTheory.pYImpl K m (NotForallNotIffDefTheory.fractionRingSubring K hr :) :) E (NotForallNotIffDefTheory.sumInProof K m hn :) (fun b A => A ≠ 0 ∧ ∀ u, eval u A ≠ 0 → ∃ x ∈ S (σ b), ev (π b) x = u) fun Θ τ m' A hA => ?_)
    fun a => ⟨fun ⟨π, B, a, b, c, d⟩ => ⟨π, a, B, c, b, d⟩, fun ⟨π, a, B, c, b, d⟩ => ⟨π, B, a, b, c, d⟩⟩
  replace hπ : submoduleSubmodule_2 Δ π := hπ
  have tFImpl := NotForallNotIffDefTheory.pYImpl K m' (NotForallNotIffDefTheory.pYImpl K m (NotForallNotIffDefTheory.fractionRingSubring K hr :) :)
  have w := NotForallNotIffDefTheory.sigmaInProof K Θ fun c => Fin (r (σ (τ c)))
  have basicOpenInProof := NotForallNotIffDefTheory.pYImpl K w (NotForallNotIffDefTheory.pYImpl K m' (NotForallNotIffDefTheory.pYImpl K m t :) :)
  have w' := NotForallNotIffDefTheory.sigmaInProof K (Θ.comapIffValuation_3 fun c => Fin (r (σ (τ c)))) fun c => ι (σ (τ c.1))
  exact (NotForallNotIffDefTheory.analyticAtGtPolynomial K (valueNeZero_535 K tFImpl hA) (NotForallNotIffDefTheory.natNatGtGt K tFImpl (NotForallNotIffDefTheory.integrableGtNorm K (NotForallNotIffDefTheory.notAevalOneNeZero K (NotForallNotIffDefTheory.eq K hA.2 (NotForallNotIffDefTheory.tendstoAtTop K _))) (NotForallNotIffDefTheory.normIdentity_5 K basicOpenInProof (NotForallNotIffDefTheory.analyticAtGtPolynomial K (NotForallNotIffDefTheory.pS K w (NotForallNotIffDefTheory.pS K m' (NotForallNotIffDefTheory.pS K m hS :) :) :)
    (NotForallNotIffDefTheory.comapIffValuation_10 K (NotForallNotIffDefTheory.pYImpl K w' (NotForallNotIffDefTheory.pYImpl K w tFImpl :) :) (evalIffAeval_2 K basicOpenInProof (submoduleSubmoduleGt_4 K w (submoduleSubmoduleGt_4 K m' hπ :) :) :) (NotForallNotIffDefTheory.pV K w' (NotForallNotIffDefTheory.valueEqZero_36 K Θ fun c => Fin (r (σ (τ c)))) :) :))))) :)

theorem vanishingIdealEqIdeal (hn : PrimrecPredEncCondition Γ n) (hS : mvPolynomialInProof_2 Γ S) : MatrixPderivGtNotAndCases Γ fun a => MvPolynomialEvalCondition_6 (n a) (S a) := by
  refine (E K Γ ι t n hn).1 _ fun Δ σ m r hr => (E K Δ _ (NotForallNotIffDefTheory.pYImpl K m t :) _ (NotForallNotIffDefTheory.sumInProof K m hn :)).1 (fun b a => ValuationSubringTotalDegreeCondition (n (σ b)) (r b) (S (σ b)) ∧ ValuationSubringTotalDegreeCondition_2 a (r b + 1) (S (σ b)) ∧
    ∀ A : valuationSubringInProof (ι (σ b)), A.totalDegree ≤ a → (∀ x ∈ S (σ b), eval x A = 0) ∨ ValuationSubringTotalDegreeCondition_2 (n (σ b)) (r b) {x ∈ S (σ b) | eval x A = 0}) fun Θ τ m' a ha => ?_
  have basicOpenInProof := NotForallNotIffDefTheory.pYImpl K m' (NotForallNotIffDefTheory.pYImpl K m t :)
  have h1 := NotForallNotIffDefTheory.sumInProof K m' (NotForallNotIffDefTheory.sumInProof K m hn :)
  have h2 := NotForallNotIffDefTheory.sumInProof K m' hr
  have h3 := NotForallNotIffDefTheory.pS K m' (NotForallNotIffDefTheory.pS K m hS :)
  refine NotForallNotIffDefTheory.analyticAtGtPolynomial K (tIdentity_13 K basicOpenInProof E h1 h2 h3) (NotForallNotIffDefTheory.analyticAtGtPolynomial K (totalDegreeLeAeval K basicOpenInProof E ha (NotForallNotIffDefTheory.addGt_3 K h2 (NotForallNotIffDefTheory.supportEqUpdate Θ 1) :) h3) (NotForallNotIffDefTheory.continuousAtGt (NotForallNotIffDefTheory.notAevalOneNeZero K (expBound_6 K basicOpenInProof E ha
    (fun c A => ¬ ((∀ x ∈ S (σ (τ c)), eval x A = 0) ∨ ValuationSubringTotalDegreeCondition_2 (n (σ (τ c))) (r (τ c)) {x ∈ S (σ (τ c)) | eval x A = 0})) fun Ξ ρ m'' A hA => ?_))
    fun _ => ⟨fun h ⟨A, a, b⟩ => b (h A a), fun h A a => by_contra fun b => h ⟨A, a, b⟩⟩))
  have z := NotForallNotIffDefTheory.eq K hA.2 (NotForallNotIffDefTheory.tendstoAtTop K _)
  exact (NotForallNotIffDefTheory.notAevalOneNeZero K (NotForallNotIffDefTheory.tautoIffDefGt K (NotForallNotIffDefTheory.natNatGtGt K (NotForallNotIffDefTheory.pYImpl K m'' basicOpenInProof :) (NotForallNotIffDefTheory.integrableGtNorm K (NotForallNotIffDefTheory.pS K m'' h3 :) z)) (totalDegreeLeAeval K (S := fun c => {x ∈ S (σ (τ (ρ c))) | eval x (A c) = 0}) (NotForallNotIffDefTheory.pYImpl K m'' basicOpenInProof :) E (NotForallNotIffDefTheory.sumInProof K m'' h1 :) (NotForallNotIffDefTheory.sumInProof K m'' h2 :)
    (NotForallNotIffDefTheory.analyticAtGtPolynomial K (NotForallNotIffDefTheory.pS K m'' h3 :) z :))) :)

theorem integralBound (hn : PrimrecPredEncCondition Γ n) (hU : mvPolynomialInProof_2 Γ U) (hS : mvPolynomialInProof_2 Γ S) : MatrixPderivGtNotAndCases Γ fun a => CsImpl (n a) (U a) (S a) := by
  refine (E K Γ ι t n hn).2.1 (fun a => Fin (n a)) (fun a A => S a = {x ∈ U a | ∀ i, eval x (A i) = 0}) (NotForallNotIffDefTheory.fractionRingSubring K hn :) fun Δ σ m A hA => ?_
  replace hA : submoduleSubmodule_2 Δ A := hA
  have basicOpenInProof := NotForallNotIffDefTheory.pYImpl K m t
  exact NotForallNotIffDefTheory.continuousAtGt (NotForallNotIffDefTheory.natNatGtGt K basicOpenInProof (NotForallNotIffDefTheory.iffIffDefMatrix K (NotForallNotIffDefTheory.pS K m hS :) (NotForallNotIffDefTheory.analyticAtGtPolynomial K (NotForallNotIffDefTheory.pS K m hU :) (NotForallNotIffDefTheory.natGt K (NotForallNotIffDefTheory.pYImpl K (NotForallNotIffDefTheory.sigmaInProof K Δ fun b => ι (σ b)) (NotForallNotIffDefTheory.pYImpl K m (NotForallNotIffDefTheory.fractionRingSubring K hn :) :) :) (NotForallNotIffDefTheory.eq K (evalIffAeval_2 K basicOpenInProof hA :) (NotForallNotIffDefTheory.tendstoAtTop K _))))) :)
    fun _ => Set.ext_iff
end

theorem integralBoundMatrixGt (E : SubalgebraEndCondition_3) : MvPolynomialCondition_34 := by
  refine fun K => ⟨fun Γ ι _ _ t n U Z hn hU hZImpl => ⟨integralBound K t E hn hU hZImpl, vanishingIdealEqIdeal K t E hn hZImpl⟩, fun Γ n N M hn hN hM => ?_⟩
  have matrixGt_3 := NotForallNotIffDefTheory.fractionRingSubring K (NotForallNotIffDefTheory.addGt_3 K hN (NotForallNotIffDefTheory.supportEqUpdate Γ 1) :)
  have lamGt_4 := NotForallNotIffDefTheory.fractionRingSubring K (NotForallNotIffDefTheory.addGt_3 K hM (NotForallNotIffDefTheory.supportEqUpdate Γ 1) :)
  have mvPowerSeries_4 := derivationGtGt_2 K matrixGt_3 lamGt_4
  have w := NotForallNotIffDefTheory.sigmaInProof K Γ fun a => Fin (N a + 1) ⊕ Fin (M a + 1)
  have v := NotForallNotIffDefTheory.valueEqZero_36 K Γ fun a => Fin (N a + 1) ⊕ Fin (M a + 1)
  have pr : mvPolynomialInProof_2 Γ fun a => mvPolynomialLeCard ℂ (N a) (M a) := (NotForallNotIffDefTheory.analyticAtGtPolynomial K (valueNeZero_500 K (NotForallNotIffDefTheory.pYImpl K w matrixGt_3 :) (polynomialMvPolynomial_3 K v :)) (valueNeZero_500 K (NotForallNotIffDefTheory.pYImpl K w lamGt_4 :) (inrGt_3 K v :)) :)
  refine ⟨fun Z hZImpl => ?_, pr, fun Z hZImpl => ?_⟩
  · have w := NotForallNotIffDefTheory.sigmaInProof K Γ fun a => Fin (N a + 1)
    have v := NotForallNotIffDefTheory.valueEqZero_36 K Γ fun a => Fin (N a + 1)
    have w' := NotForallNotIffDefTheory.sigmaInProof K (Γ.comapIffValuation_3 fun a => Fin (N a + 1)) fun _ => Unit
    have u := succPos K (Γ.comapIffValuation_3 fun a => Fin (N a + 1))
    exact (NotForallNotIffDefTheory.analyticAtGtPolynomial K (integralBound K (U := fun a => ({x | x ≠ 0} : Set (Fin (N a + 1) → ℂ))) matrixGt_3 E hn (valueNeZero_500 K (NotForallNotIffDefTheory.pYImpl K w matrixGt_3 :) v :) hZImpl) (NotForallNotIffDefTheory.analyticAtGtPolynomial K (vanishingIdealEqIdeal K matrixGt_3 E hn hZImpl) (NotForallNotIffDefTheory.natNatGtGt K matrixGt_3 (NotForallNotIffDefTheory.integrableGtNorm K hZImpl
      (matrixGt_24 K (Γ := Γ.comapIffValuation_3 fun a => Fin (N a + 1)) (Φ := fun z c => c ≠ 0 → c • z.2 ∈ Z z.1) (NotForallNotIffDefTheory.integrableGtNorm K (NotForallNotIffDefTheory.notAevalOneNeZero K (NotForallNotIffDefTheory.eq K u (NotForallNotIffDefTheory.tendstoAtTop K _))) (NotForallNotIffDefTheory.zModIff K (NotForallNotIffDefTheory.pYImpl K w' (NotForallNotIffDefTheory.pYImpl K w matrixGt_3 :) :) (NotForallNotIffDefTheory.pS K w' (NotForallNotIffDefTheory.pS K w hZImpl :) :) (inlGt_13 K u (NotForallNotIffDefTheory.pV K w' v :) :) :) :))))) :)
  · have w' := NotForallNotIffDefTheory.sigmaInProof K (Γ.comapIffValuation_3 fun a => Fin (N a + 1) ⊕ Fin (M a + 1)) fun _ => Unit
    have w'' := NotForallNotIffDefTheory.sigmaInProof K ((Γ.comapIffValuation_3 fun a => Fin (N a + 1) ⊕ Fin (M a + 1)).comapIffValuation_3 fun _ => Unit) fun _ => Unit
    have u := NotForallNotIffDefTheory.idealMvPolynomial_4 K w'' (succPos K _)
    have u' := succPos K ((Γ.comapIffValuation_3 fun a => Fin (N a + 1) ⊕ Fin (M a + 1)).comapIffValuation_3 fun _ => Unit)
    have v' := NotForallNotIffDefTheory.pV K w'' (NotForallNotIffDefTheory.pV K w' v :)
    have k := NotForallNotIffDefTheory.integrableGtNorm K (NotForallNotIffDefTheory.notAevalOneNeZero K (NotForallNotIffDefTheory.eq K u (NotForallNotIffDefTheory.tendstoAtTop K _))) (NotForallNotIffDefTheory.integrableGtNorm K (NotForallNotIffDefTheory.notAevalOneNeZero K (NotForallNotIffDefTheory.eq K u' (NotForallNotIffDefTheory.tendstoAtTop K _))) (NotForallNotIffDefTheory.zModIff K (NotForallNotIffDefTheory.pYImpl K w'' (NotForallNotIffDefTheory.pYImpl K w' (NotForallNotIffDefTheory.pYImpl K w mvPowerSeries_4 :) :) :) (NotForallNotIffDefTheory.pS K w'' (NotForallNotIffDefTheory.pS K w' (NotForallNotIffDefTheory.pS K w hZImpl :) :) :)
      (elimGt K (NotForallNotIffDefTheory.pYImpl K w'' (NotForallNotIffDefTheory.pYImpl K w' (NotForallNotIffDefTheory.pYImpl K w matrixGt_3 :) :) :) (inlGt_13 K u (polynomialMvPolynomial_3 K v' :) :) (inlGt_13 K u' (inrGt_3 K v' :) :) :) :))
    exact (NotForallNotIffDefTheory.analyticAtGtPolynomial K (integralBound K mvPowerSeries_4 E hn pr hZImpl) (NotForallNotIffDefTheory.analyticAtGtPolynomial K (vanishingIdealEqIdeal K mvPowerSeries_4 E hn hZImpl) (NotForallNotIffDefTheory.natNatGtGt K mvPowerSeries_4 (NotForallNotIffDefTheory.integrableGtNorm K hZImpl
      (matrixGt_24 K (Γ := Γ.comapIffValuation_3 fun a => Fin (N a + 1) ⊕ Fin (M a + 1)) (Φ := fun z s => ∀ t : ℂ, s ≠ 0 → t ≠ 0 → Sum.elim (s • (z.2 ∘ .inl)) (t • (z.2 ∘ .inr)) ∈ Z z.1)
        (matrixGt_24 K (Γ := (Γ.comapIffValuation_3 fun a => Fin (N a + 1) ⊕ Fin (M a + 1)).comapIffValuation_3 fun _ => Unit) (Φ := fun z t => z.2 () ≠ 0 → t ≠ 0 → Sum.elim (z.2 () • (z.1.2 ∘ .inl)) (t • (z.1.2 ∘ .inr)) ∈ Z z.1.1) k))))) :)

end EffectiveDefinability.WMorTheory
