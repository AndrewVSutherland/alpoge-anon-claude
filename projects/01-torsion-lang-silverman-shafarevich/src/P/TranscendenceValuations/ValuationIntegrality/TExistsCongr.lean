import P.TranscendenceValuations.ValuationIntegrality.OverValuation
import P.ShafarevichVarieties.ComputableHeightBounds.MPderiv
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace UniformPoints.TExistsCongrTheory
open MvPolynomial EffectiveDefinability.subalgebraInProof_5 SmoothHypersurfaces.EffectiveFormImpl.BddSigmaTheory

section uniformMordellCountSharpEqRoot
variable {ι κ ν : Type} [Fintype κ] (P : MvPolynomial ι ℂ) (A : κ → MvPolynomial ι ℂ) (Q : Option ι → MvPolynomial κ ℂ)
  (F : κ × ν → MvPolynomial κ ℂ)
def submoduleInProof_146 (z : ι → ℂ) (c : κ) (q : κ → ℂ) : Prop := eval z P = 0 ∧ eval z (A c) ≠ 0 ∧ ∀ i, eval z (A c) * q i = eval z (A i)
def R1Impl (o : κ) : Prop := ∃ z q, submoduleInProof_146 P A z o q ∧ (∀ i, q i ≠ 0) ∧ eval q (Q none) ≠ 0
def R2Impl (o : κ) : Prop := ∀ z q, submoduleInProof_146 P A z o q → ∀ i, eval q (Q (some i)) = z i * eval q (Q none)
def EvalSubmoduleCondition (c : κ) (q : κ → ℂ) : Prop := ∀ l, eval q (F (c, l)) = 0
def SubmoduleEvalCondition : Prop := ∀ z c q, submoduleInProof_146 P A z c q → EvalSubmoduleCondition F c q
def EvalPderivCondition (c : κ) (q w : κ → ℂ) : Prop := ∀ l, ∑ i, w i * eval q (pderiv i (F (c, l))) = 0
def matrixInProof_55 (n : ℕ) (c : κ) (q : κ → ℂ) : Prop := ∃ J : Fin n → κ, ∀ w : κ → ℂ, EvalPderivCondition F c q w → (∀ j, w (J j) = 0) → w = 0
def MatrixMvPolynomialCondition_3 (n : ℕ) : Prop := ∀ c q, EvalSubmoduleCondition F c q → matrixInProof_55 F n c q
def MvPolynomialTotalDegreeCondition_10 (ν : Type) (b n : ℕ) (o : κ) : Prop := (∃ Q : Option ι → MvPolynomial κ ℂ, (∀ j, (Q j).totalDegree ≤ b) ∧ R1Impl P A Q o ∧ R2Impl P A Q o) ∧
  ∃ F : κ × ν → MvPolynomial κ ℂ, (∀ j, (F j).totalDegree ≤ b) ∧ SubmoduleEvalCondition P A F ∧ MatrixMvPolynomialCondition_3 F n
def AlgebraicNumbersProjCondition (ν : Type) (b n : ℕ) (o : κ) : Prop := ∃ A : κ → MvPolynomial ι ℂ, (∀ j, (A j).totalDegree ≤ b) ∧ MvPolynomialTotalDegreeCondition_10 P A ν b n o
end uniformMordellCountSharpEqRoot

theorem submoduleIffToR (b n : ℕ) (P : MvPolynomial (Fin (n + 1)) ℂ) : (∃ M ≤ b, AlgebraicNumbersProjCondition P (Fin b) b n (0 : Fin (M + 1))) ↔ ValuationSubringOverCondition b P :=
  exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ =>
    ⟨fun ⟨h1, ⟨Q, h2, r1, r2⟩, F, h3, addBound, zMod_4⟩ => ⟨Q, fun c l => F (c, l), h1, h2, fun c l => h3 (c, l), r1, r2, addBound,
      fun c q h => (zMod_4 c q h).imp fun _ g w u v => g w u (congrFun v)⟩,
    fun ⟨Q, F, h1, h2, h3, r1, r2, addBound, zMod_4⟩ => ⟨h1, ⟨Q, h2, r1, r2⟩, fun p => F p.1 p.2, fun p => h3 p.1 p.2, addBound,
      fun c q h => (zMod_4 c q h).imp fun _ g w u v => g w u (_root_.funext v)⟩⟩

def filterInProof (Γ : EncArrTopEncData) {ι κ : Γ.α → Type} [∀ a, subalgebraEnd_2 (ι a)] [∀ a, subalgebraEnd_2 (κ a)] (A : ∀ a, κ a → MvPolynomial (ι a) ℂ) : Prop :=
  TotalDegreeMatrixCondition (Γ.ixImpl κ) (ι := fun z => ι z.1) fun z => A z.1 z.2

variable {Γ : EncArrTopEncData} {ι κ ν : Γ.α → Type} [∀ a, subalgebraEnd_2 (ι a)] [∀ a, subalgebraEnd_2 (κ a)] [∀ a, subalgebraEnd_2 (ν a)] [∀ a, Fintype (ι a)] [∀ a, Fintype (κ a)]
  [∀ a, Fintype (ν a)] {b n : Γ.α → ℕ} {P : ∀ a, MvPolynomial (ι a) ℂ} {A : ∀ a, κ a → MvPolynomial (ι a) ℂ}
  {Q : ∀ a, Option (ι a) → MvPolynomial (κ a) ℂ} {F : ∀ a, κ a × ν a → MvPolynomial (κ a) ℂ} {z : ∀ a, ι a → ℂ} {c : ∀ a, κ a}
  {q w : ∀ a, κ a → ℂ} (K : EffectiveDefinability.subalgebraInProof_5.SchemeBranchSmoothCurveIntegralData)
include K
theorem unfoldFilterGt {Δ : EncArrTopEncData} {σ : Δ.α → Γ.α} (μ : EncPrimrecCondition Γ Δ σ) (h : filterInProof Γ A) {j : ∀ x, κ (σ x)} (hj : Dt Δ j) :
    TotalDegreeMatrixCondition Δ fun x => A (σ x) (j x) := by
  have m := ixImpl K μ hj
  unfold filterInProof at h
  have a := pyImpl K m h
  exact a
theorem filterGt_3 {Δ : EncArrTopEncData} {σ : Δ.α → Γ.α} (μ : EncPrimrecCondition Γ Δ σ) (h : filterInProof Γ A) : filterInProof Δ fun x => A (σ x) := by
  have m := renameEqCoeff K μ (auxTerm K (Γ := Δ) (ι := fun x => κ (σ x)))
  have d := morMatrixGt_3 K (Γ := Δ) (ι := fun x => κ (σ x))
  have a := unfoldFilterGt K m h d
  exact a
theorem tLeFinrank (h : filterInProof Γ A) (hc : Dt Γ c) : TotalDegreeMatrixCondition Γ fun a => A a (c a) := unfoldFilterGt K (aGt K) h hc
theorem mvPolynomialBound_47 (t : PrimrecPrimrecRelCondition Γ ι) (t' : PrimrecPrimrecRelCondition Γ κ) (hb : PrimrecPredEncCondition Γ b) {Φ : ∀ a, (κ a → MvPolynomial (ι a) ℂ) → Prop}
    (h : ∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ A : ∀ x, κ (σ x) → MvPolynomial (ι (σ x)) ℂ, filterInProof Δ A → MatrixPderivGtNotAndCases Δ fun x => Φ (σ x) (A x)) :
    MatrixPderivGtNotAndCases Γ fun a => ∃ A : κ a → MvPolynomial (ι a) ℂ, (∀ j, (A j).totalDegree ≤ b a) ∧ Φ a A := by
  have y := smoothHypersurfacesEffectiveFormGt_4 K (smoothHypersurfacesEffectiveFormGt_2 K t) hb
  have e := ((K.mNePolynomial Γ ι t).1 b hb).1
  refine continuousAtGt (injectiveIdentity_4 K y t' (Φ := fun a x => Φ a fun j => mvPolynomialInProof_42 (x j)) fun Δ σ μ x hx => ?_) fun a =>
    ⟨fun ⟨x, g⟩ => ⟨_, fun j => (e a _).2 ⟨x j, rfl⟩, g⟩, fun ⟨A, g, g'⟩ => ?_⟩
  · refine h Δ σ μ (fun u j => mvPolynomialInProof_42 (x u j)) ?_
    have m := auxTerm K (Γ := Δ) (ι := fun u => κ (σ u))
    have M := renameEqCoeff K μ m
    have d := morMatrixGt_3 K (Γ := Δ) (ι := fun u => κ (σ u))
    have x₁ := unfoldMatrixGtGt_2 K m hx
    have r := unfoldMatrixGtGt K x₁ d
    have t₁ := idealSpan_4 K M t
    have b₁ := oneLtValuation K M hb
    have a := mvPolynomialGt_12 K t₁ b₁ r
    exact a
  · choose x hx using fun j => (e a (A j)).1 (g j)
    exact ⟨x, (_root_.funext hx : A = _) ▸ g'⟩

theorem submoduleGt_45 (t : PrimrecPrimrecRelCondition Γ ι) (t' : PrimrecPrimrecRelCondition Γ κ) (hP : TotalDegreeMatrixCondition Γ P) (hA : filterInProof Γ A) (hz : MatrixMvPolynomialCondition Γ z) (hc : Dt Γ c) (hq : MatrixMvPolynomialCondition Γ q) :
    MatrixPderivGtNotAndCases Γ fun a => submoduleInProof_146 (P a) (A a) (z a) (c a) (q a) := by
  have a1 := tendstoGtAtTop_2 K (mvPolynomialInProof_124 K t hP hz)
  have e := mvPolynomialInProof_124 K t (tLeFinrank K hA hc) hz
  have a2 := nonnegativeInProof K (tendstoGtAtTop_2 K e)
  have a3 := natNonnegativeGt K t' (Φ := fun a i => eval (z a) (A a (c a)) * q a i = eval (z a) (A a i)) fun Δ σ μ i hi => by
    have e₁ := matrixGtEval K μ e
    have q₁ := matrixGt_9 K μ hq hi
    have p := unfoldFilterGt K μ hA hi
    have t₁ := idealSpan_4 K μ t
    have z₁ := comapIffValuation_3 K μ hz
    have a := matrixGt_16 K (measureUnitAddTorus K e₁ q₁) (mvPolynomialInProof_124 K t₁ p z₁)
    exact a
  have a := analyticAtGtPolynomial K a1 (analyticAtGtPolynomial K a2 a3)
  exact a
theorem submoduleEvalGt_2 (t : PrimrecPrimrecRelCondition Γ ι) (t' : PrimrecPrimrecRelCondition Γ κ) (hP : TotalDegreeMatrixCondition Γ P) (hA : filterInProof Γ A) (hQ : filterInProof Γ Q) (hc : Dt Γ c) :
    MatrixPderivGtNotAndCases Γ fun a => R1Impl (P a) (A a) (Q a) (c a) := by
  have q0 := tLeFinrank K hQ (matrixGt_29 K (Γ := Γ) (ι := ι))
  refine existsIsNoetherianNoetherian K t (Φ := fun a z => ∃ q, submoduleInProof_146 (P a) (A a) z (c a) q ∧ (∀ i, q i ≠ 0) ∧ eval q (Q a none) ≠ 0) fun Δ σ μ z hz => ?_
  have y := idealSpan_4 K μ t'
  refine existsIsNoetherianNoetherian K y (Φ := fun u q => submoduleInProof_146 (P (σ u)) (A (σ u)) (z u) (c (σ u)) q ∧ (∀ i, q i ≠ 0) ∧ eval q (Q (σ u) none) ≠ 0)
    fun Θ θ μ' q hq => ?_
  have M := renameEqCoeff K μ μ'
  have t₁ := idealSpan_4 K M t
  have t₂ := idealSpan_4 K M t'
  have P₁ := pyImpl K M hP
  have A₁ := filterGt_3 K M hA
  have z₁ := comapIffValuation_3 K μ' hz
  have c₁ := morMatrixGt_2 K M hc
  have q₁ := pyImpl K M q0
  have a1 := submoduleGt_45 K t₁ t₂ P₁ A₁ z₁ c₁ hq
  have a2 := natNonnegativeGt K t₂ (Φ := fun u i => q u i ≠ 0) fun _ _ m i hi => by
    have a := nonnegativeInProof K (tendstoGtAtTop_2 K (matrixGt_9 K m hq hi))
    exact a
  have a3 := nonnegativeInProof K (tendstoGtAtTop_2 K (mvPolynomialInProof_124 K t₂ q₁ hq))
  have a := analyticAtGtPolynomial K a1 (analyticAtGtPolynomial K a2 a3)
  exact a
theorem submoduleEvalGt (t : PrimrecPrimrecRelCondition Γ ι) (t' : PrimrecPrimrecRelCondition Γ κ) (hP : TotalDegreeMatrixCondition Γ P) (hA : filterInProof Γ A) (hQ : filterInProof Γ Q) (hc : Dt Γ c) :
    MatrixPderivGtNotAndCases Γ fun a => R2Impl (P a) (A a) (Q a) (c a) := by
  have q0 := tLeFinrank K hQ (matrixGt_29 K (Γ := Γ) (ι := ι))
  refine coeffGtMorGtGt K t (Φ := fun a z => ∀ q, submoduleInProof_146 (P a) (A a) z (c a) q → ∀ i, eval q (Q a (some i)) = z i * eval q (Q a none))
    fun Δ σ μ z hz => ?_
  have y := idealSpan_4 K μ t'
  refine coeffGtMorGtGt K y (Φ := fun u q => submoduleInProof_146 (P (σ u)) (A (σ u)) (z u) (c (σ u)) q →
    ∀ i, eval q (Q (σ u) (some i)) = z u i * eval q (Q (σ u) none)) fun Θ θ μ' q hq => ?_
  have M := renameEqCoeff K μ μ'
  have t₁ := idealSpan_4 K M t
  have t₂ := idealSpan_4 K M t'
  have P₁ := pyImpl K M hP
  have A₁ := filterGt_3 K M hA
  have Q₁ := filterGt_3 K M hQ
  have z₁ := comapIffValuation_3 K μ' hz
  have c₁ := morMatrixGt_2 K M hc
  have q₁ := pyImpl K M q0
  have a1 := submoduleGt_45 K t₁ t₂ P₁ A₁ z₁ c₁ hq
  have e := mvPolynomialInProof_124 K t₂ q₁ hq
  have a2 := natNonnegativeGt K t₁ (Φ := fun u i => eval (q u) (Q (σ (θ u)) (some i)) = z (θ u) i * eval (q u) (Q (σ (θ u)) none))
    fun _ _ m i hi => by
    have s := matrixSubmoduleZModGt K hi
    have p := unfoldFilterGt K m Q₁ s
    have t₃ := idealSpan_4 K m t₂
    have q₂ := comapIffValuation_3 K m hq
    have e₁ := mvPolynomialInProof_124 K t₃ p q₂
    have e₂ := matrixGt_9 K m z₁ hi
    have e₃ := matrixGtEval K m e
    have a := matrixGt_16 K e₁ (measureUnitAddTorus K e₂ e₃)
    exact a
  have a := integrableGtNorm K a1 a2
  exact a
theorem tEvalGt_2 (t' : PrimrecPrimrecRelCondition Γ κ) (t'' : PrimrecPrimrecRelCondition Γ ν) (hF : filterInProof Γ F) (hc : Dt Γ c) (hq : MatrixMvPolynomialCondition Γ q) : MatrixPderivGtNotAndCases Γ fun a => EvalSubmoduleCondition (F a) (c a) (q a) :=
  natNonnegativeGt K t'' (Φ := fun a l => eval (q a) (F a (c a, l)) = 0) fun Δ σ μ l hl => by
    have c₁ := morMatrixGt_2 K μ hc
    have d := numGt K c₁ hl
    have p := unfoldFilterGt K μ hF d
    have t₁ := idealSpan_4 K μ t'
    have q₁ := comapIffValuation_3 K μ hq
    have a := tendstoGtAtTop_2 K (mvPolynomialInProof_124 K t₁ p q₁)
    exact a
theorem submoduleIdealSpanGt (t : PrimrecPrimrecRelCondition Γ ι) (t' : PrimrecPrimrecRelCondition Γ κ) (t'' : PrimrecPrimrecRelCondition Γ ν) (hP : TotalDegreeMatrixCondition Γ P) (hA : filterInProof Γ A) (hF : filterInProof Γ F) :
    MatrixPderivGtNotAndCases Γ fun a => SubmoduleEvalCondition (P a) (A a) (F a) := by
  refine coeffGtMorGtGt K t (Φ := fun a z => ∀ c q, submoduleInProof_146 (P a) (A a) z c q → EvalSubmoduleCondition (F a) c q) fun Δ₁ σ₁ m₁ z hz => ?_
  have y₁ := idealSpan_4 K m₁ t'
  refine natNonnegativeGt K y₁ (Φ := fun u c => ∀ q, submoduleInProof_146 (P (σ₁ u)) (A (σ₁ u)) (z u) c q → EvalSubmoduleCondition (F (σ₁ u)) c q) fun Δ₂ σ₂ m₂ c hc => ?_
  have y₂ := idealSpan_4 K m₂ y₁
  refine coeffGtMorGtGt K y₂ (Φ := fun u q => submoduleInProof_146 (P (σ₁ (σ₂ u))) (A (σ₁ (σ₂ u))) (z (σ₂ u)) (c u) q → EvalSubmoduleCondition (F (σ₁ (σ₂ u))) (c u) q)
    fun Δ σ m₃ q hq => ?_
  have M₂ := renameEqCoeff K m₂ m₃
  have M := renameEqCoeff K m₁ M₂
  have t₁ := idealSpan_4 K M t
  have t₂ := idealSpan_4 K M t'
  have t₃ := idealSpan_4 K M t''
  have P₁ := pyImpl K M hP
  have A₁ := filterGt_3 K M hA
  have F₁ := filterGt_3 K M hF
  have z₁ := comapIffValuation_3 K M₂ hz
  have c₁ := morMatrixGt_2 K m₃ hc
  have a1 := submoduleGt_45 K t₁ t₂ P₁ A₁ z₁ c₁ hq
  have a2 := tEvalGt_2 K t₂ t₃ F₁ c₁ hq
  have a := integrableGtNorm K a1 a2
  exact a
theorem tEvalGt (t' : PrimrecPrimrecRelCondition Γ κ) (t'' : PrimrecPrimrecRelCondition Γ ν) (hF : filterInProof Γ F) (hc : Dt Γ c) (hq : MatrixMvPolynomialCondition Γ q) (hw : MatrixMvPolynomialCondition Γ w) :
    MatrixPderivGtNotAndCases Γ fun a => EvalPderivCondition (F a) (c a) (q a) (w a) :=
  natNonnegativeGt K t'' (Φ := fun a l => ∑ i, w a i * eval (q a) (pderiv i (F a (c a, l))) = 0) fun Δ σ μ l hl => by
    have c₁ := morMatrixGt_2 K μ hc
    have d := numGt K c₁ hl
    have p := unfoldFilterGt K μ hF d
    have t₁ := idealSpan_4 K μ t'
    have s := contDiffAtGt K t₁ (Φ := fun u i => w (σ u) i * eval (q (σ u)) (pderiv i (F (σ u) (c (σ u), l u)))) fun Θ θ μ' i hi => by
      have M := renameEqCoeff K μ μ'
      have t₂ := idealSpan_4 K M t'
      have p₂ := pyImpl K μ' p
      have p₃ := pderivGt_4 K t₂ p₂ hi
      have q₂ := comapIffValuation_3 K M hq
      have e₁ := matrixGt_9 K M hw hi
      have a := measureUnitAddTorus K e₁ (mvPolynomialInProof_124 K t₂ p₃ q₂)
      exact a
    have a := tendstoGtAtTop_2 K s
    exact a
theorem isTranscendenceBasisEqQ (t' : PrimrecPrimrecRelCondition Γ κ) (t'' : PrimrecPrimrecRelCondition Γ ν) (hn : PrimrecPredEncCondition Γ n) (hF : filterInProof Γ F) (hc : Dt Γ c) (hq : MatrixMvPolynomialCondition Γ q) :
    MatrixPderivGtNotAndCases Γ fun a => matrixInProof_55 (F a) (n a) (c a) (q a) := by
  have y := smoothHypersurfacesEffectiveFormGt_4 K t' hn
  refine nonnegativeNotForallNotGt K y (Φ := fun a J => ∀ w : κ a → ℂ, EvalPderivCondition (F a) (c a) (q a) w → (∀ j, w (J j) = 0) → w = 0) fun Δ σ μ J hJImpl => ?_
  have y₁ := idealSpan_4 K μ t'
  refine coeffGtMorGtGt K y₁ (Φ := fun u w => EvalPderivCondition (F (σ u)) (c (σ u)) (q (σ u)) w → (∀ j, w (J u j) = 0) → w = 0) fun Θ θ μ' w hw => ?_
  have M := renameEqCoeff K μ μ'
  have t₂ := idealSpan_4 K M t'
  have t₃ := idealSpan_4 K M t''
  have F₁ := filterGt_3 K M hF
  have c₁ := morMatrixGt_2 K M hc
  have q₁ := comapIffValuation_3 K M hq
  have J₁ := morMatrixGt_2 K μ' hJImpl
  have n₁ := smoothHypersurfacesEffectiveFormGt K (oneLtValuation K M hn)
  have a1 := tEvalGt K t₂ t₃ F₁ c₁ q₁ hw
  have a2 := natNonnegativeGt K n₁ (Φ := fun u j => w u (J (θ u) j) = 0) fun _ _ m j hj => by
    have J₂ := morMatrixGt_2 K m J₁
    have d := numPrimrecGt K J₂ hj
    have a := tendstoGtAtTop_2 K (matrixGt_9 K m hw d)
    exact a
  have a3 := valueEqZero_361 K t₂ hw
  have a := integrableGtNorm K a1 (integrableGtNorm K a2 a3)
  exact a
theorem matrixIdealSpanGt (t' : PrimrecPrimrecRelCondition Γ κ) (t'' : PrimrecPrimrecRelCondition Γ ν) (hn : PrimrecPredEncCondition Γ n) (hF : filterInProof Γ F) : MatrixPderivGtNotAndCases Γ fun a => MatrixMvPolynomialCondition_3 (F a) (n a) := by
  refine natNonnegativeGt K t' (Φ := fun a c => ∀ q, EvalSubmoduleCondition (F a) c q → matrixInProof_55 (F a) (n a) c q) fun Δ σ μ c hc => ?_
  have y := idealSpan_4 K μ t'
  refine coeffGtMorGtGt K y (Φ := fun u q => EvalSubmoduleCondition (F (σ u)) (c u) q → matrixInProof_55 (F (σ u)) (n (σ u)) (c u) q) fun Θ θ μ' q hq => ?_
  have M := renameEqCoeff K μ μ'
  have t₂ := idealSpan_4 K M t'
  have t₃ := idealSpan_4 K M t''
  have F₁ := filterGt_3 K M hF
  have c₁ := morMatrixGt_2 K μ' hc
  have n₁ := oneLtValuation K M hn
  have a1 := tEvalGt_2 K t₂ t₃ F₁ c₁ hq
  have a2 := isTranscendenceBasisEqQ K t₂ t₃ n₁ F₁ c₁ hq
  have a := integrableGtNorm K a1 a2
  exact a
theorem tIdealSpanGt (t : PrimrecPrimrecRelCondition Γ ι) (t' : PrimrecPrimrecRelCondition Γ κ) (t'' : PrimrecPrimrecRelCondition Γ ν) (hb : PrimrecPredEncCondition Γ b) (hn : PrimrecPredEncCondition Γ n) (hP : TotalDegreeMatrixCondition Γ P) (hA : filterInProof Γ A) (hc : Dt Γ c) :
    MatrixPderivGtNotAndCases Γ fun a => MvPolynomialTotalDegreeCondition_10 (P a) (A a) (ν a) (b a) (n a) (c a) := by
  have o := smoothHypersurfacesEffectiveFormGt_2 K t
  have p := smoothHypersurfacesEffectiveFormGt_3 K t' t''
  have a1 := mvPolynomialBound_47 K t' o hb (Φ := fun a Q => R1Impl (P a) (A a) Q (c a) ∧ R2Impl (P a) (A a) Q (c a)) fun Δ σ μ Q hQ => by
    have t₁ := idealSpan_4 K μ t
    have t₂ := idealSpan_4 K μ t'
    have P₁ := pyImpl K μ hP
    have A₁ := filterGt_3 K μ hA
    have c₁ := morMatrixGt_2 K μ hc
    have b1Impl := submoduleEvalGt_2 K t₁ t₂ P₁ A₁ hQ c₁
    have b2Impl := submoduleEvalGt K t₁ t₂ P₁ A₁ hQ c₁
    have a := analyticAtGtPolynomial K b1Impl b2Impl
    exact a
  have a2 := mvPolynomialBound_47 K t' p hb (Φ := fun a F => SubmoduleEvalCondition (P a) (A a) F ∧ MatrixMvPolynomialCondition_3 F (n a)) fun Δ σ μ F hF => by
    have t₁ := idealSpan_4 K μ t
    have t₂ := idealSpan_4 K μ t'
    have t₃ := idealSpan_4 K μ t''
    have P₁ := pyImpl K μ hP
    have A₁ := filterGt_3 K μ hA
    have n₁ := oneLtValuation K μ hn
    have b1Impl := submoduleIdealSpanGt K t₁ t₂ t₃ P₁ A₁ hF
    have b2Impl := matrixIdealSpanGt K t₂ t₃ n₁ hF
    have a := analyticAtGtPolynomial K b1Impl b2Impl
    exact a
  have a := analyticAtGtPolynomial K a1 a2
  exact a
theorem idealSpanTGt (t : PrimrecPrimrecRelCondition Γ ι) (t' : PrimrecPrimrecRelCondition Γ κ) (t'' : PrimrecPrimrecRelCondition Γ ν) (hb : PrimrecPredEncCondition Γ b) (hn : PrimrecPredEncCondition Γ n) (hP : TotalDegreeMatrixCondition Γ P) (hc : Dt Γ c) :
    MatrixPderivGtNotAndCases Γ fun a => AlgebraicNumbersProjCondition (P a) (ν a) (b a) (n a) (c a) :=
  mvPolynomialBound_47 K t t' hb (Φ := fun a A => MvPolynomialTotalDegreeCondition_10 (P a) A (ν a) (b a) (n a) (c a)) fun Δ σ μ A hA => by
    have t₁ := idealSpan_4 K μ t
    have t₂ := idealSpan_4 K μ t'
    have t₃ := idealSpan_4 K μ t''
    have b₁ := oneLtValuation K μ hb
    have n₁ := oneLtValuation K μ hn
    have P₁ := pyImpl K μ hP
    have c₁ := morMatrixGt_2 K μ hc
    have a := tIdealSpanGt K t₁ t₂ t₃ b₁ n₁ P₁ hA c₁
    exact a
end UniformPoints.TExistsCongrTheory

open EffectiveDefinability.subalgebraInProof_5 SmoothHypersurfaces.EffectiveFormImpl.BddSigmaTheory in
theorem UniformPoints.TExistsCongrTheory.uniformPoints_150 (K : EffectiveDefinability.subalgebraInProof_5.SchemeBranchSmoothCurveIntegralData) : UniformPoints.MvPolynomialIrreducibleCondition_2 := by
  intro Γ b n P hb hn hP
  have t := instMulIdentityCard K hn
  have a1 := ((K.mNePolynomial Γ _ t).2 P hP).2.2
  have a2 := traceBound K hb (Φ := fun a M => UniformPoints.TExistsCongrTheory.AlgebraicNumbersProjCondition (P a) (Fin (b a)) (b a) (n a) (0 : Fin (M + 1))) fun Δ σ μ M hM => by
    have t₁ := idealSpan_4 K μ t
    have t₂ := instMulIdentityCard K hM
    have b₁ := oneLtValuation K μ hb
    have t₃ := smoothHypersurfacesEffectiveFormGt K b₁
    have n₁ := oneLtValuation K μ hn
    have P₁ := pyImpl K μ hP
    have z : Dt Δ fun u => (0 : Fin (M u + 1)) := (iffNumGt K).2 (coeffEqSupport 0)
    have a := UniformPoints.TExistsCongrTheory.idealSpanTGt K t₁ t₂ t₃ b₁ n₁ P₁ z
    exact a
  have a := integrableGtNorm K a1 (continuousAtGt a2 fun a => UniformPoints.TExistsCongrTheory.submoduleIffToR (b a) (n a) (P a))
  exact a
