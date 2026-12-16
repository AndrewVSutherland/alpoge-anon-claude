import P.SpecialClosureComplexity.AdicRootDecompositions.ArithmeticAction
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.FactorizationGeneralLinearGroup

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.WeilRestrictionEmbeddings
open Matrix Polynomial
open L (MvPolynomialIsHomogeneousCondition)
open E (snocLast)
open InvariantKernel (matrixInProof_8)

abbrev valuationSubringArithmeticAction := ℂ ≃+* ℂ
section
variable {F : snocLast} {σ τ ρ : valuationSubringArithmeticAction} {a c : Type}
theorem matrixReflEq {A : Matrix a c ℂ} (h : IntegralBoundLieCondition F A) (e : ValuationAlgebraMapCondition F σ τ) : A.map σ = A.map τ := Matrix.ext fun i j => e _ (h i j)
theorem reflSymmApplyEq : ValuationAlgebraMapCondition F σ σ := fun _ _ => rfl
theorem eqvNoncommRing (e : ValuationAlgebraMapCondition F σ τ) : ValuationAlgebraMapCondition F τ σ := fun z m => (e z m).symm
theorem eqvENoncommRing (e : ValuationAlgebraMapCondition F σ τ) (e' : ValuationAlgebraMapCondition F τ ρ) : ValuationAlgebraMapCondition F σ ρ := fun z m => (e z m).trans (e' z m)
theorem reflIff : ValuationAlgebraMapCondition F (σ.trans τ.symm) (.refl ℂ) ↔ ValuationAlgebraMapCondition F σ τ := forall₂_congr fun _ _ => τ.symm_apply_eq
theorem sumMemMulMem {b : Type} [Fintype b] {A : Matrix a b ℂ} {B : Matrix b c ℂ} (p : IntegralBoundLieCondition F A) (q : IntegralBoundLieCondition F B) : IntegralBoundLieCondition F (A * B) :=
  fun i j => sum_mem fun k _ => mul_mem (p i k) (q k j)
theorem xIdentity_60 (σ : valuationSubringArithmeticAction) (x : a → ℂ) : σ ∘ σ.symm ∘ x = x := funext fun _ => σ.apply_symm_apply _
theorem existsPolyLie (σ : valuationSubringArithmeticAction) (A : Matrix a c ℂ) : (A.map σ.symm).map σ = A := Matrix.ext fun _ _ => σ.apply_symm_apply _
theorem spanIdentity_17 (σ ρ : valuationSubringArithmeticAction) (A : Matrix a c ℂ) : (A.map (σ.trans ρ.symm)).map ρ = A.map σ := existsPolyLie ρ (A.map σ)
theorem matrixIdentity_80 (σ : valuationSubringArithmeticAction) (A : Matrix a c ℚ) : (matrixInProof_8 A).map σ = matrixInProof_8 A := Matrix.ext fun _ _ => map_ratCast σ _
theorem integralBoundBound {n : ℕ} {U : CoeffConstantZeroCondition n} (σ : valuationSubringArithmeticAction) {x : MatrixMvPolynomialCondition n ℂ} (m : x ∈ integralBound U) : σ ∘ x ∈ integralBound U := by
  refine Submodule.span_induction (p := fun x _ => σ ∘ x ∈ integralBound U) ?_ (by simp [valueEqZero_36]) (fun x y _ _ p q => addIdentity_269 σ x y ▸ add_mem p q)
    (fun t x _ p => mapsEq σ t x ▸ Submodule.smul_mem _ _ p) m
  rintro _ ⟨y, p, rfl⟩
  exact Submodule.subset_span ⟨y, p, funext fun i => by simp [comapIdentity, isAdicCompleteIdeal]⟩
variable {l : ℕ} [Fact l.Prime] {v : valuationSubringInProof l}
theorem commuteRefl_2 : v.commuteInProof (.refl ℂ) := fun _ => rfl
theorem commuteInProof_17 (h : v.commuteInProof ρ) : v.commuteInProof ρ.symm := fun a => ρ.symm_apply_eq.2 (h a).symm
theorem commuteInProof_24 (h : v.commuteInProof ρ) (h' : v.commuteInProof τ) : v.commuteInProof (ρ.trans τ) := fun a => (congrArg τ (h a)).trans (h' a)
theorem commuteMatrixEq (h : v.commuteInProof ρ) (y : a → ℚ_[l]) : ρ ∘ v.κ ∘ y = v.κ ∘ y := funext fun _ => h _
theorem matrixCommuteEq (h : v.commuteInProof ρ) (A : Matrix a c ℚ_[l]) : (A.map v.κ).map ρ = A.map v.κ := Matrix.ext fun _ _ => h _
theorem subringIff_17 (h : v.commuteInProof ρ) {r : ℝ} {y : a → ℂ} : subringInProof v.toVal r (ρ ∘ y) ↔ subringInProof v.toVal r y :=
  forall_congr' fun i => by rw [Function.comp_apply, v.iso ρ h]
theorem matrixIff_50 (h : v.commuteInProof ρ) {r : ℝ} {A : Matrix a c ℂ} : matrixInProof_25 v.toVal r (A.map ρ) ↔ matrixInProof_25 v.toVal r A := forall_congr' fun _ => subringIff_17 h
theorem subringIff_7 {r : ℝ} {y : a → ℚ_[l]} : subringInProof v.toVal r (v.κ ∘ y) ↔ subringInProof (subIffIdeal l) r y :=
  forall_congr' fun i => by rw [Function.comp_apply, v.nm]; rfl
theorem matrixIff_51 {r : ℝ} {A : Matrix a c ℚ_[l]} : matrixInProof_25 v.toVal r (A.map v.κ) ↔ matrixInProof_25 (subIffIdeal l) r A := forall_congr' fun _ => subringIff_7
theorem matrixIdentity_126 {n : ℕ} (g : subalgebraInProof_2 n) : (existsCastSubmatrix l g).1.map v.κ = matrixInProof_8 g.1 := Matrix.ext fun _ _ => map_ratCast v.κ _
abbrev subringInProof_3 (v : valuationSubringInProof l) (F : snocLast) (σ : valuationSubringArithmeticAction) : Prop := ∃ ρ, v.commuteInProof ρ ∧ ValuationAlgebraMapCondition F σ ρ
theorem subringIff_12 (e : ValuationAlgebraMapCondition F σ τ) : subringInProof_3 v F σ ↔ subringInProof_3 v F τ :=
  exists_congr fun _ => and_congr_right' ⟨eqvENoncommRing (eqvNoncommRing e), eqvENoncommRing e⟩
theorem subringIff_19 (h : v.commuteInProof ρ) : subringInProof_3 v F (σ.trans ρ) ↔ subringInProof_3 v F σ :=
  ⟨fun ⟨τ, p, q⟩ => ⟨τ.trans ρ.symm, commuteInProof_24 p (commuteInProof_17 h), fun z m => ρ.eq_symm_apply.2 (q z m)⟩,
    fun ⟨τ, p, q⟩ => ⟨τ.trans ρ, commuteInProof_24 p h, fun z m => congrArg ρ (q z m)⟩⟩
end

variable {D D₁ : Dt} {F : snocLast} {ε : FlipCondition D.n ℂ} {q : ℕ} (b : Bc D D₁ F ε q) {a : Type}
theorem jjImpl (σ : valuationSubringArithmeticAction) : b.J'.map σ * b.J.map σ = ε.map σ := by rw [← ofRealIdentity_4, b.jjImpl.1]
theorem mulIdentity_28 (σ : valuationSubringArithmeticAction) : b.J.map σ * ε.map σ = b.J.map σ := by rw [← ofRealIdentity_4, b.jjImpl.2.1]
theorem argInProof (σ : valuationSubringArithmeticAction) : ε.map σ * b.J'.map σ = b.J'.map σ := by rw [← ofRealIdentity_4, b.jjImpl.2.2.1]
theorem evalInProof (σ : valuationSubringArithmeticAction) : b.J.map σ * b.J'.map σ ∈ cenImpl D₁.L ℂ := ofRealIdentity_4 σ b.J b.J' ▸ aevalGtEval σ b.jjImpl.2.2.2.2.1
theorem supportIdentity {σ τ : valuationSubringArithmeticAction} (h : ¬ ValuationAlgebraMapCondition F τ σ) : b.J'.map σ * b.J.map τ = 0 := by
  rw [← spanIdentity_17 τ σ, ← ofRealIdentity_4, (b.rat.2.2.2.2.1 _).1 (mt reflIff.1 h), matrixEqZero_4]
theorem rangeLeAdd_6 : ∑ σ ∈ b.s, b.J.map σ * b.J'.map σ = 1 := by simpa only [ofRealIdentity_4] using b.rat.2.2.2.2.2
theorem aEqSum (A : Matrix (Fin D₁.n) a ℂ) : A = ∑ σ ∈ b.s, b.J.map σ * (b.J'.map σ * A) := by
  simp only [← Matrix.mul_assoc]; rw [← Matrix.sum_mul, rangeLeAdd_6, Matrix.one_mul]
theorem submoduleZMod_55 (y : MatrixMvPolynomialCondition D₁.n ℂ) : y = ∑ σ ∈ b.s, b.J.map σ *ᵥ b.J'.map σ *ᵥ y := by
  simp only [mulVec_mulVec]; rw [← sum_mulVec, rangeLeAdd_6, one_mulVec]
theorem aEqB_47 {A B : Matrix (Fin D₁.n) a ℂ} (h : ∀ σ : valuationSubringArithmeticAction, b.J'.map σ * A = b.J'.map σ * B) : A = B := by
  rw [aEqSum b A, aEqSum b B]; simp only [h]
theorem xEqY_39 {x y : MatrixMvPolynomialCondition D₁.n ℂ} (h : ∀ σ : valuationSubringArithmeticAction, b.J'.map σ *ᵥ x = b.J'.map σ *ᵥ y) : x = y := by
  rw [submoduleZMod_55 b x, submoduleZMod_55 b y]; simp only [h]
theorem mulIdentity_162 (σ : valuationSubringArithmeticAction) (x : MatrixMvPolynomialCondition D.n ℂ) : ad D₁.L ℂ (b.J.map σ *ᵥ x) = b.J.map σ * ad D.L ℂ x * b.J'.map σ := by
  rw [← xIdentity_60 σ x, ← valuationStrictBound, ← subIff_2, ← subIff_2, ← ofRealIdentity_4, ← ofRealIdentity_4, b.jjImpl.2.2.2.2.2.2]
theorem aevalIdentity_5 {A : FlipCondition D₁.n ℂ} (σ : valuationSubringArithmeticAction) (h : b.J.map σ * b.J'.map σ * A = A * (b.J.map σ * b.J'.map σ)) :
    b.J'.map σ * A = b.J'.map σ * A * b.J.map σ * b.J'.map σ := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, jjImpl, argInProof]
theorem up {A : subalgebraInProof_2 D₁.n} {A₀ : FlipCondition D.n ℂ} (h : b.mvPolynomialInProof_6 A A₀) (σ : valuationSubringArithmeticAction) : b.J'.map σ * matrixInProof_8 A.1 = A₀.map σ * b.J'.map σ := by
  rw [← matrixIdentity_80 σ, ← ofRealIdentity_4, h.2, ofRealIdentity_4]
section
variable (hε : ε ∈ cenImpl D.L ℂ)
include hε
theorem hom (σ : valuationSubringArithmeticAction) (y : MatrixMvPolynomialCondition D₁.n ℂ) : b.J'.map σ * ad D₁.L ℂ y = ad D.L ℂ (b.J'.map σ *ᵥ y) * b.J'.map σ := by
  have := congrArg (b.J'.map σ * ·) (mulIdentity_162 b σ (b.J'.map σ *ᵥ y))
  simp only [mulVec_mulVec, depIdentity_8 (evalInProof b σ), ← Matrix.mul_assoc, jjImpl, argInProof] at this
  rw [this, aevalGtEval σ hε, Matrix.mul_assoc, argInProof]
theorem hom' (σ : valuationSubringArithmeticAction) (y : MatrixMvPolynomialCondition D₁.n ℂ) : b.J.map σ * ad D.L ℂ (b.J'.map σ *ᵥ y) = ad D₁.L ℂ y * b.J.map σ := by
  have := congrArg (· * b.J.map σ) (mulIdentity_162 b σ (b.J'.map σ *ᵥ y))
  simp only [mulVec_mulVec, depIdentity_8 (evalInProof b σ), evalInProof b σ y, Matrix.mul_assoc, jjImpl, mulIdentity_28] at this
  rw [this, ← aevalGtEval σ hε, ← Matrix.mul_assoc, mulIdentity_28]
theorem sumIdentity_667 : isKillingDistinct D₁.L ℂ = ∑ σ ∈ b.s, (b.J'.map σ)ᵀ * isKillingDistinct D.L ℂ * b.J'.map σ := PureShimura.L.mvPolynomialIdentity_4 fun x y => by
  rw [PureShimura.L.traceIdentity, aEqSum b (_ * _), trace_sum, sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose, PureShimura.L.traceIdentity, trace_mul_comm, ← Matrix.mul_assoc,
    hom b hε, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (b.J.map σ), hom b hε, Matrix.mul_assoc, jjImpl, ← aevalGtEval σ hε,
    ← depIdentity_8 (aevalGtEval σ hε), mulVec_mulVec, argInProof]
theorem mulIdentity_795 {A : FlipCondition D₁.n ℂ} (h : ∀ σ : valuationSubringArithmeticAction, ∃ B, b.J'.map σ * A = B * b.J'.map σ ∧ Bᵀ * isKillingDistinct D.L ℂ = isKillingDistinct D.L ℂ * B) :
    Aᵀ * isKillingDistinct D₁.L ℂ = isKillingDistinct D₁.L ℂ * A := by
  rw [sumIdentity_667 b hε, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  obtain ⟨B, p, r⟩ := h σ
  rw [Matrix.mul_assoc _ _ A, p, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, p, transpose_mul, Matrix.mul_assoc _ Bᵀ, r]
  simp only [Matrix.mul_assoc]
theorem matrixZeroMul_3 {c : ℕ} {y : MatrixMvPolynomialCondition D₁.n ℂ} (h : ∀ σ : valuationSubringArithmeticAction, Zd D.L c (b.J'.map σ *ᵥ y)) : Zd D₁.L c y := aevalIff_49.2 <| aEqB_47 b fun σ => by
  rw [mapDomainEqDegree (hom b hε σ y), aevalIff_49.1 (h σ), Matrix.zero_mul, Matrix.mul_zero]
end

variable {l : ℕ} [Fact l.Prime] {v : valuationSubringInProof l}
theorem matrixToVal_3 {r : ℝ} (tendstoGtAtTop : 0 ≤ r) {A : Matrix (Fin D₁.n) a ℂ} (h : ∀ σ : valuationSubringArithmeticAction, matrixInProof_25 v.toVal r (b.J'.map σ * A)) :
    matrixInProof_25 v.toVal (l ^ q.factorization l * r) A := fun i j => by
  rw [aEqSum b A, Matrix.sum_apply]
  exact logBound_12 _ (by positivity) fun σ _ => (matrixToVal v b.toAffinePoint.2.1 b.rat.2.2.1 σ).mul (h σ) (by positivity) tendstoGtAtTop i j
theorem subringToVal {r : ℝ} (tendstoGtAtTop : 0 ≤ r) {y : MatrixMvPolynomialCondition D₁.n ℂ} (h : ∀ σ : valuationSubringArithmeticAction, subringInProof v.toVal r (b.J'.map σ *ᵥ y)) :
    subringInProof v.toVal (l ^ q.factorization l * r) y := fun i => matrixToVal_3 b tendstoGtAtTop (A := of fun i (_ : Unit) => y i) (fun σ i _ => h σ i) i ()
theorem mulIdentity_396 {σ ρ : valuationSubringArithmeticAction} (h : v.commuteInProof ρ) (e : ValuationAlgebraMapCondition F σ ρ) (A : Matrix (Fin D₁.n) a ℚ_[l]) :
    b.J'.map σ * A.map v.κ = (b.J' * A.map v.κ).map ρ := by rw [ofRealIdentity_4, matrixCommuteEq h, matrixReflEq b.rat.2.1 e]
theorem ratCommuteEq {σ ρ : valuationSubringArithmeticAction} (h : v.commuteInProof ρ) (e : ValuationAlgebraMapCondition F σ ρ) (y : MatrixMvPolynomialCondition D₁.n ℚ_[l]) :
    b.J'.map σ *ᵥ (v.κ ∘ y) = ρ ∘ (b.J' *ᵥ (v.κ ∘ y)) := by rw [valuationStrictBound, commuteMatrixEq h, matrixReflEq b.rat.2.1 e]
theorem algebraMapIdentity_4 (φ : valuationSubringArithmeticAction → MatrixMvPolynomialCondition D.n ℂ) (h1 : ∀ σ τ, ValuationAlgebraMapCondition F σ τ → φ σ = φ τ) (h2 : ∀ σ ρ, v.commuteInProof ρ → φ (σ.trans ρ) = ρ ∘ φ σ)
    (h3 : ∀ σ : valuationSubringArithmeticAction, ε.map σ *ᵥ φ σ = φ σ) : ∃ y : MatrixMvPolynomialCondition D₁.n ℚ_[l], ∀ σ : valuationSubringArithmeticAction, b.J'.map σ *ᵥ (v.κ ∘ y) = φ σ := by
  have p (σ : valuationSubringArithmeticAction) : b.J'.map σ *ᵥ ∑ τ ∈ b.s, b.J.map τ *ᵥ φ τ = φ σ := by
    obtain ⟨τ, ⟨m, e⟩, u⟩ := (b.rat.2.2.2.2.1 σ).2
    rw [mulVec_sum, Finset.sum_eq_single_of_mem τ m fun μ m' n => by
      rw [mulVec_mulVec, supportIdentity b fun e' => n (u μ ⟨m', eqvNoncommRing e'⟩), zero_mulVec], ← h1 σ τ e, ← matrixReflEq b.rat.1 e, mulVec_mulVec, jjImpl, h3]
  generalize ∑ τ ∈ b.s, b.J.map τ *ᵥ φ τ = Y at p
  have r (ρ : valuationSubringArithmeticAction) (h : v.commuteInProof ρ) : ρ ∘ Y = Y := xEqY_39 b fun σ => by
    rw [p, ← spanIdentity_17 σ ρ, ← valuationStrictBound, p, h2 _ _ (commuteInProof_17 h), xIdentity_60]
  choose y hy using fun i => v.fix (Y i) fun ρ h => congrFun (r ρ h) i
  exact ⟨y, fun σ => by rw [show v.κ ∘ y = Y from funext hy, p]⟩
theorem lift (F₀ : snocLast) (A : valuationSubringArithmeticAction → Prop) (le : F₀ ≤ F) (i : IntegralBoundLieCondition F₀ ε) (a1 : ∀ σ τ, ValuationAlgebraMapCondition F σ τ → (A σ ↔ A τ))
    (a2 : ∀ σ ρ, v.commuteInProof ρ → (A (σ.trans ρ) ↔ A σ)) (a3 : ∀ σ, A σ → subringInProof_3 v F₀ σ) {y₀ : MatrixMvPolynomialCondition D.n ℂ} (e : ε *ᵥ y₀ = y₀)
    (f : ∀ ρ, v.commuteInProof ρ → ValuationAlgebraMapCondition F₀ ρ (.refl ℂ) → ρ ∘ y₀ = y₀) : ∃ y : MatrixMvPolynomialCondition D₁.n ℚ_[l], ∀ σ : valuationSubringArithmeticAction,
      (A σ → ∀ ρ, v.commuteInProof ρ → ValuationAlgebraMapCondition F₀ σ ρ → b.J'.map σ *ᵥ (v.κ ∘ y) = ρ ∘ y₀) ∧ (¬ A σ → b.J'.map σ *ᵥ (v.κ ∘ y) = 0) := by
  classical
  have : ∀ σ, ∃ z : MatrixMvPolynomialCondition D.n ℂ, (A σ → ∀ ρ, v.commuteInProof ρ → ValuationAlgebraMapCondition F₀ σ ρ → z = ρ ∘ y₀) ∧ (¬ A σ → z = 0) := fun σ => by
    by_cases h : A σ
    · obtain ⟨τ, p, r⟩ := a3 σ h
      refine ⟨τ ∘ y₀, fun _ ρ p' r' => ?_, fun n => absurd h n⟩
      conv_rhs => rw [← f _ (commuteInProof_24 p (commuteInProof_17 p')) (reflIff.2 (eqvENoncommRing (eqvNoncommRing r) r'))]
      exact (xIdentity_60 ρ _).symm
    · exact ⟨0, fun n => absurd n h, fun _ => rfl⟩
  choose φ p r using this
  refine Exists.elim (algebraMapIdentity_4 b (v := v) φ (fun σ τ g => ?_) (fun σ ρ g => ?_) fun σ => ?_) fun y hy =>
    ⟨y, fun σ => by rw [hy σ]; exact ⟨p σ, r σ⟩⟩
  all_goals by_cases h : A σ
  · obtain ⟨ρ, s, t⟩ := a3 σ h
    rw [p σ h ρ s t, p τ ((a1 σ τ g).1 h) ρ s (eqvENoncommRing (fun z m => (g z (le m)).symm) t)]
  · rw [r σ h, r τ (mt (a1 σ τ g).2 h)]
  · obtain ⟨τ, s, t⟩ := a3 σ h
    rw [p σ h τ s t, p _ ((a2 σ ρ g).2 h) (τ.trans ρ) (commuteInProof_24 s g) fun z m => congrArg ρ (t z m)]; rfl
  · rw [r σ h, r _ (mt (a2 σ ρ g).1 h), valueEqZero_36]
  · obtain ⟨ρ, s, t⟩ := a3 σ h
    rw [p σ h ρ s t, matrixReflEq i t, ← valuationStrictBound, e]
  · rw [r σ h, mulVec_zero]
theorem artinLSeries_25 {y₀ : MatrixMvPolynomialCondition D.n ℂ} (e : ε *ᵥ y₀ = y₀) (f : ∀ ρ, v.commuteInProof ρ → ValuationAlgebraMapCondition F ρ (.refl ℂ) → ρ ∘ y₀ = y₀) : ∃ y : MatrixMvPolynomialCondition D₁.n ℚ_[l],
    b.J' *ᵥ (v.κ ∘ y) = y₀ ∧ ∀ σ, ¬ subringInProof_3 v F σ → b.J'.map σ *ᵥ (v.κ ∘ y) = 0 := by
  obtain ⟨y, h⟩ := lift b F (subringInProof_3 v F) le_rfl (b.jjImpl.1 ▸ sumMemMulMem b.rat.2.1 b.rat.1) (fun _ _ => subringIff_12) (fun _ _ => subringIff_19) (fun _ => id) e f
  exact ⟨y, (h _).1 ⟨_, commuteRefl_2, reflSymmApplyEq⟩ _ commuteRefl_2 reflSymmApplyEq, fun σ => (h σ).2⟩
theorem mulEqZero_21 {A₀ : Matrix (Fin D.n) a ℂ} (e : ε * A₀ = A₀) (f : IntegralBoundLieCondition F A₀) : ∃ A : Matrix (Fin D₁.n) a ℚ_[l],
    b.J' * A.map v.κ = A₀ ∧ ∀ σ, ¬ subringInProof_3 v F σ → b.J'.map σ * A.map v.κ = 0 := by
  choose y p r using fun j => artinLSeries_25 b (v := v) (y₀ := fun i => A₀ i j) (funext fun i => congrFun (congrFun e i) j)
    fun ρ _ g => funext fun i => g _ (f i j)
  exact ⟨of fun i j => y j i, Matrix.ext fun i j => congrFun (p j) i, fun σ n => Matrix.ext fun i j => congrFun (r j σ n) i⟩

def MvPolynomialTotalDegreeCondition (v : valuationSubringInProof l) (e₁ : FlipCondition D₁.n ℚ_[l]) : Prop := b.J' * e₁.map v.κ = b.J' ∧ ∀ σ, ¬ subringInProof_3 v F σ → b.J'.map σ * e₁.map v.κ = 0
variable {b} {e₁ : FlipCondition D₁.n ℚ_[l]} (t : MvPolynomialTotalDegreeCondition b v e₁)
include t
theorem MvPolynomialTotalDegreeCondition.on {σ : valuationSubringArithmeticAction} (h : subringInProof_3 v F σ) : b.J'.map σ * e₁.map v.κ = b.J'.map σ := by
  obtain ⟨ρ, p, r⟩ := h
  rw [mulIdentity_396 b p r, t.1, matrixReflEq b.rat.2.1 r]
theorem MvPolynomialTotalDegreeCondition.mulEqZero_17 {A : Matrix (Fin D₁.n) a ℚ_[l]} : e₁ * A = A ↔ ∀ σ, ¬ subringInProof_3 v F σ → b.J'.map σ * A.map v.κ = 0 :=
  ⟨fun h σ n => by rw [← h, ofRealIdentity_4, ← Matrix.mul_assoc, t.2 σ n, Matrix.zero_mul], fun h => aEqB_10 v.κ <| aEqB_47 b fun σ => by
    rw [ofRealIdentity_4, ← Matrix.mul_assoc]
    by_cases n : subringInProof_3 v F σ
    · rw [t.on n]
    · rw [t.2 σ n, h σ n, Matrix.zero_mul]⟩
theorem MvPolynomialTotalDegreeCondition.valueEqZero_400 {y : MatrixMvPolynomialCondition D₁.n ℚ_[l]} : e₁ *ᵥ y = y ↔ ∀ σ, ¬ subringInProof_3 v F σ → b.J'.map σ *ᵥ (v.κ ∘ y) = 0 :=
  ⟨fun h σ n => by rw [← h, valuationStrictBound, mulVec_mulVec, t.2 σ n, zero_mulVec], fun h => subMemSubmodule_2 v.κ <| xEqY_39 b fun σ => by
    rw [valuationStrictBound, mulVec_mulVec]
    by_cases n : subringInProof_3 v F σ
    · rw [t.on n]
    · rw [t.2 σ n, h σ n, zero_mulVec]⟩
theorem MvPolynomialTotalDegreeCondition.mulIdentity_322 {A B : Matrix (Fin D₁.n) a ℚ_[l]} (h : b.J' * A.map v.κ = b.J' * B.map v.κ) : e₁ * A = e₁ * B :=
  aEqB_10 v.κ <| aEqB_47 b fun σ => by
    rw [ofRealIdentity_4, ofRealIdentity_4, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    by_cases n : subringInProof_3 v F σ
    · rw [t.on n]; obtain ⟨ρ, p, r⟩ := n; rw [mulIdentity_396 b p r, mulIdentity_396 b p r, h]
    · rw [t.2 σ n, Matrix.zero_mul, Matrix.zero_mul]
theorem MvPolynomialTotalDegreeCondition.mulIdentityMatrixEq {x y : MatrixMvPolynomialCondition D₁.n ℚ_[l]} (h : b.J' *ᵥ (v.κ ∘ x) = b.J' *ᵥ (v.κ ∘ y)) : e₁ *ᵥ x = e₁ *ᵥ y := funext fun i =>
  congrFun (congrFun (t.mulIdentity_322 (A := of fun i (_ : Unit) => x i) (B := of fun i (_ : Unit) => y i)
    (Matrix.ext fun i _ => congrFun h i)) i) ()
theorem MvPolynomialTotalDegreeCondition.distBound_5 (hε : ε ∈ cenImpl D.L ℂ) : e₁ ∈ cenImpl D₁.L ℚ_[l] := fun x => aEqB_10 v.κ <| aEqB_47 b fun σ => by
  rw [ofRealIdentity_4, ofRealIdentity_4, subIff_2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hom b hε, Matrix.mul_assoc (ad _ _ _)]
  by_cases n : subringInProof_3 v F σ
  · rw [t.on n, hom b hε]
  · rw [t.2 σ n, Matrix.zero_mul, Matrix.mul_zero]
theorem MvPolynomialTotalDegreeCondition.cases {y : MatrixMvPolynomialCondition D₁.n ℚ_[l]} (h : e₁ *ᵥ y = y) (σ : valuationSubringArithmeticAction) :
    b.J'.map σ *ᵥ (v.κ ∘ y) = 0 ∨ ∃ ρ, v.commuteInProof ρ ∧ ValuationAlgebraMapCondition F σ ρ ∧ b.J'.map σ *ᵥ (v.κ ∘ y) = ρ ∘ (b.J' *ᵥ (v.κ ∘ y)) :=
  (em (subringInProof_3 v F σ)).symm.imp (t.valueEqZero_400.1 h σ) fun ⟨ρ, p, r⟩ => ⟨ρ, p, r, ratCommuteEq b p r y⟩
end PureShimura.AdicIndexBounds.WeilRestrictionEmbeddings
