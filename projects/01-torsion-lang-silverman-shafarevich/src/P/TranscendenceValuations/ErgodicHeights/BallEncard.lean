import P.TranscendenceValuations.ValuationLemmas.BallW
import P.TranscendenceValuations.ErgodicHeights.InteriorIsCompact
import P.TranscendenceValuations.ErgodicHeights.BallMapsTo

set_option autoImplicit false
noncomputable section
namespace ErgodicHeights.Z
open MeasureTheory Filter Topology Metric Set MvPolynomial ErgodicHeights.K ValuationHeightToolkit
open scoped NNReal ENNReal
open Function (Injective update)
open MapsToBijectiveTheory.Bd (idealMvPolynomial_9 repEqZero subringInProof_2)
open VectorFieldLieBracketTheory.submoduleResidueField (E submoduleCompletion coneImpl)

section uniformMordellCountSharpEqRoot
variable {ι : Type} [Fintype ι] {k : ℕ}
def elimInr (k : ℕ) (Z : Set (ι → ℂ)) : Prop := ∃ (p : Ideal (MvPolynomial ι ℂ)) (σ : MvPolynomial ι ℂ), p.IsPrime ∧ σ ∉ p ∧
  Algebra.trdeg ℂ (MvPolynomial ι ℂ ⧸ p) = k ∧ Z = {x ∈ idealMvPolynomial_9 p | eval x σ ≠ 0}
def rootsInProof (Z : Set (ι → ℂ)) (P : MvPolynomial ι ℂ) : Prop := ∃ x ∈ Z, eval x P ≠ 0
def existsMvPolynomialAeval (Z : Set (ι → ℂ)) (P : MvPolynomial ι ℂ) : Set (ι → ℂ) := {x ∈ Z | eval x P ≠ 0}
def ev {μ : Type} (q : μ → MvPolynomial ι ℂ) (x : ι → ℂ) : μ → ℂ := fun j => eval x (q j)
def HasDerivAtCondition (Z : Set (ι → ℂ)) (D : Set (E k)) (γ : E k → ι → ℂ) : Prop := IsOpenAnalyticOnNhdCondition D γ Z ∧ IsPreconnected D ∧ InjOn γ D ∧
  (∀ z ∈ D, Injective (fderiv ℂ γ z)) ∧ ∀ P, rootsInProof Z P → rootsInProof (γ '' D) P
def submoduleInProof_23 (Z : Set (ι → ℂ)) (u : (ι → ℂ) → ℝ) : Prop := ContinuousOn u Z ∧ (∃ C : ℝ, ∀ x ∈ Z, u x ≤ C * finiteDimensionalAdjoin x + C) ∧
  ∃ w : ℕ → (ι → ℂ) → ℝ, ForAllDataInProof fun κ _ _ => ∀ (D : Set (κ → ℂ)) γ, IsOpenAnalyticOnNhdCondition D γ Z → expAevalIdentity D (u ∘ γ) (w · ∘ γ)
def EvalMeasurableSetCondition (Z : Set (ι → ℂ)) (u : Fin k → (ι → ℂ) → ℝ) (m : Measure (ι → ℂ)) : Prop := m Zᶜ = 0 ∧ (∀ P, rootsInProof Z P → m {x | eval x P = 0} = 0) ∧
  ∀ D γ, HasDerivAtCondition Z D γ → ∀ A ⊆ D, MeasurableSet A → m (γ '' A) = measureInProof_2 D (u · ∘ γ) A
def tendstoGtAtTop_2 (Z : Set (ι → ℂ)) (u : Fin k → (ι → ℂ) → ℝ) : Measure (ι → ℂ) := Classical.epsilon (EvalMeasurableSetCondition Z u)
def ratFuncSubmodule {μ : Type} [Fintype μ] (Z : Set (ι → ℂ)) (π : (ι → ℂ) → μ → ℂ) (Z' : Set (μ → ℂ)) : Prop := MapsTo π Z Z' ∧ (∀ P, rootsInProof Z' P → rootsInProof (π '' Z) P) ∧
  ∃ (q : μ → MvPolynomial ι ℂ) (b : MvPolynomial ι ℂ), ∀ x ∈ Z, eval x b ≠ 0 ∧ π x = (eval x b)⁻¹ • ev q x
def finrankEqProd (o : ι) (x : ι → ℂ) : ι → ℂ := (x o)⁻¹ • x
def idealInProof (p : Ideal (MvPolynomial ι ℂ)) (o : ι) : Set (ι → ℂ) := {x ∈ idealMvPolynomial_9 p | x o = 1}
def elimInProof_6 (r : ℕ) (p : Ideal (MvPolynomial ι ℂ)) (o : ι) : Prop := p.IsPrime ∧ Hom p ∧ X o ∉ p ∧ Algebra.trdeg ℂ (MvPolynomial ι ℂ ⧸ p) = (r + 1 : ℕ)
end uniformMordellCountSharpEqRoot
def ElimInrCondition_3 (P : ∀ {ι : Type} [Fintype ι] (k : ℕ), Set (ι → ℂ) → Prop) : Prop := ∀ (ι : Type) [Fintype ι] k (Z : Set (ι → ℂ)), elimInr k Z → P k Z

def ElimInrBindCondition : Prop := (ElimInrCondition_3 fun {ι _} k Z => (∀ P, rootsInProof Z P → elimInr k (existsMvPolynomialAeval Z P)) ∧ ∃ p y N w, ∃ C : ℝ, 0 < N ∧ Z ⊆ idealMvPolynomial_9 p ∧ repEqZero p ⊥ (ev (μ := Fin k) y) N w ∧
    rootsInProof Z (bind₁ y w) ∧ existsMvPolynomialAeval (idealMvPolynomial_9 p) (bind₁ y w) ⊆ Z ∧ (∀ P, rootsInProof Z P ↔ P ∉ p) ∧ ∀ x ∈ idealMvPolynomial_9 p, finiteDimensionalAdjoin x ≤ C * finiteDimensionalAdjoin (ev y x) + C) ∧
  ∀ (ι : Type) [Fintype ι] r p (o : ι), elimInProof_6 r p o → elimInr r (idealInProof p o) ∧ ∀ m P, P.IsHomogeneous m → (rootsInProof (idealInProof p o) P ↔ P ∉ p)
def ClosureIsPreconnectedCondition : Prop := ElimInrCondition_3 fun _ Z => ∀ P, rootsInProof Z P → Z ⊆ closure (existsMvPolynomialAeval Z P) ∧ ∃ w, rootsInProof Z w ∧ P ∣ w ∧ IsPreconnected (existsMvPolynomialAeval Z w)
def SubmoduleMvPolynomialCondition_5 : Prop := ∀ (ι : Type) [Fintype ι] (Z : Set (ι → ℂ)), (∀ u v (c : ℝ≥0) (a : ℝ), submoduleInProof_23 Z u → submoduleInProof_23 Z v → submoduleInProof_23 Z (fun x => u x + c * v x + a) ∧ submoduleInProof_23 Z (u ⊔ v)) ∧
  (∀ (μ : Type) [Fintype μ] (q : μ → MvPolynomial ι ℂ), (∀ x ∈ Z, ev q x ≠ 0) → submoduleInProof_23 Z (isHomogeneousMemAlgebraMap ∘ ev q)) ∧
  ∀ (u : ℕ → (ι → ℂ) → ℝ) v, (∀ l, submoduleInProof_23 Z (u l) ∧ ForAllDataInProof fun κ _ _ => ∀ (D : Set (κ → ℂ)) γ, IsOpenAnalyticOnNhdCondition D γ Z → arithmeticActionSubring D (u l ∘ γ)) → TendstoUniformlyOn u v atTop Z → submoduleInProof_23 Z v
def Loc {ι : Type} [Fintype ι] {k : ℕ} (Z : Set (ι → ℂ)) (u : Fin k → (ι → ℂ) → ℝ) : Prop := ∀ (D : Set (E k)) γ, IsOpenAnalyticOnNhdCondition D γ Z → SubringLamCondition D (u · ∘ γ)
def LocMeasureCondition_3 : Prop := ElimInrCondition_3 fun {ι _} k Z => (∀ u : Fin k → _, Loc Z u → EvalMeasurableSetCondition Z u (tendstoGtAtTop_2 Z u)) ∧ ∀ (m m' : Measure (ι → ℂ)) (O : Set (ι → ℂ)) Q, IsOpen O → rootsInProof Z Q → m Zᶜ = 0 →
  (∀ P, rootsInProof Z P → m {x | eval x P = 0} = 0) → (∀ (D : Set (E k)) γ, HasDerivAtCondition Z D γ → MapsTo γ D (existsMvPolynomialAeval O Q) → ∀ A ⊆ D, MeasurableSet A → m (γ '' A) ≤ m' (γ '' A)) →
    m.restrict O ≤ m'
def IsPrimeBindCondition : Prop := ElimInrCondition_3 fun {ι _} k Z => ∀ p y N w, p.IsPrime → repEqZero p ⊥ (ev (μ := Fin k) y) N w → Z = existsMvPolynomialAeval (idealMvPolynomial_9 p) (bind₁ y w) → ∀ (K : Set (ι → ℂ)) (u u' : Fin k → _),
  IsCompact K → K ⊆ Z → (∀ i, submoduleInProof_23 Z (u i) ∧ submoduleInProof_23 Z (u' i) ∧ EqOn (u i) (u' i) (Z \ K)) → tendstoGtAtTop_2 Z u K = tendstoGtAtTop_2 Z u' K
def SubmoduleUnivCondition_3 : Prop := ElimInrCondition_3 fun k Z => ∀ u u' : Fin k → _, (∀ i, submoduleInProof_23 Z (u i) ∧ submoduleInProof_23 Z (u' i) ∧ ∃ C : ℝ, ∀ x ∈ Z, u i x ≤ u' i x + C) →
  tendstoGtAtTop_2 Z u univ ≤ tendstoGtAtTop_2 Z u' univ ∧ tendstoGtAtTop_2 Z u' univ ≠ ⊤
def FlipClosedCondition : Prop := ElimInrCondition_3 fun k Z => ∀ u u' a b (g C : ℝ) (ε : ℝ≥0), submoduleInProof_23 Z u → submoduleInProof_23 Z u' → submoduleInProof_23 Z a → submoduleInProof_23 Z b →
  (∀ x ∈ Z, |u x - u' x| ≤ g ∧ a x ≤ ε * u' x + C ∧ b x ≤ ε * u' x + C) → (tendstoGtAtTop_2 Z fun _ : Fin k => u).real {x | g < a x - b x} ≤
    (tendstoGtAtTop_2 Z fun _ : Fin k => u').real {x | -g ≤ a x - b x} + ((1 + ε) ^ k - 1) * (tendstoGtAtTop_2 Z fun _ : Fin k => u').real univ
def CharZeroMvPolynomialCondition_3 : Prop := ElimInrCondition_3 fun k Z => ElimInrCondition_3 fun j Z' => ∀ π, ratFuncSubmodule Z π Z' → (∀ (D : Set (E k)) γ, HasDerivAtCondition Z D γ → (∀ z ∈ D, finrankLeMinpoly (π ∘ γ) z ≤ j) ∧ ∃ z ∈ D, finrankLeMinpoly (π ∘ γ) z = j) ∧
  (j = k → (∀ P, rootsInProof Z P → ∃ Q, rootsInProof Z' Q ∧ ∀ x ∈ Z, eval x P = 0 → eval (π x) Q = 0) ∧
    ∃ (N : ℕ) (Q : _), 0 < N ∧ rootsInProof Z' Q ∧ ∀ y ∈ existsMvPolynomialAeval Z' Q, {x ∈ Z | π x = y}.encard = N)
def ElimInrLocCondition : Prop := ElimInrCondition_3 fun k Z => ∀ (μ : Type) [Fintype μ] (Z' : Set (μ → ℂ)) π (u : Fin k → _), elimInr k Z' → ratFuncSubmodule Z π Z' → Loc Z' u → ∀ g, Measurable g →
  ∫⁻ x, g x ∂tendstoGtAtTop_2 Z (u · ∘ π) = ∫⁻ y, ∑' x : {x ∈ Z | π x = y}, g x ∂tendstoGtAtTop_2 Z' u
def MatrixPosDefCondition_3 : Prop := ElimInrCondition_3 fun k Z => ElimInrCondition_3 fun j Z' => ∀ (μ : Type) [Fintype μ] (Z₀ : Set (μ → ℂ)) π π₀ (s : Finset (Fin k)), elimInr k Z₀ → ratFuncSubmodule Z π Z' → ratFuncSubmodule Z π₀ Z₀ →
  (tendstoGtAtTop_2 Z (fun i => if i ∈ s then finiteDimensionalAdjoin ∘ π else finiteDimensionalAdjoin ∘ π₀) = 0 ↔ j < s.card)
def SubmoduleCompletionMapsToCondition : Prop := ∀ (T : EvenAevalIdentityValuationData ℂ) G, submoduleCompletion T G → ∀ (ι : Type) [Fintype ι] (Z : Set (ι → ℂ)) q, MapsTo (ev q) Z (coneImpl T) → submoduleInProof_23 Z (G ∘ ev q)

variable (S : EvenAevalIdentityValuationData ℂ) (G : (S.ι → ℂ) → ℝ) (o : S.ι)
def evalGtIdentity (r : ℕ) (p : Ideal S.R) : Measure (S.ι → ℂ) := (tendstoGtAtTop_2 (idealInProof p o) (fun _ : Fin r => G) univ)⁻¹ • tendstoGtAtTop_2 (idealInProof p o) fun _ : Fin r => G
def instMulIdentityCard (n : ℕ) (x : S.ι → ℂ) : S.ι → ℂ := finrankEqProd o (S.eNNRealIdentity^[n] x)
def StrictMonoUnivCondition (r : ℕ) (p : Ideal S.R) : Prop := ∃ φ : ℕ → ℕ, StrictMono φ ∧
  TendstoAtTopCondition_3 univ atTop (fun M => (φ M : ℝ≥0∞)⁻¹ • ∑ n ∈ Finset.range (φ M), (evalGtIdentity S G o r p).map (instMulIdentityCard S o n)) (evalGtIdentity S G o (S.n - 1) S.I)
def mvPowerSeries_2 {r : ℕ} (p : Ideal S.R) (n : ℕ) (l : (S.ι → ℂ) →L[ℂ] E r) (c : E r) (e C : ℝ) (s : E r → S.ι → ℂ) : Prop := subringInProof_2 s c e ∧
  ∀ w ∈ ball c e, s w ∈ idealInProof p o ∧ instMulIdentityCard S o n (s w) o = 1 ∧ l (instMulIdentityCard S o n (s w)) = w ∧ ‖instMulIdentityCard S o n (s w)‖ ≤ C
def SSImpl : Prop := ∀ (S : EvenAevalIdentityValuationData ℂ) G o r p, submoduleCompletion S G → S.I ≤ p → elimInProof_6 r p o → ∃ L : Finset ((S.ι → ℂ) →L[ℂ] E r),
  (∃ C : ℕ, ∀ n, ∀ l ∈ L, ∀ᵐ w, {x ∈ idealInProof p o | instMulIdentityCard S o n x o = 1 ∧ l (instMulIdentityCard S o n x) = w}.encard ≤ (C * S.d ^ (n * r) : ℕ)) ∧
  ∀ R ε : ℝ, 0 < ε → ∃ e > (0 : ℝ), ∃ C : ℝ, ∀ n, (evalGtIdentity S G o r p).real {x | instMulIdentityCard S o n x o = 1 ∧ ‖instMulIdentityCard S o n x‖ ≤ R ∧
    ¬ ∃ l ∈ L, ∃ s, mvPowerSeries_2 S o p n l (l (instMulIdentityCard S o n x)) e C s ∧ s (l (instMulIdentityCard S o n x)) = x} ≤ ε
def ElimPushCondition : Prop := ∀ (S : EvenAevalIdentityValuationData ℂ) o r p, S.I ≤ p → elimInProof_6 r p o → ∃ g : (S.ι → ℂ) ≃L[ℂ] S.ι → ℂ, ∀ n (φ : Fin r ↪ S.ι), X o ∉ S.push^[n] p →
  ∃ N w, 0 < N ∧ repEqZero p ⊥ (fun x => (Fin.cons (S.eNNRealIdentity^[n] x o) (g (S.eNNRealIdentity^[n] x) ∘ φ) : E (r + 1))) N w ∧
    ∀ x ∈ idealMvPolynomial_9 p, S.eNNRealIdentity^[n] x o = 0 → g (S.eNNRealIdentity^[n] x) ∘ φ = 0 → x = 0
def SubmoduleAnalyticOnNhdCondition : Prop := ElimInrCondition_3 fun {ι _} k Z => ∃ c : ℕ, ∀ (m : ℕ) (q : Fin k → _) b, 1 ≤ m → (∀ i, (q i).totalDegree ≤ m) → b.totalDegree ≤ m → rootsInProof Z b →
  ratFuncSubmodule (existsMvPolynomialAeval Z b) (fun x => (eval x b)⁻¹ • ev q x) univ → ∃ δ, rootsInProof Z δ ∧ b ∣ δ ∧ δ.totalDegree ≤ c * m ∧ ∃ Dv : E k → MvPolynomial ι ℂ → MvPolynomial ι ℂ,
    (∀ v P, (Dv v P).totalDegree ≤ P.totalDegree + c * m) ∧ ∀ x ∈ existsMvPolynomialAeval Z δ, ∃ s : E k → ι → ℂ, ∃ z, AnalyticAt ℂ s z ∧ s z = x ∧ map s (𝓝 z) = 𝓝[Z] x ∧
      (∀ᶠ w in 𝓝 z, (eval (s w) b)⁻¹ • ev q (s w) = w) ∧ ∀ v P, eval x δ * fderiv ℂ (fun w => eval (s w) P) z v = eval x (Dv v P)
def AnalyticOnNhdBallCondition : Prop := ∃ Γ : Finset ℂ, ∀ R : ℝ, ∃ A ≥ (1 : ℝ), ∀ (e : ℝ) (φ : ℂ → ℂ), AnalyticOnNhd ℂ φ (ball 0 e) → (∀ τ ∈ ball (0 : ℂ) e, φ τ ∉ Γ) → ‖φ 0‖ ≤ R →
  ∀ τ ∈ ball (0 : ℂ) (e / A), ‖φ τ‖ ≤ A
def aevalIdentity_6 {k : ℕ} (φ : E k → ℂ) (c v : E k) (j : ℕ) : ℂ := iteratedDeriv j (fun τ : ℂ => φ (c + τ • v)) 0 / j.factorial
def PtsMatrixCondition : Prop := ∀ k, ∃ A ≥ (1 : ℝ), ∀ (φ : E k → ℂ) c (t : ℝ), 0 < t → AnalyticAt ℂ φ c → (∀ j, Continuous (aevalIdentity_6 φ c · j)) ∧
  (volume (ball (0 : E k) 1) ≤ 2 * volume {v ∈ ball (0 : E k) 1 | ∀ j ≥ 1, ‖aevalIdentity_6 φ c v j‖ ≤ t ^ j} → ∀ v ∈ ball (0 : E k) 1, ∀ j ≥ 1, ‖aevalIdentity_6 φ c v j‖ ≤ (A * t) ^ j) ∧
  ((∀ v ∈ ball (0 : E k) 1, ∀ j ≥ 1, ‖aevalIdentity_6 φ c v j‖ ≤ t ^ j) → ∃ ψ, subringInProof_2 ψ c (1 / (2 * t)) ∧ ψ =ᶠ[𝓝 c] φ ∧ ∀ w ∈ ball c (1 / (2 * t)), ‖ψ w - φ c‖ ≤ 1)
def TotalDegreeCondition {ι μ : Type} [Fintype ι] {k : ℕ} (Z : Set (ι → ℂ)) (π : (ι → ℂ) → E k) (ψ : (ι → ℂ) → μ → ℂ) (t : ℝ) (x : ι → ℂ) : Prop := ∃ s, AnalyticAt ℂ s (π x) ∧ s (π x) = x ∧
  (∀ᶠ w in 𝓝 (π x), s w ∈ Z ∧ π (s w) = w) ∧ ∀ i, ∀ v ∈ ball (0 : E k) 1, ∀ j ≥ 1, ‖aevalIdentity_6 (fun w => ψ (s w) i) (π x) v j‖ ≤ t ^ j
def cardLeIntermediateField {ι μ : Type} [Fintype ι] (q : μ → MvPolynomial ι ℂ) (b : MvPolynomial ι ℂ) (x : ι → ℂ) : μ → ℂ := (eval x b)⁻¹ • ev q x
def AlgebrCondition : Prop := ElimInrCondition_3 fun {ι _} k Z => ∃ c : ℕ, ∀ (m : ℕ) (μ : Type) [Fintype μ] (q : μ → _) b (φ : Fin k → μ), 1 ≤ m → (∀ i, (q i).totalDegree ≤ m) → b.totalDegree ≤ m →
  rootsInProof Z b → ratFuncSubmodule (existsMvPolynomialAeval Z b) (cardLeIntermediateField (q ∘ φ) b) univ → ∃ (δ : _) (A : ℕ → (ι → ℂ) → ℝ), rootsInProof Z δ ∧ b ∣ δ ∧ δ.totalDegree ≤ c * m ∧ Monotone A ∧
    (∀ J, submoduleInProof_23 (existsMvPolynomialAeval Z δ) (A J) ∧ ∃ C : ℝ, ∀ x ∈ existsMvPolynomialAeval Z δ, A J x ≤ c * m * finiteDimensionalAdjoin x + C) ∧ ∀ x ∈ existsMvPolynomialAeval Z δ, ∀ t ≥ (1 : ℝ),
      (TotalDegreeCondition Z (cardLeIntermediateField (q ∘ φ) b) (fun x => Sum.elim x (cardLeIntermediateField q b x)) t x → ∀ J, A J x ≤ 2 * Real.log ‖eval x δ‖ + Real.log t + 1) ∧
      ((∀ J, A J x ≤ 2 * Real.log ‖eval x δ‖ + Real.log t) → TotalDegreeCondition Z (cardLeIntermediateField (q ∘ φ) b) (fun x => Sum.elim x (cardLeIntermediateField q b x)) t x)
def EvalElimCondition_2 : Prop := ElimInrCondition_3 fun k Z => ∀ (μ : Type) [Fintype μ] [DecidableEq μ] (q : μ → _) b, (∀ x ∈ Z, eval x b ≠ 0) →
  (tendstoGtAtTop_2 Z fun _ : Fin k => finiteDimensionalAdjoin ∘ cardLeIntermediateField q b) ≤ ∑ φ : Fin k ↪ μ, tendstoGtAtTop_2 Z fun i x => ‖cardLeIntermediateField q b x (φ i)‖ ^ 2
def ElimIsHomogeneousCondition : Prop := ∀ (ι μ : Type) [Fintype ι] [Fintype μ] r p (o : ι), elimInProof_6 r p o → ∀ (R : ℝ) (ε : ℝ≥0), 0 < ε → ∃ t ≥ (1 : ℝ), ∀ (m : ℕ) (q : μ → _) b (φ : Fin r → μ) N w,
  1 ≤ m → (∀ i, (q i).IsHomogeneous m) → b.IsHomogeneous m → repEqZero p ⊥ (ev (Fin.cons b (q ∘ φ) : Fin (r + 1) → _)) N w → 0 < N →
  (∀ x ∈ idealMvPolynomial_9 p, eval x b = 0 → ev (q ∘ φ) x = 0 → x = 0) → ratFuncSubmodule (existsMvPolynomialAeval (idealInProof p o) b) (cardLeIntermediateField (q ∘ φ) b) univ ∧
    (∀ᵐ c, m * {x ∈ existsMvPolynomialAeval (idealInProof p o) b | cardLeIntermediateField (q ∘ φ) b x = c}.encard = N) ∧ m * ∫⁻ c, ({x ∈ existsMvPolynomialAeval (idealInProof p o) b | cardLeIntermediateField (q ∘ φ) b x = c ∧ ‖x‖ ≤ R ∧ ‖cardLeIntermediateField q b x‖ ≤ R ∧
      ¬ TotalDegreeCondition (idealInProof p o) (cardLeIntermediateField (q ∘ φ) b) (fun x => Sum.elim x (cardLeIntermediateField q b x)) t x}.encard : ℝ≥0∞) ≤ ε * N
def AlgebrConditionCondition : Prop := SubringPullCondition_2 → MA → ForAllDataSubMembershipCondition → ElimInrBindCondition → SubmoduleMvPolynomialCondition_5 → LocMeasureCondition_3 → SubmoduleUnivCondition_3 → FlipClosedCondition → ElimInrLocCondition → MatrixPosDefCondition_3 → SubmoduleCompletionMapsToCondition → ElimPushCondition → PtsMatrixCondition → AlgebrCondition → EvalElimCondition_2 → ElimIsHomogeneousCondition → SSImpl

def SubmoduleCompletionMeasureCondition : Prop := ∀ (S : EvenAevalIdentityValuationData ℂ) G o, submoduleCompletion S G → X o ∉ S.I → MeasurePreserving (instMulIdentityCard S o 1) (evalGtIdentity S G o (S.n - 1) S.I) (evalGtIdentity S G o (S.n - 1) S.I) ∧
  IsProbabilityMeasure (evalGtIdentity S G o (S.n - 1) S.I) ∧ ∀ N e, MapsToBijectiveTheory.Bd.submonoidEnd_2 S N e → N = S.d ^ S.n
def BallEvalCondition_4 : Prop := MapsToBijectiveTheory.Bd.FinrankConditionDimCondition fun S N => ∀ P ∉ S.I, ∃ W ∉ S.I, ∀ a r s, MapsToBijectiveTheory.Bd.HasDerivAtCondition S a r s → (∀ z ∈ ball a r, eval (s z) W ≠ 0) → ∀ ε > (0 : ℝ), ∃ b, ∀ i,
  ∃ (m : ℕ) (σ : Fin m → E S.n → S.ι → ℂ), N ^ i ≤ 2 * m ∧ MapsToBijectiveTheory.Bd.endInProof S i a (r / 32) σ ∧ ∀ j, ∀ z ∈ ball a (r / 32), S.eNNRealIdentity^[i] (σ j z) = s z ∧
    ∀ k ≤ i, eval (S.eNNRealIdentity^[k] (σ j z)) P ≠ 0 ∧ (k + b ≤ i → ‖S.eNNRealIdentity^[k] (σ j z) - S.eNNRealIdentity^[k] (σ j a)‖ ≤ ε)

end ErgodicHeights.Z
