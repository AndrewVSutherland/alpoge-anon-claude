import P.SiegelModularVarieties.LieNormalizers.TSub
import P.SiegelModularVarieties.LieNormalizers.LieNormalizer
import P.SiegelModularVarieties.LieNormalizers.BinaryPolynomial

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits
open Matrix Complex SiegelModularVarieties NumberField Filter Topology IsDedekindDomain
open Real (posLog)

structure UltrafilterNumberFieldPosGermData where
  𝒰 : Ultrafilter ℕ
  k : ℕ → snocLast
  existsNumberFieldFinrank : ∀ m, NumberField (k m)
  h : ℕ → ℝ
  pos : ∀ m, 0 < h m
  factorialBound : Tendsto (fun m => (@logDiscr_2 (k m) (existsNumberFieldFinrank m) + Module.finrank ℚ (k m)) / h m) 𝒰 (𝓝 0)
abbrev UltrafilterNumberFieldPosGermData.G (S : UltrafilterNumberFieldPosGermData) := Germ (S.𝒰 : Filter ℕ) ℂ
def UltrafilterNumberFieldPosGermData.ht (S : UltrafilterNumberFieldPosGermData) (x : ∀ m, S.k m) (m : ℕ) : ℝ :=
  haveI := S.existsNumberFieldFinrank m; Height.logHeight₁ (x m) / Module.finrank ℚ (S.k m) / S.h m
def UltrafilterNumberFieldPosGermData.idealIdentity (S : UltrafilterNumberFieldPosGermData) (x : ∀ m, S.k m) : S.G := (fun m => (x m : ℂ) : ℕ → ℂ)
def UltrafilterNumberFieldPosGermData.o (S : UltrafilterNumberFieldPosGermData) : Set S.G := {a | ∃ x, a = S.idealIdentity x ∧ Tendsto (S.ht x) S.𝒰 (𝓝 0)}
def UltrafilterNumberFieldPosGermData.idealMvPowerSeries (S : UltrafilterNumberFieldPosGermData) : Set S.G := {a | ∃ x C, a = S.idealIdentity x ∧ ∀ᶠ m in (S.𝒰 : Filter ℕ), S.ht x m ≤ C}
def U1Impl : Prop := ∀ S : UltrafilterNumberFieldPosGermData, ∃ k₀ k₁ : Subfield S.G, ↑k₀ = S.o ∧ ↑k₁ = S.idealMvPowerSeries ∧ k₀ ≤ k₁ ∧
  ∀ x, IsAlgebraic k₀ (S.idealIdentity x) → S.idealIdentity x ∈ k₀
def SubfieldDerivationCondition : Prop := ∀ (S : UltrafilterNumberFieldPosGermData) (k₀ : Subfield S.G) (ν β : Type) [Fintype ν] [Fintype β] (κ : β → Type) [∀ b, Fintype (κ b)]
  (ρ a n : ℕ) (ξ : ν → ∀ m, S.k m) (δ : Fin ρ → Derivation k₀ S.G S.G) (finiteIndexInProof_24 : Fin ρ → ν → ∀ m, S.k m)
  (x : ∀ m b, κ b → S.k m) (e : β → ℤ) (supportLeLog : ℕ → ValuationSubring ℂ → Prop) (w : ℕ → ℝ), ↑k₀ ⊆ S.o →
  (∀ j, S.idealIdentity (ξ j) ∈ S.idealMvPowerSeries) → Algebra.trdeg k₀ (IntermediateField.adjoin k₀ (Set.range fun j => S.idealIdentity (ξ j))) = ρ →
  (∀ i j, δ i (S.idealIdentity (ξ j)) = S.idealIdentity (finiteIndexInProof_24 i j)) → (∀ m, @submoduleInProof_3 (S.k m) (S.existsNumberFieldFinrank m) (supportLeLog m) (w m)) →
  Tendsto (fun m => w m / S.h m) S.𝒰 (𝓝 0) →
  (∀ᶠ m in (S.𝒰 : Filter ℕ), (∀ b, x m b ≠ 0) ∧ ∀ (v : AbsoluteValue (S.k m) ℝ) (s : ℝ), 0 ≤ s →
    (∀ p q, v (p + q) ≤ Real.exp s * max (v p) (v q)) → ∃ (I : Fin ρ → ν) (logLeNatAbs : Fin ρ → Bool),
      (Matrix.of fun i j => finiteIndexInProof_24 i (I j) m).det ≠ 0 ∧ (∀ j, logLeNatAbs j = true → ξ (I j) m ≠ 0 ∧ ∀ O : ValuationSubring ℂ,
        (∀ p : S.k m, (p : ℂ) ∈ O ↔ v p ≤ 1) → ¬ supportLeLog m O → v (ξ (I j) m) = 1) ∧
      ∑ b, e b * Real.log (⨆ i, v (x m b i)) ≤ a * (Real.log (v (Matrix.of fun i j => finiteIndexInProof_24 i (I j) m).det) -
        ∑ j, if logLeNatAbs j then Real.log (v (ξ (I j) m)) else 2 * posLog (v (ξ (I j) m))) + n * s) →
  ∀ ε > 0, ∀ᶠ m in (S.𝒰 : Filter ℕ), ∑ b, e b * sInfAlg (fun i => (x m b i : ℂ)) ≤ ε * S.h m
def UltrafilterDerivationCondition_2 : Prop := ∀ (𝒰 : Ultrafilter ℕ) (ν : Type) [Fintype ν] (ξ finiteIndexInProof_24 : ℕ → ν → ℂ)
  (δ : Derivation ℤ (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)) (c : Set ν) (𝓔 : Finset (MvPolynomial ν ℤ)),
  (∀ j, δ (fun m => ξ m j : ℕ → ℂ) = (fun m => finiteIndexInProof_24 m j : ℕ → ℂ)) → (∀ j ∈ c, ∀ m, finiteIndexInProof_24 m j = 0) →
  (∀ f ∈ 𝓔, ∀ m, MvPolynomial.aeval (ξ m) f = 0) → ∀ᶠ m in (𝒰 : Filter ℕ), ∃ x : ℂ → ν → ℂ, AnalyticAt ℂ x 0 ∧
    x 0 = ξ m ∧ HasDerivAt x (finiteIndexInProof_24 m) 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), (∀ j ∈ c, x s j = ξ m j) ∧ ∀ f ∈ 𝓔, MvPolynomial.aeval (x s) f = 0
def UltrafilterSubfieldCondition : Prop := ∀ (𝒰 : Ultrafilter ℕ) (K : Subfield ℂ) (ν : Type) [Fintype ν] (ξ : ℕ → ν → ℂ) (𝒟 : ν → MvPolynomial ν K)
  (δ : Derivation ℤ (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)) (𝒢 : Set (MvPolynomial ν K)),
  (∀ a ∈ K, δ (fun _ => a : ℕ → ℂ) = 0) →
  (∀ j, δ (fun m => ξ m j : ℕ → ℂ) = (fun m => MvPolynomial.aeval (ξ m) (𝒟 j) : ℕ → ℂ)) →
  (∀ f ∈ 𝒢, ∀ m, MvPolynomial.aeval (ξ m) f = 0) → ∀ᶠ m in (𝒰 : Filter ℕ), ∀ x : ℂ → ν → ℂ, AnalyticAt ℂ x 0 → x 0 = ξ m →
    (∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt x (fun j => MvPolynomial.aeval (x s) (𝒟 j)) s) →
      ∀ f ∈ 𝒢, ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.aeval (x s) f = 0

variable {g : ℕ}
def tendstoGtAtTop_2 (M : ℕ) (τ : Pt g) (c : toLexInProof g M) (z : Fin g → ℂ) : ℂ := inrInl_20 τ (fun i => ((c i : ℕ) : ℚ) / M) z
def derivLogDeriv (M : ℕ) (τ : Pt g) (c₁ : toLexInProof g M) (z v : Fin g → ℂ) (c : toLexInProof g M) : ℂ :=
  deriv (fun s : ℂ => tendstoGtAtTop_2 M τ c (z + s • v) / tendstoGtAtTop_2 M τ c₁ (z + s • v)) 0
def hasDerivAtGtEval (M : ℕ) (τ : Pt g) (c : toLexInProof g M) (z v : Fin g → ℂ) : ℂ := deriv (logDeriv fun s : ℂ => tendstoGtAtTop_2 M τ c (z + s • v)) 0
def fIff (M : ℕ) (τ : Pt g) (c₀ : toLexInProof g M) (p q : toLexInProof g M → ℂ) : Option (Fin 4 × toLexInProof g M) → ℂ :=
  fun o => o.elim (mvPolynomialInProof_7 M) fun i => ![matrixIdentity_3 M c₀ τ, fun c => (matrixIdentity_3 M c₀ τ c)⁻¹, p, q] i.1 i.2
def SpanBoundMvPolynomialCondition : Prop := ∀ g (M : ℕ), 4 ∣ M → 0 < M → ∀ a b c c' : toLexInProof g M, (∀ i, 2 ∣ (a i : ℕ) + b i + c i + c' i) →
  ∃ (n : (idealMvPowerSeries_2 g → Fin 2) → ℕ) (p : (idealMvPowerSeries_2 g → Fin 2) → Fin 4 → toLexInProof g M), ∀ τ ∈ pNeEval g, ∀ z w,
    2 ^ g * (tendstoGtAtTop_2 M τ a (z + w) * tendstoGtAtTop_2 M τ b (z - w) * spanBound M τ c * spanBound M τ c') = ∑ η, mvPolynomialInProof_7 M ^ n η *
      (tendstoGtAtTop_2 M τ (p η 0) z * tendstoGtAtTop_2 M τ (p η 1) z * tendstoGtAtTop_2 M τ (p η 2) w * tendstoGtAtTop_2 M τ (p η 3) w)
def MvPolynomialSpanBoundCondition : Prop := ∀ g (M : ℕ), 4 ∣ M → 0 < M → ∀ (Z : Set (toLexInProof g M)) (c₀ c₁ : toLexInProof g M),
  ∃ (𝒟 : toLexInProof g M → toLexInProof g M → MvPolynomial (Option (Fin 4 × toLexInProof g M)) ℚ) (W : MvPolynomial (Option (Fin 4 × toLexInProof g M)) ℚ),
    ∀ τ ∈ pNeEval g, {c | spanBound M τ c = 0} = Z → c₀ ∉ Z → ∀ z v, tendstoGtAtTop_2 M τ c₁ z ≠ 0 →
      (∀ c, derivLogDeriv M τ c₁ z v c = ∑ b, MvPolynomial.aeval (fIff M τ c₀ 0 fun e => tendstoGtAtTop_2 M τ e z / tendstoGtAtTop_2 M τ c₁ z) (𝒟 c b) *
        derivLogDeriv M τ c₀ 0 v b) ∧ hasDerivAtGtEval M τ c₁ z v - hasDerivAtGtEval M τ c₀ 0 v =
        MvPolynomial.aeval (fIff M τ c₀ (derivLogDeriv M τ c₀ 0 v) fun e => tendstoGtAtTop_2 M τ e z / tendstoGtAtTop_2 M τ c₁ z) W
def AbsoluteValueMvPolynomialCondition_2 : Prop := ∀ g (M : ℕ), 4 ∣ M → 0 < M → ∃ n : ℕ, ∀ τ ∈ pNeEval g, ∀ (k : snocLast) (c₀ c₁ : toLexInProof g M) (z : Fin g → ℂ)
  (u x : toLexInProof g M → k) (v : AbsoluteValue k ℝ) (κ : ℝ), mvPolynomialInProof_7 M ∈ k → spanBound M τ c₀ ≠ 0 → tendstoGtAtTop_2 M τ c₁ z ≠ 0 →
  (∀ c, (u c : ℂ) = matrixIdentity_3 M c₀ τ c ∧ (x c : ℂ) = tendstoGtAtTop_2 M τ c z / tendstoGtAtTop_2 M τ c₁ z ∧ v (x c) ≤ 1) → 0 ≤ κ →
  (∀ p q, v (p + q) ≤ Real.exp κ * max (v p) (v q)) → ∃ A : Matrix (toLexInProof g M) (toLexInProof g M) k,
    (∀ b c, v (A b c) ≤ Real.exp (n * (κ + posLog (v 2⁻¹) + ∑ e, (posLog (v (u e)) + posLog (v (u e)⁻¹))))) ∧
    ∀ w b, derivLogDeriv M τ c₀ 0 w b = ∑ c, (A b c : ℂ) * derivLogDeriv M τ c₁ z w c
def UltrafilterDerivationCondition : Prop := ∀ g, PrimesPminLogPminData fun M => ∀ r (𝒰 : Ultrafilter ℕ) (T : ℕ → Pt (g + r)) (finiteIndexInProof_24 : ℕ → elimAddCases g r M × elimAddCases g r M → ℂ)
  (δ : Derivation ℤ (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)), (∀ m, T m ∈ detEqUniv g r) →
  (∀ j, δ (fun m => rtImpl (OptimalSubvarieties.co M (T m)) j : ℕ → ℂ) = (fun m => finiteIndexInProof_24 m j : ℕ → ℂ)) →
  (∀ c c' m, finiteIndexInProof_24 m ((none, c), (none, c')) = 0) → ∀ᶠ m in (𝒰 : Filter ℕ), ∃ Δ : Pt (g + r), Δ.IsSymm ∧ rankLeMinpoly Δ = 0 ∧
    ∀ j, OptimalSubvarieties.co M (T m) j.2 ≠ 0 → HasDerivAt (fun s : ℂ => rtImpl (OptimalSubvarieties.co M (T m + s • Δ)) j) (finiteIndexInProof_24 m j) 0
def SubringMvPolynomialCondition_7 : Prop := subringInProof_10 fun g r M 𝔲 D => (∀ T ∈ detEqUniv g r, ∀ (k : snocLast) (e : elimAddCases g r M → ℤ), mvPolynomialInProof_7 M ∈ k →
    (∀ i, rtImpl (D.θ T) i ∈ k) → ∑ j, e j = 0 → (∀ S ∈ 𝔲, ∑ j, (e j : ℚ) * j.1.elim 0 (idealSpan_2 S) = 0) →
      ∏ j, OptimalSubvarieties.co M T j ^ e j ∈ k) ∧
  ∀ i i', (∃ T ∈ detEqUniv g r, D.θ T i * D.θ T i' ≠ 0) → ∑ j, D.α i j = ∑ j, D.α i' j ∧
    ∀ S ∈ 𝔲, ∑ j, ((D.α i j : ℚ) - D.α i' j) * j.1.elim 0 (idealSpan_2 S) = 0
def SubfieldMatrixCondition_2 : Prop := ∀ (F : Type) [Field F] (k₀ : Subfield F) (ρ a : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (Ω : α → Fin ρ → F) (l : β → Fin ρ → F), (Matrix.of Ω).rank = a → (Matrix.of (Sum.elim Ω l)).rank = ρ → 0 < ρ →
  (∀ I I' : Fin ρ → α ⊕ β, (∀ j, ((I j).isLeft = true ↔ (j : ℕ) < a) ∧ ((I' j).isLeft = true ↔ (j : ℕ) < a)) →
    (Matrix.of fun j => Sum.elim Ω l (I j)).det / (Matrix.of fun j => Sum.elim Ω l (I' j)).det ∈ k₀) →
  (∃ x : Fin ρ → F, x ≠ 0 ∧ (∀ b, Ω b ⬝ᵥ x = 0) ∧ ∀ b, l b ⬝ᵥ x ∈ k₀) ∨ ∃ (X : Matrix (Fin ρ) (Fin ρ) F) (I : Fin ρ → α),
    Matrix.of (fun j => Ω (I j)) * X = 1 ∧ ∀ b j, (Matrix.of Ω * X) b j ∈ k₀
def mulIdentity_5 (N : ℕ) (τ : Pt g) (z : Fin g → ℂ) (I : Option (Fin g) → toLexInProof g N) : ℂ :=
  (Matrix.of fun i j : Option (Fin g) => j.elim (tendstoGtAtTop_2 N τ (I i) z) fun l =>
    deriv (fun s : ℂ => tendstoGtAtTop_2 N τ (I i) (z + s • Pi.single l 1)) 0).det
def MulIdentityAlgCondition : Prop := ∀ g, ∃ N : ℕ, 0 < N ∧ 8 ∣ N ∧ (∀ τ ∈ pNeEval g, ∀ z, mulIdentity_5 N τ z ≠ 0) ∧
  (∀ M, 0 < M → N ∣ M → ∃ c : ℝ, ∀ τ ∈ pNeEval g, ∀ l : idealMvPowerSeries_2 g → ℤ, AlgImpl (spanBound M τ) → AlgImpl (mulIdentity_5 N τ (mapsToIdentity τ fun i => l i / M)) →
    (g + 2) * sInfAlg (spanBound M τ) ≤ sInfAlg (mulIdentity_5 N τ (mapsToIdentity τ fun i => l i / M)) + c) ∧
  ∀ (M k r : ℕ) (𝒮 : Finset (MvPolynomial (Fin r × toLexInProof g N) ℂ)), ∀ τ ∈ pNeEval g, 0 < M → N * k.factorial ∣ M →
    ∑ H ∈ 𝒮, H.totalDegree ≤ k → (∀ H ∈ 𝒮, (∃ d : Fin r → ℕ, H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) ∧
      ∃ p : Fin r → idealMvPowerSeries_2 g → ℝ, MvPolynomial.eval (fun v => pointSubmodule N τ (p v.1) v.2) H ≠ 0) →
    ∃ l : Fin r → idealMvPowerSeries_2 g → ℤ, ∀ H ∈ 𝒮, MvPolynomial.eval (fun v => pointSubmodule N τ (fun i => l v.1 i / M) v.2) H ≠ 0
def SubmoduleFieldSubmoduleMatrix : Prop := submoduleField → submoduleMatrix → U1Impl → SubfieldDerivationCondition → UltrafilterDerivationCondition → MulIdentityAlgCondition → NumberFieldMvPolynomialCondition_51
def SubmoduleFieldCondition_2 : Prop := submoduleField → NumberFieldMvPolynomialCondition_51 → U1Impl → SubfieldDerivationCondition → UltrafilterSubfieldCondition → MvPolynomialSpanBoundCondition → AbsoluteValueMvPolynomialCondition_2 → UltrafilterDerivationCondition → SubringMvPolynomialCondition_7 → SubfieldMatrixCondition_2 → LieIntegralBoundCondition → SubringNumberFieldCondition_8

end OptimalSubvarieties.ThetaGaloisOrbits
