import P.TranscendenceValuations.MordellLangCurves.GeneralPosition

set_option autoImplicit false
noncomputable section
namespace ErgodicHeights.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal
abbrev IsUnitCondition := ℂ ≃+* ℂ
instance : MeasurableSpace IsUnitCondition := .comap (fun τ a => τ a) (inferInstance : MeasurableSpace (ℂ → ℂ))
abbrev valuationSubringInProof (ι : Type) := MvPolynomial ι ℂ
def ht {κ : Type} [Fintype κ] (P : Measure IsUnitCondition) (H : Submodule ℤ ℂ → ℝ) (x : κ → ℂ) : ℝ :=
  H (.span ℤ (Set.range x)) + ∫ τ : IsUnitCondition, Real.log ‖τ ∘ x‖ ∂P
structure MeasureIsProbabilityMeasureData where
  P : Measure IsUnitCondition
  arithmeticOrder : IsProbabilityMeasure P
  H : Submodule ℤ ℂ → ℝ
  int : ∀ a, Integrable (fun τ : IsUnitCondition => Real.log ‖τ a‖) P
  mono : ∀ M N, M ≠ ⊥ → N.FG → M ≤ N → H M ≤ H N
  mul : ∀ M N, M ≠ ⊥ → N ≠ ⊥ → M.FG → N.FG → H (M * N) = H M + H N
  pf : ∀ a ≠ 0, ht P H ![a] = 0
abbrev MeasureIsProbabilityMeasureData.h (A : MeasureIsProbabilityMeasureData) {κ : Type} [Fintype κ] (x : κ → ℂ) : ℝ := ht A.P A.H x
def MeasureIsProbabilityMeasureData.SubSubmoduleCondition (A : MeasureIsProbabilityMeasureData) : Prop := ∀ (c : Finset ℂ) (B : ℝ), {a ∈ Subfield.closure (c : Set ℂ) | A.h ![1, a] ≤ B}.Finite
structure NumberFieldFinrankCondition_4 extends MeasureIsProbabilityMeasureData where
  inlEqMvPolynomial : toMeasureIsProbabilityMeasureData.SubSubmoduleCondition

section uniformMordellCountSharpEqRoot
variable {ι κ κ' : Type}
def idealMvPolynomial_9 (p : Ideal (valuationSubringInProof ι)) : Set (ι → ℂ) := {x | p ≤ ValuationHeightToolkit.colLeSpan ℂ x}
def ev (s : κ → valuationSubringInProof ι) (x : ι → ℂ) : κ → ℂ := fun k => eval x (s k)
def mapDomainEqDegree (τ : IsUnitCondition) (s : κ → valuationSubringInProof ι) : κ → valuationSubringInProof ι := fun k => map (τ : ℂ →+* ℂ) (s k)
def idealValuationSubring_3 (τ : IsUnitCondition) (p : Ideal (valuationSubringInProof ι)) : Ideal (valuationSubringInProof ι) := p.map (MvPolynomial.map (τ : ℂ →+* ℂ) : valuationSubringInProof ι →+* valuationSubringInProof ι)
def gen (p : Ideal (valuationSubringInProof ι)) : Filter (ι → ℂ) := ⨅ g ∉ p, 𝓟 {x ∈ idealMvPolynomial_9 p | eval x g ≠ 0}
def elimInr (p : Ideal (valuationSubringInProof ι)) (r : ℕ) : Prop := p.IsPrime ∧ Algebra.trdeg ℂ (valuationSubringInProof ι ⧸ p) = r
abbrev CoeffConstantZeroCondition (p : Ideal (valuationSubringInProof ι)) := Submodule ℂ (valuationSubringInProof ι ⧸ p)
def aevalIdentity_2 (p : Ideal (valuationSubringInProof ι)) (s : κ → valuationSubringInProof ι) : CoeffConstantZeroCondition p := .span ℂ (Set.range fun k => Ideal.Quotient.mk p (s k))
def Sub {p : Ideal (valuationSubringInProof ι)} (B L : CoeffConstantZeroCondition p) : Prop := ∃ (g : valuationSubringInProof ι ⧸ p) (N : CoeffConstantZeroCondition p), g ≠ 0 ∧ N ≠ ⊥ ∧ N.FG ∧ .span ℂ {g} * B * N ≤ L * N
def existsDifferentiableOnMetric (ι : Type) : Option ι → valuationSubringInProof ι := fun o => o.elim 1 X
def ContainsSpecialLinearImpl (p : Ideal (valuationSubringInProof ι)) (s : κ → valuationSubringInProof ι) : Prop := ∃ m, Sub (aevalIdentity_2 p (existsDifferentiableOnMetric ι)) (aevalIdentity_2 p s ^ (m + 1))
def CardSubmoduleCondition {p : Ideal (valuationSubringInProof ι)} (L : CoeffConstantZeroCondition p) (r δ : ℕ) : Prop := 0 < δ ∧ ∃ b₀ : CoeffConstantZeroCondition p, b₀.FG ∧ ∀ b : CoeffConstantZeroCondition p, b.FG → b₀ ≤ b →
  Tendsto (fun e : ℕ => (Module.finrank ℂ ↥(L ^ e * b) : ℝ) * r.factorial / e ^ r) atTop (𝓝 δ)
def starIdentity_3 {r : ℕ} (p : Ideal (valuationSubringInProof ι)) (q : Fin (r + 1) → valuationSubringInProof ι) (t : Fin r → ℂ) : Set (ι → ℂ) :=
  {z ∈ idealMvPolynomial_9 p | ev q z 0 ≠ 0 ∧ ∀ i, ev q z i.succ = t i * ev q z 0}
def mvPowerSeries {r : ℕ} (ν : Measure (Fin r → ℂ)) (c : ℝ) : Prop := IsProbabilityMeasure ν ∧ ν ≪ volume ∧
  (∀ θ : Fin r → ℂ, (∀ i, ‖θ i‖ = 1) → ν.map (θ * ·) = ν) ∧ ∫⁻ t, .ofReal (∑ i, |Real.log ‖t i‖|) ∂ν ≤ .ofReal c ∧ 0 ≤ c
def IsProbabilityMeasureMeasurableSet {r : ℕ} (p : Ideal (valuationSubringInProof ι)) (q : Fin (r + 1) → valuationSubringInProof ι) (ν : Measure (Fin r → ℂ)) (δ : ℕ) (m : Measure (ι → ℂ)) : Prop :=
  IsProbabilityMeasure m ∧ ∀ S, MeasurableSet S → δ * m S = ∫⁻ t, (S ∩ starIdentity_3 p q t).encard ∂ν
structure ExpExpSymCondition (ι : Type) where
  n : ℕ
  a : Fin n → valuationSubringInProof ι
  b : Fin n → valuationSubringInProof ι
  t : NNReal
def ExpExpSymCondition.at (ψ : ExpExpSymCondition ι) (τ : IsUnitCondition) (z : ι → ℂ) : ℝ := Real.log (max ‖ev (mapDomainEqDegree τ ψ.a) z‖ ‖ev (mapDomainEqDegree τ ψ.b) z‖) -
  Real.log (max (Real.exp (-ψ.t) * ‖ev (mapDomainEqDegree τ ψ.a) z‖) ‖ev (mapDomainEqDegree τ ψ.b) z‖)
def submoduleInProof_3 (χ : IsUnitCondition → ℝ) : Prop := Measurable χ ∧ ∃ C, ∀ τ, |χ τ| ≤ C
abbrev PriorityBleLeOfBleEqTrueBleClass (ι : Type) := IsUnitCondition → Measure (ι → ℂ)
variable (A : NumberFieldFinrankCondition_4)
def PriorityBleLeOfBleEqTrueBleClass.SubringLamCondition (p : Ideal (valuationSubringInProof ι)) (m : PriorityBleLeOfBleEqTrueBleClass ι) : Prop := (∀ᵐ τ ∂A.P, IsProbabilityMeasure (m τ) ∧ m τ (idealMvPolynomial_9 (idealValuationSubring_3 τ p))ᶜ = 0) ∧
  (∀ ψ : ExpExpSymCondition ι, AEMeasurable (fun τ => ∫ z, ψ.at τ z ∂m τ) A.P) ∧ ∀ g ∉ p, ∀ᵐ τ ∂A.P, m τ {z | eval z (map (τ : ℂ →+* ℂ) g) = 0} = 0
def completionIdentity (m : PriorityBleLeOfBleEqTrueBleClass ι) (χ : IsUnitCondition → ℝ) (ψ : ExpExpSymCondition ι) (y : ι → ℂ) : ℝ := ∫ τ, χ τ * (ψ.at τ (τ ∘ y) - ∫ z, ψ.at τ z ∂m τ) ∂A.P
def SubmoduleGenCondition [Fintype κ] (p : Ideal (valuationSubringInProof ι)) (s : κ → valuationSubringInProof ι) (η : ℝ) (m : PriorityBleLeOfBleEqTrueBleClass ι) : Prop := m.SubringLamCondition A p ∧
  ∀ n (χ : Fin n → IsUnitCondition → ℝ) (ψ : Fin n → ExpExpSymCondition ι), (∀ i, submoduleInProof_3 (χ i)) → ∀ δ > 0, ∃ᶠ y in gen p, A.h (ev s y) - η - δ ≤ ∑ i, completionIdentity A m (χ i) (ψ i) y
def SubmoduleTendstoCondition (p : Ideal (valuationSubringInProof ι)) (𝓕 : Filter (ι → ℂ)) (μ : PriorityBleLeOfBleEqTrueBleClass ι) : Prop := μ.SubringLamCondition A p ∧ ∀ χ ψ, submoduleInProof_3 χ → Tendsto (completionIdentity A μ χ ψ) 𝓕 (𝓝 0)
end uniformMordellCountSharpEqRoot

structure addSubgroupLam (d : ℕ) where
  κ : Type
  [fin : Fintype κ]
  J : Ideal (valuationSubringInProof κ)
  F : κ → valuationSubringInProof κ
  hom : ∀ k, (F k).IsHomogeneous d
  cone : ∀ x ∈ idealMvPolynomial_9 J, ∀ c : ℂ, c • x ∈ idealMvPolynomial_9 J
  maps : Set.MapsTo (ev F) (idealMvPolynomial_9 J) (idealMvPolynomial_9 J)
  nz : ∀ x ∈ idealMvPolynomial_9 J, ev F x = 0 → x = 0
attribute [instance] addSubgroupLam.fin
section dyn
variable {ι I : Type} [Fintype I] {d : ℕ} (A : NumberFieldFinrankCondition_4)
def prodMemF (C : addSubgroupLam d) (x : C.κ → ℂ) : ℝ := limUnder atTop fun l => A.h ((ev C.F)^[l] x) / d ^ l
def grImpl {κ : Type} [Fintype κ] (F : κ → valuationSubringInProof κ) (d : ℕ) (z : κ → ℂ) : ℝ := limUnder atTop fun l => Real.log ‖(ev F)^[l] z‖ / d ^ l
def addSubgroupLam.submoduleInProof_22 (C : addSubgroupLam d) (x : C.κ → ℂ) : Prop := ∃ a b, a < b ∧ ∃ c : ℂ, (ev C.F)^[b] x = c • (ev C.F)^[a] x
variable (p : Ideal (valuationSubringInProof ι)) (C : I → addSubgroupLam d) (s : ∀ i, (C i).κ → valuationSubringInProof ι)
def subringInProof_3 : Prop := 2 ≤ d ∧ ∀ i, Set.MapsTo (ev (s i)) (idealMvPolynomial_9 p) (idealMvPolynomial_9 (C i).J) ∧ ∃ k, s i k ∉ p
def smImpl : Filter (ι → ℂ) := gen p ⊓ ⨅ i, comap (fun x => prodMemF A (C i) (ev (s i) x)) (𝓝 0)
def evalEqSum (l : ℕ) : (∀ i, (C i).κ) → valuationSubringInProof ι := fun k => ∏ i, bind₁ (s i) ((bind₁ (C i).F)^[l] (X (k i)))
def EvalIsCompactCondition [Fintype ι] (τ : IsUnitCondition) {r : ℕ} (ν : Measure (Fin r → ℂ)) (δ : ℕ) (μ : Measure (ι → ℂ)) : Prop :=
  (∀ g ∉ idealValuationSubring_3 τ p, μ {z | eval z g = 0} = 0) ∧ ∀ (D : Set (Fin r → ℂ)) (γ : (Fin r → ℂ) → ι → ℂ) L, IsCompact D → LipschitzOnWith L γ D →
    (∀ z ∈ D, γ z ∈ idealMvPolynomial_9 (idealValuationSubring_3 τ p) ∧ ∀ i, ev (mapDomainEqDegree τ (s i)) (γ z) ≠ 0) → ∃ (q : ℕ → Fin (r + 1) → valuationSubringInProof ι) (m : ℕ → Measure (ι → ℂ)),
      (∀ l, IsProbabilityMeasureMeasurableSet (idealValuationSubring_3 τ p) (q l) ν (d ^ (l * r) * δ) (m l) ∧ ContainsSpecialLinearImpl (idealValuationSubring_3 τ p) (q l) ∧ ∃ c : ℝ, ∀ z ∈ idealMvPolynomial_9 (idealValuationSubring_3 τ p),
        ‖ev (mapDomainEqDegree τ (evalEqSum C s l)) z‖ ≤ c * ‖ev (q l) z‖ ∧ ‖ev (q l) z‖ ≤ c * ‖ev (mapDomainEqDegree τ (evalEqSum C s l)) z‖) ∧
      (∀ φ : (ι → ℂ) →ᵇ ℝ, Tendsto (fun l => ∫ z, φ z ∂m l) atTop (𝓝 (∫ z, φ z ∂μ))) ∧
      TendstoUniformlyOn (fun l z => Real.log ‖ev (q l) (γ z)‖ / d ^ l) (fun z => ∑ i, grImpl (mapDomainEqDegree τ (C i).F) d (ev (mapDomainEqDegree τ (s i)) (γ z))) atTop D
def MatrixDerivationCondition {Ω : Type} [Field Ω] [Algebra ℂ Ω] (y : ∀ i, (C i).κ → Ω) : Prop :=
  subringInProof_3 (ValuationHeightToolkit.colLeSpan ℂ fun k : Σ i, (C i).κ => y k.1 k.2) C (fun i k => X ⟨i, k⟩) ∧
    (smImpl A (ValuationHeightToolkit.colLeSpan ℂ fun k : Σ i, (C i).κ => y k.1 k.2) C fun i k => X ⟨i, k⟩).NeBot
end dyn
def TendstoIioCondition (S : Set ℕ) : Prop := Tendsto (fun n : ℕ => ((S ∩ Set.Iio n).ncard : ℝ) / n) atTop (𝓝 0)
def eNNRealLeBall (N : ℕ) (a : ℕ → ℝ) : ℝ := (∑ n ∈ Finset.range N, a n) / N
def SpanCoeffCondition {ι : Type} (c : Finset ℂ) (p : Ideal (valuationSubringInProof ι)) : Prop := p ≤ .span {g ∈ p | ∀ m, g.coeff m ∈ Subfield.closure (c : Set ℂ)}
def ElimInrCondition_3 (P : ∀ (ι : Type) [Fintype ι], Ideal (valuationSubringInProof ι) → ℕ → Prop) : Prop := ∀ (ι : Type) [Fintype ι] p r, elimInr p r → P ι p r

def subringInProof_11 : Prop := ∀ (B : Type) (P : valuationSubringInProof B), P ≠ 0 → let μ := Measure.infinitePi fun _ : B => (volume : Measure ℝ).restrict (Set.Ioc 0 1)
  let f := fun θ : B → ℝ => ‖eval (fun b => Complex.exp (2 * Real.pi * Complex.I * θ b)) P‖
  (∀ᵐ θ ∂μ, f θ ≠ 0) ∧ Integrable (fun θ => Real.log (f θ)) μ ∧ ∀ m ∈ P.support, Real.log ‖P.coeff m‖ ≤ ∫ θ, Real.log (f θ) ∂μ + Real.log 2 * ∑ b ∈ P.vars, (P.degreeOf b : ℝ)
def PtsMatrixCondition : Prop := ∀ (F L : Type) [Field F] [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] (v : AbsoluteValue F ℝ), IsNonarchimedean v →
  ∃ w : AbsoluteValue L ℝ, IsNonarchimedean w ∧ ∀ a, w (algebraMap F L a) = v a
def MeasurableIsAlgebraicCondition {F Ω : Type} [Field F] [MeasurableSpace Ω] (μ : Measure Ω) (σ : F → Ω → ℂ) : Prop := (∀ a, Measurable (σ a)) ∧ σ 1 =ᵐ[μ] 1 ∧
  ∀ a b, σ (a + b) =ᵐ[μ] σ a + σ b ∧ σ (a * b) =ᵐ[μ] σ a * σ b
def SubringMatrixCondition_3 : Prop := ∀ (F L Ω : Type) [Field F] [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [MeasurableSpace Ω] (μ : Measure Ω) (σ : F → Ω → ℂ),
  MeasurableIsAlgebraicCondition μ σ → ∃ σ' : L → Ω → ℂ, MeasurableIsAlgebraicCondition μ σ' ∧ ∀ a, σ' (algebraMap F L a) =ᵐ[μ] σ a
def MeasurableSpaceMeasureCondition_6 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (σ : ℂ → Ω → ℂ), MeasurableIsAlgebraicCondition μ σ →
  ∃ P : Measure IsUnitCondition, P.map (fun τ a => τ a) = μ.map fun ω a => σ a ω
def IntegrableLogCondition : Prop := ∀ (A : MeasureIsProbabilityMeasureData) (κ κ' : Type) [Fintype κ] [Fintype κ'] (x : κ → ℂ), x ≠ 0 → Integrable (fun τ : IsUnitCondition => Real.log ‖τ ∘ x‖) A.P ∧ 0 ≤ A.h x ∧
  (∀ c : ℂ, c ≠ 0 → A.h (c • x) = A.h x) ∧ (∀ n : ℕ, A.h (x ^ n) = n * A.h x) ∧ (∀ y : κ' → ℂ, y ≠ 0 → A.h (fun k : κ × κ' => x k.1 * y k.2) = A.h x + A.h y) ∧
  (∀ y : κ' → ℂ, y ≠ 0 → Set.range y ⊆ insert 0 (Set.range x) → A.h y ≤ A.h x) ∧
  (∀ a : Matrix κ' κ ℂ, a.mulVec x ≠ 0 → A.h (a.mulVec x) ≤ A.h (fun k : κ' × κ => a k.1 k.2) + A.h x + Real.log (Fintype.card κ)) ∧
  (∀ k, x k ≠ 0 → ∫ τ : IsUnitCondition, (Real.log ‖τ ∘ x‖ - Real.log ‖τ (x k)‖) ∂A.P ≤ A.h x ∧ A.h x ≤ ∑ j, A.h ![x k, x j]) ∧
  ∀ R : ℝ, (∀ k, IsIntegral ℤ (x k) ∧ ∀ τ : IsUnitCondition, ‖τ (x k)‖ ≤ R) → A.h x ≤ Real.log R
def MatrixSubmoduleArithmeticAction {F I : Type} [Field F] (v : I → AbsoluteValue F ℝ) : Prop := (∀ i, IsNonarchimedean (v i)) ∧ ∀ a ≠ 0, {i | v i a ≠ 1}.Finite
def ValuationSubringComapCondition : Prop := ∀ (B F : Type) [Field F] [Algebra (MvPolynomial B ℤ) F] [IsFractionRing (MvPolynomial B ℤ) F] (m : MvPolynomial B ℤ → ℝ),
  (∀ P Q, P ≠ 0 → Q ≠ 0 → m (P * Q) = m P + m Q) → (∀ P ≠ 0, 0 ≤ m P + ∑ᶠ b, (P.degreeOf b : ℝ)) → ∃ (I : Type) (v : I → AbsoluteValue F ℝ), MatrixSubmoduleArithmeticAction v ∧
    ∀ P ≠ 0, ∑ᶠ i, Real.log (v i (algebraMap _ F P)) = - m P ∧ ∀ Q, IsRelPrime P Q →
      ∑ᶠ i, Real.log (max (v i (algebraMap _ F P)) (v i (algebraMap _ F Q))) = ∑ᶠ b, (max (P.degreeOf b) (Q.degreeOf b) : ℕ)
structure Base where
  F : IntermediateField ℚ ℂ
  alg : Algebra.IsAlgebraic F ℂ
  rat : ∀ a ∈ F, IsAlgebraic ℚ a → a ∈ (⊥ : IntermediateField ℚ ℂ)
  I : Type
  v : I → AbsoluteValue F ℝ
  mvPolynomialIffValuation : MatrixSubmoduleArithmeticAction v
  Ω : Type
  [ms : MeasurableSpace Ω]
  μ : Measure Ω
  arithmeticOrder : IsProbabilityMeasure μ
  σ : F → Ω → ℂ
  hom : MeasurableIsAlgebraicCondition μ σ
  pf : ∀ a ≠ 0, Integrable (fun ω => Real.log ‖σ a ω‖) μ ∧ ∑ᶠ i, Real.log (v i a) + ∫ ω, Real.log ‖σ a ω‖ ∂μ = 0
  inlEqMvPolynomial : ∀ (c : Finset ℂ) (B : ℝ), {a : F | IsAlgebraic (IntermediateField.adjoin ℚ (c : Set ℂ)) (a : ℂ) ∧
    ∑ᶠ i, Real.log (max 1 (v i a)) + ∫ ω, Real.log (max 1 ‖σ a ω‖) ∂μ ≤ B}.Finite
attribute [instance] Base.ms
def MvPolynomialAlgebraicIndependent_5 : Prop := ∀ (B : Type) (t : B → ℂ) (S : Set B) (P Q : MvPolynomial B ℤ), AlgebraicIndependent ℚ t → P ≠ 0 → IsRelPrime P Q →
  IsAlgebraic (IntermediateField.adjoin ℚ (t '' S)) (aeval t Q / aeval t P) → ↑P.vars ⊆ S ∧ ↑Q.vars ⊆ S
def SubringBaseCondition : Prop := subringInProof_11 → ValuationSubringComapCondition → MvPolynomialAlgebraicIndependent_5 → Nonempty Base
def LamSurjectiveCondition : Prop := ∀ (F : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic F ℂ], ∃ ν : Measure IsUnitCondition, IsProbabilityMeasure ν ∧ (∀ a ∈ F, ∀ᵐ g ∂ν, g a = a) ∧
  (∀ g : ℂ ≃ₐ[F] ℂ, ν.map g.toRingEquiv.trans = ν) ∧ ∀ (a : ℂ) (f : ℂ → ℝ), ∫ g, f (g a) ∂ν = (((minpoly F a).aroots ℂ).map f).sum / (minpoly F a).natDegree
def BaseSubmoduleCondition : Prop := PtsMatrixCondition → LamSurjectiveCondition → ∀ b : Base, ∃ H : Submodule ℤ ℂ → ℝ, (∀ M N, M ≠ ⊥ → N.FG → (M ≤ N → H M ≤ H N) ∧ (N ≠ ⊥ → M.FG → H (M * N) = H M + H N)) ∧
  (∀ (g : ℂ ≃ₐ[b.F] ℂ) (S : Set ℂ), S.Finite → H (.span ℤ (g '' S)) = H (.span ℤ S)) ∧
  (∀ a ≠ 0, H (.span ℤ {a}) = (∑ᶠ i, Real.log (b.v i ((minpoly b.F a).coeff 0))) / (minpoly b.F a).natDegree) ∧
  ∀ a : b.F, H (.span ℤ {1, (a : ℂ)}) = ∑ᶠ i, Real.log (max 1 (b.v i a))
def BaseMeasureCondition : Prop := SubringMatrixCondition_3 → MeasurableSpaceMeasureCondition_6 → LamSurjectiveCondition → ∀ b : Base, ∃ P : Measure IsUnitCondition, IsProbabilityMeasure P ∧ (∀ g : ℂ ≃ₐ[b.F] ℂ, P.map g.toRingEquiv.trans = P) ∧
  (∀ a : b.F, P.map (fun τ => τ a) = b.μ.map (b.σ a)) ∧ ∀ a, Integrable (fun τ : IsUnitCondition => Real.log ‖τ a‖) P
def valuationSubringOver : Prop := IntegrableLogCondition → ∀ (A : MeasureIsProbabilityMeasureData) (K : Type) [Field K] [NumberField K] (j : K →+* ℂ), (∀ j' : K →+* ℂ, ∃ g : IsUnitCondition, g ∘ j = j' ∧ A.P.map g.trans = A.P) →
  ∀ n (x : Fin n → K), x ≠ 0 → A.h (j ∘ x) = Height.logHeight x / Module.finrank ℚ K
def IntermediateFieldIsAlgebraic_5 : Prop := IntegrableLogCondition → ∀ (A : MeasureIsProbabilityMeasureData) (F : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic F ℂ], (∀ (g : ℂ ≃ₐ[F] ℂ) a, A.h ![1, g a] = A.h ![1, a]) →
  (∀ (c : Finset ℂ) (B : ℝ), {a ∈ F | IsAlgebraic (IntermediateField.adjoin ℚ (c : Set ℂ)) a ∧ A.h ![1, a] ≤ B}.Finite) → A.SubSubmoduleCondition
def NumberFieldHeightCondition : Prop := ∃ A : NumberFieldFinrankCondition_4, ∀ (K : Type) [Field K] [NumberField K] (j : K →+* ℂ) n (x : Fin n → K), x ≠ 0 →
  A.h (j ∘ x) = Height.logHeight x / Module.finrank ℚ K
def BaseCondition_11 : Prop := Nonempty Base → PtsMatrixCondition → SubringMatrixCondition_3 → MeasurableSpaceMeasureCondition_6 → LamSurjectiveCondition → IntegrableLogCondition → BaseSubmoduleCondition → BaseMeasureCondition → valuationSubringOver → IntermediateFieldIsAlgebraic_5 → NumberFieldHeightCondition
def IsProbabilityMeasureCondition_2 : Prop := ∀ (A : NumberFieldFinrankCondition_4) (τ : IsUnitCondition), ∃ A' : NumberFieldFinrankCondition_4, ∀ (κ : Type) [Fintype κ] (x : κ → ℂ), A'.h (τ ∘ x) = A.h x

def IsAlgClosedDenCondition : Prop := ∀ (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (a : κ → valuationSubringInProof ι) (g : valuationSubringInProof ι), aeval y g ≠ 0 →
  (gen (ValuationHeightToolkit.colLeSpan ℂ y)).NeBot ∧ Filter.map (fun x => (eval x g)⁻¹ • ev a x) (gen (ValuationHeightToolkit.colLeSpan ℂ y)) = gen (ValuationHeightToolkit.colLeSpan ℂ fun k => aeval y (a k) / aeval y g)
def NumberFieldFinrankCondition_2 : Prop := ElimInrCondition_3 fun ι _ p r => (∀ B L M : CoeffConstantZeroCondition p, (Sub B L → Sub L M → Sub B M) ∧ (Sub B L → Sub (B * M) (L * M))) ∧
  ∀ (κ Ω : Type) [Fintype κ] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (s : κ → valuationSubringInProof ι), ValuationHeightToolkit.colLeSpan ℂ y = p → (∃ k, s k ∉ p) →
    (ContainsSpecialLinearImpl p s ↔ ValuationHeightToolkit.algebraicIndependentEqZero ℂ (ValuationHeightToolkit.totalDegreeEqAeval fun k => aeval y (s k)) = r) ∧ (ContainsSpecialLinearImpl p s → ∀ B : CoeffConstantZeroCondition p, B.FG → ∃ m, Sub B (aevalIdentity_2 p s ^ (m + 1))) ∧
    ∀ n (s' : Fin n → valuationSubringInProof ι) (j : ℕ), ContainsSpecialLinearImpl p s' → ValuationHeightToolkit.algebraicIndependentEqZero ℂ (ValuationHeightToolkit.totalDegreeEqAeval fun k => aeval y (s k)) = j → ∃ c > (0 : ℝ), ∀ b δ : ℕ, CardSubmoduleCondition (aevalIdentity_2 p s' * aevalIdentity_2 p s ^ b) r δ → c * b ^ j ≤ δ
def nonUnitalSubalgebra : Prop := ElimInrCondition_3 fun ι _ p r => ∀ (κ : Type) [Fintype κ] (s : κ → valuationSubringInProof ι) (a : Fin (r + 1) → κ → ℂ), (∃ k, s k ∉ p) →
  ∃ ζ : Fin (r + 1) → κ → ℂ, (∀ i k, IsOfFinOrder (ζ i k)) ∧ ∃ n, aevalIdentity_2 p s ^ (n + 1) ≤ (aevalIdentity_2 p fun i => ∑ k, (a i k + ζ i k) • s k) * aevalIdentity_2 p s ^ n
def ValuationSubringContainsSpecial : Prop := ElimInrCondition_3 fun ι _ p r => (∀ (κ : Type) [Fintype κ] (s : κ → valuationSubringInProof ι), ContainsSpecialLinearImpl p s → ∃ δ, CardSubmoduleCondition (aevalIdentity_2 p s) r δ) ∧ ∀ (L L' : CoeffConstantZeroCondition p) δ, L.FG → L'.FG →
  CardSubmoduleCondition L r δ → (∀ a > 0, CardSubmoduleCondition (L ^ a) r (a ^ r * δ)) ∧ (Sub L L' → Sub L' L → CardSubmoduleCondition L' r δ) ∧ ∀ δ', CardSubmoduleCondition L' r δ' → Sub L L' → δ ≤ δ'
def SubringContainsSpecialLinear_3 : Prop := ElimInrCondition_3 fun ι _ p r => ∀ (q : Fin (r + 1) → valuationSubringInProof ι) δ, ContainsSpecialLinearImpl p q → CardSubmoduleCondition (aevalIdentity_2 p q) r δ →
  (∀ g ∉ p, ∃ w : valuationSubringInProof (Fin r), w ≠ 0 ∧ ∀ t, eval t w ≠ 0 → ∃ σ : Fin δ → (Fin r → ℂ) → ι → ℂ, (∀ j, ContinuousAt (σ j) t) ∧
    ∀ᶠ t' in 𝓝 t, Function.Injective (σ · t') ∧ Set.range (σ · t') = starIdentity_3 p q t' ∧ ∀ j, eval (σ j t') g ≠ 0) ∧ ∀ ν c, mvPowerSeries ν c → ∃! m, IsProbabilityMeasureMeasurableSet p q ν δ m
def ElimInrValuationSubringCondition : Prop := ElimInrCondition_3 fun ι _ p r => ∀ τ, elimInr (idealValuationSubring_3 τ p) r ∧ (∀ g : valuationSubringInProof ι, map (τ : ℂ →+* ℂ) g ∈ idealValuationSubring_3 τ p ↔ g ∈ p) ∧ idealMvPolynomial_9 (idealValuationSubring_3 τ p) = (τ ∘ ·) '' idealMvPolynomial_9 p ∧
  ∀ (κ : Type) [Fintype κ] (s : κ → valuationSubringInProof ι) δ, (ContainsSpecialLinearImpl p s → ContainsSpecialLinearImpl (idealValuationSubring_3 τ p) (mapDomainEqDegree τ s)) ∧ (CardSubmoduleCondition (aevalIdentity_2 p s) r δ → CardSubmoduleCondition (aevalIdentity_2 (idealValuationSubring_3 τ p) (mapDomainEqDegree τ s)) r δ)
def MeasurableSpaceMeasureCondition_2 : Prop := ∀ (ι : Type) [Fintype ι] (F : ι → valuationSubringInProof ι) (p I : Ideal (valuationSubringInProof ι)), p.IsPrime → I.IsPrime →
  (∀ a, ∀ b > 0, ⨅ j, (Ideal.comap (bind₁ F))^[a + b * j] p = I) → ∀ g ∉ I, TendstoIioCondition {n | g ∈ (Ideal.comap (bind₁ F))^[n] p}

def AffineHeightInlIdentityCondition : Prop := ∀ (A : NumberFieldFinrankCondition_4) (ι κ κ' : Type) [Fintype ι] [Fintype κ] [Fintype κ'] (p : Ideal (valuationSubringInProof ι)) (b : κ → valuationSubringInProof ι) (s : κ' → valuationSubringInProof ι), p.IsPrime → (∃ k, b k ∉ p) →
  Sub (aevalIdentity_2 p b) (aevalIdentity_2 p s) → ∃ c, ∀ᶠ y in gen p, A.h (ev b y) ≤ A.h (ev s y) + c
def submoduleInProof_44 : Prop := ∀ d (C : addSubgroupLam d), 2 ≤ d → (∀ A : NumberFieldFinrankCondition_4, ∃ c, ∀ x ∈ idealMvPolynomial_9 C.J, x ≠ 0 → (∀ l, |A.h ((ev C.F)^[l] x) - d ^ l * prodMemF A C x| ≤ c) ∧
    (prodMemF A C x = 0 ↔ C.submoduleInProof_22 x)) ∧ (∃ c, ∀ x ∈ idealMvPolynomial_9 C.J, x ≠ 0 → ∀ l, |Real.log ‖(ev C.F)^[l] x‖ - d ^ l * grImpl C.F d x| ≤ c) ∧
  ∀ (ι : Type) (p : Ideal (valuationSubringInProof ι)) (s : C.κ → valuationSubringInProof ι), p.IsPrime → Set.MapsTo (ev s) (idealMvPolynomial_9 p) (idealMvPolynomial_9 C.J) → Finite ι →
    Sub (aevalIdentity_2 p s ^ d) (aevalIdentity_2 p fun k => bind₁ s (C.F k))
def CardFiniteDimensionalCondition : Prop := ∀ r, ∃ c > (0 : ℝ), ∀ (A : NumberFieldFinrankCondition_4) (ι κ : Type) [Fintype ι] [Fintype κ] (p : Ideal (valuationSubringInProof ι)) (s : κ → valuationSubringInProof ι) (l : Fin 2 → valuationSubringInProof ι) (u v : ℕ) (η H : ℝ),
  elimInr p r → ContainsSpecialLinearImpl p s → l 0 ∉ p → 0 < u → 0 < v → Sub (aevalIdentity_2 p l ^ v) (aevalIdentity_2 p s ^ u) → (∃ᶠ x in gen p, A.h (ev s x) ≤ η ∧ A.h (ev l x) ≤ H) →
    ∀ δ > 0, ∀ᶠ y in gen p, A.h (ev l y) ≤ 3 * H + c * u / v * (η + A.h (ev s y)) + δ
def SubgroupMvPolynomialCondition_4 : Prop := ∀ (ρ k : ℕ) (M₁ M₂ M₃ M₄ : Matrix (Fin ρ) (Fin ρ) ℂ) (ε : ℝ), 0 < ε → ε ≤ 1 → (Matrix.fromBlocks M₁ M₂ M₃ M₄).rank ≤ ρ + k →
  ‖M₁.det * M₄.det‖ * ε ^ k ≤ 4 ^ ρ * (2 * ρ).factorial * ∏ i, max (ε * ‖fun j => M₁ i j‖) ‖fun j => M₂ i j‖ * max ‖fun j => M₃ i j‖ ‖fun j => M₄ i j‖
def IsCompactSpanBoundCondition : Prop := ∀ (ι : Type) (p : Ideal (valuationSubringInProof ι)) (ρ k J : ℕ) (β : Fin ρ → valuationSubringInProof ι) (ψ : ExpExpSymCondition ι) (x y : Fin ρ → ι → ℂ) (τ : IsUnitCondition),
  (∀ i, x i ∈ idealMvPolynomial_9 p ∧ y i ∈ idealMvPolynomial_9 p ∧ ev (Sum.elim ψ.a ψ.b) (x i) ≠ 0 ∧ ev (Sum.elim ψ.a ψ.b) (y i) ≠ 0) →
  Module.finrank ℂ ↥(aevalIdentity_2 p (Sum.elim ψ.a ψ.b) ^ J * aevalIdentity_2 p β) ≤ ρ + k → let D := fun x : Fin ρ → ι → ℂ => (Matrix.of fun i => ev β (x i)).det
  D x ≠ 0 → D y ≠ 0 → let differentiableOnGtEval := fun x : Fin ρ → ι → ℂ => ∑ i, Real.log ‖τ ∘ ev β (x i)‖ - Real.log ‖τ (D x)‖
    J * ∑ i, (ψ.at τ (τ ∘ x i) - ψ.at τ (τ ∘ y i)) ≤ k * J * ψ.t + differentiableOnGtEval x + differentiableOnGtEval y + ρ * (8 * ψ.n + 2 + 2 * Real.log (2 * ρ))
def ValuationSubringContainsSpecial_4 : Prop := ElimInrCondition_3 fun ι _ p r => ∀ (A : NumberFieldFinrankCondition_4) (κ : Type) [Fintype κ] (s : κ → valuationSubringInProof ι) n (ψ : Fin n → ExpExpSymCondition ι) (u v : Fin n → ℕ) (ε : Fin n → ℝ) (B δ : ℝ), ContainsSpecialLinearImpl p s → 0 < δ →
  (∀ i, 0 < u i ∧ 0 < v i ∧ ε i ∈ Set.Ioc (0 : ℝ) 1 ∧ Sub (aevalIdentity_2 p (Sum.elim (ψ i).a (ψ i).b) ^ v i) (aevalIdentity_2 p s ^ u i)) →
  ∃ (ρ : ℕ) (β : Fin ρ → valuationSubringInProof ι) (g : valuationSubringInProof ι), g ∉ p ∧ (∀ a : Fin ρ → ℂ, ∑ i, a i • β i ∈ p → a = 0) ∧ ∀ (χ : Fin n → IsUnitCondition → ℝ) (S : Fin 2 → Set (ι → ℂ)),
    (∀ i, Measurable (χ i)) → (∀ τ, ∑ i, |χ i τ| * u i / (v i * ε i) ≤ 1) → (∀ k, (∀ x ∈ S k, x ∈ idealMvPolynomial_9 p ∧ eval x g ≠ 0 ∧ A.h (ev s x) ≤ B) ∧
      ∀ a : Fin ρ → ℂ, (∀ x ∈ S k, eval x (∑ i, a i • β i) = 0) → a = 0) → ∃ x ∈ S 0, ∃ y ∈ S 1,
      ∑ i, ∫ τ, (χ i τ * ((ψ i).at τ (τ ∘ x) - (ψ i).at τ (τ ∘ y)) - |χ i τ| * (2 ^ r * ε i * (ψ i).t)) ∂A.P ≤ A.h (ev s x) + A.h (ev s y) + δ
def IntermediateFieldGeneralType : Prop := ElimInrCondition_3 fun ι _ p r => ∀ (A : NumberFieldFinrankCondition_4) (κ : Type) [Fintype κ] (s : κ → valuationSubringInProof ι) η η' m m' (ψ : ℕ → ExpExpSymCondition ι) (u v : ℕ → ℕ), ContainsSpecialLinearImpl p s →
  SubmoduleGenCondition A p s η m → SubmoduleGenCondition A p s η' m' → (∀ i, 0 < u i ∧ 0 < v i ∧ Sub (aevalIdentity_2 p (Sum.elim (ψ i).a (ψ i).b) ^ v i) (aevalIdentity_2 p s ^ u i)) →
    ∃ D : IsUnitCondition → ℝ, Integrable D A.P ∧ 0 ≤ D ∧ ∫ τ, D τ ∂A.P ≤ η + η' ∧ ∀ᵐ τ ∂A.P, ∀ i, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      |∫ z, (ψ i).at τ z ∂m τ - ∫ z, (ψ i).at τ z ∂m' τ| ≤ 2 ^ r * ε * (ψ i).t + u i / v i * D τ / ε
def ValuationSubringContainsSpecial_3 : Prop := ElimInrCondition_3 fun ι _ p r => ∀ (A : NumberFieldFinrankCondition_4) (κ : Type) [Fintype κ] (s : κ → valuationSubringInProof ι) (q : Fin (r + 1) → valuationSubringInProof ι) δ ν c (α β : ℝ) (m : PriorityBleLeOfBleEqTrueBleClass ι), ContainsSpecialLinearImpl p q →
  CardSubmoduleCondition (aevalIdentity_2 p q) r δ → mvPowerSeries ν c → 0 ≤ β → (∃ k, s k ∉ p) → (∀ τ, IsProbabilityMeasureMeasurableSet (idealValuationSubring_3 τ p) (mapDomainEqDegree τ q) ν δ (m τ)) →
    (∀ᶠ y in gen p, A.h (ev s y) ≤ α + β * A.h (ev q y)) → SubmoduleGenCondition A p s (α + β * c) m
def valuationStrictBound_2 {ι : Type} [Fintype ι] (a : Option ι → GaussianInt) (b : ℕ) (t : NNRat) (z : ι → ℂ) : ℝ :=
  let f := ‖(a none : ℂ) + ∑ i, (a (some i) : ℂ) * z i‖; Real.log (max f (b + 1)) - Real.log (max (Real.exp (-t) * f) (b + 1))
def ProbabilityMeasureMeasureCondition : Prop := ∀ (ι : Type) [Fintype ι], (∀ m m' : ProbabilityMeasure (ι → ℂ), 
    (∀ a b t, ∫ z, valuationStrictBound_2 a b t z ∂(m : Measure (ι → ℂ)) = ∫ z, valuationStrictBound_2 a b t z ∂(m' : Measure (ι → ℂ))) → m = m') ∧
  ∀ (m : ℕ → ProbabilityMeasure (ι → ℂ)) (Λ : (Option ι → GaussianInt) → ℕ → NNRat → ℝ),
    (∀ a b t, Tendsto (fun n => ∫ z, valuationStrictBound_2 a b t z ∂(m n : Measure (ι → ℂ))) atTop (𝓝 (Λ a b t))) →
    (∀ a, Tendsto (Λ a · 1) atTop (𝓝 0)) → ∃ m', Tendsto m atTop (𝓝 m')
def IsCompactNNRealCondition : Prop := ∀ r n (D : Set (Fin r → ℂ)), IsCompact D → ∃ c : ℝ, ∀ (γ : (Fin r → ℂ) → Fin n → ℂ) (L : NNReal) (Q : ℕ), 1 ≤ L → 0 < Q → LipschitzOnWith L γ D →
  (∀ z ∈ D, ‖γ z‖ = 1) → ({a : Fin (r + 1) → Fin n → Fin Q × Fin Q | ∃ z ∈ D, ‖fun i => ∑ k, (((a i k).1 : ℕ) + ((a i k).2 : ℕ) * Complex.I) * γ z k‖ < 1 / 4}.ncard : ℝ)
    * Q ^ 2 ≤ c * L ^ (2 * r) * Q ^ (2 * n * (r + 1))

end ErgodicHeights.A
