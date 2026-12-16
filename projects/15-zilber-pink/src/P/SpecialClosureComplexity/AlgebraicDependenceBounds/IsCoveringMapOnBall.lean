import P.SpecialClosureComplexity.AlgebraicDependenceBounds.IsOpenIsConnectedCondition
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.UncurryIsWeightedHomogeneous

set_option autoImplicit false
noncomputable section
namespace PureShimura.AlgebraicCoordinates.H
open MvPolynomial W V K
open BaseChangeLmulCharpolyBaseChangeTheory (subringInProof_16)
open SiegelModularVarieties.F (AlgebraicNumbersImpl)

section
variable {κ : Type} [Fintype κ]
abbrev ez (v : κ → ℂ) : MvPolynomial κ subringInProof_16 →+* ℂ := eval₂Hom subringInProof_16.subtype v
abbrev mvPolynomialSubring (σ : ℂ ≃+* ℂ) (v : κ → ℂ) : MvPolynomial κ subringInProof_16 →+* ℂ := eval₂Hom (σ.toRingHom.comp subringInProof_16.subtype) v
def TotalDegreeCondition (B : ℝ) (Q : ℕ) (f : MvPolynomial κ subringInProof_16) : Prop := f.totalDegree ≤ Q ∧ ∀ σ v, ‖mvPolynomialSubring σ v f‖ ≤ Real.exp B * (1 + ‖v‖) ^ Q
def AdjoinRangeCondition (B : ℝ) (k : ℕ) (a : ℂ) (x : κ → ℂ) : Prop := ∃ P : Polynomial (MvPolynomial κ subringInProof_16), P.Monic ∧ P.eval₂ (ez x) a = 0 ∧
  ∀ σ v t, P.eval₂ (mvPolynomialSubring σ v) t = 0 → ‖t‖ ≤ Real.exp B * (1 + ‖v‖) ^ k
end
def CharZeroIsAlgClosedCondition_8 : Prop := ∀ e n, ∃ c : ℕ, ∀ (κ Λ : Type) [Fintype κ] [Fintype Λ] (ω : κ → ℂ) (j : Fin e → κ) (Q k k' : ℕ) (B : ℝ)
  (a a' p h : MvPolynomial κ subringInProof_16) (b b' : Λ → MvPolynomial κ subringInProof_16), Fintype.card κ ≤ n → Fintype.card Λ ≤ Q → k ≤ Q → 0 < k → 0 ≤ B →
  AlgebraicIndependent AlgebraicNumbersImpl (ω ∘ j) → (∀ o, SubmoduleMatrixCondition Q (ω ∘ j) (ω o) ∧ AdjoinRangeCondition B Q (ω o) (ω ∘ j)) → TotalDegreeCondition B Q a → TotalDegreeCondition B Q a' → ez ω a' ≠ 0 →
  ez ω p ≠ 0 → (∀ l, TotalDegreeCondition B Q (b l) ∧ TotalDegreeCondition B Q (b' l) ∧ ez ω (b' l) ≠ 0) →
  (∀ i, ∃ l l', ez ω (b l') ≠ 0 ∧ (ez ω (b l') / ez ω (b' l') - ez ω (b l) / ez ω (b' l)) * ω (j i) = ez ω (b l') / ez ω (b' l')) →
  (∀ N₀, ∃ N ≥ N₀, ∃ K ≥ 0, ∀ v ∈ IsOpenIsConnectedCondition ω, ez v a' ≠ 0 → ez v p ≠ 0 → ∀ ρ : ℝ, 1 ≤ ρ →
    (∀ l, ez v (b' l) ≠ 0 ∧ ‖ez v (b l) / ez v (b' l)‖ ≤ ρ) →
      ‖ez v a / ez v a'‖ ^ N * ‖ez v p‖ ≤ K * ρ ^ (k * N + k') * ‖ez v h‖) →
  ∃ d, d ≠ 0 ∧ PowLePowRightOneLeTwoCondition ((Q + B + 2) ^ c) d ∧ Le ((Q + B + 2) ^ c) k (d * (ez ω a / ez ω a'))
    fun o : Option Λ => o.elim 1 fun l => ez ω (b l) / ez ω (b' l)
def afImpl {e : ℕ} (s : Fin (e + 1) → ℂ) (j : Fin e) : ℂ := s j.succ / s 0
def SubringElimCondition : Prop := MvPolynomialSubringCondition_3 fun c D _ M w z Δ => ∀ A (M' k : ℕ) a y, AddSubgroupEncardCondition z A → 0 < M' → M ∣ M' → D.subringInProof_4 M' (w * k) a →
  mvPolynomialAeval_5 D.X (fun x (o : Option _) => o.elim (a x) (sAImpl z A x)) y → sAImpl z A y 0 ≠ 0 ∧ AlgebraicIndependent AlgebraicNumbersImpl (afImpl (sAImpl z A y)) ∧
    (IsIntegral (subfieldInProof_5 (afImpl (sAImpl z A y))) (a y / sAImpl z A y 0 ^ k) → SubmoduleMatrixCondition ((Δ + M' + k + 2) ^ c) (afImpl (sAImpl z A y)) (a y / sAImpl z A y 0 ^ k) ∧
      Int (Set.univ : Set Unit) AlgebraicNumbersImpl k (fun _ => a y / sAImpl z A y 0 ^ k) fun _ => (Fin.cons 1 (afImpl (sAImpl z A y)) : Fin (existsFderivContDiff D + 1) → ℂ))
def IsCoveringMapOnCondition_2 : Prop := ElimMvPolynomialCondition → SubringElimCondition

section
variable {e : ℕ} (q : Fin e → MvPolynomial (Fin e) subringInProof_16) (x : Fin e → ℂ)
def SingleSubmoduleCondition (f : Fin e → ℂ) : Prop := ∀ j, ez (x + Pi.single j (f j)) (q j) = 0
def submoduleInProof_23 (B : ℝ) (w : ℕ) (a : ℂ) : Prop := (∀ O : ValuationSubring ℂ, ∃ f, SingleSubmoduleCondition q x f ∧ a * (∏ j, f j) ^ w ∈ O) ∧
  ∀ φ : ℂ ≃+* ℂ, ∃ f, SingleSubmoduleCondition q x f ∧ ‖φ (a * (∏ j, f j) ^ w)‖ ≤ Real.exp B
end
def SummableAnalyticAtCondition : Prop := ∀ (D : Dt) (M w : ℕ) β (s : MatrixMvPolynomialCondition D.n ℝ → Fin (existsFderivContDiff D + 1) → ℂ) a (𝒰 : Set _) (N : ℕ), 0 < M → 3 ∣ M → BsImpl D β →
  (∀ j, D.subringInProof_4 M w (s · j)) → D.subringInProof_4 M w a → IsCoveringMapOn (fun p : D.X × ℂˣ => (p.2 : ℂ) • s p.1) 𝒰 →
  (∀ y ∈ D.X, ∀ l : ℂ, l • s y ∈ 𝒰 → pderivDivisibility D β s y ≠ 0) → ∃ K ≥ 0, ∀ y ∈ D.X, ∀ ψ : (Fin (existsFderivContDiff D) → ℂ) → Fin (existsFderivContDiff D) → ℂ, s y 0 ≠ 0 →
    ψ 0 = afImpl (s y) → DifferentiableOn ℂ ψ (Metric.ball 0 1) → (∀ v ∈ Metric.ball 0 1, Fin.cons 1 (ψ v) ∈ 𝒰) →
      ‖a y‖ ^ (N * (existsFderivContDiff D + 1)) * ‖s y 0 ^ (existsFderivContDiff D + 1) * (fderiv ℂ ψ 0).det‖ ^ (w * (N + 1) * (existsFderivContDiff D + 1) + 1) ≤
        K * ‖pderivDivisibility D β s y‖ ^ (w * (N + 1) * (existsFderivContDiff D + 1))
def IsCoveringMapOnCondition_3 : Prop := ElimMvPolynomialCondition → InvariantKernel.ClosureRangeCondition → DifferentiableOnMetricCondition_3 → SummableAnalyticAtCondition

end PureShimura.AlgebraicCoordinates.H
