import P.SiegelModularVarieties.LieNormalizers.BinaryPolynomial
import P.SiegelModularVarieties.LieNormalizers.LieNormalizer

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaValueBounds
open Matrix Complex NumberField OptimalSubvarieties.ThetaGaloisOrbits
open ThetaFunctions (eeImpl subringIdentity detIdentity toSubmoduleInProof finrankIdentity subringInProof_7 intermediateFieldInProof addSubmonoidInProof Std SubringCondition_5 mulMemOfReal IsRat isAlgebraicIff matrixInProof_4 subalgebraEnd_2 MatrixDerivationCondition)

def MatrixSubmoduleArithmeticAction {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) (t : Γ) : Prop :=
  1 ≤ t ∧ ∀ a b, ν (a + b) ≤ t * max (ν a) (ν b)
def dNotMemAdjoin {Γ κ : Type} [LinearOrderedCommGroupWithZero Γ] [Fintype κ] (ν : ℂ →*₀ Γ) (x : κ → ℂ) : Γ :=
  Finset.univ.sup fun i => ν (x i)
def IsAlgebraicSubringCondition {κ : Type} (x : κ → ℂ) : Prop := ∀ i, IsAlgebraic ℚ (x i)
def Le {κ κ' : Type} [Fintype κ] [Fintype κ'] (e : ℕ) (x : κ → ℂ) (y : κ' → ℂ) : Prop :=
  ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) t, MatrixSubmoduleArithmeticAction ν t → dNotMemAdjoin ν x ≤ t ^ e * dNotMemAdjoin ν y
def SubmoduleMatrixCondition {κ : Type} (k : snocLast) (x : κ → ℂ) : Prop := ∀ i j, x i / x j ∈ k
def subgroupRingAut (k : snocLast) (σ : ℂ ≃+* ℂ) : Prop := ∀ a ∈ k, σ a = a

def PolynomialMonicCondition : Prop := (∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (x : κ → ℂ) (y : κ' → ℂ) (e : ℕ), Le e x y →
    (IsAlgebraicSubringCondition y → IsAlgebraicSubringCondition x) ∧ (AlgImpl y → x ≠ 0 → AlgImpl x ∧ sInfAlg x ≤ sInfAlg y + e)) ∧
  (∀ (κ : Type) [Fintype κ] (x : κ → ℂ), AlgImpl x → (∀ s : ℂ, s ≠ 0 → AlgImpl (s • x) ∧ sInfAlg (s • x) = sInfAlg x) ∧
    ∀ n : ℕ, AlgImpl (x ^ n) ∧ sInfAlg (x ^ n) = n * sInfAlg x) ∧
  ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (x : κ → ℂ) (y : κ' → ℂ), AlgImpl x → AlgImpl y →
    AlgImpl (fun p : κ × κ' => x p.1 * y p.2) ∧ sInfAlg (fun p : κ × κ' => x p.1 * y p.2) = sInfAlg x + sInfAlg y

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def subgroupInProof_19 (θ : (ι → ℝ) → ℂ) : Prop := ∀ P, ∃ c, θ (P + mulMemOfReal c) ≠ 0
def unitsEqMul_2 {r : ℕ} (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (N : ℕ) (v : Matrix ι (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℂ)
    (a : (ι → ℤ) × (Fin r → ℤ)) : ℂ :=
  subringInProof_7 E (finrankIdentity N a.1) θ (v *ᵥ toSubmoduleInProof a.2) * exp ((fun j => (a.2 j : ℂ)) ⬝ᵥ S *ᵥ fun j => (a.2 j : ℂ))
def numberFieldInProof : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J θ g (H n r : ℕ) v S c₀,
  intermediateFieldInProof E J θ → SubringCondition_5 g E θ → subgroupInProof_19 θ → 0 < H → 0 < n → isAlgClosedIsLocalRing E θ (4 * H) 0 c₀ ≠ 0 →
  ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) t, MatrixSubmoduleArithmeticAction ν t →
    let ψ := fun a => dNotMemAdjoin ν fun c : ι → Fin (4 * H) =>
      unitsEqMul_2 E θ (4 * H * n) v S (a + (fun i => ((n * c i : ℕ) : ℤ), 0)) / isAlgClosedIsLocalRing E θ (4 * H) 0 c₀
    submoduleInProof_25 (n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) (2 * H) (t ^ 2 ^ Fintype.card ι * dNotMemAdjoin ν ![1, 1 / 2] ^ g)
      (dNotMemAdjoin ν (rtImpl (isAlgClosedIsLocalRing E θ (4 * H) 0))) (fun a => ν (unitsEqMul_2 E θ (4 * H * n) v S a / isAlgClosedIsLocalRing E θ (4 * H) 0 c₀)) ψ ∧ ∀ a, ψ a ≠ 0
def MatrixIntermediateFieldCondition_7 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J θ g, intermediateFieldInProof E J θ → SubringCondition_5 g E θ → subgroupInProof_19 θ
def SubmoduleFieldNumberFieldCondition : Prop := submoduleField → PolynomialMonicCondition → FlipClosedCondition → numberFieldInProof → MatrixIntermediateFieldCondition_7 → submoduleMatrix

def IsNoetherianRingIsAlgebraicCondition : Prop := ∀ (K : snocLast) [NumberField K] [IsGalois ℚ K] (T G R C : Type) [AddCommGroup T] [Finite T] [Group G]
  [Finite G] [Fintype R] [DistribMulAction G T] (s : G →* (K ≃ₐ[ℚ] K)) (S₀ : AddSubgroup T) (w : T) (n ν d ρ : ℕ)
  (π : C → T) (Φ : R → C → K) (η ε : ℝ) (y : Fin (2 * ρ + 1) → R),
  (∀ γ : G, ∀ x ∈ S₀, γ • x ∈ S₀) → 2 ^ n • w ∈ S₀ → Nat.card {x : T // 2 • x = 0} ≤ ν →
  Module.finrank ℚ K ≤ d * Nat.card s.range → 0 ≤ η → 0 < ε → (∀ b, sInfAlg (fun a => (Φ a b : ℂ)) ≤ η) →
  (∀ γ : G, ∃ (p : R ≃ R) (f : C ≃ C) (c : C → ℂ), ∀ b, c b ≠ 0 ∧ π (f b) = γ • π b ∧
    ∀ a, (s γ (Φ a b) : ℂ) = c b * Φ (p a) (f b)) →
  (∀ (a : Fin (2 * ρ + 1) → R) (ξ : Fin (2 * ρ + 1) → ℂ) (b : C) (j : ℤ),
    (∀ b', π b' - (π b - j • w) ∈ S₀ → ∑ i, ξ i * Φ (a i) b' = 0) →
      ‖∑ i, ξ i * Φ (a i) b‖ ≤ ε * ((∑ i, ‖ξ i‖) * ⨆ a, ‖(Φ a b : ℂ)‖)) →
  (∃ P : Finset C, P.card ≤ ρ ∧ ∀ b, π b ∈ S₀ → ∃ p ∈ P, ∃ c : ℂ, ∀ i, (Φ (y i) b : ℂ) = c * Φ (y i) p) →
  2 * ν * d * (η + Real.log (2 * ρ + 1)) < -Real.log ε →
  ∃ ξ : Fin (2 * ρ + 1) → ℂ, ξ ≠ 0 ∧ ∀ b (j : ℤ), π b - j • w ∈ S₀ → ∑ i, ξ i * Φ (y i) b = 0
def valuationSubringInProof_4 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) J θ (k : snocLast) [NumberField k]
  (η : ℝ) (N' R : ℕ) (w : ι → ℝ) (y : Fin (4 * R + 3) → ι → ℤ), intermediateFieldInProof E J θ → 0 < N' → 1 ≤ η → 60 * R * detIdentity E J w ≤ 1 →
  (∀ σ, subgroupRingAut k σ → ∀ N, 0 < N → ∃ (u : _) (b : ι → ℤ), FinrankIdentitySubringIdentity E θ N σ u w (N' • b)) →
  (∀ N, 0 < N → N' ∣ N → ∀ t : ℚ, |t| ≤ R → AlgImpl (isAlgClosedIsLocalRing E θ N ((t : ℝ) • w)) ∧ sInfAlg (isAlgClosedIsLocalRing E θ N ((t : ℝ) • w)) ≤ η) →
  (∀ P x, ∃ a, ‖θ x‖ ≤ Real.exp η * ‖subringInProof_7 E (finrankIdentity N' a) θ P‖) →
  c * Module.finrank ℚ k * (η + Real.log (R + 1)) < R → ∀ n : ℕ, ∃ ξ : Fin _ → ℂ, ξ ≠ 0 ∧ ∀ j : ℤ, |j| ≤ R * 2 ^ n →
    ∀ a : ι → ℤ, ∑ i, ξ i * subringInProof_7 E (finrankIdentity N' (y i)) θ (((j : ℝ) / 2 ^ n) • w + toSubmoduleInProof (N' • a)) = 0
def MatrixIntermediateFieldCondition_4 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J θ, intermediateFieldInProof E J θ →
  (∀ N (σ : ℂ ≃+* ℂ) u w c, 0 < N → FinrankIdentitySubringIdentity E θ N σ u w c → ∀ (q : ℤ) (l : ι → ℤ),
    FinrankIdentitySubringIdentity E θ N σ u ((q : ℝ) • w + toSubmoduleInProof l) (q • c + (u *ᵥ l - l))) ∧
  (subgroupInProof_19 θ → ∀ (W : Submodule ℝ (ι → ℝ)) (L : ℕ), IsRat W → W ≠ ⊥ → ∃ y : Fin L → ι → ℤ, ∀ ξ : Fin L → ℂ,
    (∀ x ∈ W, ∑ i, ξ i * subringInProof_7 E (finrankIdentity (2 * L) (y i)) θ x = 0) → ξ = 0) ∧
  ∀ w, ∃ W, IsLeast (ThetaFunctions.submoduleInProof_80 J w) W
def ToSubmoduleMatrixCondition {r : ℕ} (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (k : snocLast) (v : Matrix ι (Fin r) ℝ) : Prop :=
  ∀ σ, subgroupRingAut k σ → ∀ N, 0 < N → ∀ n, ∃ u c, FinrankIdentitySubringIdentity E θ N σ u (v *ᵥ toSubmoduleInProof n) c
def ValuationSubmonoidCondition {r : ℕ} {κ : Type} {R : Type} [Ring R] (v : Matrix κ (Fin r) R) (Y : ℝ) : Prop := ∀ n : Fin r → ℤ,
  (∃ (e : ℕ) (a : κ → ℤ), 0 < e ∧ e • (v *ᵥ fun j => (n j : R)) = fun i => (a i : R)) → ∃ q : ℤ, q ≠ 0 ∧
    q • n ∈ Submodule.span ℤ {b : Fin r → ℤ | (∀ j, |(b j : ℝ)| ≤ Y) ∧ ∃ (e : ℕ) (a : κ → ℤ), 0 < e ∧ (e : ℝ) ≤ Y ∧
      e • (v *ᵥ fun j => (b j : R)) = fun i => (a i : R)}
def matrixInProof_72 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M r : ℕ), 4 ∣ M → 0 < M → ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) J θ g
  (k : snocLast) [NumberField k] (X : ℝ) (v : Matrix ι (Fin r) ℝ), intermediateFieldInProof E J θ → SubringCondition_5 g E θ → g ≤ Fintype.card ι → Std E →
  Module.finrank ℚ k ≤ X → (∀ i j, |J i j| ≤ X) → AlgImpl (isAlgClosedIsLocalRing E θ M 0) → sInfAlg (isAlgClosedIsLocalRing E θ M 0) ≤ X →
  (∀ j, AlgImpl (isAlgClosedIsLocalRing E θ M (vᵀ j)) ∧ sInfAlg (isAlgClosedIsLocalRing E θ M (vᵀ j)) ≤ X) →
  (∀ P x, ∃ a, ‖θ x‖ ≤ Real.exp X * ‖isAlgClosedIsLocalRing E θ M P a‖) → ToSubmoduleMatrixCondition E θ k v → ValuationSubmonoidCondition v ((X + 2) ^ c)
def NumberFieldFinrankCondition_105 : Prop := ∀ r : ℕ, ∃ c : ℕ, ∀ (k : snocLast) [NumberField k] (X : ℝ) (z : Fin r → ℂ), Module.finrank ℚ k ≤ X →
  (∀ j, SiegelModularVarieties.ex (z j) ∈ k ∧ sInfAlg ![1, SiegelModularVarieties.ex (z j)] ≤ X) → ValuationSubmonoidCondition (replicateRow Unit z) ((X + 2) ^ c)

def valuationLePow (κ : Type) [DecidableEq κ] {R : Type} [Zero R] (A : Matrix ι ι R) : Matrix (ι × κ) (ι × κ) R :=
  blockDiagonal fun _ => A
def subsemiringDep {κ : Type} [Fintype κ] [DecidableEq κ] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (A : Matrix (ι × κ) (ι × κ) ℤ)
    (D : ℕ) : Prop := 0 < D ∧ Aᵀ * valuationLePow κ E * A = ((D : ℤ) ^ 2) • valuationLePow κ E ∧ isAlgebraicIff A ∈ subalgebraEnd_2 (valuationLePow κ J)
def CenterInvariant (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ) : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
  (A : Matrix (ι × κ) (ι × κ) ℤ) (D : ℕ), subsemiringDep E J A D → ∃ s : ℂ, s ≠ 0 ∧ ∀ M : ℕ, 0 < M → ∀ c : ι × κ → ℤ,
    ∃ (ζ : (ι × κ → Fin (2 * D)) → ℂ) (x : (ι × κ → Fin (2 * D)) → ι × κ → ℤ),
      (∀ m, ζ m ^ (2 * (2 * D ^ 2 * M) ^ 2) = 1) ∧ ∀ y : ι × κ → ℝ,
      s * ∏ j, subringInProof_7 E (finrankIdentity M fun i => c (i, j)) θ (fun i => ((D : ℝ)⁻¹ • matrixInProof_4 (isAlgebraicIff A) *ᵥ y) (i, j)) =
        ∑ m, ζ m * ∏ j, subringInProof_7 E (finrankIdentity (2 * D ^ 2 * M) fun i => x m (i, j)) θ fun i => y (i, j)
def OnePointCenterInvariantCondition : Prop := onePoint_2 ∧ ∀ g, ∀ τ ∈ SiegelModularVarieties.pNeEval g, CenterInvariant (-J (Fin g) ℤ) (-SiegelModularVarieties.ofRealIdentity τ) (SiegelModularVarieties.MumfordTateBounds.intermediateFieldInProof_9 τ)
def matrixInProof_123 {R : Type} (A : Matrix (ι × Fin 2) (ι × Fin 2) R) : Matrix ι ι R := of fun i j => A (i, 0) (j, 1)
def IdealInjectiveCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ m c : ℕ, ∀ (E : Matrix ι ι ℤ) J (X : ℝ), addSubmonoidInProof E J → Std E →
  0 ≤ X → MatrixDerivationCondition (subalgebraEnd_2 J) X → ∃ (A : Fin m → Matrix (ι × Fin 2) (ι × Fin 2) ℤ) (D : Fin m → ℕ),
    (∀ l, subsemiringDep E J (A l) (D l) ∧ (D l : ℝ) ≤ (X + 2) ^ c ∧ isAlgebraicIff (matrixInProof_123 (A l)) ∈ subalgebraEnd_2 J ∧ ∀ p q, |(A l p q : ℝ)| ≤ (X + 2) ^ c) ∧
      subalgebraEnd_2 J ⊆ Submodule.span ℚ (Set.range fun l => isAlgebraicIff (matrixInProof_123 (A l)))
def SubmoduleCondition_6 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J θ A (D M : ℕ) (p : ι → ℝ) (k : snocLast),
  intermediateFieldInProof E J θ → subgroupInProof_19 θ → CenterInvariant E J θ → subsemiringDep E J A D → 0 < M → 2 ∣ M → let N := 2 * D ^ 2 * M
  let p' := (D : ℝ)⁻¹ • matrixInProof_4 (isAlgebraicIff (matrixInProof_123 A)) *ᵥ p
  (AlgImpl (isAlgClosedIsLocalRing E θ N p) → AlgImpl (isAlgClosedIsLocalRing E θ N 0) → AlgImpl (isAlgClosedIsLocalRing E θ M p') ∧
    sInfAlg (isAlgClosedIsLocalRing E θ M p') ≤ sInfAlg (isAlgClosedIsLocalRing E θ N p) + sInfAlg (isAlgClosedIsLocalRing E θ N 0) + (2 * D) ^ (2 * Fintype.card ι)) ∧
  (SiegelModularVarieties.ex (1 / (2 * N ^ 2 : ℕ)) ∈ k → SubmoduleMatrixCondition k (isAlgClosedIsLocalRing E θ N p) → SubmoduleMatrixCondition k (isAlgClosedIsLocalRing E θ N 0) → SubmoduleMatrixCondition k (isAlgClosedIsLocalRing E θ M p'))
def SubalgebraFinrankCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) J θ (k : snocLast) [NumberField k]
  (w : ι → ℝ) (N : ℕ), intermediateFieldInProof E J θ → 0 < N → (∀ σ, subgroupRingAut k σ → ∃ u b, FinrankIdentitySubringIdentity E θ N σ u w b) → ∃ k' : snocLast,
    FiniteDimensional ℚ k' ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ SubmoduleMatrixCondition k' (isAlgClosedIsLocalRing E θ N w)
def SubringSubalgebraCondition_5 : Prop := ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (r : ℕ), ∃ c : ℕ,
  ∀ (E : Matrix ι ι ℤ) J (U : Submodule ℚ (Matrix ι (Fin r) ℚ)) (D₁ D₂ : Matrix (Fin r) κ ℤ) (X : ℕ), addSubmonoidInProof E J → Std E →
  SubmoduleSpanCondition U X → (∀ w ∈ U, J * OptimalSubvarieties.matrixInProof_4 w ∈ submoduleMatrix_6 ℝ U) → (∀ i j, |D₁ i j| ≤ X ∧ |D₂ i j| ≤ X) → D₂ * D₁ᵀ = 0 →
  (∀ w ∈ U, ∀ w' ∈ U, (wᵀ * isAlgebraicIff E * w' * (D₁ * D₁ᵀ - D₂ * D₂ᵀ).map Int.cast).trace = 0) →
  ∃ A D, subsemiringDep E J A D ∧ D ≤ (X + 2) ^ c ∧ ∀ w ∈ submoduleMatrix_6 ℝ U,
    (D : ℝ)⁻¹ • matrixInProof_4 (isAlgebraicIff A) *ᵥ (fun p => (w * D₁.map (Int.cast : ℤ → ℝ)) p.1 p.2) =
      fun p => (w * D₂.map (Int.cast : ℤ → ℝ)) p.1 p.2
def SubringPrimeCondition : Prop := ∀ (m n : Type) [Fintype m] [Fintype n], ∃ c : ℕ, ∀ (X : ℕ) (𝒮 : Set (Matrix m n ℤ)) (x : Matrix m n ℂ),
  (∀ i j, |(x i j).re| ≤ X) → (∀ a ∈ 𝒮, (∀ i j, |a i j| ≤ X) ∧ ∃ (e : ℕ) (z : ℤ), 0 < e ∧ e ≤ X ∧
    e * ∑ i, ∑ j, a i j * x i j = z) →
  ∃ (q : ℕ) (z : Matrix m n ℤ) (U : Submodule ℚ (Matrix m n ℚ)), 0 < q ∧ q ≤ (X + 2) ^ c ∧ (∀ i j, |z i j| ≤ (X + 2) ^ c) ∧
    SubmoduleSpanCondition U ((X + 2) ^ c) ∧ (∀ w, w ∈ U ↔ ∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * w i j = 0) ∧
    (∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * (x i j + z i j / q) = 0) ∧
    ∀ (K : Type) [Field K] [CharZero K] (w : Matrix m n K), w ∈ submoduleMatrix_6 K U ↔ ∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * w i j = 0

end OptimalSubvarieties.ThetaValueBounds
