import P.NumberFieldAbc.DenominatorBounds.EffectiveFormExplicitInequalities
import P.NumberFieldAbc.DenominatorBounds.WittVector
import P.NumberFieldAbc.CharPElimination.ArithmeticSubmoduleMatrixCondition

noncomputable section
namespace Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.AllDegreesForm
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

structure DataImpl (p : ℕ) [Fact p.Prime] (α β κ : Type) [Fintype α] [Fintype β] [Fintype κ] where
  n : ℕ
  N : ℕ
  k : ℕ
  H : ℕ
  len : ℕ
  t : ℕ
  c : ℕ
  k' : ℕ
  den : MvPolynomial α (WittVectorSubfieldCarrier p)
  num : β → MvPolynomial α (WittVectorSubfieldCarrier p)
  ρ : κ → MvPolynomial α (WittVectorSubfieldCarrier p)
  u : ℕ → α
  τ : (α ⊕ β) ⊕ Bool → ℝ
  γ : ℕ → ℝ
  nStrictBound : 0 < n
  rangeIdentity_9 : c = ((N + n + k + t + 2) * (H + 2) ^ len) ^ 10
  hPowBound_30 : c ^ 3 ≤ k'
  hDenLeN : den.totalDegree ≤ N
  num_le : ∀ l, (num l).totalDegree ≤ N
  hTotalDegreeLeN : ∀ i, (ρ i).totalDegree ≤ N
  hValueNonneg_11 : ∀ l, 0 ≤ τ l ∧ τ l ≤ t
  hSubfieldNeZero : aevalIdentityInl p (PrimeFieldClosure p) n (β := β) den ≠ 0
  T : MatrixCoeffCarrier (PrimeFieldClosure p) n (α ⊕ β) →ₗ[PrimeFieldClosure p] MatrixCoeffCarrier (PrimeFieldClosure p) n (α ⊕ β)
  topLeMapMatrix : ∀ F A, T (pull p (PrimeFieldClosure p) n .inl F * A) = pull p (PrimeFieldClosure p) n .inl F * T A
  T_one : T 1 = aevalIdentityInl p (PrimeFieldClosure p) n (β := β) den ^ n
  natDegreeLeAdd : ∀ (ω : α ⊕ β → ℝ) (t₀ δ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ ω l ∧ ω l ≤ t₀) →
      A ∈ submoduleDep p _ (PrimeFieldClosure p) ω δ →
    T A ∈ submoduleDep p _ (PrimeFieldClosure p) ω (δ + t₀ * (n * N + N + 1 : ℕ))
  submoduleDepSubfield : ∀ (b : ℕ) A, 1 ≤ b → A ∈ submoduleDep p _ (PrimeFieldClosure p) 1 b → EvalCondition p (PrimeFieldClosure p) n den num A →
    aevalIdentityInl p (PrimeFieldClosure p) n (β := β) den ^ (n * (b - 1)) * T A ∈
      submoduleInProof_15 p (PrimeFieldClosure p) n b (rel p (PrimeFieldClosure p) n den num) * submoduleDep p _ (PrimeFieldClosure p) 1 (b + n * N * b : ℕ)
  primeCharP_2 : InjectiveSubmoduleDepCondition p (PrimeFieldClosure p) n
  monotoneWittVector : Arithmetic.V.UniformlyEncardCondition.PrimeCharPCondition_2
  specIdentity : PrimeCharPCondition_27

namespace DataImpl
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : DataImpl p α β κ)

def subfieldInProof_12 : MatrixCoeffCarrier (PrimeFieldClosure p) D.n α := (mvPolynomialWittVector p (PrimeFieldClosure p) (aevalIdentity p _ (PrimeFieldClosure p)) D.den).coeff 0 ^ p ^ (D.n - 1)

abbrev Field : Type := FractionRing (MatrixCoeffCarrier (PrimeFieldClosure p) D.n α)

def denInProof_2 : Pt p α D.Field := fun a =>
  WittVector.map (algebraMap (MatrixCoeffCarrier (PrimeFieldClosure p) D.n α) D.Field) (aevalIdentity p (fun _ : α => D.n) (PrimeFieldClosure p) a)

def wittVector_50 : WittVector p D.Field := Ring.inverse (mvPolynomialWittVector p (PrimeFieldClosure p) D.denInProof_2 D.den)

def valuationIdentity_4 : Pt p (α ⊕ β) D.Field := Sum.elim D.denInProof_2 fun l =>
    D.wittVector_50 * mvPolynomialWittVector p (PrimeFieldClosure p) D.denInProof_2 (D.num l)

def subfieldInProof_22 : MatrixCoeffCarrier (PrimeFieldClosure p) D.n (α ⊕ β) →ₐ[PrimeFieldClosure p] D.Field := ev (PrimeFieldClosure p) _ D.valuationIdentity_4

def isUnitGtElim (b : ℝ) : Submodule (PrimeFieldClosure p) D.Field :=
  submoduleInProof_17 p (PrimeFieldClosure p) D.n (fun o : Option α => o.elim D.wittVector_50 D.denInProof_2) b

def evalEqZero_4 : Submodule (PrimeFieldClosure p) D.Field :=
  submoduleInProof_57 p (PrimeFieldClosure p) D.n D.k fun i => mvPolynomialWittVector p (PrimeFieldClosure p) D.denInProof_2 (D.ρ i)

def LenSubfieldCondition (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) : Prop :=
  𝒞 0 = ⊥ ∧ (∀ a < D.len, 𝒞 (a + 1) ≤ D.isUnitGtElim D.k ∧ ∀ q ∈ 𝒞 (a + 1),
    ∃ P R : MatrixCoeffCarrier (PrimeFieldClosure p) D.n (α ⊕ β), P ∈ submoduleDep p _ _ (D.τ ∘ .inl) (D.γ a) ∧ P ∈ submoduleDep p _ _ 1 D.k ∧
        R ∈ submoduleDep p _ _ 1 D.k ∧
      q ∈ Submodule.span (PrimeFieldClosure p) {D.subfieldInProof_22 P} * D.isUnitGtElim D.k ⊔ (𝒞 a ⊔ D.evalEqZero_4) * D.isUnitGtElim D.k ∧
      D.subfieldInProof_22 (P - aevalIdentityInl_2 p (PrimeFieldClosure p) D.n (D.u a) * R) ∈ (𝒞 a ⊔ D.evalEqZero_4) * D.isUnitGtElim D.k) ∧
  (1 : D.Field) ∈ (𝒞 D.len ⊔ D.evalEqZero_4) * D.isUnitGtElim D.k

def valueEqZero_46 : Pt p (Option (β ⊕ κ)) (MatrixCoeffCarrier (PrimeFieldClosure p) D.n ((α ⊕ β) ⊕ Bool)) := fun i =>
  eval₂ (WittVector.map C) (aevalIdentity p _ (PrimeFieldClosure p)) (mvPolynomialInProof_88 D.den D.num D.ρ i)

def surjectiveIffValuation (j : ℕ) : (α ⊕ β) ⊕ Bool := if j % 3 = 1 then .inl (.inl (D.u (j / 3))) else .inr true

def eeInProof (j : ℕ) : ℕ := if j % 3 = 1 then D.H * (D.H + 2) ^ (j / 3) else D.c + 1

def bound (j : ℕ) : ℝ :=
  if j % 3 = 1 then ((D.H + 1) * (D.H + 2) ^ (j / 3) : ℕ) * D.γ (j / 3) +
      (D.t * (D.n * D.N + D.N + 1) : ℕ) else D.c

def dataAt (j : ℕ) : Submodule (PrimeFieldClosure p) (MatrixCoeffCarrier (PrimeFieldClosure p) D.n ((α ⊕ β) ⊕ Bool)) :=
  submoduleSubfield_6 p D.n D.k' (mvPolynomialInProof_88 D.den D.num D.ρ) D.surjectiveIffValuation D.eeInProof D.τ D.bound j

def submoduleSubfield_9 : Submodule (PrimeFieldClosure p) (MatrixCoeffCarrier (PrimeFieldClosure p) D.n ((α ⊕ β) ⊕ Bool)) := submoduleInProof_15 p (PrimeFieldClosure p) D.n D.k' D.valueEqZero_46

def mvPolynomialElimInr : MatrixCoeffCarrier (PrimeFieldClosure p) D.n α →ₐ[PrimeFieldClosure p] MatrixCoeffCarrier (PrimeFieldClosure p) D.n ((α ⊕ β) ⊕ Bool) :=
  pull p (PrimeFieldClosure p) D.n fun a => .inl (.inl a)

def subfieldInProof_34 : MatrixCoeffCarrier (PrimeFieldClosure p) D.n (α ⊕ β) →ₐ[PrimeFieldClosure p] MatrixCoeffCarrier (PrimeFieldClosure p) D.n ((α ⊕ β) ⊕ Bool) :=
  pull p (PrimeFieldClosure p) D.n .inl

def matrixIdentity_59 : ℕ := (D.N + 2) * (D.k + 1)

def polynomialMvPolynomial_7 (a : ℕ) : ℕ := D.matrixIdentity_59 * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.matrixIdentity_59 *
    (D.H + 2) ^ D.len

def matrixIdentityLen : ℕ := 2 * D.matrixIdentity_59 * (D.H + 2) ^ (2 * D.len)

def mvPolynomialInProof_80 : ℕ := D.n * D.matrixIdentityLen

def ContainsSpecialLinearNumberField (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) (a : ℕ) : Prop :=
  ∀ y ∈ (𝒞 a ⊔ D.evalEqZero_4) ^ ((D.H + 2) ^ a) * D.isUnitGtElim (D.polynomialMvPolynomial_7 a), ∀ Q : MatrixCoeffCarrier (PrimeFieldClosure p) D.n α,
    algebraMap _ D.Field Q = algebraMap _ D.Field D.subfieldInProof_12 ^ D.mvPolynomialInProof_80 * y →
    D.mvPolynomialElimInr Q ∈ (D.dataAt (3 * a) ⊔ D.submoduleSubfield_9) * submoduleDep p _ (PrimeFieldClosure p) 1 (D.c ^ 2 : ℕ)

end DataImpl
end Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition

end

noncomputable section
namespace Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.AllDegreesForm
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

namespace PosMatrixSubData

theorem matrixBound_87 (N n k t H len : ℕ) :
    (t + 1) * (4 * (n + 1) * (n * N + 1) *
        (2 * ((N + 2) * (k + 1)) * (H + 2) ^ (2 * len)) + n * N + N + 1) ≤
      ((N + n + k + t + 2) * (H + 2) ^ len) ^ 10 := by
  have hh : 1 ≤ (H + 2) ^ len := Nat.one_le_pow _ _ (by omega)
  rw [mul_comm 2 len, pow_mul]
  generalize (H + 2) ^ len = h at hh ⊢
  obtain ⟨s, hs⟩ : ∃ s, s = N + n + k + t + 2 := ⟨_, rfl⟩
  rw [← hs]
  have h2 : 2 ≤ s := by omega
  have ht : t + 1 ≤ s := by omega
  have hn : n + 1 ≤ s := by omega
  have hnN : n * N + 1 ≤ s ^ 2 := by nlinarith
  have hw : (N + 2) * (k + 1) ≤ s ^ 2 := by nlinarith
  have hB : n * N + N + 1 ≤ s ^ 2 := by nlinarith
  have hh2Impl : h ^ 2 ≤ h ^ 10 := Nat.pow_le_pow_right hh (by norm_num)
  have hh1Impl : 1 ≤ h ^ 2 := Nat.one_le_pow _ _ hh
  have hSBound_4 : 9 ≤ s ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 4)
  have absDiv : s ^ 2 ≤ s ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc (t + 1) * (4 * (n + 1) * (n * N + 1) * (2 * ((N + 2) * (k + 1)) * h ^ 2) + n * N + N + 1)
      = (t + 1) * (8 * ((n + 1) * (n * N + 1) * ((N + 2) * (k + 1))) * h ^ 2 +
          (n * N + N + 1)) := by ring
    _ ≤ s * (8 * (s * s ^ 2 * s ^ 2) * h ^ 2 + s ^ 2) := by gcongr
    _ ≤ s * (8 * (s * s ^ 2 * s ^ 2) * h ^ 2 + s ^ 5 * h ^ 2) := by
        gcongr
        exact le_trans absDiv (Nat.le_mul_of_pos_right _ hh1Impl)
    _ = 9 * s ^ 6 * h ^ 2 := by ring
    _ ≤ s ^ 4 * s ^ 6 * h ^ 10 := Nat.mul_le_mul (Nat.mul_le_mul_right _ hSBound_4) hh2Impl
    _ = (s * h) ^ 10 := by ring

end PosMatrixSubData

namespace DataImpl
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : DataImpl p α β κ)

theorem lenOneLePowLe : 4 ≤ D.c := by
  have hh : 1 ≤ (D.H + 2) ^ D.len := Nat.one_le_pow _ _ (by omega)
  have h1 : 2 ≤ (D.N + D.n + D.k + D.t + 2) * (D.H + 2) ^ D.len :=
    le_trans (by omega) (Nat.mul_le_mul (le_refl _) hh)
  rw [D.rangeIdentity_9]
  exact le_trans (by norm_num) (Nat.pow_le_pow_left h1 10)

theorem powBoundInProof_287 : 4 * D.c ^ 2 ≤ D.k' :=
  calc 4 * D.c ^ 2 ≤ D.c * D.c ^ 2 := Nat.mul_le_mul_right _ D.lenOneLePowLe
    _ = D.c ^ 3 := by ring
    _ ≤ D.k' := D.hPowBound_30

theorem addBound_59 :
    (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.matrixIdentityLen + D.n * D.N + D.N + 1) ≤ D.c := by
  rw [D.rangeIdentity_9]
  exact PosMatrixSubData.matrixBound_87 D.N D.n D.k D.t D.H D.len

theorem matrixIdentityBound {a : ℕ} (ha : a < D.len) :
    D.polynomialMvPolynomial_7 (a + 1) + D.matrixIdentity_59 * ((D.H + 1) * (D.H + 2) ^ (a + 1)) ≤ D.polynomialMvPolynomial_7 a := by
  have hle : (D.H + 2) ^ (a + 1 + 1) ≤ (D.H + 2) ^ (D.len + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hsplit : (D.H + 2) ^ (a + 1 + 1) =
      (D.H + 2) ^ (a + 1) + (D.H + 1) * (D.H + 2) ^ (a + 1) := by ring
  unfold polynomialMvPolynomial_7
  rw [hsplit] at hle ⊢
  generalize (D.H + 1) * (D.H + 2) ^ (a + 1) = R at hle ⊢
  generalize (D.H + 2) ^ (a + 1) = Q at hle ⊢
  generalize (D.H + 2) ^ (D.len + 1) = P at hle ⊢
  generalize D.matrixIdentity_59 * (D.H + 2) ^ D.len = L
  have hPQ : P - (Q + R) + R = P - Q := by omega
  rw [← hPQ, Nat.mul_add]
  omega

theorem powBoundInProof_149 {a : ℕ} (ha : a ≤ D.len) :
    D.polynomialMvPolynomial_7 a + (D.H + 2) ^ a * ((D.N + 1) * D.k) ≤ D.matrixIdentityLen := by
  have hk : (D.N + 1) * D.k ≤ D.matrixIdentity_59 := by unfold matrixIdentity_59; nlinarith
  unfold polynomialMvPolynomial_7 matrixIdentityLen
  rcases Nat.eq_zero_or_pos D.len with h0 | hpos
  · obtain rfl : a = 0 := by omega
    simp only [h0, Nat.sub_self, Nat.mul_zero, Nat.zero_add, pow_zero, Nat.mul_one, Nat.one_mul]
    omega
  · have hX : 0 < D.H + 2 := by omega
    have hQ : (D.H + 2) ^ (a + 1) ≤ (D.H + 2) ^ (D.len + 1) := Nat.pow_le_pow_right hX (by omega)
    have hP : (D.H + 2) ^ (D.len + 1) ≤ (D.H + 2) ^ (2 * D.len) :=
        Nat.pow_le_pow_right hX (by omega)
    have hL : (D.H + 2) ^ D.len ≤ (D.H + 2) ^ (2 * D.len) := Nat.pow_le_pow_right hX (by omega)
    have hA : (D.H + 2) ^ a ≤ (D.H + 2) ^ (a + 1) := Nat.pow_le_pow_right hX (by omega)
    calc D.matrixIdentity_59 * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.matrixIdentity_59 * (D.H + 2) ^ D.len +
          (D.H + 2) ^ a * ((D.N + 1) * D.k)
        ≤ D.matrixIdentity_59 * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.matrixIdentity_59 * (D.H + 2) ^ D.len +
          D.matrixIdentity_59 * (D.H + 2) ^ (a + 1) := by
          rw [Nat.mul_comm D.matrixIdentity_59 ((D.H + 2) ^ (a + 1))]
          exact Nat.add_le_add_left (Nat.mul_le_mul hA hk) _
      _ = D.matrixIdentity_59 * (D.H + 2) ^ (D.len + 1) + D.matrixIdentity_59 * (D.H + 2) ^ D.len := by
          rw [Nat.add_right_comm, ← Nat.mul_add, Nat.sub_add_cancel hQ]
      _ ≤ D.matrixIdentity_59 * (D.H + 2) ^ (2 * D.len) + D.matrixIdentity_59 * (D.H + 2) ^ (2 * D.len) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hP) (Nat.mul_le_mul_left _ hL)
      _ = 2 * D.matrixIdentity_59 * (D.H + 2) ^ (2 * D.len) := by ring

theorem lenBound : (D.H + 2) ^ D.len * D.k ≤ D.polynomialMvPolynomial_7 D.len := by
  have hk : D.k ≤ D.matrixIdentity_59 := by unfold matrixIdentity_59; nlinarith
  unfold polynomialMvPolynomial_7
  rw [Nat.sub_self, Nat.mul_zero, Nat.zero_add, Nat.mul_comm D.matrixIdentity_59]
  exact Nat.mul_le_mul_left _ hk

theorem matrixIdentityBound_9 {a : ℕ} (ha : a < D.len) : (D.H + 2) ^ (a + 1) * D.matrixIdentity_59 ≤
    D.matrixIdentityLen := by
  have hle : (D.H + 2) ^ (a + 1) ≤ (D.H + 2) ^ (2 * D.len) :=
      Nat.pow_le_pow_right (by omega) (by omega)
  unfold matrixIdentityLen
  calc (D.H + 2) ^ (a + 1) * D.matrixIdentity_59 ≤ (D.H + 2) ^ (2 * D.len) * D.matrixIdentity_59 :=
        Nat.mul_le_mul_right _ hle
    _ ≤ 2 * ((D.H + 2) ^ (2 * D.len) * D.matrixIdentity_59) := Nat.le_mul_of_pos_left _ (by norm_num)
    _ = 2 * D.matrixIdentity_59 * (D.H + 2) ^ (2 * D.len) := by ring

end DataImpl
end Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition

end

noncomputable section
namespace Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.AllDegreesForm
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

namespace DataImpl
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : DataImpl p α β κ)

private theorem valuationIdentityEqDen : D.valuationIdentity_4 ∘ Sum.inl = D.denInProof_2 := rfl

private theorem subfieldEqAlgebraMap_2 (F : MatrixCoeffCarrier (PrimeFieldClosure p) D.n α) :
    ev (PrimeFieldClosure p) (fun _ : α => D.n) D.denInProof_2 F = algebraMap _ D.Field F := by
  have h : ev (PrimeFieldClosure p) (fun _ : α => D.n) D.denInProof_2 =
      IsScalarTower.toAlgHom (PrimeFieldClosure p) (MatrixCoeffCarrier (PrimeFieldClosure p) D.n α) D.Field := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [depEqCoeff, IsScalarTower.coe_toAlgHom', denInProof_2, WittVector.map_coeff]
    simp [aevalIdentity, v.2]
    rfl
  rw [h, IsScalarTower.coe_toAlgHom']

private theorem subfieldEqWittVector_2 (P : MvPolynomial α (WittVectorSubfieldCarrier p)) :
    mvPolynomialWittVector p (PrimeFieldClosure p) D.denInProof_2 P =
      WittVector.map (algebraMap (MatrixCoeffCarrier (PrimeFieldClosure p) D.n α) D.Field)
          (mvPolynomialWittVector p (PrimeFieldClosure p) (aevalIdentity p _ (PrimeFieldClosure p)) P) := by
  rw [mvPolynomialWittVector, mvPolynomialWittVector, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
  congr 1

theorem pullEqSubfield : pull p (PrimeFieldClosure p) D.n .inl D.subfieldInProof_12 = aevalIdentityInl p (PrimeFieldClosure p) D.n (β := β) D.den := by
  have h := congrArg (fun w => WittVector.coeff w 0)
      (Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory.wittVectorEqEval (p := p) (K := PrimeFieldClosure p) D.n
    (Sum.inl : α → α ⊕ β) id D.den)
  simp only [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, id] at h
  rw [subfieldInProof_12, map_pow, aevalIdentityInl, mvPolynomialWittVector, mvPolynomialWittVector, coe_eval₂Hom, coe_eval₂Hom,
      MvPolynomial.algebraMap_eq]
  exact congrArg (· ^ p ^ (D.n - 1)) h

theorem subfieldNeZero : (mvPolynomialWittVector p (PrimeFieldClosure p) (D.valuationIdentity_4 ∘ .inl) D.den).coeff 0 ≠ 0 := by
  rw [valuationIdentityEqDen, subfieldEqWittVector_2, WittVector.map_coeff]
  refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 fun h0 => D.hSubfieldNeZero ?_
  rw [← pullEqSubfield, subfieldInProof_12, h0, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), map_zero]

theorem subfieldEqOne : mvPolynomialWittVector p (PrimeFieldClosure p) D.denInProof_2 D.den * D.wittVector_50 = 1 := by
  have : CharP D.Field p :=
    charP_of_injective_algebraMap (algebraMap (PrimeFieldClosure p) D.Field).injective p
  exact Ring.mul_inverse_cancel _ (WittVector.isUnit_of_coeff_zero_ne_zero _ D.subfieldNeZero)

theorem subfieldIdentity_14 (l : β) :
    mvPolynomialWittVector p (PrimeFieldClosure p) (D.valuationIdentity_4 ∘ .inl) D.den * D.valuationIdentity_4 (.inr l) =
        mvPolynomialWittVector p (PrimeFieldClosure p) (D.valuationIdentity_4 ∘ .inl) (D.num l) := by
  rw [valuationIdentityEqDen, show D.valuationIdentity_4 (.inr l) =
      D.wittVector_50 * mvPolynomialWittVector p (PrimeFieldClosure p) D.denInProof_2 (D.num l) from rfl,
    ← mul_assoc, subfieldEqOne, one_mul]

theorem subfieldEqAlgebraMap (F : MatrixCoeffCarrier (PrimeFieldClosure p) D.n α) : D.subfieldInProof_22 (pull p (PrimeFieldClosure p) D.n .inl F) =
    algebraMap _ D.Field F := by
  rw [subfieldInProof_22, (D.primeCharP_2 Sum.inl Sum.inl_injective).2.2.1, valuationIdentityEqDen, subfieldEqAlgebraMap_2]

theorem injectiveGtValuationIdentity : Function.Injective (ev (PrimeFieldClosure p) (fun _ : α => D.n) (D.valuationIdentity_4 ∘ .inl)) := by
  intro F G h
  rw [valuationIdentityEqDen, subfieldEqAlgebraMap_2, subfieldEqAlgebraMap_2] at h
  exact IsFractionRing.injective _ _ h

theorem existsSubmoduleSubfield (h : DepLamCondition p D.n D.den D.num D.ρ D.u (D.τ ∘ .inl) D.γ D.k D.len) :
    ∃ 𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field, D.LenSubfieldCondition 𝒞 := by
  obtain ⟨𝒞, h𝒞⟩ := h D.Field D.valuationIdentity_4 D.wittVector_50 D.subfieldEqOne fun _ => rfl
  exact ⟨𝒞, h𝒞⟩

end DataImpl
end Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition

end

noncomputable section
namespace Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.AllDegreesForm
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

namespace DataImpl
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : DataImpl p α β κ)

private theorem pullIdentity_13 (F : MatrixCoeffCarrier (PrimeFieldClosure p) D.n α) : D.subfieldInProof_34 (pull p (PrimeFieldClosure p) D.n .inl F) =
    D.mvPolynomialElimInr F := by
  have h1 : pull p (PrimeFieldClosure p) D.n (Sum.inl : α → α ⊕ β) F =
      ev (PrimeFieldClosure p) _ (fun s => aevalIdentity p (fun _ : α ⊕ β => D.n) (PrimeFieldClosure p) (Sum.inl s)) F := rfl
  rw [subfieldInProof_34, mvPolynomialElimInr, h1, Arithmetic.WittVectorMethod.CharPElimination.pullEqWittVector]
  simp only [Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory.wittVectorEqAevalIdentity_3]
  rfl

private theorem toRingHomEqEval (l : β) :
    WittVector.map (pull p (PrimeFieldClosure p) D.n (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool)).toRingHom
      (rel p (PrimeFieldClosure p) D.n D.den D.num l) = D.valueEqZero_46 (some (.inl l)) := by
  simp only [rel, valueEqZero_46, mvPolynomialInProof_88, mvPolynomialWittVector, MvPolynomial.algebraMap_eq, coe_eval₂Hom, map_sub,
      map_mul,
    Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory.wittVectorEqEval,
        Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory.wittVectorEqAevalIdentity_3, eval₂_sub,
    eval₂_mul, eval₂_rename, eval₂_X, Function.comp_def]

theorem transfer {b e : ℕ} (hb : 1 ≤ b) (hbkImpl : 2 * b ≤ D.k') (he : e * D.N ≤ b)
    {A : MatrixCoeffCarrier (PrimeFieldClosure p) D.n (α ⊕ β)}
    {Q : MatrixCoeffCarrier (PrimeFieldClosure p) D.n α} (hA : A ∈ submoduleDep p _ (PrimeFieldClosure p) 1 b) (hQ : Q ∈ submoduleDep p _ (PrimeFieldClosure p) 1 b)
    (h : algebraMap _ D.Field D.subfieldInProof_12 ^ e * D.subfieldInProof_22 A = algebraMap _ D.Field Q) :
    D.mvPolynomialElimInr D.subfieldInProof_12 ^ (e + D.n * (2 * b - 1)) * D.subfieldInProof_34 (D.T A) -
      D.mvPolynomialElimInr D.subfieldInProof_12 ^ (D.n * (2 * b)) * D.mvPolynomialElimInr Q ∈
        D.submoduleSubfield_9 * submoduleDep p _ (PrimeFieldClosure p) 1 (2 * b + D.n * D.N * (2 * b) : ℕ) := by
  obtain ⟨dBImpl, hpd⟩ : ∃ dBImpl, pull p (PrimeFieldClosure p) D.n (Sum.inl : α → α ⊕ β) D.subfieldInProof_12 = dBImpl := ⟨_, rfl⟩
  have hdB : aevalIdentityInl p (PrimeFieldClosure p) D.n (β := β) D.den = dBImpl := D.pullEqSubfield.symm.trans hpd
  obtain ⟨A', hA'⟩ : ∃ A', A' = dBImpl ^ e * A - pull p (PrimeFieldClosure p) D.n (Sum.inl : α → α ⊕ β) Q := ⟨_, rfl⟩
  have hgvImpl : ev (PrimeFieldClosure p) _ D.valuationIdentity_4 A' = 0 := by
    change D.subfieldInProof_22 A' = 0
    rw [hA', map_sub, map_mul, map_pow, ← hpd, D.subfieldEqAlgebraMap, D.subfieldEqAlgebraMap, h, sub_self]
  have hvan : EvalCondition p (PrimeFieldClosure p) D.n D.den D.num A' :=
    D.specIdentity p (PrimeFieldClosure p) α β D.Field D.n D.den D.num D.valuationIdentity_4 A' D.nStrictBound D.injectiveGtValuationIdentity
        D.subfieldNeZero
      D.subfieldIdentity_14 hgvImpl
  have hfacts := D.primeCharP_2 (Sum.inl : α → α ⊕ β) Sum.inl_injective
  have hSubfieldIdentity_23 : pull p (PrimeFieldClosure p) D.n (Sum.inl : α → α ⊕ β) Q ∈ submoduleDep p _ (PrimeFieldClosure p) 1 b :=
    hfacts.1 1 b Q (by rw [Pi.one_comp]; exact hQ)
  have hpowImpl : dBImpl ^ e ∈ submoduleDep p _ (PrimeFieldClosure p) 1 (e * D.N : ℕ) := by
    have := powMemDep (Arithmetic.V.DegreeOneTransfer.MemMulMemMulInductionOnTheory.denSubmoduleDep (β := β) D.nStrictBound D.hDenLeN) e
    rw [hdB] at this
    simpa [Nat.cast_mul] using this
  have hSubfieldEqBy : A' ∈ submoduleDep p _ (PrimeFieldClosure p) 1 ((2 * b : ℕ) : ℝ) := by
    have hb' : (e : ℝ) * D.N ≤ b := by exact_mod_cast he
    rw [hA']
    refine sub_mem (Arithmetic.V.DegreeOneTransfer.MemMulMemMulInductionOnTheory.qMemDep (mulMemDep hpowImpl hA) ?_)
      (Arithmetic.V.DegreeOneTransfer.MemMulMemMulInductionOnTheory.qMemDep hSubfieldIdentity_23 ?_)
    · push_cast; linarith
    · push_cast; linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
  have hT := D.submoduleDepSubfield (2 * b) A' (by omega) hSubfieldEqBy hvan
  rw [hdB] at hT
  have hPowEqBy_138 : D.T A' = dBImpl ^ e * D.T A - pull p (PrimeFieldClosure p) D.n (Sum.inl : α → α ⊕ β) Q * dBImpl ^ D.n := by
    have hQ1Impl : D.T (pull p (PrimeFieldClosure p) D.n (Sum.inl : α → α ⊕ β) Q) =
        pull p (PrimeFieldClosure p) D.n (Sum.inl : α → α ⊕ β) Q * dBImpl ^ D.n := by
      rw [← mul_one (pull p (PrimeFieldClosure p) D.n (Sum.inl : α → α ⊕ β) Q), D.topLeMapMatrix, D.T_one, mul_one, hdB]
    rw [hA', map_sub, hQ1Impl, ← hpd, ← map_pow, D.topLeMapMatrix]
  have hkeyImpl : dBImpl ^ (e + D.n * (2 * b - 1)) * D.T A - dBImpl ^ (D.n * (2 * b)) * pull p (PrimeFieldClosure p) D.n
      (Sum.inl : α → α ⊕ β) Q =
      dBImpl ^ (D.n * (2 * b - 1)) * D.T A' := by
    have h2 : D.n * (2 * b) = D.n * (2 * b - 1) + D.n := by
      rw [← Nat.mul_succ]; congr 1; omega
    rw [hPowEqBy_138, h2]
    ring
  have mvPolynomialInProof_1019 : (submoduleInProof_15 p (PrimeFieldClosure p) D.n (2 * b) (rel p (PrimeFieldClosure p) D.n D.den D.num)).map
      D.subfieldInProof_34.toLinearMap ≤ D.submoduleSubfield_9 :=
    ((D.primeCharP_2 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective).2.2.2.2
        (some ∘ Sum.inl) _ D.valueEqZero_46 (2 * b)
      ((Option.some_injective _).comp Sum.inl_injective) fun l j _ => by
        rw [Function.comp_apply, ← D.toRingHomEqEval l]).trans (Arithmetic.WittVectorMethod.IntegerPointTransfer.unfoldSubmoduleLe hbkImpl _)
  have hdegImpl : ∀ c : ℝ, (submoduleDep p _ (PrimeFieldClosure p) 1 c).map D.subfieldInProof_34.toLinearMap ≤ submoduleDep p _ (PrimeFieldClosure p) 1 c := by
    rintro c _ ⟨B, hB, rfl⟩
    exact (D.primeCharP_2 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective).1 1 c B
        (by rw [Pi.one_comp]; exact hB)
  have h1 := Submodule.mem_map_of_mem (f := D.subfieldInProof_34.toLinearMap) hT
  rw [Submodule.map_mul] at h1
  rw [← hkeyImpl] at h1
  have h2 := mul_le_mul' mvPolynomialInProof_1019 (hdegImpl _) h1
  rw [AlgHom.toLinearMap_apply, map_sub, map_mul, map_mul, map_pow, map_pow, ← hpd, D.pullIdentity_13,
    D.pullIdentity_13] at h2
  exact h2

end DataImpl
end Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition

end
