import P.PureShimuraVarieties.LieLattices.CoprimeLam
import P.PureShimuraVarieties.LieLattices.LieSubalgebraLieAlgebra

set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups
open Matrix IsLocalRing
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData MvPolynomialIsHomogeneousCondition_2 Eqv matrixInProof_4)
open Lie (IsUnitCondition colIdentity)
variable {n l : ℕ} (H : SingleSubmoduleSpanCoprimeData n l) {R : Type} [CommRing R]

structure Std : Prop where
  isKillingDistinct : (isKillingDistinct H.L ℚ).det ≠ 0
  expIdentity : ∀ i, H.wt i ≠ 0 → ad H.L ℤ (Pi.single i 1) ^ 3 = 0
  base : (∀ k, ∃ i, H.wt i = Pi.single k 1) ∧ ∀ i, 0 ≤ H.wt i ∨ H.wt i ≤ 0
  rank : (Finset.univ.filter fun i => H.wt i = 0).card = l
def x (i : Fin n) (a : R) : FlipCondition n R :=
  1 + a • ad H.L R (Pi.single i 1) + (Ring.inverse 2 * a ^ 2) • ad H.L R (Pi.single i 1) ^ 2
abbrev LtImpl (l : ℕ) := AddSubgroup (Fin l → ℤ)
variable (Λ : LtImpl l) (A : Subring R)
def T : Submonoid (FlipCondition n R) := .closure {g | ∃ (ν : Fin l → ℤ) (u : Rˣ), u.1 ∈ A ∧ u⁻¹.1 ∈ A ∧ g = H.finrankEqSubmodule ν u}
def U (Ψ : Set (Fin l → ℤ)) : Submonoid (FlipCondition n R) := .closure {g | ∃ i, H.wt i ≠ 0 ∧ H.wt i ∈ Ψ ∧ ∃ a ∈ A, g = x H i a}
def G : Submonoid (FlipCondition n R) := T H A ⊔ U H A Λ
def mvPolynomialInProof_6 (ν : Fin l → ℤ) : Submonoid (FlipCondition n R) := U H A {v | v ∈ Λ ∧ 0 < v ⬝ᵥ ν}
def N : Set (FlipCondition n R) := {g | g ∈ G H Λ A ∧ ∀ j, H.wt j ≠ 0 → ∃ i, ∀ i', i' ≠ i → g i' j = 0}
def evalGt (ν : Fin l → ℤ) : LtImpl l := Λ ⊓ (AddMonoidHom.mk' (· ⬝ᵥ ν) fun a b => add_dotProduct a b ν).ker
def lead (ν : Fin l → ℤ) (g : FlipCondition n R) : R := (g.submatrix (fun i : {i // 0 ≤ H.wt i ⬝ᵥ ν} => i.1) fun i => i.1).det
def AddSubgroupIsOpenDifferentiableOn (v : MatrixMvPolynomialCondition n R) : Prop := ∀ i, H.wt i ≠ 0 → v i = 0
def SubringLamCondition (c : ℕ) (A : Subring R) : Prop := ∃ b ∈ A, b * c.factorial = 1
def IsNoetherianRingMaximalIdeal {F : Type} [Field F] (O : ValuationSubring F) (ϖ : Fˣ) : Prop :=
  IsNoetherianRing O ∧ ∃ h : ϖ.1 ∈ O, maximalIdeal O = Ideal.span {⟨ϖ.1, h⟩}
def ForAllDataStdCondition (I : Ideal R) (g h : FlipCondition n R) : Prop := ∀ i j, (g - h) i j ∈ I
def ForAllDataInProof (P : ∀ {n l : ℕ}, SingleSubmoduleSpanCoprimeData n l → ℕ → LtImpl l → Prop) : Prop := ∀ n l (H : SingleSubmoduleSpanCoprimeData n l), Std H → ∃ c, 0 < c ∧ ∀ Λ, P H c Λ

def LieDetCondition : Prop := ∀ n (L : LieLattice n), Lie.ArithmeticCondition L → (isKillingDistinct L ℚ).det ≠ 0 →
  (∀ i, (L.c i).IsDiag ∨ L.c i ^ 3 = 0) → ∃ (l : ℕ) (H : SingleSubmoduleSpanCoprimeData n l), H.L = L ∧ Std H
def MvPolynomialCardCondition : Prop := ForAllDataInProof fun H c Λ => ∀ (R : Type) [CommRing R] (A : Subring R), SubringLamCondition c A → H.K A = G H ⊤ A ∧
  (∀ g ∈ G H Λ A, IsUnitCondition H.L g ∧ (∀ i j, g i j ∈ A) ∧ ∃ g' ∈ G H Λ A, g * g' = 1) ∧ ∀ i, H.wt i ≠ 0 →
    (∀ a b : R, x H i a * x H i b = x H i (a + b)) ∧ (∃ j, H.wt i + H.wt j = 0) ∧
    (∀ ν (u : Rˣ) (a : R), H.finrankEqSubmodule ν u * x H i a = x H i ((u ^ (H.wt i ⬝ᵥ ν) : Rˣ) * a) * H.finrankEqSubmodule ν u) ∧ ∀ j, H.wt j ≠ 0 →
      (H.wt i + H.wt j ≠ 0 → ∀ a ∈ A, ∀ b ∈ A, ∃ y ∈ U H A {v | ∃ p q : ℕ, v = (p + 1) • H.wt i + (q + 1) • H.wt j},
        x H i a * x H j b = x H j b * x H i a * y) ∧
      (H.wt i + H.wt j = 0 → ∃ (m : ℤ) (ν : _), m ∣ c.factorial ∧ H.wt i ⬝ᵥ ν = 2 ∧ ∀ (a b : R) (u : Rˣ),
        2 * u.1 = 2 + m * a * b → x H i a * x H j b = x H j (b * u⁻¹.1) * H.finrankEqSubmodule ν u * x H i (a * u⁻¹.1))
def MatrixAnalyticOnNhdCondition : Prop := ForAllDataInProof fun H c Λ => ∀ (R : Type) [CommRing R] (A : Subring R), SubringLamCondition c A → ∀ ν (s : List _), s.Nodup →
  (∀ i, i ∈ s ↔ H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν) → ∀ g ∈ mvPolynomialInProof_6 H Λ A ν, ∃! a : _ → R, (∀ i, a i ∈ A) ∧ (∀ i, i ∉ s → a i = 0) ∧
    g = (s.map fun i => x H i (a i)).prod
def NumberFieldFinrankCondition_2 : Prop := ForAllDataInProof fun H c Λ => ∀ (R : Type) [CommRing R], SubringLamCondition c (⊤ : Subring R) → ∀ ν (g : FlipCondition _ R), IsUnitCondition H.L g →
  (IsUnit (lead H ν g) ↔ ∃ u ∈ mvPolynomialInProof_6 H ⊤ (⊤ : Subring R) (-ν), ∃ u' ∈ mvPolynomialInProof_6 H ⊤ (⊤ : Subring R) ν, ∃ m, IsUnitCondition H.L m ∧ g = u * m * u' ∧
    ∀ i j, (H.wt i ⬝ᵥ ν).sign ≠ (H.wt j ⬝ᵥ ν).sign → m i j = 0) ∧
  (IsLocalRing R → g ∈ G H Λ (⊤ : Subring R) → IsUnit (lead H ν g) →
    ∃ u ∈ mvPolynomialInProof_6 H Λ (⊤ : Subring R) (-ν), ∃ u' ∈ mvPolynomialInProof_6 H Λ (⊤ : Subring R) ν, ∃ m ∈ G H (evalGt Λ ν) (⊤ : Subring R), g = u * m * u')
def ForAllDataSubringCondition : Prop := ForAllDataInProof fun H c Λ => ∀ (k : Type) [Field k], SubringLamCondition c (⊤ : Subring k) →
  (∀ g ∈ G H Λ (⊤ : Subring k), ∃ u ∈ mvPolynomialInProof_6 H Λ (⊤ : Subring k) 1, ∃ w ∈ N H Λ (⊤ : Subring k), ∃ u' ∈ mvPolynomialInProof_6 H Λ (⊤ : Subring k) 1, g = u * w * u') ∧
  (∀ w ∈ N H Λ (⊤ : Subring k), ∀ w' ∈ N H Λ (⊤ : Subring k), ∀ u ∈ mvPolynomialInProof_6 H Λ (⊤ : Subring k) 1, ∀ u' ∈ mvPolynomialInProof_6 H Λ (⊤ : Subring k) 1, u * w = w' * u' → w = w') ∧
  ∃ 𝒩 : Finset (FlipCondition _ k), 𝒩.card ≤ c ∧ ↑𝒩 ⊆ N H Λ (⊤ : Subring k) ∧ ∀ w ∈ N H Λ (⊤ : Subring k), ∃ w₀ ∈ 𝒩, ∃ t ∈ T H (⊤ : Subring k), w = w₀ * t
def SubfieldCountableCondition : Prop := ForAllDataInProof fun H c _ => ∃ 𝒟 : Finset (FlipCondition _ ℤ), (∀ δ ∈ 𝒟, ∀ i j, δ i j ≠ 0 → H.wt i ⬝ᵥ 1 = H.wt j ⬝ᵥ 1) ∧
  ∀ (R : Type) [CommRing R] [IsLocalRing R], SubringLamCondition c (⊤ : Subring R) → ∀ g : FlipCondition _ R,
    IsUnitCondition H.L g ↔ ∃! δ, δ ∈ 𝒟 ∧ ∃ k ∈ H.K (⊤ : Subring R), (c.factorial : R) • g = δ.map (Int.cast : ℤ → R) * k
def ForAllDataValuationSubringCondition_2 : Prop := ForAllDataInProof fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F), SubringLamCondition c O.toSubring →
  ∀ g ∈ G H Λ (⊤ : Subring F), ((∀ i j, g i j ∈ O) → g ∈ G H Λ O.toSubring) ∧
    ∃ u ∈ mvPolynomialInProof_6 H Λ (⊤ : Subring F) 1, ∃ t ∈ T H (⊤ : Subring F), ∃ k ∈ G H Λ O.toSubring, g = u * t * k
def LieSubmonoidCondition : Prop := ForAllDataInProof fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ, IsNoetherianRingMaximalIdeal O ϖ → SubringLamCondition c O.toSubring →
  ∀ g ∈ G H Λ (⊤ : Subring F), ∃! ν, (∀ i, H.wt i ∈ Λ → 0 ≤ H.wt i → 0 ≤ H.wt i ⬝ᵥ ν) ∧
    ∃ k ∈ G H Λ O.toSubring, ∃ k' ∈ G H Λ O.toSubring, g = k * H.finrankEqSubmodule ν ϖ * k'
def ForAllDataValuationSubringCondition_4 : Prop := ForAllDataInProof fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) (ϖ : Fˣ), ϖ.1 ∈ O → SubringLamCondition c O.toSubring →
  ∀ ν, ∀ k ∈ G H Λ O.toSubring, H.finrankEqSubmodule (-ν) ϖ * k * H.finrankEqSubmodule ν ϖ ∈ G H Λ O.toSubring → ∃ s : List (_ × F), s.length ≤ c ∧
    (∀ p ∈ s, H.wt p.1 ≠ 0 ∧ H.wt p.1 ∈ Λ ∧ p.2 ∈ O ∧ (ϖ ^ (-(H.wt p.1 ⬝ᵥ ν)) : Fˣ) * p.2 ∈ O) ∧
      ∃ t ∈ T H O.toSubring, k = (s.map fun p => x H p.1 p.2).prod * t
def MonotoneCharZeroCondition : Prop := ForAllDataInProof fun H c _ => ∀ (R : Type) [CommRing R] (A : Subring R), SubringLamCondition c A →
  (∀ g ∈ H.K A, ∃ t ∈ T H A, ∃ e ∈ U H A Set.univ, g = t * e) ∧ ∀ t ∈ T H A, t ^ c ∈ U H A Set.univ
def BinaryPolynomialTopCondition : Prop := ForAllDataInProof fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ (q : ℕ), IsNoetherianRingMaximalIdeal O ϖ → SubringLamCondition c O.toSubring →
  0 < q → Nat.card (ResidueField O) = q → ∀ ν (s : Finset _), (∀ i, i ∈ s ↔ H.wt i ∈ Λ) → ∃ m : ℕ,
    Set.encard {S : Set (FlipCondition _ F) | ∃ k ∈ G H Λ O.toSubring, S = (k * H.finrankEqSubmodule ν ϖ * ·) '' G H Λ O.toSubring} = m ∧
      q ^ ∑ i ∈ s, (H.wt i ⬝ᵥ ν).toNat ≤ m ∧ m ≤ c * q ^ ∑ i ∈ s, (H.wt i ⬝ᵥ ν).toNat
def IsAlgClosedLamCondition : Prop := ForAllDataInProof fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F), SubringLamCondition c O.toSubring → ∀ d ∈ O,
  ∀ η ∈ T H (⊤ : Subring F), (∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∃ b ∈ O, b * (η i i - 1) = d) → ∀ g ∈ G H Λ (⊤ : Subring F),
    ∀ k ∈ G H Λ O.toSubring, η * g = g * k → ∃ t ∈ T H (⊤ : Subring F), ∀ i j, d ^ c * (t * g) i j ∈ O ∧ d ^ c * (t * g)⁻¹ i j ∈ O

def IsOfFinAddOrderLinearIndependent : Prop := ForAllDataInProof fun H c Λ => ∀ (O : Type) [CommRing O] (I : Ideal O) [IsAdicComplete I O] [IsLocalRing O],
  SubringLamCondition c (⊤ : Subring O) → (∀ t₀ ∈ T H (⊤ : Subring O), (∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (t₀ i i - 1)) →
    ∀ g ∈ G H Λ (⊤ : Subring O), ForAllDataStdCondition I g t₀ → ∃ k ∈ G H Λ (⊤ : Subring O), ∃ t ∈ T H (⊤ : Subring O), ForAllDataStdCondition I k 1 ∧ k * g = t * k) ∧
  ∀ y₀ y : MatrixMvPolynomialCondition _ O, AddSubgroupIsOpenDifferentiableOn H y₀ → (∀ i, H.wt i ≠ 0 → IsUnit (ad H.L O y₀ i i)) → (∀ i, (y - y₀) i ∈ I) →
    ∃ k ∈ H.K (⊤ : Subring O), ForAllDataStdCondition I k 1 ∧ AddSubgroupIsOpenDifferentiableOn H (k *ᵥ y)
def SSImpl : Prop := ForAllDataInProof fun H c Λ => ∀ (k : Type) [Field k] [IsAlgClosed k], SubringLamCondition c (⊤ : Subring k) →
  (∀ g ∈ G H Λ (⊤ : Subring k), ∃ h ∈ G H Λ (⊤ : Subring k), ∃ t ∈ T H (⊤ : Subring k), ∃ u ∈ mvPolynomialInProof_6 H Λ (⊤ : Subring k) 1, h * g = t * u * h ∧ t * u = u * t) ∧
  (∀ y : MatrixMvPolynomialCondition _ k, Module.End.IsSemisimple (toLin' (ad H.L k y)) → ∃ h ∈ H.K (⊤ : Subring k), AddSubgroupIsOpenDifferentiableOn H (h *ᵥ y)) ∧
  ∀ t ∈ T H (⊤ : Subring k), ∀ t' ∈ T H (⊤ : Subring k), ∀ h ∈ G H Λ (⊤ : Subring k), h * t = t' * h → ∃ w ∈ N H Λ (⊤ : Subring k), w * t = t' * w
def MorGtSubringCondition : Prop := ∀ n (L : LieLattice n) (K : Type) [Field K] [CharZero K], (isKillingDistinct L ℚ).det ≠ 0 → ∀ g : FlipCondition n K, IsUnitCondition L g →
  ∃ (s : FlipCondition n K) (e h f : MatrixMvPolynomialCondition n K), IsUnitCondition L s ∧ Module.End.IsSemisimple (toLin' s) ∧ s ∈ Algebra.adjoin K {g} ∧
    IsNilpotent (ad L K e) ∧ g = s * IsNilpotent.exp (ad L K e) ∧ s *ᵥ e = e ∧ s *ᵥ f = f ∧ colIdentity L K e f = h ∧
    colIdentity L K h e = (2 : K) • e ∧ colIdentity L K h f = -((2 : K) • f)
def ForAllDataCharZeroCondition : Prop := ForAllDataInProof fun H _ _ => ∀ (K : Type) [Field K] [CharZero K] (h : MatrixMvPolynomialCondition _ K),
  ⨆ j : ℤ, Module.End.eigenspace (toLin' (ad H.L K h)) j = ⊤ →
    ∃ k ∈ H.K (⊤ : Subring K), ∃ ν, ad H.L K (k *ᵥ h) = diagonal fun i => ((H.wt i ⬝ᵥ ν : ℤ) : K)
def ForAllDataIsLocalRingCondition_2 : Prop := ForAllDataInProof fun H c Λ => ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
  [IsAdicComplete (maximalIdeal O) O] [IsAlgClosed (ResidueField O)] (σ : O →+* O) (q : ℕ) (θ : FlipCondition _ O), 2 ≤ q →
  SubringLamCondition c (⊤ : Subring O) → (∀ a, σ a - a ^ q ∈ maximalIdeal O) → IsUnitCondition H.L θ →
  (∀ i j, θ i j ≠ 0 → (H.wt i ∈ Λ ↔ H.wt j ∈ Λ)) → ∀ g ∈ G H Λ (⊤ : Subring O), ∃ h ∈ G H Λ (⊤ : Subring O), h * g * θ = θ * h.map σ
def ForAllDataIsLocalRingCondition : Prop := ForAllDataInProof fun H c Λ => ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
  [IsAlgClosed (ResidueField O)] (τ : O →+* O) (e : ℕ) (ζ : Oˣ), SubringLamCondition c (⊤ : Subring O) → IsUnit (e : O) →
  IsPrimitiveRoot (residue O ζ) e → ζ ^ e = 1 → τ ^ e = 1 → (∀ a, τ a - a ∈ maximalIdeal O) → ∀ g ∈ G H Λ (⊤ : Subring O),
    ((List.range e).map fun j => g.map (τ ^ j : O →+* O)).prod = 1 → ∃ k ∈ G H Λ (⊤ : Subring O), ∃ ν, k * g = H.finrankEqSubmodule ν ζ * k.map τ
def InjectivePrimeCondition : Prop := ForAllDataInProof fun H c Λ => ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [ExpChar k p], c < p →
  ∀ S ≤ G H Λ (⊥ : Subring k), (∀ w ∈ N H Λ (⊥ : Subring k), ∃ h ∈ G H Λ (⊤ : Subring k), (∃ t ∈ T H (⊤ : Subring k), h.map (frobenius k p) = h * w * t) ∧
    ∀ g ∈ G H Λ (⊥ : Subring k), (∃ t ∈ T H (⊤ : Subring k), g * h = h * t) → g ∈ S) → S = G H Λ (⊥ : Subring k)
def SubringAddSubgroupCondition : Prop := ForAllDataInProof fun H c Λ => ∀ (p : ℕ) [Fact p.Prime], c < p → ∀ S ≤ G H Λ (⊤ : Subring ℤ_[p]), T H (⊤ : Subring ℤ_[p]) ≤ S →
  (∀ g ∈ G H Λ (⊤ : Subring ℤ_[p]), ∃ s ∈ S, ForAllDataStdCondition (Ideal.span {(p : ℤ_[p])}) g s) →
    ∀ g ∈ G H Λ (⊤ : Subring ℤ_[p]), ∀ j : ℕ, ∃ s ∈ S, ForAllDataStdCondition (Ideal.span {(p : ℤ_[p]) ^ j}) g s
def IdealValuationSubringCondition : Prop := ForAllDataInProof fun H c _ => ∃ 𝒬 : Finset (MvPolynomial _ ℤ), ∀ (k : Type) [Field k], SubringLamCondition c (⊤ : Subring k) →
  (∀ P ∈ 𝒬, ∀ g ∈ H.K (⊤ : Subring k), ∀ y, MvPolynomial.aeval (g *ᵥ y) P = MvPolynomial.aeval y P) ∧ ∀ y y' : MatrixMvPolynomialCondition _ k,
    AddSubgroupIsOpenDifferentiableOn H y → AddSubgroupIsOpenDifferentiableOn H y' → (∀ P ∈ 𝒬, MvPolynomial.aeval y P = MvPolynomial.aeval y' P) → ∃ w ∈ N H ⊤ (⊤ : Subring k), y' = w *ᵥ y
def SubgroupNormalCondition : Prop := ∀ n, ∃ c : ℕ, ∀ S : Subgroup (GL (Fin n) ℂ), Finite S → ∃ B : Subgroup S, B.Normal ∧ B.index ≤ c ∧
  ∀ a ∈ B, ∀ b ∈ B, a * b = b * a

def MatrixOverCondition (D : Dt) {r : ℕ} [Fact r.Prime] (P : Matrix (Fin D.n) (Fin n) ℚ_[r]) : Prop := P.rank = n ∧
  (∀ y, P * ad H.L ℚ_[r] y = ad D.L ℚ_[r] (P *ᵥ y) * P) ∧ ∀ a y, ∃ y', ad D.L ℚ_[r] a *ᵥ P *ᵥ y = P *ᵥ y'
def subfieldInProof_2 (D : Dt) (r M : ℕ) : Set (FlipCondition D.n ℚ) := {α | D.Hom D α ∧ (∃ j, MvPolynomialIsHomogeneousCondition_2 (r ^ j) α) ∧ Eqv r M α 1}
def CharZeroSubmoduleCondition_2 : Prop := ∀ (D : Dt) (M : ℕ) (K : Type) [Field K] [CharZero K], 0 < M →
  (∀ a, (∀ y ∈ D.X, ad D.L ℝ y *ᵥ isAdicCompleteIdeal a = 0) → a = 0) → ∀ W : Submodule K (MatrixMvPolynomialCondition D.n K),
    (∀ γ ∈ D.subMembership M, ∀ a ∈ W, γ.1.map (Int.cast : ℤ → K) *ᵥ a ∈ W) → ∀ b, ∀ a ∈ W, ad D.L K b *ᵥ a ∈ W
def aevalIdentityEqArithmeticAction : Prop := ForAllDataInProof fun H c _ => ∀ (D : Dt) (r : ℕ) [Fact r.Prime] P, c < r → MatrixOverCondition H D (r := r) P →
  (∀ a, (∀ y ∈ D.X, ad D.L ℝ y *ᵥ isAdicCompleteIdeal a = 0) → a = 0) → ∀ M, 0 < M → M.Coprime r → ∀ i, H.wt i ≠ 0 → ∀ (a : ℚ_[r]) (ε : ℝ),
    0 < ε → ∃ α ∈ subfieldInProof_2 D r M, ∀ j j', ‖(α j j' : ℚ_[r]) - (1 + a • ad D.L ℚ_[r] (Pᵀ i) +
      (a ^ 2 / 2) • ad D.L ℚ_[r] (Pᵀ i) ^ 2 : FlipCondition D.n ℚ_[r]) j j'‖ < ε
def ForAllDataPrimeCondition : Prop := ForAllDataInProof fun {n _} H c _ => ∀ (D : Dt) (r : ℕ) [Fact r.Prime] P, c < r → MatrixOverCondition H D (r := r) P → n = D.n →
  ∀ M, 0 < M → M.Coprime r → ∃ s : Finset (FlipCondition D.n ℚ), ↑s ⊆ subfieldInProof_2 D r M ∧ ∀ Y ∈ D.pp D.y₀, ∀ (F : Finset (MatrixMvPolynomialCondition D.n ℝ)) (ε : ℝ),
    ↑F ⊆ D.X → 0 < ε → ∃ α ∈ Submonoid.closure (↑s ∪ {α | ∃ γ ∈ D.subMembership M, α = SubgroupZModCondition.isAlgebraicIff γ.1} : Set (FlipCondition D.n ℚ)),
      ∀ y ∈ F, ‖matrixInProof_4 α *ᵥ y - NormedSpace.exp (ad D.L ℝ Y) *ᵥ y‖ < ε
def TopologicalSpaceIsTopologicalGroup : Prop := ∀ (Δ 𝒢 : Type) [Group Δ] [Group 𝒢] [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢] [ConnectedSpace 𝒢]
  (ι : Δ →* 𝒢), DenseRange ι → ∀ (K : Type) [Field K] m (f : Δ →* FlipCondition m K) (V : Set 𝒢), IsOpen V → V.Nonempty →
    ∀ Q : MvPolynomial (Fin m × Fin m) K, (∀ δ, ι δ ∈ V → MvPolynomial.eval (fun i => f δ i.1 i.2) Q = 0) →
      ∀ δ, MvPolynomial.eval (fun i => f δ i.1 i.2) Q = 0
def PtsLieCondition : Prop := ∀ n (L : LieLattice n), ∀ J ∈ pts L, ∀ E r A (P : Lie.IntermediateFieldMatrixSubmoduleData L J E (r := r) A ⊤), Lie.FiniteDimensionalStarCondition E → P.FullImpl →
  ∃ J' ∈ hermitianDomain L J, ∃ P' : Lie.IntermediateFieldMatrixSubmoduleData L J' E A ⊤, P'.FullImpl ∧ P'.μ = P.μ ∧ ∀ (v : Fin r → ℤ) (e : MatrixMvPolynomialCondition n ℂ), Lie.SubmonoidMatrixSubmoduleIdealData A v →
    (∃ j, Odd ((v ᵥ* A) j)) → (∀ i, e i ∈ E) → (∀ j, colIdentity L ℂ (colIdentity L ℂ (P'.e j) (P'.f j)) e = (v ᵥ* A) j • e) →
    ∀ a : MatrixMvPolynomialCondition n ℚ, (fun i => (a i : ℂ)) ∈ Submodule.span ℂ {z | ∃ σ : ℂ ≃+* ℂ, z = σ ∘ e ∨ z = σ ∘ colIdentity L ℂ e (star e)} →
      IsNilpotent (ad L ℚ a) → a = 0
def LieCondition_8 : Prop := CharZeroSubmoduleCondition_2 → MvPolynomialCardCondition → IsOfFinAddOrderLinearIndependent → aevalIdentityEqArithmeticAction
def LieCondition_10 : Prop := CharZeroSubmoduleCondition_2 → IsOfFinAddOrderLinearIndependent → Lie.PtsBijOnCondition → ForAllDataPrimeCondition

end PureShimura.ChevalleyGroups
