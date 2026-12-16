import P.AbcPolynomialMethod.FinalStage.SupportCoeff
import P.AbcPolynomialMethod.Specialization.ClsSplits
import P.AbcPolynomialMethod.AbcStatements.SharpInequalityAt

section

noncomputable section
namespace ExplicitBounds.SharpInequalityReduction
open MvPolynomial NumberField IsDedekindDomain
def supportCoeff {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

def MatrixDerivationCondition (X b : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop := P.totalDegree ≤ b ∧ supportCoeff P ≤ X ^ b

def NatDegreeCoeffCondition (X b : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ b ∧ ∀ k, MatrixDerivationCondition X b (q.coeff k)

def ArithmeticSubmoduleMatrixCondition_8 (X b : ℕ) {s : ℕ} {Φ B : Type} (𝓜 : MvPolynomialPolynomialRootClsData Empty s Φ B) : Prop :=
  MatrixDerivationCondition X b 𝓜.dl ∧ NatDegreeCoeffCondition X b 𝓜.W ∧ (∀ f, NatDegreeCoeffCondition X b (𝓜.el f) ∧ NatDegreeCoeffCondition X b (𝓜.mp f)) ∧
    ∀ β, MatrixDerivationCondition X b (𝓜.P β)

section Symbols
variable {L : Type} [Field L]
def arithmeticSubmoduleMatrix_2 : Fin 3 → L → L := ![fun x => x, fun x => 1 - x, fun x => x⁻¹]

def arithmeticSubmoduleMatrix_5 : Fin 3 → L → L := ![fun _ => 1, fun _ => -1, fun x => -(x ^ 2)⁻¹]

structure PermEquivPermData (d : ℕ) where
  perm : Equiv.Perm (Fin d)
  coord : Fin 3
  start : Fin d
  algebraMapIdentity_17 : Fin d.factorial
  shift : Bool
deriving DecidableEq, Fintype

variable {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L)
def PermEquivPermData.ShiftCondition (b : PermEquivPermData d) : Prop := b.shift = true → (b.algebraMapIdentity_17 : ℕ) = 0

def PermEquivPermData.algebraMapIdentity (b : PermEquivPermData d) : L :=
  (∑ j ∈ Finset.range d.factorial,
      ζ ^ (j * (b.algebraMapIdentity_17 : ℕ)) * arithmeticSubmoduleMatrix_2 b.coord (x ((b.perm ^ j) b.start))) +
    if b.shift then 1 else 0

def PermEquivPermData.valueImpl (b : PermEquivPermData d) : L := b.algebraMapIdentity ζ x ^ d.factorial

def PermEquivPermData.evalLeUniv (b : PermEquivPermData d) : Fin s → L :=
  ∑ j ∈ Finset.range d.factorial,
    (ζ ^ (j * (b.algebraMapIdentity_17 : ℕ)) * arithmeticSubmoduleMatrix_5 b.coord (x ((b.perm ^ j) b.start))) •
      g ((b.perm ^ j) b.start)

def matrixDependent (H : Fin s → PermEquivPermData d) : L :=
  (Matrix.of fun a => ((d.factorial : L) / (H a).algebraMapIdentity ζ x) • (H a).evalLeUniv ζ x g).det

structure FilterCondition : Prop where
  prim : IsPrimitiveRoot ζ d.factorial
  ne : ∀ i, x i ≠ 0 ∧ x i ≠ 1
  hValueNeZero_9 : ∀ b : PermEquivPermData d, b.evalLeUniv ζ x g ≠ 0 → b.algebraMapIdentity ζ x ≠ 0

def SubmoduleCondition_5 [NumberField L] (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) : Prop :=
  γ ζ = ζ ∧ ∀ i, γ (x i) = x (π i)

end Symbols
section primeAlgebraicNumbers
variable {L : Type} [Field L] [NumberField L]
def valuationInProof_6 {d s : ℕ} (ζ : L) (x : Fin d → L) (w : heightOneSpectrum_3 L) (H : Fin s → PermEquivPermData d) : ℝ := by
  classical exact if ∀ a, w.valuation L ((H a).algebraMapIdentity ζ x) = 1 then 0 else 1

def SubgroupZpowersCondition (w : heightOneSpectrum_3 L) (γ : L ≃ₐ[ℚ] L) : Prop :=
  ExplicitBoundsDimConditionCondition_2 w γ ∧ ∀ h, ExplicitBoundsDimConditionCondition_2 w h → h ∈ Subgroup.zpowers γ

def maxInProof_10 (v : L → ℝ) (y : L) : ℝ := max (v y) 0 + max (v (1 - y)) 0 - max (-v y) 0

end primeAlgebraicNumbers
def NumberFieldIsGaloisCondition_2 : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] {d s : ℕ}
    (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (ζ : L) (g : Fin d → Fin s → L) (A : Fin s → Fin d),
    Module.finrank ℚ F = d → FilterCondition ζ (fun i => σ i x₀) g → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ (w : Nat.Primes → heightOneSpectrum_3 L) (H : Nat.Primes → Fin s → PermEquivPermData d) (τ : L →+* ℂ)
      (SubmoduleIndepCondition : Fin s → PermEquivPermData d),
      (∀ q : Nat.Primes, AlgebraMapDefsCondition (w q) q ∧ matrixDependent ζ (fun i => σ i x₀) g (H q) ≠ 0 ∧
        (∀ a, (H q a).ShiftCondition) ∧
        ((q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) → ∀ a, (H q a).perm = 1) ∧
        (Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ π, SubgroupZpowersCondition (w q) γ ∧ SubmoduleCondition_5 ζ (fun i => σ i x₀) γ π ∧
          ∀ a, (H q a).perm = π)) ∧
      matrixDependent ζ (fun i => σ i x₀) g SubmoduleIndepCondition ≠ 0 ∧ (∀ a, (SubmoduleIndepCondition a).perm = 1 ∧ (SubmoduleIndepCondition a).ShiftCondition) ∧
      s * (AbcStatement.ht x₀ - AbcStatement.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d) -
          4 * (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 ≤
        (∑ᶠ q : Nat.Primes, (-clsInProof_2 (w q) q (matrixDependent ζ (fun i => σ i x₀) g (H q)) -
          valuationInProof_6 ζ (fun i => σ i x₀) (w q) (H q)) * Real.log (q : ℕ)) +
          Real.log ‖τ (matrixDependent ζ (fun i => σ i x₀) g SubmoduleIndepCondition)‖

def NumberFieldIsPrimitiveRootCondition : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] {d : ℕ} (ζ : L) (x : Fin d → L) (γ : L ≃ₐ[ℚ] L)
      (b : PermEquivPermData d),
    IsPrimitiveRoot ζ d.factorial → b.ShiftCondition → SubmoduleCondition_5 ζ x γ b.perm → γ (b.valueImpl ζ x) = b.valueImpl ζ x

abbrev Frame (d s : ℕ) := Fin s → Option (PermEquivPermData d)

abbrev ArithmeticSubmoduleMatrixCarrier_2 (d s : ℕ) (S : Finset (Frame d s)) : Type :=
  Bool × (Fin s ⊕ PermEquivPermData d ⊕ PermEquivPermData d ⊕ Fin d × Bool ⊕ Fin d × Fin s ⊕ Unit ⊕ S × Fin 3)

structure ModelEmptyNumberFieldPermData {s : ℕ} {Φ B : Type} (𝓜 : MvPolynomialPolynomialRootClsData Empty s Φ B) (b : ℕ) (t : Fin s → ℚ)
    (L : Type) [Field L] [NumberField L] (ϑ : L) : Prop where
  theoremProved : 𝓜.ValuationConditionConjCondition Empty.elim
  ne : mvPolynomialInProof_665 Empty.elim t 𝓜.dl ≠ 0
  sep : ∀ f, ((𝓜.mp f).map (mvPolynomialInProof_665 Empty.elim t)).Separable
  card : Nat.card (L ≃ₐ[ℚ] L) ≤ b
  split : (𝓜.W.map (mvPolynomialInProof_665 Empty.elim fun i => (t i : L))).Splits ∧
    ∀ f, ((𝓜.mp f).map (mvPolynomialInProof_665 Empty.elim fun i => (t i : L))).Splits
  root : evalMvPolynomial_7 Empty.elim (fun i => (t i : L)) ϑ 𝓜.W = 0

def MvPolynomialCardCondition_4 (d : ℕ) (zilberPinkHeightsIdentity : ℕ → ℕ) (finrankBound_3 : ℕ → ℕ → ℕ) : Prop :=
  ∀ (s : ℕ) (S : Finset (Frame d s)) (𝓜 : MvPolynomialPolynomialRootClsData Empty s (ArithmeticSubmoduleMatrixCarrier_2 d s S) S) (X b m : ℕ)
    (J : ℝ) (t : Fin s → ℚ) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L)
    (w : Nat.Primes → heightOneSpectrum_3 L) (β : Nat.Primes → S) (τ : L →+* ℂ) (βi : S),
    0 < s → s ≤ d → d ≤ b → 2 ≤ X → ArithmeticSubmoduleMatrixCondition_8 X b 𝓜 → finrankBound_3 b m * Real.log X ≤ J →
    ModelEmptyNumberFieldPermData 𝓜 b t L ϑ →
    (∀ i, Height.logHeight₁ (t i) ≤ b * J) →
    (∀ q : Nat.Primes, AlgebraMapDefsCondition (w q) q ∧
      (b < (q : ℕ) → ∀ i, ClsCondition_3 (w q) (𝓜.valueImpl Empty.elim t ϑ (𝓜.fr (β q) i)))) →
    J / b ≤ (∑ᶠ q : Nat.Primes, (clsInProof_2 (w q) q (𝓜.valueImpl Empty.elim t ϑ (𝓜.primrecGtUnpair_2 (β q))) -
        𝓜.valuationValue Empty.elim t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
      Real.log ‖τ (𝓜.valueImpl Empty.elim t ϑ (𝓜.primrecGtUnpair_2 βi))‖ →
    SharpInequalityReduction.MvPolynomialTotalDegreeCondition_4 (zilberPinkHeightsIdentity b) m J t

def lmulCharpoly {F : Type} [Field F] [NumberField F] (d : ℕ) (x₀ : F) : Fin d → ℚ :=
  fun i => (Algebra.lmul ℚ F x₀).charpoly.coeff i

def MvPolynomialAevalCondition_2 (X κ : ℕ) {s : ℕ} (t : Fin s → ℚ) : Prop :=
  ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ MatrixDerivationCondition X κ H ∧ aeval t H = 0

structure MvPolynomialSmallAevalIsLeftData (X b s r : ℕ) {d : ℕ} (a : Fin d → ℚ) where
  left : Matrix (Fin s ⊕ Fin r) (Fin d) ℤ
  right : Matrix (Fin d) (Fin s ⊕ Fin r) ℤ
  inv : left * right = 1 ∧ right * left = 1 ∧ (∀ i j, (left i j).natAbs ≤ X ^ b) ∧
    ∀ i j, (right i j).natAbs ≤ X ^ b
  scale : ℤ
  hScaleDistinct : scale ≠ 0 ∧ scale.natAbs ≤ X ^ b
  eqn : Fin r → Polynomial (MvPolynomial (Fin s) ℤ)
  eqnMonic : ∀ i, (eqn i).Monic ∧ NatDegreeCoeffCondition X b (eqn i) ∧
    (eqn i).eval₂ (aeval fun j => ∑ l, (left (.inl j) l : ℚ) * a l).toRingHom
      (scale * ∑ l, (left (.inr i) l : ℚ) * a l) = 0

def MvPolynomialSmallAevalIsLeftData.imLmEqReLm {X b s r d : ℕ} {a : Fin d → ℚ} (S : MvPolynomialSmallAevalIsLeftData X b s r a) : Fin s → ℚ :=
  fun j => ∑ l, (S.left (.inl j) l : ℚ) * a l

def MonotoneCondition_2 (P : (ℕ → ℕ) → Prop) : Prop :=
  ∃ G₀ : ℕ → ℕ, ∀ G : ℕ → ℕ, Monotone G → (∀ b, G₀ b ≤ G b) → P G

def ArithmeticSubmoduleMatrixCondition_2 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (a : Fin d → ℚ) (S : MvPolynomialSmallAevalIsLeftData X b (s + 1) r a), s + 1 + r = d → 2 ≤ X → d ≤ b →
    MvPolynomialAevalCondition_2 X b S.imLmEqReLm → Nonempty (MvPolynomialSmallAevalIsLeftData X (G b) s (r + 1) a)

def NumberFieldFinrankCondition_28 (G : ℕ → ℕ) : Prop :=
  ∀ (X b d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F),
    Module.finrank ℚ F = d → 2 ≤ X → d ≤ b →
    MvPolynomialSmallAevalIsLeftData X b 0 d (lmulCharpoly d x₀) → AbcStatement.ht x₀ < G b * Real.log X

def NumberFieldLmulCharpolyCondition_2 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
    (S : MvPolynomialSmallAevalIsLeftData X b s r (lmulCharpoly d x₀)),
    Module.finrank ℚ F = d → 2 ≤ X → d ≤ b → Real.log X ≤ AbcStatement.ht x₀ →
    ∀ i, Height.logHeight₁ (S.imLmEqReLm i) ≤ G b * AbcStatement.ht x₀

def NumberFieldLmulCharpolyCondition_3 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
    (S₀ : MvPolynomialSmallAevalIsLeftData X b s r (lmulCharpoly d x₀)),
    Module.finrank ℚ F = d → s + r = d → x₀ ≠ 0 → x₀ ≠ 1 → 2 ≤ X → d ≤ b → 0 < s →
    MvPolynomialAevalCondition_2 X (G b) S₀.imLmEqReLm ∨
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L)
      (σ : Fin d ≃ (F →ₐ[ℚ] L)) (ζ ϑ : L) (g : Fin d → Fin s → L) (A : Fin s → Fin d)
      (S : Finset (Frame d s)) (𝓜 : MvPolynomialPolynomialRootClsData Empty s (ArithmeticSubmoduleMatrixCarrier_2 d s S) S),
      ArithmeticSubmoduleMatrixCondition_8 X (G b) 𝓜 ∧ ModelEmptyNumberFieldPermData 𝓜 (G b) S₀.imLmEqReLm L ϑ ∧ FilterCondition ζ (fun i => σ i x₀) g ∧
      (Matrix.of fun a => g (A a)).det ≠ 0 ∧
      ∀ H : Fin s → PermEquivPermData d, matrixDependent ζ (fun i => σ i x₀) g H ≠ 0 →
        ∃ (β : S) (π : Equiv.Perm (Fin s)),
          (∀ a, 𝓜.valueImpl Empty.elim S₀.imLmEqReLm ϑ (𝓜.fr β a) = (H (π a)).valueImpl ζ fun i => σ i x₀) ∧
          (𝓜.valueImpl Empty.elim S₀.imLmEqReLm ϑ (𝓜.primrecGtUnpair_2 β) * matrixDependent ζ (fun i => σ i x₀) g H) ^ 2 = 1

def ArithmeticSubmoduleMatrixCondition_4 : Prop :=
  (∀ (X X' b b' s r d : ℕ) (a : Fin d → ℚ) (S : MvPolynomialSmallAevalIsLeftData X b s r a), 2 ≤ X → X ≤ X' → b ≤ b' →
    ∃ S' : MvPolynomialSmallAevalIsLeftData X' b' s r a, S'.imLmEqReLm = S.imLmEqReLm) ∧
  ∀ (X X' κ κ' s : ℕ) (t : Fin s → ℚ), 2 ≤ X → X ≤ X' → κ ≤ κ' →
    MvPolynomialAevalCondition_2 X κ t → MvPolynomialAevalCondition_2 X' κ' t

def finrankBound_11 (G : ℕ → ℕ) (finrankBound_3 : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, b => G b
  | s + 1, b => finrankBound_3 (G b) (2 * finrankBound_11 G finrankBound_3 s (G^[4] b)) +
      4 * finrankBound_11 G finrankBound_3 s (G^[4] b) + 2 * G (G b)

def finrankBound_6 (G : ℕ → ℕ) (finrankBound_3 : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ :=
  finrankBound_11 G finrankBound_3 d (d + 2 * n + 5)

def FinrankBoundMonotoneCondition : Prop :=
  ∀ (d : ℕ) (G : ℕ → ℕ) (finrankBound_3 : ℕ → ℕ → ℕ), Monotone G → (∀ b, 100 * (b + 1) ^ 5 ≤ G b) →
    ArithmeticSubmoduleMatrixCondition_2 G → NumberFieldFinrankCondition_28 G → NumberFieldLmulCharpolyCondition_2 G → NumberFieldLmulCharpolyCondition_3 G → MvPolynomialCardCondition_4 d G finrankBound_3 →
    NumberFieldIsGaloisCondition_2 → NumberFieldIsPrimitiveRootCondition → ArithmeticSubmoduleMatrixCondition_4 →
    ∀ n : ℕ, AbcStatement.SharpInequalityAt d (1 / (n + 1)) (finrankBound_6 G finrankBound_3 d n)

end ExplicitBounds.SharpInequalityReduction
