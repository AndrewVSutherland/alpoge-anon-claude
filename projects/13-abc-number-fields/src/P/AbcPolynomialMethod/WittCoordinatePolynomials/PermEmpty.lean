import P.AbcPolynomialMethod.WittCoordinatePolynomials.JacPar2
import P.AbcPolynomialMethod.WittCoordinatePolynomials.AvoidsCenters

section

noncomputable section
namespace Arithmetic.WittVectorMethod.NumberFieldSide
open Arithmetic Arithmetic.WittVectorMethod.Core MvPolynomial NumberField IsDedekindDomain

def supportCoeff {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

def MatrixDerivationCondition (X b : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop := P.totalDegree ≤ b ∧ supportCoeff P ≤ X ^ b

def NatDegreeCoeffCondition (X b : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ b ∧ ∀ k, MatrixDerivationCondition X b (q.coeff k)

def ArithmeticSubmoduleMatrixCondition_8 (X b : ℕ) {s : ℕ} {Φ B : Type} (𝓜 : ModelInProof Empty s Φ B) : Prop :=
  MatrixDerivationCondition X b 𝓜.dl ∧ NatDegreeCoeffCondition X b 𝓜.W ∧ (∀ f, NatDegreeCoeffCondition X b (𝓜.el f) ∧ NatDegreeCoeffCondition X b (𝓜.mp f)) ∧ ∀ β,
      MatrixDerivationCondition X b (𝓜.P β)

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
  (∑ j ∈ Finset.range d.factorial, ζ ^ (j * (b.algebraMapIdentity_17 : ℕ)) * arithmeticSubmoduleMatrix_2 b.coord
      (x ((b.perm ^ j) b.start))) +
    if b.shift then 1 else 0

def PermEquivPermData.val (b : PermEquivPermData d) : L := b.algebraMapIdentity ζ x ^ d.factorial

def PermEquivPermData.evalLeUniv (b : PermEquivPermData d) : Fin s → L :=
  ∑ j ∈ Finset.range d.factorial,
    (ζ ^ (j * (b.algebraMapIdentity_17 : ℕ)) * arithmeticSubmoduleMatrix_5 b.coord (x ((b.perm ^ j) b.start))) • g
        ((b.perm ^ j) b.start)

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

def valuationInProof_6 {d s : ℕ} (ζ : L) (x : Fin d → L) (w : PrImpl L) (H : Fin s → PermEquivPermData d) : ℝ := by
  classical exact if ∀ a, w.valuation L ((H a).algebraMapIdentity ζ x) = 1 then 0 else 1

def SubgroupZpowersCondition (w : PrImpl L) (γ : L ≃ₐ[ℚ] L) : Prop :=
  ValuationCondition_2 w γ ∧ ∀ h, ValuationCondition_2 w h → h ∈ Subgroup.zpowers γ

end primeAlgebraicNumbers

def NumberFieldIsGaloisCondition_2 : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] {d s : ℕ}
    (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (ζ : L) (g : Fin d → Fin s → L) (A : Fin s → Fin d),
    Module.finrank ℚ F = d → FilterCondition ζ (fun i => σ i x₀) g → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ (w : Nat.Primes → PrImpl L) (H : Nat.Primes → Fin s → PermEquivPermData d) (τ : L →+* ℂ)
        (SubmoduleIndepCondition : Fin s → PermEquivPermData d),
      (∀ q : Nat.Primes, Over (w q) q ∧ matrixDependent ζ (fun i => σ i x₀) g (H q) ≠ 0 ∧
          (∀ a, (H q a).ShiftCondition) ∧
        ((q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) → ∀ a, (H q a).perm = 1) ∧
        (Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ π, SubgroupZpowersCondition (w q) γ ∧ SubmoduleCondition_5 ζ (fun i => σ i x₀) γ π ∧ ∀ a,
            (H q a).perm = π)) ∧
      matrixDependent ζ (fun i => σ i x₀) g SubmoduleIndepCondition ≠ 0 ∧ (∀ a, (SubmoduleIndepCondition a).perm = 1 ∧ (SubmoduleIndepCondition a).ShiftCondition) ∧
      s * (AbcStatement.ht x₀ - AbcStatement.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d) -
          4 * (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 ≤
        (∑ᶠ q : Nat.Primes, (-pMemIdeal (w q) q (matrixDependent ζ (fun i => σ i x₀) g (H q)) -
          valuationInProof_6 ζ (fun i => σ i x₀) (w q) (H q)) * Real.log (q : ℕ)) +
          Real.log ‖τ (matrixDependent ζ (fun i => σ i x₀) g SubmoduleIndepCondition)‖

def NumberFieldIsPrimitiveRootCondition : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] {d : ℕ} (ζ : L) (x : Fin d → L) (γ : L ≃ₐ[ℚ] L)
      (b : PermEquivPermData d),
    IsPrimitiveRoot ζ d.factorial → b.ShiftCondition → SubmoduleCondition_5 ζ x γ b.perm → γ (b.val ζ x) = b.val ζ x

abbrev Frame (d s : ℕ) := Fin s → Option (PermEquivPermData d)

abbrev ArithmeticSubmoduleMatrixCarrier_2 (d s : ℕ) (S : Finset (Frame d s)) : Type :=
  Bool × (Fin s ⊕ PermEquivPermData d ⊕ PermEquivPermData d ⊕ Fin d × Bool ⊕ Fin d × Fin s ⊕ Unit ⊕ S × Fin 3)

structure ModelEmptyNumberFieldPermData {s : ℕ} {Φ B : Type} (𝓜 : ModelInProof Empty s Φ B) (b : ℕ) (t : Fin s → ℚ) (L : Type)
    [Field L]
    [NumberField L] (ϑ : L) : Prop where
  theoremProved : 𝓜.ValuationConditionConjCondition Empty.elim
  ne : polynomialAlgebraicNumbers Empty.elim t 𝓜.dl ≠ 0
  sep : ∀ f, ((𝓜.mp f).map (polynomialAlgebraicNumbers Empty.elim t)).Separable
  card : Nat.card (L ≃ₐ[ℚ] L) ≤ b
  split : (𝓜.W.map (polynomialAlgebraicNumbers Empty.elim fun i => (t i : L))).Splits ∧
    ∀ f, ((𝓜.mp f).map (polynomialAlgebraicNumbers Empty.elim fun i => (t i : L))).Splits
  root : subInProof_4 Empty.elim (fun i => (t i : L)) ϑ 𝓜.W = 0

def MvPolynomialCardCondition_4 (d : ℕ) (zilberPinkHeightsIdentity : ℕ → ℕ) (finrankBound_3 : ℕ → ℕ → ℕ) : Prop :=
  ∀ (s : ℕ) (S : Finset (Frame d s)) (𝓜 : ModelInProof Empty s (ArithmeticSubmoduleMatrixCarrier_2 d s S) S) (X b m : ℕ) (J : ℝ)
      (t : Fin s → ℚ)
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → PrImpl L)
    (β : Nat.Primes → S)
    (τ : L →+* ℂ) (βi : S),
    0 < s → s ≤ d → d ≤ b → 2 ≤ X → ArithmeticSubmoduleMatrixCondition_8 X b 𝓜 → finrankBound_3 b m * Real.log X ≤ J →
        ModelEmptyNumberFieldPermData 𝓜 b t L ϑ →
    (∀ i, Height.logHeight₁ (t i) ≤ b * J) →
    (∀ q : Nat.Primes, Over (w q) q ∧ (b < (q : ℕ) → ∀ i,
        ValuationSubringIdealCondition (w q) (𝓜.val Empty.elim t ϑ (𝓜.fr (β q) i)))) →
    J / b ≤ (∑ᶠ q : Nat.Primes, (pMemIdeal (w q) q (𝓜.val Empty.elim t ϑ (𝓜.primrecGtUnpair_2 (β q))) -
        𝓜.inlEqOne Empty.elim t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
      Real.log ‖τ (𝓜.val Empty.elim t ϑ (𝓜.primrecGtUnpair_2 βi))‖ →
    ValuationSubmonoidCondition (zilberPinkHeightsIdentity b) m J t

def lmulCharpoly {F : Type} [Field F] [NumberField F] (d : ℕ) (x₀ : F) : Fin d → ℚ :=
  fun i => (Algebra.lmul ℚ F x₀).charpoly.coeff i

def MvPolynomialAevalCondition_2 (X κ : ℕ) {s : ℕ} (t : Fin s → ℚ) : Prop :=
  ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ MatrixDerivationCondition X κ H ∧ aeval t H = 0

structure MvPolynomialSmallAevalIsLeftData (X b s r : ℕ) {d : ℕ} (a : Fin d → ℚ) where
  left : Matrix (Fin s ⊕ Fin r) (Fin d) ℤ
  right : Matrix (Fin d) (Fin s ⊕ Fin r) ℤ
  inv : left * right = 1 ∧ right * left = 1 ∧ (∀ i j, (left i j).natAbs ≤ X ^ b) ∧ ∀ i j,
      (right i j).natAbs ≤ X ^ b
  scale : ℤ
  hScaleDistinct : scale ≠ 0 ∧ scale.natAbs ≤ X ^ b
  eqn : Fin r → Polynomial (MvPolynomial (Fin s) ℤ)
  eqnMonic : ∀ i, (eqn i).Monic ∧ NatDegreeCoeffCondition X b (eqn i) ∧
    (eqn i).eval₂ (aeval fun j => ∑ l, (left (.inl j) l : ℚ) * a l).toRingHom
      (scale * ∑ l, (left (.inr i) l : ℚ) * a l) = 0

def MvPolynomialSmallAevalIsLeftData.imLmEqReLm {X b s r d : ℕ} {a : Fin d → ℚ} (S : MvPolynomialSmallAevalIsLeftData X b s r a) : Fin s → ℚ :=
  fun j => ∑ l, (S.left (.inl j) l : ℚ) * a l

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
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (σ : Fin d ≃ (F →ₐ[ℚ] L))
        (ζ ϑ : L)
      (g : Fin d → Fin s → L) (A : Fin s → Fin d) (S : Finset (Frame d s))
      (𝓜 : ModelInProof Empty s (ArithmeticSubmoduleMatrixCarrier_2 d s S) S),
      ArithmeticSubmoduleMatrixCondition_8 X (G b) 𝓜 ∧ ModelEmptyNumberFieldPermData 𝓜 (G b) S₀.imLmEqReLm L ϑ ∧ FilterCondition ζ (fun i => σ i x₀) g ∧
      (Matrix.of fun a => g (A a)).det ≠ 0 ∧
      ∀ H : Fin s → PermEquivPermData d, matrixDependent ζ (fun i => σ i x₀) g H ≠ 0 →
          ∃ (β : S) (π : Equiv.Perm (Fin s)),
        (∀ a, 𝓜.val Empty.elim S₀.imLmEqReLm ϑ (𝓜.fr β a) = (H (π a)).val ζ fun i => σ i x₀) ∧
        (𝓜.val Empty.elim S₀.imLmEqReLm ϑ (𝓜.primrecGtUnpair_2 β) * matrixDependent ζ (fun i => σ i x₀) g H) ^ 2 = 1

end Arithmetic.WittVectorMethod.NumberFieldSide

end

end

section

namespace Arithmetic.WittVectorMethod.NumberFieldSide

theorem powBoundInProof_352 {X X' b b' : ℕ} (hX : 1 ≤ X) (ecInProof_2 : X ≤ X') (hb : b ≤ b') :
    X ^ b ≤ X' ^ b' :=
  (Nat.pow_le_pow_right hX hb).trans (Nat.pow_le_pow_left ecInProof_2 b')

theorem MatrixDerivationCondition.mono {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : MatrixDerivationCondition X b P) (hX : 1 ≤ X)
    (ecInProof_2 : X ≤ X') (hb : b ≤ b') : MatrixDerivationCondition X' b' P :=
  ⟨h.1.trans hb, h.2.trans (powBoundInProof_352 hX ecInProof_2 hb)⟩

theorem NatDegreeCoeffCondition.mono {X X' b b' : ℕ} {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : NatDegreeCoeffCondition X b q) (hX : 1 ≤ X) (ecInProof_2 : X ≤ X') (hb : b ≤ b') : NatDegreeCoeffCondition X' b' q :=
  ⟨h.1.trans hb, fun k => (h.2 k).mono hX ecInProof_2 hb⟩

def MvPolynomialSmallAevalIsLeftData.mono {X X' b b' s r d : ℕ} {a : Fin d → ℚ} (S : MvPolynomialSmallAevalIsLeftData X b s r a) (hX : 1 ≤ X)
    (ecInProof_2 : X ≤ X')
    (hb : b ≤ b') : MvPolynomialSmallAevalIsLeftData X' b' s r a where
  left := S.left
  right := S.right
  inv := ⟨S.inv.1, S.inv.2.1, fun i j => (S.inv.2.2.1 i j).trans (powBoundInProof_352 hX ecInProof_2 hb),
    fun i j => (S.inv.2.2.2 i j).trans (powBoundInProof_352 hX ecInProof_2 hb)⟩
  scale := S.scale
  hScaleDistinct := ⟨S.hScaleDistinct.1, S.hScaleDistinct.2.trans (powBoundInProof_352 hX ecInProof_2 hb)⟩
  eqn := S.eqn
  eqnMonic := fun i => ⟨(S.eqnMonic i).1, (S.eqnMonic i).2.1.mono hX ecInProof_2 hb, (S.eqnMonic i).2.2⟩

end Arithmetic.WittVectorMethod.NumberFieldSide

end

section

noncomputable section
namespace Arithmetic.WittVectorMethod.NumberFieldSide
open MvPolynomial IntermediateField

abbrev mvPolynomialFractionRing_2 (s : ℕ) := MvPolynomial (Fin s) ℤ
abbrev fractionRingAlgebraicClosure (s : ℕ) := FractionRing (mvPolynomialFractionRing_2 s)
abbrev algebraicClosureIntegralClosure (s : ℕ) := AlgebraicClosure (fractionRingAlgebraicClosure s)
abbrev intermediateFieldInProof_17 (s : ℕ) := IntermediateField (fractionRingAlgebraicClosure s) (algebraicClosureIntegralClosure s)

def algebraMapMvPolynomial {s : ℕ} (K : intermediateFieldInProof_17 s) (i : Fin s) : K :=
  algebraMap (fractionRingAlgebraicClosure s) K (algebraMap (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s) (MvPolynomial.X i))

structure IntermediateFieldDerivationCoordData {s : ℕ} (K : intermediateFieldInProof_17 s) where
  D : Fin s → Derivation ℤ K K
  coord : ∀ i j, D i (algebraMapMvPolynomial K j) = if i = j then 1 else 0

def IntermediateFieldDerivationCoordData.det {s : ℕ} {K : intermediateFieldInProof_17 s} (𝒟 : IntermediateFieldDerivationCoordData K) (v : Fin s → K) : K :=
  (Matrix.of fun a i => 𝒟.D i (v a)).det

end Arithmetic.WittVectorMethod.NumberFieldSide

end

end

section

noncomputable section
namespace Arithmetic.WittVectorMethod.NumberFieldSide
open MvPolynomial

variable {σ : Type}

theorem supportCoeffEqCoeff_2 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    supportCoeff P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

theorem supportCoeffBound_3 (P Q : MvPolynomial σ ℤ) : supportCoeff (P + Q) ≤ supportCoeff P + supportCoeff Q := by
  classical
  rw [supportCoeffEqCoeff_2 (support_add (p := P) (q := Q)),
    supportCoeffEqCoeff_2 (Finset.subset_union_left (s₂ := Q.support)),
    supportCoeffEqCoeff_2 (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by rw [MvPolynomial.coeff_add]; exact Int.natAbs_add_le _ _

theorem supportCoeffIdentity (P : MvPolynomial σ ℤ) : supportCoeff (-P) = supportCoeff P := by
  simp [supportCoeff, support_neg, MvPolynomial.coeff_neg, Int.natAbs_neg]

theorem supportCoeffLeNatAbs (m : σ →₀ ℕ) (c : ℤ) : supportCoeff (monomial m c) = c.natAbs := by
  classical
  unfold supportCoeff
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [MvPolynomial.coeff_monomial]

theorem supportCoeffEqZero : supportCoeff (0 : MvPolynomial σ ℤ) = 0 := by simp [supportCoeff]

theorem supportCoeffEqOne : supportCoeff (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, supportCoeffLeNatAbs]; rfl

theorem supportCoeffBound {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff (∑ j ∈ s, f j) ≤ ∑ j ∈ s, supportCoeff (f j) := by
  classical
  refine Finset.induction_on s (by simp [supportCoeffEqZero]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (supportCoeffBound_3 _ _).trans (Nat.add_le_add_left ih _)

theorem supportCoeffBound_2 (P Q : MvPolynomial σ ℤ) : supportCoeff (P * Q) ≤ supportCoeff P * supportCoeff Q := by
  calc supportCoeff (P * Q)
      = supportCoeff (∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) := by
        congr 1
    _ ≤ ∑ a ∈ P.support, supportCoeff (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) :=
        supportCoeffBound _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (supportCoeffBound _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => supportCoeffLeNatAbs _ _))
    _ = supportCoeff P * supportCoeff Q := by
        unfold supportCoeff
        rw [Finset.sum_mul]
        simp only [Int.natAbs_mul, Finset.mul_sum]

theorem supportCoeffBound_7 (P : MvPolynomial σ ℤ) (k : ℕ) : supportCoeff (P ^ k) ≤ supportCoeff P ^ k := by
  induction k with
  | zero => simp [supportCoeffEqOne]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (supportCoeffBound_2 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem supportCoeffBound_5 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff (∏ j ∈ s, f j) ≤ ∏ j ∈ s, supportCoeff (f j) := by
  classical
  refine Finset.induction_on s (by simp [supportCoeffEqOne]) ?_
  intro a s ha ih
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (supportCoeffBound_2 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem aevalLeSum {τ : Type} {X b : ℕ} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, MatrixDerivationCondition X b (Q i))
    (m : σ →₀ ℕ) (c : ℤ) :
    (aeval Q (monomial m c)).totalDegree ≤ b * m.sum (fun _ e => e) ∧
      supportCoeff (aeval Q (monomial m c)) ≤ c.natAbs * X ^ (b * m.sum fun _ e => e) := by
  rw [aeval_monomial, algebraMap_eq]
  have hprodImpl : m.prod (fun i k => Q i ^ k) = ∏ i ∈ m.support, Q i ^ m i := rfl
  have hdegImpl : (m.sum fun _ e => e) = ∑ i ∈ m.support, m i := rfl
  rw [hprodImpl, hdegImpl]
  constructor
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, Finset.mul_sum]
    refine (totalDegree_finset_prod _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (totalDegree_pow _ _).trans ?_
    rw [mul_comm b]
    exact Nat.mul_le_mul_left _ (hQ i).1
  · refine (supportCoeffBound_2 _ _).trans ?_
    rw [C_apply, supportCoeffLeNatAbs]
    refine Nat.mul_le_mul_left _ ((supportCoeffBound_5 _ _).trans ?_)
    calc ∏ i ∈ m.support, supportCoeff (Q i ^ m i) ≤ ∏ i ∈ m.support, (X ^ b) ^ m i :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
            (fun i _ => (supportCoeffBound_7 _ _).trans (Nat.pow_le_pow_left (hQ i).2 _))
      _ = X ^ (b * ∑ i ∈ m.support, m i) := by
          simp_rw [← pow_mul]
          rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]

end Arithmetic.WittVectorMethod.NumberFieldSide

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.IntegerPointTransfer
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.Core Arithmetic.WittVectorMethod.RationalPointInProof

def maximalIdealEqLog {φ R : Type} [One R] (v : R) (u : φ → R) : ℕ → Option φ → R
  | 1, none => 1
  | 1, some f => u f
  | _, none => v
  | _, some _ => 1

def ClsPrimesCondition : Prop := ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (a d : φ → ℤ) (b : ℤ), b ≠ 0 →
    (∀ f, a f ≠ 0 ∧ d f ≠ 0) →
  (∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) →
  ∃ u A B lam mu : φ → ℤ, (∀ f, 0 < u f ∧ A f * u f * b = B f * a f ∧
      lam f * B f * d f + mu f * u f = 1 ∧
      intLogHeight (u f) ≤ intLogHeight (a f) ∧ intLogHeight (A f) ≤ intLogHeight (a f) ∧ intLogHeight (B f) ≤ intLogHeight b ∧ intLogHeight (lam f) ≤ intLogHeight (a f) ∧
               intLogHeight (mu f) ≤ intLogHeight b + intLogHeight (d f) + 1) ∧
    Pairwise (fun f f' => IsCoprime (u f) (u f')) ∧
    ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤ ∑ f, intLogHeight (u f)
abbrev LeadInlCarrier (σ ν φ : Type) : Type := Option (σ ⊕ ν) ⊕ Option φ ⊕ φ × Fin 3
section
variable {σ ν ζ φ : Type} [Fintype φ] [DecidableEq φ] (k a : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ)
  (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)
def optionEquivLeftEqZero (σ ν : Type) (T : Finset φ) : MvPolynomial (LeadInlCarrier σ ν φ) ℤ :=
  X (.inl none) * (∏ f : Option φ, X (.inr (.inl f))) * ∏ f ∈ T, X (.inr (.inr (f, 0)))
end

end Arithmetic.WittVectorMethod.IntegerPointTransfer

end

end
