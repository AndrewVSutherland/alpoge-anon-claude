module
public import P.ThetaIntegralModels.UniformCechExactness.TwistRankZero
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.EtaleCoordinates

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ExplicitInequalitiesImpl

open MvPolynomial Matrix Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra UniformCechExactness
open scoped Nat

section existsSmall_3

variable {c ι B : Type} [CommRing B]

def specialiseImpl (c : Type) (w : ι → B) : MvPolynomial (c ⊕ ι) ℤ →+* MvPolynomial c B :=
  eval₂Hom (Int.castRingHom _) (Sum.elim X fun i => C (w i))

def MvPolynomialAevalCondition_41 (N : ℕ) (w : ι → B) : Prop :=
  ∀ b : B, ∃ (k : ℕ) (P : MvPolynomial ι ℤ), (N : B) ^ k * b = aeval w P

def mvPolynomialInProof_276 {κ : Type} (t : κ → ℤ) (d : ℤ) (v : κ → MvPolynomial c B) :
    κ → MvPolynomial c B :=
  fun l => if t l ≤ d then homogeneousComponent (d - t l).toNat (v l) else 0

def IsHomogeneousCondition_8 {μ κ : Type} (ta : μ → ℤ) (tb : κ → ℤ)
    (D : Matrix μ κ (MvPolynomial c B)) : Prop :=
  ∀ k l, D k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = tb l - ta k ∧ (D k l).IsHomogeneous n

structure MatrixMvPolynomialExistsSmallData [Fintype c] [Fintype ι] (w : ι → B) (g : ℕ) {a b : ℕ} (ta : Fin a → ℤ)
    (tb : Fin b → ℤ) (D : Matrix (Fin a) (Fin b) (MvPolynomial c B)) : Prop where
  exists_small : ∃ A : Matrix (Fin a) (Fin b) (MvPolynomial (c ⊕ ι) ℤ),
    MatrixDerivationCondition g A ∧ A.map (specialiseImpl c w) = D
  homogeneous : IsHomogeneousCondition_8 ta tb D
  monomialMemK : ∀ k, 0 ≤ ta k ∧ ta k ≤ g
  hValueNonneg_20 : ∀ l, 0 ≤ tb l ∧ tb l ≤ g

end existsSmall_3

theorem emptyElim_11 (B : Type) [CommRing B] :
    MatrixMvPolynomialExistsSmallData (c := Unit) (ι := Empty) (B := B) Empty.elim 3 (a := 1) (b := 1) (fun _ => 0)
      (fun _ => 1) (Matrix.of fun _ _ => X ()) where
  exists_small := by
    refine ⟨Matrix.of fun _ _ => X (.inl ()), ⟨by simp, fun _ _ => ⟨by simp, ?_⟩⟩, ?_⟩
    · simp [support_X]
    · ext : 2
      simp [specialiseImpl]
  homogeneous _ _ _ := ⟨1, by simp, isHomogeneous_X _ _⟩
  monomialMemK _ := by simp
  hValueNonneg_20 _ := by simp

def LinearOrderFamCondition_2 (G : ℕ → ℕ) : Prop :=
  ∀ (E : FieldCharZeroCharZeroQuotData) (s : ℕ) (ι c : Type) [Fintype ι] [Fintype c] [LinearOrder c] (w : ι → E.K)
    (y : c → E.K) (N : ℕ), E.FamImpl s w → E.FamImpl s y → N ≠ 0 → (G s)! ∣ N →
    let 𝔞 := RingHom.ker (aeval (R := subringInProof_59 N w) y)
    (∀ F ∈ 𝔞, ∀ m, homogeneousComponent m F ∈ 𝔞) →
    (∀ a, Module.Flat (subringInProof_59 N w) (Localization.Away (Ideal.Quotient.mk 𝔞 (X a)))) →
    ∀ (B' ν : Type) [CommRing B'] [Algebra (subringInProof_59 N w) B'] (q m : ℕ), G s ≤ m →
      CardFilterCardCondition (endMvPolynomial 𝔞 (ν →₀ B')) (submoduleMvPolynomial_3 𝔞 (ν →₀ B')) q m

def MvPolynomialSpecialiseCondition : Prop :=
  ∀ (c ι B : Type) [CommRing B] (N : ℕ) (w : ι → B), MvPolynomialAevalCondition_41 N w →
    ∀ F : MvPolynomial c B, ∃ (k : ℕ) (P : MvPolynomial (c ⊕ ι) ℤ),
      (N : MvPolynomial c B) ^ k * F = specialiseImpl c w P

def RingHomKerCondition_3 : Prop :=
  ∀ (c ι B : Type) [CommRing B] (w : ι → B), RingHom.ker (specialiseImpl c w) =
    (RingHom.ker (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] B)).map
      (rename Sum.inr : MvPolynomial ι ℤ →ₐ[ℤ] MvPolynomial (c ⊕ ι) ℤ)

def MvPolynomialSpecialiseCondition_2 : Prop :=
  ∀ (c ι B : Type) [CommRing B] (w : ι → B) (n : ℕ) (P : MvPolynomial (c ⊕ ι) ℤ),
    specialiseImpl c w (weightedHomogeneousComponent (Sum.elim (fun _ => 1) fun _ => 0) n P) =
      homogeneousComponent n (specialiseImpl c w P) ∧
    (specialiseImpl c w P).totalDegree ≤ P.totalDegree ∧
    ∀ g, Bounded g P →
      Bounded g (weightedHomogeneousComponent (Sum.elim (fun _ => 1) fun _ => 0) n P)

def MvPolynomialMatrixCondition_14 : Prop :=
  ∀ G : ℕ → ℕ, MatrixMvPolynomialCondition_14 G → ∀ (c ι κ B : Type) [Fintype c] [Fintype ι] [Fintype κ]
    [CommRing B] (N n g a b : ℕ) (w : ι → B) (h : κ → MvPolynomial ι ℤ)
    (A : Matrix (Fin a) (Fin b) (MvPolynomial (c ⊕ ι) ℤ)), MvPolynomialAevalCondition_41 N w → IsUnit (N : B) →
    IsUnit (n : B) → IsUnit ((G g)! : B) → Fintype.card κ ≤ g →
    (∀ j, aeval w (h j) = 0 ∧ Bounded g (h j)) →
    (∀ F : MvPolynomial ι ℤ, aeval w F = 0 → ∃ e : ℕ, n ^ e • F ∈ Ideal.span (Set.range h)) →
    MatrixDerivationCondition g A → ∃ (m : ℕ) (A' : Matrix (Fin b) (Fin m) (MvPolynomial (c ⊕ ι) ℤ)),
      MatrixDerivationCondition (G g) A' ∧
        ∀ v, A.map (specialiseImpl c w) *ᵥ v = 0 ↔ ∃ z, A'.map (specialiseImpl c w) *ᵥ z = v

def ArithmeticAbelianHeightsCondition_397 : Prop := MvPolynomialSpecialiseCondition → RingHomKerCondition_3 → MvPolynomialMatrixCondition_14

def MvPolynomialIsUnitCondition_3 : Prop :=
  ∀ (c ι κ B K : Type) [CommRing B] [CommRing K] [Algebra B K] (N n : ℕ) (w : ι → B) (y : c → K)
    (f : κ → MvPolynomial (c ⊕ ι) ℤ), MvPolynomialAevalCondition_41 N w → IsUnit (N : B) → IsUnit (n : B) →
    (∀ j, aeval (Sum.elim y fun i => algebraMap B K (w i)) (f j) = 0) →
    (∀ F : MvPolynomial (c ⊕ ι) ℤ, aeval (Sum.elim y fun i => algebraMap B K (w i)) F = 0 →
      ∃ e : ℕ, n ^ e • F ∈ Ideal.span (Set.range f)) →
    RingHom.ker (aeval (R := B) y) = Ideal.span (Set.range fun j => specialiseImpl c w (f j))

def ArithmeticAbelianHeightsCondition_224 : Prop := MvPolynomialSpecialiseCondition → MvPolynomialIsUnitCondition_3

def MatrixMvPolynomialCondition_27 : Prop :=
  ∀ (c B μ κ : Type) [CommRing B] [Fintype κ] (ta : μ → ℤ) (tb : κ → ℤ)
    (D : Matrix μ κ (MvPolynomial c B)), IsHomogeneousCondition_8 ta tb D →
    ∀ v, D *ᵥ v = 0 → ∀ d, D *ᵥ mvPolynomialInProof_276 tb d v = 0

def SubmoduleMvPolynomialCondition_8 : Prop :=
  ∀ (c ι B : Type) [Fintype c] [Fintype ι] [CommRing B] (w : ι → B) (g b m : ℕ) (tb : Fin b → ℤ)
    (U : Submodule (MvPolynomial c B) (Fin b → MvPolynomial c B))
    (A : Matrix (Fin b) (Fin m) (MvPolynomial (c ⊕ ι) ℤ)), (∀ l, 0 ≤ tb l ∧ tb l ≤ g) →
    (∀ v ∈ U, ∀ d, mvPolynomialInProof_276 tb d v ∈ U) → MatrixDerivationCondition g A →
    (∀ v, v ∈ U ↔ ∃ z, A.map (specialiseImpl c w) *ᵥ z = v) →
    ∃ (n : ℕ) (algebraMapIdentity_3 : Fin n → ℤ) (D : Matrix (Fin b) (Fin n) (MvPolynomial c B)),
      MatrixMvPolynomialExistsSmallData w (2 * g * (g + 1)) tb algebraMapIdentity_3 D ∧ ∀ v, v ∈ U ↔ ∃ z, D *ᵥ z = v

def ArithmeticAbelianHeightsCondition_316 : Prop := MvPolynomialSpecialiseCondition_2 → SubmoduleMvPolynomialCondition_8

def MatrixMvPolynomialCondition_24 : Prop :=
  ∀ (c B : Type) [CommRing B] (r : ℕ) (P : ℕ → ∀ a b : ℕ, (Fin a → ℤ) → (Fin b → ℤ) →
      Matrix (Fin a) (Fin b) (MvPolynomial c B) → Prop),
    (∀ j a b ta tb D, P j a b ta tb D → IsHomogeneousCondition_8 ta tb D) →
    (∀ j < r, ∀ a b ta tb D, P j a b ta tb D → ∃ n algebraMapIdentity_3 D', P (j + 1) b n tb algebraMapIdentity_3 D' ∧
      ∀ v, D *ᵥ v = 0 ↔ ∃ z, D' *ᵥ z = v) →
    ∀ a b ta tb D, P 0 a b ta tb D →
      ∃ (C : RankTwistDiffVertexData c B) (h₀ : C.rank 0 = a) (h₁ : C.rank 1 = b),
        (∀ k, C.twist 0 k = ta (Fin.cast h₀ k)) ∧
        (∀ k l, C.diff 0 k l = D (Fin.cast h₀ k) (Fin.cast h₁ l)) ∧
        (∀ j < r, ∀ v, C.diff j *ᵥ v = 0 → ∃ z, C.diff (j + 1) *ᵥ z = v) ∧
        ∀ j ≤ r, P j (C.rank j) (C.rank (j + 1)) (C.twist j) (C.twist (j + 1)) (C.diff j)

end Arithmetic.AbelianHeights.ExplicitInequalitiesImpl
