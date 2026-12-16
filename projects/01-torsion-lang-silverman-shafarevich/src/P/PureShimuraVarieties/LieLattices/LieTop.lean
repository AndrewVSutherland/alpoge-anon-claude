import P.PureShimuraVarieties.LieLattices.CanonicalHeights
import P.PureShimuraVarieties.LieLattices.LieSubalgebraLieAlgebra

set_option autoImplicit false
noncomputable section
namespace PureShimura.Top
open Matrix Complex MvPolynomial

abbrev dualNumber := IntermediateField ℚ ℂ
structure submoduleInProof_22 (D : Dt) (E : dualNumber) where
  m : ℕ
  r : Fin m → ℕ
  A : ∀ j, Matrix (Fin (r j)) (Fin (r j)) ℤ
  U : Fin m → CoeffConstantZeroCondition D.n
  P : ∀ j, Lie.IntermediateFieldMatrixSubmoduleData D.L D.y₀ E (A j) (U j)
  cm : Lie.FiniteDimensionalStarCondition E
  sum : ⨆ j, U j = ⊤ ∧ ∀ i j, i ≠ j → U i ≤ D.cenImpl (U j)
  mulEqPow_2 : ∀ j, (P j).FullImpl ∧ (A j)ᵀ = A j ∧ 2 ≤ r j ∧ ∃ σ, (P j).μ σ ≠ 0
def submoduleInProof_22.ForAllDataInProof {D : Dt} {E : dualNumber} (p : submoduleInProof_22 D E) : Prop :=
  ∀ j σ μ, Lie.TwoNegCondition (p.A j) ((p.P j).μ σ) μ → ∃ σ', (p.P j).μ σ' = μ
def CastAddCondition (D : Dt) : Prop := ∃ E, ∃ p : submoduleInProof_22 D E, p.ForAllDataInProof
def InjInjectivePadicValNatData (r n : ℕ) (E : dualNumber) : Prop := ∀ ν : AbsoluteValue ℂ ℝ, IsNonarchimedean ν → ν r < 1 → ∀ f : Polynomial ℤ, f.Monic →
  f.natDegree ≤ n → ∀ a : ℂ, Polynomial.aeval a f = 0 → ∀ ε : ℝ, 0 < ε → ∃ b ∈ E, star b = b ∧ ν (a - b) < ε
def SubfieldWittVectorCondition (D : Dt) (U₀ : CoeffConstantZeroCondition D.n) : Prop := D.Sub U₀ ∧
  ⊤ ≤ Submodule.span ℚ {v | ∃ ω : FlipCondition D.n ℚ, (∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω) ∧ ∃ x ∈ U₀, v = ω *ᵥ x}
def SubmoduleForAllDataCondition (D : Dt) (U₀ : CoeffConstantZeroCondition D.n) : Prop := SubfieldWittVectorCondition D U₀ ∧ ∃ E, ∃ p : submoduleInProof_22 D E, p.ForAllDataInProof ∧
  ∃ r : ℕ, r.Prime ∧ 3 < r ∧ InjInjectivePadicValNatData r (Module.finrank ℚ U₀) E
structure KInProof (D D' : Dt) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (z : MatrixMvPolynomialCondition D'.n ℝ) : Prop where
  lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α
  cenImpl : ad D'.L ℝ z * matrixInProof_4 α = 0 ∧ D'.aevalEqPolynomial (D'.subDep z) = ⊥
  mem : ∀ y ∈ D.X, matrixInProof_4 α *ᵥ y + z ∈ D'.X
  ker : ∀ x, α *ᵥ x = 0 → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ isAdicCompleteIdeal x = 0
def SubalgebraFinrankCondition_6 (S : EvenAevalIdentityValuationData) (D : Dt) (O : Set (MatrixMvPolynomialCondition D.n ℝ)) : Prop := ∃ c : ℕ, ∀ y ∈ O, ∀ k η, (S.C D).subalgebraInProof k y → (S.C D).DerivationMvPolynomialCondition k y η →
  ∃ N, D.EncArrTopEncData y N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def SubmoduleCondition_17 (S : EvenAevalIdentityValuationData) : Prop := ∀ D U₀, SubmoduleForAllDataCondition D U₀ → SubalgebraFinrankCondition_6 S D (submoduleInProof_2 U₀)

def SubmoduleCondition_11 : Prop := ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℚ 𝔤] [FiniteDimensional ℚ 𝔤], ∃ (n : ℕ) (L : LieLattice n)
  (e : 𝔤 ≃ₗ[ℚ] MatrixMvPolynomialCondition n ℚ), ∀ x y, e ⁅x, y⁆ = ad L ℚ (e x) *ᵥ e y
def MatrixLieCondition : Prop := ∀ D : Dt, ∃ (m : ℕ) (F : Fin m → Dt) (π : ∀ j, Matrix (Fin (F j).n) (Fin D.n) ℚ),
  (∀ j, Lie.SubmoduleColIdentityCondition (F j).L ∧ (F j).y₀ ≠ 0 ∧ D.Hom (F j) (π j) ∧ (π j).rank = (F j).n) ∧
    ∀ x, (∀ j, π j *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ isAdicCompleteIdeal x = 0
def LieFullCondition : Prop := ∀ (D : Dt) E r A (P : Lie.IntermediateFieldMatrixSubmoduleData D.L D.y₀ E (r := r) A ⊤), Lie.FiniteDimensionalStarCondition E → P.FullImpl → D.y₀ ≠ 0 →
  Lie.Ab A (Set.range P.μ) → ∃ D' α z, KInProof D D' α z ∧ Nonempty (submoduleInProof_22 D' E)
def NumberFieldFinrankCondition_2 : Prop := ∀ (s : Finset dualNumber) (n : ℕ), (∀ E ∈ s, Lie.FiniteDimensionalStarCondition E) → ∃ (r : ℕ) (E : dualNumber), r.Prime ∧ 3 < r ∧ Lie.FiniteDimensionalStarCondition E ∧ InjInjectivePadicValNatData r n E ∧
  ∀ E' ∈ s, E' ≤ E ∧ n * Module.finrank ℚ E' ≤ Module.finrank ℚ E
def UpdateFielCondition : Prop := ∀ (m : ℕ) (F : Fin m → Dt), ∃ (D : Dt) (ι : ∀ j, Matrix (Fin D.n) (Fin (F j).n) ℚ),
  (∀ j x, ι j * ad (F j).L ℚ x = ad D.L ℚ (ι j *ᵥ x) * ι j ∧ ∀ i, i ≠ j → ad D.L ℚ (ι j *ᵥ x) * ι i = 0) ∧
  Function.Bijective (fun x : ∀ j, MatrixMvPolynomialCondition (F j).n ℚ => ∑ j, ι j *ᵥ x j) ∧
  (∀ y : ∀ j, MatrixMvPolynomialCondition (F j).n ℝ, ∑ j, matrixInProof_4 (ι j) *ᵥ y j ∈ D.X ↔ ∀ j, y j ∈ (F j).X) ∧
  ∀ E, Lie.FiniteDimensionalStarCondition E → (∀ j, ∃ p : submoduleInProof_22 (F j) E, p.ForAllDataInProof) → ∃ p : submoduleInProof_22 D E, p.ForAllDataInProof
def LieFinrankCondition : Prop := ∀ (D : Dt) E', Nonempty (submoduleInProof_22 D E') → ∃ n : ℕ, ∀ E, Lie.FiniteDimensionalStarCondition E → E' ≤ E →
  n * Module.finrank ℚ E' ≤ Module.finrank ℚ E → ∃ D' α, KInProof D D' α 0 ∧ SubfieldWittVectorCondition D' (LinearMap.range α.mulVecLin) ∧
    ∃ p : submoduleInProof_22 D' E, p.ForAllDataInProof
def MatrixSubmoduleCondition_3 : Prop := ∀ D : Dt, ∃ D' α z U₀, KInProof D D' α z ∧ SubmoduleForAllDataCondition D' U₀ ∧ ∀ y ∈ D.X, matrixInProof_4 α *ᵥ y + z ∈ submoduleInProof_2 U₀
def LiePtsConditionCondition : Prop := Lie.PtsBijOnCondition → Lie.TailGtPolynomialCondition → Lie.PtsCondition → Lie.PtsMatrixCondition → Lie.MatrixCondition_9 → MatrixLieCondition → LieFullCondition → NumberFieldFinrankCondition_2 → UpdateFielCondition → LieFinrankCondition → MatrixSubmoduleCondition_3

def IdealMvPolynomialCondition_3 : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (𝓡 : Set (MvPolynomial (κ ⊕ κ') ℂ)),
  (∀ f ∈ 𝓡, ∀ μ, IsAlgebraic ℚ (f.coeff μ)) → (∀ p, {q | ∀ f ∈ 𝓡, eval (Sum.elim p q) f = 0}.Countable) →
  ∃ c : ℕ, ∀ p q (k : dualNumber) (s : ℂ) (η : ℝ), (∀ f ∈ 𝓡, eval (Sum.elim p q) f = 0) → FiniteDimensional ℚ k → s ≠ 0 → 0 ≤ η →
    (∀ i : Option κ, s * i.elim 1 p ∈ k ∧ IsIntegral ℤ (s * i.elim 1 p) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * i.elim 1 p)‖ ≤ Real.exp η) →
    ∃ (k' : dualNumber) (s' : ℂ), k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ s' ≠ 0 ∧
      ∀ i : Option κ', s' * i.elim 1 q ∈ k' ∧ IsIntegral ℤ (s' * i.elim 1 q) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ (s' * i.elim 1 q)‖ ≤ Real.exp (c * (η + 1))
def SubalgebraFinrankCondition : Prop := ∀ (D D' : Dt) (C : D.BaseBaseIsAlgebraicYData) (C' : D'.BaseBaseIsAlgebraicYData) α z, KInProof D D' α z → ∃ c : ℕ, ∀ y k η, C.subalgebraInProof k y → C.DerivationMvPolynomialCondition k y η →
  ∃ k', k ≤ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ C'.subalgebraInProof k' (matrixInProof_4 α *ᵥ y + z) ∧
    C'.DerivationMvPolynomialCondition k' (matrixInProof_4 α *ᵥ y + z) (c * (η + 1))
def MatrixSubgroupCondition : Prop := ∀ (D D' : Dt) α z, KInProof D D' α z → ∃ c : ℕ, ∀ y ∈ D.X, ∀ N', D'.EncArrTopEncData (matrixInProof_4 α *ᵥ y + z) N' →
  ∃ N, D.EncArrTopEncData y N ∧ N ≤ (N' + 2) ^ c
def subgroupInProof_44 : Prop := MatrixSubmoduleCondition_3 → SubalgebraFinrankCondition → MatrixSubgroupCondition → ∀ S, SubmoduleCondition_17 S → ContainsSpecialLinearCondition S

end PureShimura.Top
