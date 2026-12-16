import P.VarietiesOverNumberFields.LocalHeightSums.NumberFieldDimCondition

noncomputable section
namespace Arithmetic.TowerBounds
open NumberField Module TopologicalSpace Arithmetic.V.EffectiveForm Arithmetic.CompleteVarieties Variety

section
variable {k : Type} [Field k] [NumberField k] {V : Variety k}

structure Data (K D A : V.Divisor) (g : ℕ) where
  q : ℕ
  s : ℕ
  atlas : V.Atlas q s
  φ : V.K
  κ : Fin (q + 1) → V.K
  h : Fin (q + 1) → V.K
  a : Fin (q + 1) → V.K
  m : ℕ
  σ : Fin (V.dim + 1) → V.K
  nonempty : ∀ i, ∃ x, x ∈ (atlas.U i).1
  size : atlas.CardNatAbsCondition g
  form : K.RegAtEqnCondition (φ • dimInProof_4 atlas.τ) ∧ AlgOfSize g atlas.τ φ
  equations : ∀ i, atlas.GroundMvPolynomialMonicDownData g K i (κ i) ∧ atlas.GroundMvPolynomialMonicDownData g D i (h i) ∧ atlas.GroundMvPolynomialMonicDownData g A i (a i)
  sections : A.AlgebraicIndependentDimCondition m σ ∧ m ≤ g ∧ ∀ l, AlgOfSize g atlas.τ (σ l)

variable {K D A : V.Divisor} {g : ℕ}

def Data.exceptionalDivisor (Δ : Data K D A g) (e : ℕ) : Set V.X :=
  K.supportIdentity_2 ∪ D.supportIdentity_2 ∪ A.supportIdentity_2 ∪ ({x | ∃ i, x ∉ (Δ.atlas.U i).1} ∪ {x | ¬ IsUnitAt x (Δ.σ 0)} ∪
    {x | ∃ H : MvPolynomial (Fin V.dim) ℤ, H ≠ 0 ∧ Bounded e H ∧ ¬ IsUnitAt x (MvPolynomial.aeval Δ.atlas.τ H)})

def Data.IsModulus (Δ : Data K D A g) (e : ℕ) (ε : ℝ) (hXIdentity_3 logDiscr submoduleSubfield_3 : V.LocalHeight) (N : ℕ+) : Prop :=
  NumberFieldPointCondition_9 Δ.atlas K Δ.κ hXIdentity_3 (factorial e) N ∧ NumberFieldPointCondition_9 Δ.atlas D Δ.h logDiscr (factorial e) N ∧
    NumberFieldPointCondition_9 Δ.atlas A Δ.a submoduleSubfield_3 (factorial e) N ∧
    (1 < ε → ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F), P.pt ∉ Δ.exceptionalDivisor e →
      -Real.log (N : ℕ) ≤ submoduleSubfield_3.height P / finrank ℚ k)

def NumberFieldSmoothCurveCondition_6 (hXIdentity_3 logDiscr submoduleSubfield_3 : V.LocalHeight) (S : Finset (Place k)) (ε : ℝ) {F : Type} [Field F] [NumberField F]
    [Algebra k F] (P : V.Point F) (err : ℝ) : Prop :=
  hXIdentity_3.height P / finrank ℚ k + logDiscr.height P / finrank ℚ k ≤
    logDiscr.heightOneSpectrumLog P S / finrank ℚ k + ε * (submoduleSubfield_3.height P / finrank ℚ k) + err

def weilTerm (S : Finset (Place k)) (ε : ℝ) (N : ℕ+) : ℝ :=
  (8 + ε) * Real.log (N : ℕ) + 2 * (Real.log 2 + ∑ v ∈ S, v.logNorm)
end

def logRoot (F : Type) [Field F] [NumberField F] : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

def VojtaExplicitWith (G : ℕ → ℕ) (T : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (K D A : V.Divisor),
    K.IsHomogeneousEvalCondition → D.IsClosedPresheafCondition → A.AtTopDimCondition → (∃ g, Nonempty (Data K D A g)) ∧ ∀ (g : ℕ) (Δ : Data K D A g),
  (∀ e, IsClosed (Δ.exceptionalDivisor e) ∧ Δ.exceptionalDivisor e ≠ Set.univ) ∧ ∀ ε > (0 : ℝ), ∀ hXIdentity_3 logDiscr submoduleSubfield_3 : V.LocalHeight,
    (K.IsWeilFunction hXIdentity_3 → D.IsWeilFunction logDiscr → A.IsWeilFunction submoduleSubfield_3 → ∃ N, Δ.IsModulus (G g) ε hXIdentity_3 logDiscr submoduleSubfield_3 N) ∧
  ∀ N, Δ.IsModulus (G g) ε hXIdentity_3 logDiscr submoduleSubfield_3 N →
    ∀ (S : Finset (Place k)) (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F) (B : ℕ),
      P.pt ∉ Δ.exceptionalDivisor (max (G g) B) →
      (∀ r, finrank k F ≤ r → B = T (g + r * finrank ℚ k) ⌊ε⁻¹⌋₊ →
        NumberFieldSmoothCurveCondition_6 hXIdentity_3 logDiscr submoduleSubfield_3 S ε P (logRoot F + (B + weilTerm S ε N))) ∧
      (B = T g ⌊ε⁻¹⌋₊ → NumberFieldSmoothCurveCondition_6 hXIdentity_3 logDiscr submoduleSubfield_3 S ε P
        (2 ^ B * (B + weilTerm S ε N) * Real.log (2 * finrank ℚ F) ^ B * (1 + logRoot F)))

def VojtaBothDegrees : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (K D A : V.Divisor),
    K.IsHomogeneousEvalCondition → D.IsClosedPresheafCondition → A.AtTopDimCondition → ∀ ε > (0 : ℝ),
  (∀ r : ℕ, ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ K.supportIdentity_2 ∪ D.supportIdentity_2 ∪ A.supportIdentity_2 ⊆ Z ∧
    ∀ (S : Finset (Place k)) (hXIdentity_3 logDiscr submoduleSubfield_3 : V.LocalHeight),
      K.IsWeilFunction hXIdentity_3 → D.IsWeilFunction logDiscr → A.IsWeilFunction submoduleSubfield_3 → ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.Point F, P.pt ∉ Z →
      NumberFieldSmoothCurveCondition_6 hXIdentity_3 logDiscr submoduleSubfield_3 S ε P (logRoot F + C)) ∧
  ∃ (Z : Closeds V.X) (B : ℕ), Z ≠ ⊤ ∧ K.supportIdentity_2 ∪ D.supportIdentity_2 ∪ A.supportIdentity_2 ⊆ Z ∧
    ∀ (S : Finset (Place k)) (hXIdentity_3 logDiscr submoduleSubfield_3 : V.LocalHeight),
      K.IsWeilFunction hXIdentity_3 → D.IsWeilFunction logDiscr → A.IsWeilFunction submoduleSubfield_3 → ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F), P.pt ∉ Z →
      NumberFieldSmoothCurveCondition_6 hXIdentity_3 logDiscr submoduleSubfield_3 S ε P (C * Real.log (2 * finrank ℚ F) ^ B * (1 + logRoot F))

end Arithmetic.TowerBounds
