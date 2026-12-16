module
public import P.ThetaIntegralModels.ThetaConstants.Preimage
public import P.ThetaIntegralModels.SiegelModularForms.SubmoduleSubalgebraOpens
public import P.ThetaIntegralModels.SiegelModularForms.ToFunCard

@[expose] public section

namespace Arithmetic.AbelianHeights.SpecialLinearGroupData

open MvPolynomial

def BoundedDegreeImpl (s : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ s ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ s

variable {g M : ℕ}

def SubringMulVecCondition (s : ℕ) {ι D : Type} (H : Set D) (F : ι → D → ℂ) : Prop :=
  ∃ P : MvPolynomial ι ℤ, P ≠ 0 ∧ BoundedDegreeImpl s P ∧ ∀ d ∈ H, aeval (fun i => F i d) P = 0

def FrameMatrixCondition_2 (s M k : ℕ) (u : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop := ∀ f : Frame g M,
  SubringMulVecCondition s {d : ℂ × Matrix (Fin g) (Fin g) ℂ | SiegelImpl d.2} fun (o : Option (Option (arithmeticAbelianHeights g))) d =>
    o.elim (d.1 ^ k * u d.2) fun i => d.1 * expInProof M d.2 (f i)

def MatrixSiegelCondition_26 (g M s : ℕ) : Prop := (∀ a : CharZeroDerivationRankGermData g M, FrameMatrixCondition_2 s M 1 fun τ => expInProof M τ a) ∧
  (∀ f : Frame g M, FrameMatrixCondition_2 s M (arithmeticAbelianHeights_2 g) fun τ => genFinsuppMembership M τ f) ∧
  (∀ E : Fin g → CharZeroDerivationRankGermData g M, FrameMatrixCondition_2 s M (g + 2) fun τ => matrixDet_5 M τ E) ∧
  ∀ (f : Frame g M) (c : Fin (g + 2) → CharZeroDerivationRankGermData g M),
    SubringMulVecCondition s {d : (ℂ × ℂ) × Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) | SiegelImpl d.2.1}
      (Sum.elim (fun i d => d.1.1 * expInProof M d.2.1 (f i)) fun j d => d.1.2 * expInProof_2 M d.2.1 d.2.2 (c j))

def ArithmeticAbelianHeightsCondition_68 (M₀ G : ℕ → ℕ) : Prop :=
  ∀ g, 0 < M₀ g ∧ ∀ M, 0 < M → M₀ g ∣ M → MatrixSiegelCondition_26 g M (G (g + M))

def SubalgebraOpensPreimageCondition (g M C : ℕ) : Prop :=
  ∀ (d : ℕ) (F : subalgebraOpens g), F ∈ submoduleSubalgebraOpens g M d →
    (∀ (Γ : ContDiffOnContDiffOnOpensPermData g M) (G : subalgebraOpens g), G ∈ submoduleSubalgebraOpens g M d → Γ.preimageImpl G = F →
      ∀ m, leRfl_4 m ≤ (C : ℤ) * (d + 1) → toFunCard M d m G = 0) → F = 0

def LevelSlopeCondition (level : ℕ → ℕ) (slope : ℕ → ℕ → ℕ) : Prop :=
  ∀ g, 0 < level g ∧ 4 ∣ level g ∧ ∀ M, 0 < M → level g ∣ M → SubalgebraOpensPreimageCondition g M (slope g M)

abbrev EquivPermCarrier_2 (g M : ℕ) : Type :=
  Equiv.Perm (CharZeroDerivationRankGermData g M) × (CharZeroDerivationRankGermData g M → ZMod (8 * M ^ 2)) × ZMod (8 * M ^ 2) × ZMod (8 * M ^ 2)

def evalSubmoduleSubfield (g : ℕ) : ℕ := g * (g + 1) / 2

def factorialInProof_90 (g M : ℕ) : ℕ := (M ^ (2 * g)).factorial * (8 * M ^ 2) ^ (M ^ (2 * g)) * (8 * M ^ 2) ^ 2

def factorialInProof_80 (g M r k C : ℕ) : ℕ := 2 * factorialInProof_90 g M * (8 * M ^ 2) * (3 * C * k * r) ^ evalSubmoduleSubfield g

def factorialInProof_65 (g M r k C : ℕ) : ℕ := r * k * (factorialInProof_80 g M r k C - 1)

def factorialInProof_89 (g M r k H E C : ℕ) : ℕ :=
  2 ^ (evalSubmoduleSubfield g * r) * (2 ^ evalSubmoduleSubfield g * H) ^ factorialInProof_65 g M r k C *
    (C * (factorialInProof_65 g M r k C + 1) + 1) ^ ((E + evalSubmoduleSubfield g) * factorialInProof_65 g M r k C + evalSubmoduleSubfield g * r)

def ackGt_3 (g M r k H E C : ℕ) : ℕ :=
  factorialInProof_80 g M r k C ^ (r - 1) * factorialInProof_80 g M r k C ^ (r - 1) * (factorialInProof_89 g M r k H E C + 1)

def arithmeticAllDegreesForm_5 (g M k H E C δ : ℕ) : ℕ :=
  factorialInProof_65 g M (evalSubmoduleSubfield g + 2) k C +
    ackGt_3 g M (evalSubmoduleSubfield g + 2) k H E C * δ ^ factorialInProof_65 g M (evalSubmoduleSubfield g + 2) k C

def factorialInProof_69 (g : ℕ) : ℕ := g.factorial * 2 ^ ((evalSubmoduleSubfield g + g + 1) * (2 * g + 4))

def arithmeticAbelianHeights_27 (g : ℕ) : ℕ := (evalSubmoduleSubfield g + 1) * (2 * g + 4)

def arithmeticAbelianHeights_23 (g : ℕ) : ℕ := evalSubmoduleSubfield g + 1 + 2 * (g + 1)

def factorialInProof_67 (g : ℕ) : ℕ := (evalSubmoduleSubfield g + 1).factorial * 2 ^ ((evalSubmoduleSubfield g + g + 1) * (2 * arithmeticAbelianHeights_23 g + 2 * evalSubmoduleSubfield g + 4))

def arithmeticAbelianHeights_25 (g : ℕ) : ℕ := (evalSubmoduleSubfield g + 1) * (2 * arithmeticAbelianHeights_23 g + 2 * evalSubmoduleSubfield g + 4)

def arithmeticExplicitInequalities_2 (slope : ℕ → ℕ → ℕ) (g M : ℕ) : ℕ :=
  arithmeticAllDegreesForm_5 g M 1 (2 ^ g) 0 (max 1 (slope g M)) 1 +
    arithmeticAllDegreesForm_5 g M (arithmeticAbelianHeights_23 g) (factorialInProof_67 g) (arithmeticAbelianHeights_25 g) (max 1 (slope g M)) (M ^ (2 * evalSubmoduleSubfield g)) +
    arithmeticAllDegreesForm_5 g M (g + 2) (factorialInProof_69 g) (arithmeticAbelianHeights_27 g) (max 1 (slope g M)) (M ^ g) +
    arithmeticAllDegreesForm_5 (g + 1) M 1 (2 ^ (g + 1)) 0 (max 1 (slope (g + 1) M)) 1

def levelInProof_12 (level : ℕ → ℕ) (g : ℕ) : ℕ := level g * level (g + 1)

def rangeSlope (slope : ℕ → ℕ → ℕ) (t : ℕ) : ℕ :=
  ∑ g ∈ Finset.range (t + 2), ∑ M ∈ Finset.range (t + 1), arithmeticExplicitInequalities_2 slope g M

end Arithmetic.AbelianHeights.SpecialLinearGroupData
