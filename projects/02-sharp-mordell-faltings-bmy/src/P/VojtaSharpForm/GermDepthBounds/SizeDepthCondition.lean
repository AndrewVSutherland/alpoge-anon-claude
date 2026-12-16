import P.VojtaSharpForm.GermDepthBounds.Depth

noncomputable section
namespace Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
open MvPolynomial NumberField Module Matrix Height Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm Arithmetic.V.SharpForm
open Fintype (card)

def GermCardCondition : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (σ : Type) [Fintype σ] (d a : ℕ)
  (c : σ × Fin d → 𝒢.K), card σ + d ≤ a → (∀ k, 𝒢.T k ∈ Set.range c) → 𝒢.s ≤ a ^ 2 ∧ card σ * d ≤ a ^ 2

def GermInjectiveCondition : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (κ γ : Type) (e : κ → Fin 𝒢.s) (y : γ → 𝒢.K),
  Function.Injective e → (∀ k, 𝒢.T (e k) ∈ Set.range y) → LinearIndependent F (𝒢.mvPolynomialIffEval (𝒢.D ∘ e) y).row

def CharZeroGermCondition_9 : Prop := CharZeroGermCondition → ∀ (F₀ F : Type) [Field F₀] [Field F] [CharZero F] [Algebra F₀ F] (𝒢 : Germ F₀) (𝒢' : Germ F)
  (ε : 𝒢.EtaleCoordinatesCoordConstPrimesData 𝒢') (X L : ℕ), Function.Surjective ε.e → 2 ≤ X →
    𝒢'.AevalIdentityCondition_2 X L (Fin.elim0 : Fin 0 → Derivation ℚ 𝒢'.K 𝒢'.K) (𝒢'.D ∘ ε.e)

def CharZeroGermCondition_8 : Prop := CharZeroGermCondition → ∀ (F₀ F : Type) [Field F₀] [Field F] [CharZero F₀] [Algebra F₀ F]
  (𝒢 : Germ F₀) (𝒢' : Germ F) (ε : 𝒢.EtaleCoordinatesCoordConstPrimesData 𝒢') (a X L : ℕ) (ι : Type) (g : ι → 𝒢.K), 𝒢.IntermediateFieldValMaskMaskData a X L 2 →
  (∀ l, 𝒢.CoeffEvalCondition X L (g l)) → (∀ l, 𝒢'.z.val (ε.j (g l)) = algebraMap F₀ F (𝒢.z.val (g l))) ∧
    𝒢'.mvPolynomialIffEval (𝒢'.D ∘ ε.e) (ε.j ∘ g) = (𝒢.mvPolynomialIffEval 𝒢.D g).map (algebraMap F₀ F)

def GermMvPolynomialCondition_2 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (γ : Type) (c : γ → 𝒢.K) (P : MvPolynomial γ ℤ),
  (∀ k, c k ∈ 𝒢.z.A) → aeval c P ∈ 𝒢.z.A ∧ 𝒢.z.val (aeval c P) = aeval (𝒢.z.val ∘ c) P ∧
    ∀ (K' : Type) [Field K'] (j : 𝒢.K →+* K'), j (aeval c P) = aeval (j ∘ c) P

def MvPolynomialBoundedDegreeCondition_6 : Prop := MvPolynomialBoundedDegreeCondition_11 → ∀ (γ : Type) [Fintype γ] (N g A : ℕ) (τ : Fin N → MvPolynomial γ ℤ)
  (y : γ → ℚ) (J : ℝ), (∀ l, Bounded g (τ l)) → (∀ k, logHeight₁ (y k) ≤ 2 * J) → 1 ≤ J → N ≤ 2 * g →
    2 * g * g * (1 + 2 * card γ) ≤ A → ∑ l, logHeight₁ (aeval y (τ l)) ≤ A * J

def GermDepthCondition_2 : Prop := CharZeroGermCondition → LogFinInfCondition → ∀ (𝒢 : Germ ℚ) (a β X L : ℕ) (J : ℝ), 𝒢.s ≤ a ^ 2 →
  𝒢.DisjointSubgroupEquivCondition (arithmeticExplicitInequalities_2 a β) X L (depth a β * L) J →
    𝒢.IntermediateFieldValMaskMaskData (arithmeticExplicitInequalities_2 a β) X (L + dimInProof (arithmeticExplicitInequalities_2 a β) 1) 6 ∧ 𝒢.IntermediateFieldValMaskMaskData (arithmeticExplicitInequalities_2 a β) X (L + dimInProof (arithmeticExplicitInequalities_2 a β) 1) 2

def NumberFieldGermCondition_8 : Prop := CharZeroGermCondition_3 → CharZeroGermCondition_6 → CharZeroGermCondition → GermSizeCondition → GermInjectiveCondition → CharZeroGermCondition_9 →
  ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] (a β X L r : ℕ) (𝒢 : Germ ℚ) (𝒢' : Germ F)
  (ε : 𝒢.EtaleCoordinatesCoordConstPrimesData 𝒢') (c : σ × Fin (finrank ℚ F) → 𝒢.K) (ξ : σ ⊕ Fin r → 𝒢'.K), 2 ≤ X →
  𝒢.s ≤ a ^ 2 → card σ * finrank ℚ F ≤ a ^ 2 → 𝒢.IntermediateFieldValMaskMaskData (arithmeticExplicitInequalities_2 a β) X (L + dimInProof (arithmeticExplicitInequalities_2 a β) 1) 6 →
  (∀ k, 𝒢.T k ∈ Set.range c) → (∀ k, 𝒢.CoeffEvalCondition X L (c k)) → Function.Surjective ε.e →
  𝒢'.FieldIdentitySubmatrixCondition (arithmeticInProof_35 a β) X (L + dimInProof (arithmeticExplicitInequalities_2 a β) 1) ξ →
  MvPolynomialBoundedDegreeCondition_4 (arithmeticInProof_35 a β) (ε.j ∘ c) (Fin.elim0 : Fin 0 → 𝒢'.K) ξ →
    ∃ (N : ℕ) (τ : Fin N → MvPolynomial (σ × Fin (finrank ℚ F)) ℤ), let f := fun l => aeval (ε.j ∘ c) (τ l)
      (∀ l, Bounded (logInProof_15 0 (arithmeticInProof_35 a β)) (τ l)) ∧
      𝒢'.FieldIdentitySubmatrixCondition (2 * logInProof_15 0 (arithmeticInProof_35 a β)) X (L + dimInProof (arithmeticExplicitInequalities_2 a β) 1 + dimInProof (arithmeticExplicitInequalities_2 a β) 1) f ∧
      LinearIndependent F (𝒢'.mvPolynomialIffEval (𝒢'.D ∘ ε.e) f).row ∧
      𝒢'.AbsoluteValueCastCondition (arithmeticExplicitInequalities_2 a β) (X ^ size (L + dimInProof (arithmeticExplicitInequalities_2 a β) 1 + dimInProof (arithmeticExplicitInequalities_2 a β) 6)) ξ f
        (Fin.elim0 : Fin 0 → Derivation ℚ 𝒢'.K 𝒢'.K) (𝒢'.D ∘ ε.e)

def NumberFieldGermCondition_6 : Prop := CharZeroGermCondition → MvPolynomialBoundedDegreeCondition_6 → CharZeroGermCondition_8 → GermMvPolynomialCondition_2 →
  ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] (a β X L N : ℕ) (J : ℝ) (𝒢 : Germ ℚ) (𝒢' : Germ F)
  (ε : 𝒢.EtaleCoordinatesCoordConstPrimesData 𝒢') (c : σ × Fin (finrank ℚ F) → 𝒢.K) (τ : Fin N → MvPolynomial (σ × Fin (finrank ℚ F)) ℤ),
  MvPolynomialBoundedDegreeCondition_11 → 1 ≤ J → 𝒢.s ≤ a ^ 2 → card σ * finrank ℚ F ≤ a ^ 2 → arithmeticExplicitInequalities_2 a β ≤ L →
  𝒢.IntermediateFieldValMaskMaskData (arithmeticExplicitInequalities_2 a β) X (L + dimInProof (arithmeticExplicitInequalities_2 a β) 1) 2 →
  (∀ k, 𝒢.CoeffEvalCondition X L (c k) ∧ logHeight₁ (𝒢.z.val (c k)) ≤ 2 * J) →
  (∀ l, Bounded (logInProof_15 0 (arithmeticInProof_35 a β)) (τ l)) →
  𝒢'.FieldIdentitySubmatrixCondition (2 * logInProof_15 0 (arithmeticInProof_35 a β)) X (L + dimInProof (arithmeticExplicitInequalities_2 a β) 1 + dimInProof (arithmeticExplicitInequalities_2 a β) 1)
    (fun l => aeval (ε.j ∘ c) (τ l)) →
  LinearIndependent F (𝒢'.mvPolynomialIffEval (𝒢'.D ∘ ε.e) (fun l => aeval (ε.j ∘ c) (τ l))).row →
    let f₀ := fun l => aeval c (τ l)
    𝒢.GenElimCondition (arithmeticExplicitInequalities_2 a β) X (L + dimInProof (arithmeticExplicitInequalities_2 a β) 1 + dimInProof (arithmeticExplicitInequalities_2 a β) 1) J f₀ ∧
    LinearIndependent ℚ (𝒢.mvPolynomialIffEval 𝒢.D f₀).row ∧
    (∀ l, 𝒢'.z.val (aeval (ε.j ∘ c) (τ l)) = ((𝒢.z.val (f₀ l) : ℚ) : F)) ∧
    𝒢'.mvPolynomialIffEval (𝒢'.D ∘ ε.e) (fun l => aeval (ε.j ∘ c) (τ l)) = (𝒢.mvPolynomialIffEval 𝒢.D f₀).map Rat.cast

def GermDepthCondition : Prop := CharZeroGermCondition → GermFinInfCondition → ∀ (𝒢 : Germ ℚ) (a β X L N : ℕ) (J : ℝ)
  (f₀ : Fin N → 𝒢.K), 1 ≤ a → 𝒢.s ≤ a ^ 2 → 𝒢.DisjointSubgroupEquivCondition (arithmeticExplicitInequalities_2 a β) X L (depth a β * L) J →
  𝒢.GenElimCondition (arithmeticExplicitInequalities_2 a β) X (L + dimInProof (arithmeticExplicitInequalities_2 a β) 1 + dimInProof (arithmeticExplicitInequalities_2 a β) 1) J f₀ →
  LinearIndependent ℚ (𝒢.mvPolynomialIffEval 𝒢.D f₀).row →
    MatrixDetCondition_3 (𝒢.z.val ∘ f₀) (𝒢.mvPolynomialIffEval 𝒢.D f₀) (Real.exp (J / (2 ^ (β + 2) * a ^ 2)))

def NumberFieldGermCondition_9 : Prop := NumberFieldGermCondition_10 → ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (ι : Type) (m N n M : ℕ)
  (Λ : ℝ) (ξ : ι → 𝒢.K) (f : Fin N → 𝒢.K) (u : Fin m → Derivation ℚ 𝒢.K 𝒢.K) (y : Fin N → ℚ)
  (U : Matrix (Fin m) (Fin N) ℚ) (e₀ : Matrix (Fin m) (Fin m) ℚ), 2 ≤ M →
  𝒢.AbsoluteValueCastCondition n M ξ f (Fin.elim0 : Fin 0 → Derivation ℚ 𝒢.K 𝒢.K) u → (∀ l, y l ≠ 0 ∧ 𝒢.z.val (f l) = y l) →
  𝒢.mvPolynomialIffEval u f = U.map Rat.cast → (∀ w i, CoeffCondition_6 w (Real.exp Λ) y ((e₀ * U) i)) →
    ∀ (s : ℕ) (I : Fin s → Fin m), ∃ N' : ℕ, 0 < N' ∧ Real.log N' ≤ 4 * n ^ 2 * (finrank ℚ F + 2) * Real.log M ∧
      InfinitePlaceExpCondition N' (Λ + Real.log M + 1) (𝒢.z.val ∘ ξ) ((e₀.submatrix I id).map Rat.cast * 𝒢.mvPolynomialIffEval u ξ)

def CharZeroMatrixCondition_4 : Prop := ∀ (F : Type) [Field F] [CharZero F] (m n : ℕ) (ι : Type) (g : Fin m → Fin n)
  (Z : Matrix (Fin n) ι F) (e₀ : Matrix (Fin m) (Fin m) ℚ), Function.Bijective g → e₀.det ≠ 0 →
    ∃ e : Matrix (Fin n) (Fin n) F, e.det ≠ 0 ∧ ∀ (s : ℕ) (I : Fin s → Fin n), ∃ I₀ : Fin s → Fin m,
      e.submatrix I id * Z = (e₀.submatrix I₀ id).map Rat.cast * Z.submatrix g id

def NumberFieldMatrixCondition_38 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s : ℕ) (ι : Type) (N : ℕ) (Λ Λ' : ℝ) (x : ι → F)
  (Z : Matrix (Fin s) ι F), Λ ≤ Λ' → InfinitePlaceExpCondition N Λ x Z → InfinitePlaceExpCondition N Λ' x Z

def SizeDepthCondition_4 : Prop := LogFinInfCondition → ∀ (a β X L m d : ℕ) (J : ℝ), 1 ≤ a → d ≤ a → 2 ≤ X → arithmeticExplicitInequalities_2 a β ≤ L →
  ((m + 2) ^ size (depth a β * L) : ℕ) * Real.log X ≤ J →
    let M : ℕ := X ^ size (L + dimInProof (arithmeticExplicitInequalities_2 a β) 1 + dimInProof (arithmeticExplicitInequalities_2 a β) 6)
    1 ≤ J ∧ 4 * (arithmeticExplicitInequalities_2 a β : ℝ) ^ 2 * (d + 2) * Real.log M ≤ J / (2 ^ (β + 3) * a ^ 2) ∧
      J / (2 ^ (β + 2) * a ^ 2) + Real.log M + 1 ≤ J / (2 ^ (β + 1) * a ^ 2)

end Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
