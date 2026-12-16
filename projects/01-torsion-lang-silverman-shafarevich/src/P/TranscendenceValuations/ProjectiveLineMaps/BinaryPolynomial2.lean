import P.TranscendenceValuations.ProjectiveLineMaps.SetupSplits

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ProjectiveLineDynamics.mvPolynomialInProof_2
open Polynomial NumberField Height Module Finset
open Polynomial.Bivariate (swap)
open scoped Classical

def colIdentityMemValuationSubring : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : FinitePlace L) (p : ℕ), p.Prime → w (p : L) < 1 →
  (∀ n : ℕ, 1 ≤ n → n < p → w (n : L) = 1) ∧
  ∀ (D : ℕ) (u : L), (minpoly ℚ u).natDegree ≤ D → w u < 1 → w u ^ D ≤ w (p : L)

def BinaryPolynomialImpl : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : FinitePlace L) (p : ℕ), p.Prime → w (p : L) < 1 →
  ∀ (ι : Type) [Fintype ι] (a b : ι → L), Fintype.card ι + 1 < p →
    ∃ c : L, ∀ i, w (a i + c * b i) = max (w (a i)) (w (b i))

def subIff : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : FinitePlace L) (a b c : L),
  subMemSubmodule w ![a, 1] ![b, 1] = w (a - b) / (max (w a) 1 * max (w b) 1) ∧ subMemSubmodule w ![a, 1] ![b, 1] ≤ 1 ∧
  subMemSubmodule w ![a, 1] ![b, 1] = subMemSubmodule w ![b, 1] ![a, 1] ∧
  subMemSubmodule w ![a, 1] ![c, 1] ≤ max (subMemSubmodule w ![a, 1] ![b, 1]) (subMemSubmodule w ![b, 1] ![c, 1]) ∧
  (w a ≤ 1 → (subMemSubmodule w ![a, 1] ![b, 1] < 1 ↔ w (a - b) < 1))

def distIdentityEqFilter : Prop := ∀ (K L : Type) [Field K] [Field L] [NumberField L] (s s' : K →+* L) (p₀ D : ℕ) (Λ : SrcSubMembershipConstSrcData s s' p₀)
  (a b c : FinitePlace L → L), (∀ w ∈ Λ.S, 0 < Λ.submatrixIdentity w) ∧ Λ.distIdentity_32 D a b = Λ.distIdentity_32 D b a ∧
    Λ.distIdentity_32 D a c ≤ Λ.distIdentity_32 D a b + Λ.distIdentity_32 D b c ∧ (1 ≤ D → Λ.distIdentity_32 D a a = 0) ∧
    ∑ w ∈ Λ.S.filter (fun w => ¬ subMemSubmodule w ![a w, 1] ![b w, 1] < 1), Λ.submatrixIdentity w ≤ Λ.distIdentity_32 D a b

def NumberFieldCondition_12 : Prop := ∀ (K L : Type) [Field K] [Field L] [NumberField L] (s s' : K →+* L) (p₀ : ℕ) (Λ : SrcSubMembershipConstSrcData s s' p₀),
  ∃ Λ' : SrcSubMembershipConstSrcData s' s p₀, Λ'.wt = Λ.wt

def NumberFieldIndepConditionCondition_2 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : IndepCondition K L) (τ : NumberFieldFinitePlaceSetupData K L)
  (x : K), S.equivPerm_2 τ (S.ringHomEqSupport x) = 0

def ModelSpecCondition_2 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (j : L →+* AlgebraicNumbersImpl),
  (∀ σ : K →+* AlgebraicNumbersImpl, ∃ s : K →+* L, j.comp s = σ) → ∀ (w : FinitePlace L) (p : ℕ), (p : ℤ) ∣ discr K → w (p : L) < 1 →
    ∃ s s' : K →+* L, s ≠ s' ∧ ∀ a : K, w (s a) ≤ 1 → w (s' a - s a) < 1

def logLeFinrank_2 : Prop := ∀ (K : Type) [Field K] [NumberField K],
  Real.log |(discr K : ℝ)| ≤ (finrank ℚ K : ℝ) ^ 2 * ∑ p ∈ (discr K).natAbs.primeFactors, Real.log p

def NumberFieldAlgebraicNumbersCondition_3 : Prop := ∀ (K : Type) [Field K] [NumberField K] (p₀ : ℕ) (θ : ℝ), 0 ≤ θ →
  (∀ σ σ' : K →+* AlgebraicNumbersImpl, σ ≠ σ' → ¬ SecNilIsNilpotentSecData σ σ' p₀ θ) →
    Real.log |(discr K : ℝ)| ≤ (finrank ℚ K : ℝ) ^ 2 * ((finrank ℚ K : ℝ) ^ 2 * θ + 2 * p₀)

def logInProof {L : Type} [Field L] (v : AbsoluteValue L ℝ) (r : ℕ) : ℝ :=
  if IsNonarchimedean v then 0 else 2 * r * Real.log r

def injectiveNeSubmatrix : Prop := ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (r r' : ℕ) (S : Matrix (Fin r) (Fin r') L),
  (∀ c, S.mulVec c = 0 → c = 0) → ∃ g : Fin r' ↪ Fin r, (S.submatrix g id).det ≠ 0 ∧
    ∀ l a, v ((S * (S.submatrix g id)⁻¹) l a) ≤ 1

def logLeSubmodule : Prop := ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (r r' : ℕ) (M M' : Matrix (Fin r) (Fin r) L)
  (S T : Matrix (Fin r) (Fin r') L) (la la' : Fin r → L) (a a' : ℝ), M.det ≠ 0 → M'.det ≠ 0 →
  (∀ c, T.mulVec c = 0 → c = 0) → M * S = Matrix.diagonal la * (M * T) → M' * S = Matrix.diagonal la' * (M' * T) →
  0 < a → (∀ I : Finset (Fin r), I.card = r' → a ≤ ∏ i ∈ I, v (la i)) →
  (∀ I : Finset (Fin r), I.card = r' → ∏ i ∈ I, v (la' i) ≤ a') →
    Real.log a - Real.log a' ≤ polynomialMvPolynomial_2 v M + polynomialMvPolynomial_2 v M' + 2 * logInProof v r

def finitePlaceLeHeight : Prop := ∀ (L : Type) [Field L] [NumberField L] (r : ℕ) (M : Matrix (Fin r) (Fin r) L), M.det ≠ 0 →
  (∀ S : Finset (FinitePlace L), ∑ w ∈ S, polynomialMvPolynomial_2 w.1 M ≤ ∑ i, logHeight (M i) + finrank ℚ L * (r * Real.log r)) ∧
  ∀ v : InfinitePlace L, polynomialMvPolynomial_2 v.1 M ≤ ∑ i, logHeight (M i) + finrank ℚ L * (r * Real.log r)

def aLeCard : Prop := ∀ (L Pt ι : Type) [Field L] [Fintype ι] (V V' : Submodule L (Pt → L)) (g : ι → Pt → L)
  (Z Z' : Finset Pt), V' ≤ V → Submodule.span L (Set.range g) = V →
  (∀ φ ∈ V, (∀ z ∈ Z, φ z = 0) ↔ ∀ z ∈ Z', φ z = 0) →
  ∃ (z z' : Fin (finrankLeMinpoly V Z) ↪ Pt) (c : Fin (finrankLeMinpoly V Z) → ι), (∀ i, z i ∈ Z) ∧ (∀ i, z' i ∈ Z') ∧
    (Matrix.of fun i l => g (c l) (z i)).det ≠ 0 ∧ (Matrix.of fun i l => g (c l) (z' i)).det ≠ 0 ∧
    ∀ (v : AbsoluteValue L ℝ) (s t : Pt → L) (a a' : ℝ), (∀ φ ∈ V', s * φ ∈ V ∧ t * φ ∈ V) →
      (∀ i, t (z i) ≠ 0 ∧ t (z' i) ≠ 0) → 0 < a →
      (∀ I : Finset (Fin (finrankLeMinpoly V Z)), I.card = finrankLeMinpoly V' Z → a ≤ ∏ i ∈ I, v (s (z i) / t (z i))) →
      (∀ I : Finset (Fin (finrankLeMinpoly V Z)), I.card = finrankLeMinpoly V' Z → ∏ i ∈ I, v (s (z' i) / t (z' i)) ≤ a') →
        Real.log a - Real.log a' ≤ polynomialMvPolynomial_2 v (Matrix.of fun i l => g (c l) (z i)) +
          polynomialMvPolynomial_2 v (Matrix.of fun i l => g (c l) (z' i)) + 2 * logInProof v (finrankLeMinpoly V Z)

def NumberFieldValuationCondition_3 : Prop := ∀ (K L : Type) [Field K] [Field L] [NumberField L] (s s' : K →+* L) (p₀ D n k j : ℕ)
  (Λ : SrcSubMembershipConstSrcData s s' p₀) (U : ℝ) (A A' : Set L) (Z Z' : Finset (L × L)) (α β α' β' : FinitePlace L → L),
  (finrank ℚ L : ℝ) ≤ U → TruncCarrier U n A → TruncCarrier U n A' → n ^ 2 = k + 1 → j * D ≤ k →
  (∀ z, z ∈ Z ∨ z ∈ Z' → z.1 ∈ A ∧ z.2 ∈ A') →
  (∀ G ∈ box k k, (∀ z ∈ Z, ev G z = 0) ↔ ∀ z ∈ Z', ev G z = 0) → 2 * finrankLeMinpoly (submoduleInProof_219 L k k) Z + 1 ≤ p₀ →
  ∃ T ⊆ Z, ∃ T' ⊆ Z', T.card = finrankLeMinpoly (submoduleInProof_219 L k k) Z ∧ T'.card = finrankLeMinpoly (submoduleInProof_219 L k k) Z ∧
    j * (∑ z ∈ T, Λ.distIdentity_32 D (fun w => α w * z.1 + β w) (fun w => α' w * z.2 + β' w) -
      ∑ z ∈ T', Λ.distIdentity_32 D (fun w => α w * z.1 + β w) (fun w => α' w * z.2 + β' w) -
      ((finrankLeMinpoly (submoduleInProof_219 L k k) Z : ℝ) - finrankLeMinpoly (submoduleInProof_219 L (k - j * D) (k - j * D)) Z) * Λ.wt) ≤
        16 * finrankLeMinpoly (submoduleInProof_219 L k k) Z * n * U

def BoxSwapCondition : Prop := ∀ (L : Type) [Field L] (p q p' q' : ℕ) (G H : L[X][X]),
  (G ∈ box p q → H ∈ box p' q' → G * H ∈ box (p + p') (q + q')) ∧ (G ∈ box p q → H ∈ box p q → G + H ∈ box p q) ∧
  (∀ c : L, G ∈ box p q → c • G ∈ box p q) ∧ (G ∈ box p q ↔ swap G ∈ box q p) ∧
  (G ≠ 0 → H ≠ 0 → mvPolynomialLeOne (G * H) = mvPolynomialLeOne G + mvPolynomialLeOne H ∧ natDegreeInProof_2 (G * H) = natDegreeInProof_2 G + natDegreeInProof_2 H) ∧
  (G ∈ box p q ↔ G.natDegree ≤ q ∧ ∀ l, (G.coeff l).natDegree ≤ p) ∧
  (∀ z : L × L, ev (swap G) z.swap = ev G z) ∧ mvPolynomialLeOne (swap G) = natDegreeInProof_2 G ∧ natDegreeInProof_2 (swap G) = mvPolynomialLeOne G ∧
  (∀ m, IrreducibleSubmoduleCondition m G → IrreducibleSubmoduleCondition m (swap G)) ∧
  finrank L (Submodule.span L (box p q : Set L[X][X])) = (p + 1) * (q + 1) ∧
  ∀ φ, φ ∈ submoduleInProof_219 L p q ↔ ∃ G ∈ box p q, ev G = φ

def SubmodulePtsCondition : Prop := ∀ (L : Type) [Field L] (m : ℕ) (submoduleInProof : L[X][X]) (x : L), IrreducibleSubmoduleCondition m submoduleInProof →
  ringHomBound submoduleInProof x ≠ 0 ∧ (pts submoduleInProof x).card ≤ natDegreeInProof_2 submoduleInProof ∧ ∀ y, y ∈ pts submoduleInProof x ↔ ev submoduleInProof (x, y) = 0

def CardBoxCondition_2 : Prop := ∀ (L : Type) [Field L] (p q : ℕ) (A B : Finset L), p < A.card →
  (q < B.card → (∀ G ∈ box p q, (∀ z ∈ A ×ˢ B, ev G z = 0) → G = 0) ∧ finrankLeMinpoly (submoduleInProof_219 L p q) (A ×ˢ B) = (p + 1) * (q + 1)) ∧
  ∀ y : L, finrankLeMinpoly (submoduleInProof_219 L p q) (A ×ˢ {y}) = p + 1 ∧ ∀ G ∈ box p q, (∀ x ∈ A, ev G (x, y) = 0) → ∀ x, ev G (x, y) = 0

def SubmoduleSpanCondition_25 : Prop := ∀ (L ι : Type) [Field L] (k : ℕ) (g g' : ι → L[X]), Submodule.span L (Set.range g) = degreeLT L (k + 1) →
  Submodule.span L (Set.range g') = degreeLT L (k + 1) →
    Submodule.span L (Set.range fun (a : ι × ι) (z : L × L) => (g a.1).eval z.1 * (g' a.2).eval z.2) = submoduleInProof_219 L k k

def MvPolynomialAlgebraicNumbers : Prop := ∀ (L W : Type) [Field L] [AddCommGroup W] [Module L W] [FiniteDimensional L W] (submoduleInProof : L[X][X]) (p q : ℕ)
  (ψ : W →ₗ[L] L[X][X]), submoduleInProof ≠ 0 → mvPolynomialLeOne submoduleInProof ≤ p → natDegreeInProof_2 submoduleInProof ≤ q → (∀ c, ψ c ∈ box p q) →
  (p + 1) * (q + 1) < finrank L W + (p + 1 - mvPolynomialLeOne submoduleInProof) * (q + 1 - natDegreeInProof_2 submoduleInProof) → ∃ c, c ≠ 0 ∧ submoduleInProof ∣ ψ c

def C2Impl : Prop := ∀ (L : Type) [Field L] (m p q : ℕ) (submoduleInProof G : L[X][X]) (Z : Finset (L × L)), IrreducibleSubmoduleCondition m submoduleInProof → G ∈ box p q →
  ¬ submoduleInProof ∣ G → (∀ z ∈ Z, ev submoduleInProof z = 0 ∧ ev G z = 0) → Z.card ≤ m ^ 2 * (p + q)

def fEqFinrank : Prop := ∀ (L : Type) [Field L] (m k : ℕ) (submoduleInProof : L[X][X]) (Z : Finset (L × L)), IrreducibleSubmoduleCondition m submoduleInProof → m ≤ k →
  (∀ z ∈ Z, ev submoduleInProof z = 0) → 2 * m ^ 2 * k < Z.card →
    finrankLeMinpoly (submoduleInProof_219 L k k) Z + mvPolynomialLeOne submoduleInProof * natDegreeInProof_2 submoduleInProof = (mvPolynomialLeOne submoduleInProof + natDegreeInProof_2 submoduleInProof) * (k + 1)

def logHeightDistinct : Prop := ∀ (L ι κ : Type) [Field L] [NumberField L] [Fintype κ] (row : ι → κ → L) (J : ℝ) (c : κ → L), 0 ≤ J →
  (∀ i, logHeight (row i) ≤ J) → c ≠ 0 → (∀ i, row i ⬝ᵥ c = 0) → ∃ c' : κ → L, c' ≠ 0 ∧ (∀ i, row i ⬝ᵥ c' = 0) ∧
    logHeight c' ≤ Fintype.card κ * J + finrank ℚ L * (Fintype.card κ : ℝ) ^ 2

def matrixLeSubmodule : Prop := ∀ (L : Type) [Field L] [NumberField L] (m M : ℕ) (U : ℝ) (submoduleInProof : L[X][X]) (Z : Finset (L × L)),
  IrreducibleSubmoduleCondition m submoduleInProof → 2 ≤ M → (finrank ℚ L : ℝ) ≤ U →
  (∀ z ∈ Z, ev submoduleInProof z = 0 ∧ logHeight₁ z.1 ≤ 2 * U ∧ logHeight₁ z.2 ≤ 2 * U) → 3 * m ^ 3 * M < Z.card →
  ∃ matrixInProof_7 : Finset (L × L), matrixInProof_7.card ≤ 3 * m ^ 3 * M ∧ ∀ z, ev submoduleInProof z = 0 → z ∉ matrixInProof_7 →
    natDegreeInProof_2 submoduleInProof * (M - 1 : ℝ) * logHeight₁ z.2 ≤ mvPolynomialLeOne submoduleInProof * M * logHeight₁ z.1 + 44 * m ^ 4 * M ^ 2 * U

def evalNeEvalEval : Prop := ∀ (L : Type) [Field L] (m E : ℕ) (G : L[X][X]) (B₀ B₁ h0H1_2 B₁' : L[X]), G ∈ box m m →
  B₀.natDegree ≤ E → B₁.natDegree ≤ E → h0H1_2.natDegree ≤ E → B₁'.natDegree ≤ E →
  ∃ H ∈ box (m * E) (m * E), ∀ x y : L, B₁.eval x ≠ 0 → B₁'.eval y ≠ 0 →
    (ev H (x, y) = 0 ↔ ev G (B₀.eval x / B₁.eval x, h0H1_2.eval y / B₁'.eval y) = 0)

def xMemCard : Prop := ∀ (L : Type) [Field L] (m : ℕ) (intermediateFieldInProof : L[X][X]), intermediateFieldInProof ≠ 0 → intermediateFieldInProof ∈ box m m →
  (∃ F : Finset L[X][X], F.card ≤ 2 * m ∧ (∀ z, ev intermediateFieldInProof z = 0 → ∃ submoduleInProof ∈ F, ev submoduleInProof z = 0) ∧ ∀ submoduleInProof ∈ F, submoduleInProof ∣ intermediateFieldInProof ∧
    ∀ Z : Finset (L × L), (∀ z ∈ Z, ev submoduleInProof z = 0) → Set.InjOn Prod.fst (Z : Set (L × L)) →
      Set.InjOn Prod.snd (Z : Set (L × L)) → m < Z.card → IrreducibleSubmoduleCondition m submoduleInProof) ∧
  ∃ B : Finset L, B.card ≤ m ∧ ∀ x, x ∉ B → ringHomBound intermediateFieldInProof x ≠ 0

def derivativeEqSubmodule : Prop := ∀ (L : Type) [Field L] [CharZero L] (m : ℕ) (submoduleInProof : L[X][X]), IrreducibleSubmoduleCondition m submoduleInProof →
  ∃ B : Finset L, B.card ≤ 2 * m ^ 3 + m ∧ ∀ x, x ∉ B → (ringHomBound submoduleInProof x).Splits → (pts submoduleInProof x).card = natDegreeInProof_2 submoduleInProof

def evalDistinct_5 : Prop := ∀ (L : Type) [Field L] (m : ℕ) (O₁ O₂ : L[X][X]), IrreducibleSubmoduleCondition m O₁ → IrreducibleSubmoduleCondition m O₂ →
  ∃ P Q : L[X], P.natDegree ≤ 3 * m ^ 2 ∧ Q.natDegree ≤ 3 * m ^ 2 ∧
    ∀ x, FullImpl O₁ O₂ x → Q.eval x ≠ 0 ∧ P.eval x = Q.eval x * primrecGtUnpair_2 O₁ O₂ x

end ProjectiveLineDynamics.mvPolynomialInProof_2
