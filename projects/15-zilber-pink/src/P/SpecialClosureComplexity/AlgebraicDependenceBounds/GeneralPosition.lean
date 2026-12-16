import P.PureShimuraVarieties.LieLattices.CastEqOn

set_option autoImplicit false
noncomputable section
namespace PureShimura.W
open Matrix Complex MvPolynomial MeasureTheory
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelModularVarieties.F (AlgebraicNumbersImpl)

section
variable {A κ : Type} (X : Set A)
def Int (K : Set ℂ) (k : ℕ) (a : A → ℂ) (b : A → κ → ℂ) : Prop := ∃ P : Polynomial (MvPolynomial κ ℂ), P.Monic ∧
  (∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k) ∧ ∀ μ, (P.coeff m).coeff μ ∈ K) ∧
    ∀ y ∈ X, P.eval₂ (eval (b y)) (a y) = 0
structure subringInProof_5 (wt : κ → ℕ) (z : A → κ → ℂ) (e Δ Q : ℕ) (B : ℝ) : Prop where
  vanishingIdealEqIdeal : ∀ j j' P P', IsWeightedHomogeneous wt P j → IsWeightedHomogeneous wt P' j' → (∀ y ∈ X, eval (z y) (P * P') = 0) →
    (∀ y ∈ X, eval (z y) P = 0) ∨ ∀ y ∈ X, eval (z y) P' = 0
  deg : ∀ j n (P : Fin n → MvPolynomial κ ℂ), (∀ i, IsWeightedHomogeneous wt (P i) j) →
    LinearIndependent ℂ (fun i (y : X) => eval (z y) (P i)) → n ≤ Δ * (j + 1) ^ e
  pts : ∃ S ⊆ X, (∀ y ∈ S, ∃ l : ℂ, l ≠ 0 ∧ ∀ i, PowLePowRightOneLeTwoCondition B (l ^ wt i * z y i)) ∧ ∀ j ≤ Q, ∀ P, IsWeightedHomogeneous wt P j →
    (∀ y ∈ S, eval (z y) P = 0) → ∀ y ∈ X, eval (z y) P = 0
def AlgebraicIndependentIntermediate (b : A → κ → ℂ) : Prop := ∀ j P, IsHomogeneous P j → (∀ y ∈ X, eval (b y) P = 0) → P = 0
end
def RangeFinrankCondition : Prop := ∀ (ι κ : Type) [Fintype κ] (a : ι → κ → ℂ) (B : ℝ) (ρ : ℕ), 0 ≤ B → (∀ i j, PowLePowRightOneLeTwoCondition B (a i j)) →
  (Set.range a).finrank ℂ ≤ ρ → ∀ x : κ → ℂ, (∀ i, a i ⬝ᵥ x = 0) → x ∈ Submodule.span ℂ
    {v | (∀ i, a i ⬝ᵥ v = 0) ∧ ∀ j, PowLePowRightOneLeTwoCondition (ρ * (B + ρ)) (v j)}
def SpanCondition : Prop := ∀ (A κ κ' : Type) [Fintype κ] [Fintype κ'] (X : Set A) (B B' : ℝ) (k k' : ℕ) a (b : A → κ → ℂ)
  (c : A → κ' → ℂ), SubmoduleMvPolynomialCondition X B k a b → ((∀ i, SubmoduleMvPolynomialCondition X B' k' (b · i) c) → SubmoduleMvPolynomialCondition X (B + k * B') (k * k') a c) ∧
    SubmoduleMvPolynomialCondition X (k' * B) k (fun y => a y ^ k') (fun y i => b y i ^ k') ∧ SubmoduleMvPolynomialCondition X (k' * B) (k * k') (fun y => a y ^ k') b ∧
    (∀ d, PowLePowRightOneLeTwoCondition B' d → SubmoduleMvPolynomialCondition X (B + B') k (fun y => d * a y) b) ∧
    ∀ ρ : A → ℂ, SubmoduleMvPolynomialCondition X B k (fun y => ρ y ^ k * a y) fun y => ρ y • b y
def MvPolynomialCardCondition : Prop := ∀ e, ∃ c : ℕ, ∀ (A κ : Type) [Fintype κ] (X : Set A) (a : A → ℂ) (b : A → κ → ℂ) (k Δ : ℕ) (B : ℝ),
  0 ≤ B → subringInProof_5 X (fun o : Option κ => o.elim k fun _ => 1) (fun y o => o.elim (a y) (b y)) e Δ ((Δ + k + 2) ^ c) B →
  (∃ I : Fin (e + 1) → κ, AlgebraicIndependentIntermediate X fun y => b y ∘ I) → Int X Set.univ k a b → ∃ d, d ≠ 0 ∧
    PowLePowRightOneLeTwoCondition ((Δ + k + Fintype.card κ + B + 2) ^ c) d ∧ SubmoduleMvPolynomialCondition X ((Δ + k + Fintype.card κ + B + 2) ^ c) k (fun y => d * a y) b

section
variable {e : ℕ} (t : Fin e → ℂ)
def MvPolynomialAevalCondition_7 (O : ValuationSubring ℂ) : Prop := ∀ p : MvPolynomial (Fin e) ℂ, (∀ μ, p.coeff μ ∈ AlgebraicNumbersImpl) →
  (eval t p ∈ O ↔ ∀ μ, p.coeff μ ∈ O)
def EvalGtNcardCondition (L : ℕ) (C : ℝ) (a : ℂ) : Prop := ∀ σ : ℂ ≃+* ℂ, ∃ S : Set (Fin e → ℂ), L * volume S ≤ 1 ∧
  ∀ φ : ℂ ≃+* ℂ, (∀ x ∈ AlgebraicNumbersImpl, φ x = σ x) → ‖φ ∘ t‖ ≤ 1 → φ ∘ t ∉ S → ‖φ a‖ ≤ C
def Dual (δ : Fin e → Derivation ℚ ℂ ℂ) : Prop := ∀ i j, δ i (t j) = if i = j then 1 else 0
def subfieldInProof_5 : Subfield ℂ := AlgebraicNumbersImpl ⊔ Subfield.closure (Set.range t)
def AlgebraicIndependentUnivCondition_2 (δ : Fin e → Derivation ℚ ℂ ℂ) (ν : ℕ) (E : Subfield ℂ) : Prop :=
  ∀ O, MvPolynomialAevalCondition_7 t O → ∀ f ∈ E, ∀ j, ν * (δ j f / f) ∈ O
end
def SubmoduleMatrixCondition {κ : Type} (Q : ℕ) (x : κ → ℂ) (f : ℂ) : Prop := ∃ R : Polynomial (MvPolynomial κ ℂ), R.map (eval x) ≠ 0 ∧
  R.natDegree ≤ Q ∧ (∀ m, (R.coeff m).totalDegree ≤ Q ∧ ∀ μ, (R.coeff m).coeff μ ∈ AlgebraicNumbersImpl) ∧ R.eval₂ (eval x) f = 0
def Le {κ : Type} [Fintype κ] (B : ℝ) (w : ℕ) (a : ℂ) (b : κ → ℂ) : Prop :=
  (∀ (O : ValuationSubring ℂ) ρ, (∀ i, ρ * b i ∈ O) → ρ ^ w * a ∈ O) ∧ ∀ φ : ℂ ≃+* ℂ, ‖φ a‖ ≤ Real.exp B * ‖φ ∘ b‖ ^ w
def matrixIdentity_10 {e : ℕ} (δ : Fin e → Derivation ℚ ℂ ℂ) (f : Fin e → ℂ) : ℂ := (Matrix.of fun i j => δ i (f j) / f j).det
def MvPolynomialVolumeCondition_2 : Prop := ∀ e, ∃ c : ℝ, ∀ (p : MvPolynomial (Fin e) ℂ) (S : Set (Fin e → ℂ)) (C : ℝ), 2 * volume S ≤ 1 →
  (∀ x, ‖x‖ ≤ 1 → x ∉ S → ‖eval x p‖ ≤ C) → ∀ x, ‖x‖ ≤ 1 → ‖eval x p‖ ≤ Real.exp (c * p.totalDegree) * C
def AlgebraicIndependentUnivCondition : Prop := ∀ e, ∃ c : ℝ, ∀ (t : Fin e → ℂ) (k : ℕ) (B : ℝ) (a : ℂ), AlgebraicIndependent ℚ t →
  Int (Set.univ : Set Unit) AlgebraicNumbersImpl k (fun _ => a) (fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)) → (∀ O, MvPolynomialAevalCondition_7 t O → a ∈ O) →
  EvalGtNcardCondition t 2 (Real.exp B) a → SubmoduleMvPolynomialCondition (Set.univ : Set Unit) (B + c * k) k (fun _ => a) fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)
def MvPolynomialIdealCondition_4 : Prop := ∀ e (t : Fin e → ℂ) δ, Dual t δ → AlgebraicIndependentUnivCondition_2 t δ 1 (subfieldInProof_5 t) ∧ ∀ (E : IntermediateField (subfieldInProof_5 t) ℂ) (ν μ : ℕ)
  (E' : IntermediateField E ℂ), FiniteDimensional (subfieldInProof_5 t) E → FiniteDimensional E E' → AlgebraicIndependentUnivCondition_2 t δ ν E.toSubfield →
    (IsGalois E E' ∧ Module.finrank E E' ∣ μ ∨ (Module.finrank E E').factorial ∣ μ) → AlgebraicIndependentUnivCondition_2 t δ (ν * μ) E'.toSubfield
def DifferentiableOnMetricCondition_2 : Prop := ∃ c : ℝ, ∀ (g : ℂ → ℂ) (r : ℝ) (n : ℕ), 0 < r → DifferentiableOn ℂ g (Metric.ball 0 r) →
  (∀ s ∈ Metric.ball (0 : ℂ) r, g s ≠ 0) → (∀ v, {s ∈ Metric.ball (0 : ℂ) r | g s = v}.encard ≤ n) →
    r * ‖deriv g 0 / g 0‖ ≤ c * n
def MvPolynomialVolumeCondition : Prop := ∀ e (p : MvPolynomial (Fin e) ℂ) (j : Fin e) (η : ℝ), p ≠ 0 → volume {x : Fin e → ℂ | ‖x‖ ≤ 1 ∧
  ∃ s : ℂ, ‖s‖ ≤ η ∧ eval (x + Pi.single j s) p = 0} ≤ ENNReal.ofReal (4 ^ e * p.totalDegree * η ^ 2)
def NumberFieldFinrankCondition_71 : Prop := ∀ e, ∃ c : ℕ, ∀ (t : Fin e → ℂ) δ Q L f j, Dual t δ → SubmoduleMatrixCondition Q t f → EvalGtNcardCondition t L ((Q + L + 2) ^ c) (δ j f / f)
def LamCondition_14 : Prop := ∀ e, ∃ c : ℕ, ∀ (κ : Type) (t : κ → ℂ) (x : Fin e → ℂ) Q f, (∀ i, SubmoduleMatrixCondition Q t (x i)) → SubmoduleMatrixCondition Q x f →
  SubmoduleMatrixCondition ((Q + 2) ^ c) t f

section
variable (D : Dt)
abbrev existsFderivContDiff : ℕ := complexDimension D.L D.y₀
def BsImpl (β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ) : Prop := LinearIndependent ℂ β ∧ ∀ i, D.pm D.y₀ *ᵥ β i = β i
def pderivEqTotalDegree (v : MatrixMvPolynomialCondition D.n ℂ) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) : ℂ :=
  deriv (fun s : ℂ => f (Function.invFunOn (D.co D.y₀) D.X (D.co D.y₀ y + s • v))) 0
def pderivDivisibility (β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ) (s : MatrixMvPolynomialCondition D.n ℝ → Fin (existsFderivContDiff D + 1) → ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) : ℂ :=
  (Matrix.of fun j => (Fin.cons (s y j) fun i => pderivEqTotalDegree D (β i) (s · j) y : Fin (existsFderivContDiff D + 1) → ℂ)).det
variable {r : ℕ} (M w : ℕ) (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ)
structure RankMatrixCondition (Δ : ℕ) : Prop where
  pos : IsStarProjectionCondition D ∧ 0 < M ∧ 3 ∣ M ∧ 0 < w ∧ w + r ≤ Δ
  isHomogeneousIdentity : ∀ i, D.subringInProof_4 M w (z · i)
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, IdealIndRenameBindData (z y) (z y') → ∃ γ ∈ D.subMembership M, y' = arithmeticAction γ y
  imm : ∀ β, BsImpl D β → ∀ y ∈ D.X, ∃ J, pderivDivisibility D β (fun x => z x ∘ J) y ≠ 0
  int : ∀ M' k f, 0 < M' → D.subringInProof_4 M' (w * k) f → Int D.X Set.univ k f z
  dim : ∀ M' k n (f : Fin n → MatrixMvPolynomialCondition D.n ℝ → ℂ), 0 < M' → (∀ i, D.subringInProof_4 M' k (f i)) →
    LinearIndependent ℂ (fun i (y : D.X) => f i y) → n ≤ Δ * M' ^ D.n ^ 2 * (k + 1) ^ existsFderivContDiff D
  mvPolynomialIffAeval : ∀ β J, ∀ ε > 0, BsImpl D β → ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X \ fixedFieldMemIcc (D.subMembership M) K,
    ‖pderivDivisibility D β (fun x => z x ∘ J) y‖ ^ w ≤ ε * ‖z y‖ ^ (w * (existsFderivContDiff D + 1) + 1)
  spanBoundLeK : ∀ y ∈ D.X, ∃ a, a ⬝ᵥ z y ≠ 0 ∧ ∀ ε > 0, ∃ K ⊆ D.X, IsCompact K ∧
    ∀ x ∈ D.X \ fixedFieldMemIcc (D.subMembership M) K, ‖a ⬝ᵥ z x‖ ≤ ε * ‖z x‖
  addBoundCanonicalHeights : ∀ k f g φ, D.subringInProof_4 M k f → D.subringInProof_4 M k g → D.OpensDifferentiableAtToMulData φ → (∀ y ∈ D.X, f y = φ y * g y) → (∀ y ∈ D.X, g y = 0) ∨
    ∀ y ∈ D.X, φ y = φ D.y₀
def SubringLamCondition_2 (Q : ℕ) (S : Set (MatrixMvPolynomialCondition D.n ℝ)) : Prop := S ⊆ D.X ∧ ∀ k ≤ Q, ∀ f, D.subringInProof_4 M k f → (∀ y ∈ S, f y = 0) → ∀ y ∈ D.X, f y = 0
def submoduleRatFunc (β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ) (lam : ℂ) (Q : ℕ) (B : ℝ) : Prop := BsImpl D β ∧ lam ≠ 0 ∧ ∃ S, SubringLamCondition_2 D M Q S ∧ ∀ y ∈ S,
  ∃ l : ℂ, l ≠ 0 ∧ (∀ i, PowLePowRightOneLeTwoCondition B (l * z y i)) ∧ ∀ J, PowLePowRightOneLeTwoCondition B (l ^ (w * (existsFderivContDiff D + 1) + 1) * (lam * pderivDivisibility D β (fun x => z x ∘ J) y ^ w))
def GeneralPositionImpl {κ : Type} (u : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) (β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ) (y : MatrixMvPolynomialCondition D.n ℝ)
    (δ : Fin (existsFderivContDiff D) → Derivation ℚ ℂ ℂ) : Prop := y ∈ D.X ∧ SiegelModularVarieties.F.MvPolynomialIsHomogeneousCondition_9 u AlgebraicNumbersImpl D.X ∧ D.X ⊆ SiegelModularVarieties.F.detLog D.X u AlgebraicNumbersImpl y ∧
  ∀ i j k, u y k ≠ 0 → δ i (u y j / u y k) = pderivEqTotalDegree D (β i) (fun x => u x j / u x k) y
def GeneralPositionLamCondition (β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ) (lam : ℂ) (Δ : ℕ) (B : ℝ) : Prop := ∃ d, d ≠ 0 ∧ PowLePowRightOneLeTwoCondition B d ∧
  ∃ (J : Fin (existsFderivContDiff D) → Fin r) (j₀ : Fin r), ∀ y δ, GeneralPositionImpl D z β y δ → ∃ n ≤ Δ, ∃ f : Fin n → Fin (existsFderivContDiff D) → ℂ,
    (∀ a j, SubmoduleMatrixCondition Δ (fun i => z y (J i) / z y j₀) (f a j)) ∧ ∀ i, Le B w (d * z y i / lam) fun a => matrixIdentity_10 δ (f a)
end
def MvPolynomialSubringCondition_3 (P : ℕ → ∀ (D : Dt) {r : ℕ}, ℕ → ℕ → (MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) → ℕ → Prop) : Prop :=
  ∀ n, ∃ c : ℕ, ∀ (D : Dt) r M w (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) Δ, D.n ≤ n → M ≤ Δ → RankMatrixCondition D M w z Δ → P c D M w z Δ
def ElimIsHomogeneousCondition : Prop := MvPolynomialSubringCondition_3 fun c D _ M _ _ Δ => ∀ (k r' n : ℕ) (u : MatrixMvPolynomialCondition D.n ℝ → Fin r' → ℂ) (h g : MatrixMvPolynomialCondition D.n ℝ → Fin n → ℂ) (k' : ℕ)
  S (B : ℝ), 0 ≤ B → SubringLamCondition_2 D M (k + k') S → (∀ i, D.subringInProof_4 M k (u · i)) → LinearIndependent ℂ (fun i (y : D.X) => u y i) →
  (∀ j, D.subringInProof_4 M k' (g · j) ∧ ∃ a, ∀ y ∈ D.X, h y j = a ⬝ᵥ u y) → (∀ y ∈ D.X, h y ≠ 0 ∧ ∃ s : ℂ, g y = s • h y) →
  (∃ y ∈ D.X, g y ≠ 0) → (∀ y ∈ S, CardCondition B (u y) ∧ (g y ≠ 0 → CardCondition B (g y))) → ∃ (lam : ℂ) (a : Fin n → Fin r' → ℂ), lam ≠ 0 ∧
    (∀ j i, PowLePowRightOneLeTwoCondition ((Δ + k + n + B + 2) ^ c) (a j i)) ∧ ∀ y ∈ D.X, ∀ j, lam * h y j = a j ⬝ᵥ u y
def ProConditionRelativeInequalityAt : Prop := MvPolynomialSubringCondition_3 fun c D _ M w z Δ => ∀ r' (u : MatrixMvPolynomialCondition D.n ℝ → Fin r' → ℂ) β Q S (B : ℝ), 0 ≤ B → BsImpl D β →
  (Δ + 2) ^ c ≤ Q → SubringLamCondition_2 D M Q S → LinearIndependent ℂ (fun i (y : D.X) => u y i) →
  (∀ f, D.subringInProof_4 M (w * (w * (existsFderivContDiff D + 1) + 1)) f ↔ ∃ a, ∀ y ∈ D.X, f y = a ⬝ᵥ u y) → (∀ y ∈ S, CardCondition B (z y) ∧ CardCondition B (u y)) →
    ∃ lam, submoduleRatFunc D M w z β lam Q ((Δ + B + 2) ^ c)
def MatrixUnivCondition_4 : Prop := MvPolynomialSubringCondition_3 fun _ D r M _ z _ => ∀ β, BsImpl D β → ∀ y ∈ D.X, ∃ A : Matrix (Fin (existsFderivContDiff D + 1)) (Fin r) ℂ,
  (∀ i, Int D.X Set.univ 1 (z · i) fun x => A *ᵥ z x) ∧ (∀ x ∈ D.X, IdealIndRenameBindData (A *ᵥ z x) (A *ᵥ z y) →
    pderivDivisibility D β (fun x => A *ᵥ z x) x ≠ 0) ∧ ∃ K ⊆ D.X, IsCompact K ∧ ∀ᶠ p in nhds (A *ᵥ z y), ∀ x ∈ D.X,
      IdealIndRenameBindData (A *ᵥ z x) p → x ∈ fixedFieldMemIcc (D.subMembership M) K
def ValuationSubringOverCondition_4 : Prop := MvPolynomialSubringCondition_3 fun c D _ M w z Δ => ∀ β lam (B : ℝ), 0 ≤ B → submoduleRatFunc D M w z β lam ((Δ + 2) ^ c) B →
  ∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, EtaleCoordinates D z Ξ ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ ∃ d, d ≠ 0 ∧
    PowLePowRightOneLeTwoCondition ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c) d ∧ SubmoduleMvPolynomialCondition D.X ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c)
      (w * (existsFderivContDiff D + 1) + 1) (fun y => d * (lam * pderivDivisibility D β s y ^ w)) s
def FrameCardCondition (existsValuationSubringAlgebraMap : Bool) : Prop := MvPolynomialSubringCondition_3 fun c D _ M w z Δ => (existsValuationSubringAlgebraMap → ∃ K ⊆ D.X, IsCompact K ∧ D.X ⊆ fixedFieldMemIcc (D.subMembership M) K) →
  ∀ β lam (B : ℝ), 0 ≤ B → submoduleRatFunc D M w z β lam ((Δ + 2) ^ c) B → GeneralPositionLamCondition D w z β lam ((Δ + 2) ^ c) ((Δ + B + 2) ^ c)
def TendstoFilterCondition_2 : Prop := ∀ e, ∃ c : ℕ, ∀ (p : MvPolynomial (Fin e) ℂ) (Q : ℕ) (B : ℝ), p ≠ 0 → p.totalDegree ≤ Q → 0 ≤ B →
  (∀ μ, PowLePowRightOneLeTwoCondition B (p.coeff μ)) → ∃ (U : Matrix (Fin e) (Fin e) ℤ) (q : Fin e → MvPolynomial (Fin e) ℂ), U.det = 1 ∧
    (∀ i j, |U i j| ≤ (Q + 2) ^ c) ∧ (∀ j, q j ≠ 0 ∧ (q j).totalDegree ≤ (Q + 2) ^ c ∧ (∀ i, j < i → (q j).degreeOf i = 0) ∧
      ∀ μ, PowLePowRightOneLeTwoCondition ((Q + B + 2) ^ c) ((q j).coeff μ)) ∧ ∀ x, (∀ j, eval x (q j) ≠ 0) → ∃ (ρ : Fin e → ℂ)
      (ψ : (Fin e → ℂ) → Fin e → ℂ), (∀ j, eval (Function.update x j (ρ j)) (q j) = 0) ∧ ψ 0 = x ∧
      DifferentiableOn ℂ ψ (Metric.ball 0 1) ∧ (∀ v ∈ Metric.ball 0 1, eval (U.map (Int.cast : ℤ → ℂ) *ᵥ ψ v) p ≠ 0) ∧
      ∏ j, ‖x j - ρ j‖ ≤ (Q + 2) ^ c * ‖(fderiv ℂ ψ 0).det‖

def finrankIdentity {κ : Type} (x : κ → ℂ) : Subfield ℂ := AlgebraicNumbersImpl ⊔ Subfield.closure (Set.range fun p : κ × κ => x p.1 / x p.2)
def EvalDistinctExpSymCondition {A κ κ' : Type} (X : Set A) (a : A → κ → ℂ) (b : A → κ' → ℂ) (ν : ℕ) : Prop :=
  SiegelModularVarieties.F.MvPolynomialIsHomogeneousCondition_9 (fun y (p : κ × κ') => a y p.1 * b y p.2) AlgebraicNumbersImpl X ∧ ∀ y ∈ X,
    X ⊆ SiegelModularVarieties.F.detLog X (fun y (p : κ × κ') => a y p.1 * b y p.2) AlgebraicNumbersImpl y → ∃ E : IntermediateField (finrankIdentity (b y)) ℂ,
      FiniteDimensional (finrankIdentity (b y)) E ∧ IsGalois (finrankIdentity (b y)) E ∧ Module.finrank (finrankIdentity (b y)) E ∣ ν ∧ finrankIdentity (a y) ≤ E.toSubfield
def MvPolynomialAnalyticOnNhdCondition (S : EvenAevalIdentityValuationData) : Prop := ∀ (D D' : Dt) r r' M M' w w' (z : _ → Fin r → ℂ) (z' : _ → Fin r' → ℂ) Δ (N : ℕ), 0 < N →
  RankMatrixCondition D M w z Δ → RankMatrixCondition D' M' w' z' Δ → ZsImpl D M w ((S.C D).θ M) z → ZsImpl D' M' w' ((S.C D').θ M') z' →
  ∃ ν, 0 < ν ∧ ν ≤ (N ^ 2 * (isKillingDistinct D.L ℤ).det.natAbs * (isKillingDistinct D'.L ℤ).det.natAbs * M * M') ^ D.n ^ 2 ∧ ∀ α, D'.subsemiringDep D α →
    (∀ i k, (α i k).den ∣ N) → EvalDistinctExpSymCondition D'.X (fun y => z (aevalIff_2 α y)) z' ν ∧ EvalDistinctExpSymCondition D'.X z' (fun y => z (aevalIff_2 α y)) ν
def LamDetCondition : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : Dt) (r r' M M' w w' : ℕ) (z : _ → Fin r → ℂ) (z' : _ → Fin r' → ℂ) (Δ : ℕ) β β' lam mvPolynomialInProof_1020
  (B : ℝ) (N ν : ℕ), D.n ≤ n → M ≤ Δ → M' ≤ Δ → |(isKillingDistinct D.L ℤ).det| ≤ Δ → |(isKillingDistinct D'.L ℤ).det| ≤ Δ → 0 ≤ B → 0 < N → 0 < ν →
  RankMatrixCondition D M w z Δ → RankMatrixCondition D' M' w' z' Δ → submoduleRatFunc D M w z β lam ((Δ + 2) ^ c) B → submoduleRatFunc D' M' w' z' β' mvPolynomialInProof_1020 ((Δ + 2) ^ c) B →
  ∃ d, d ≠ 0 ∧ PowLePowRightOneLeTwoCondition ((Δ + B + Real.log (N * ν) + 2) ^ c) d ∧ ∀ α, D'.subsemiringDep D α → (∀ i k, (α i k).den ∣ N) →
    EvalDistinctExpSymCondition D'.X (fun y => z (aevalIff_2 α y)) z' ν → EvalDistinctExpSymCondition D'.X z' (fun y => z (aevalIff_2 α y)) ν →
      ∃ j, D'.OpensDifferentiableAtToMulData j ∧ KeepKeepData D'.X ((Δ + B + Real.log (N * ν) + 2) ^ c) d w' w (fun y => j y • z (aevalIff_2 α y)) z'
def MvPolynomialExpCondition : Prop := MvPolynomialSubringCondition_3 fun c D _ M _ _ Δ => ∀ (k k' n n' r' : ℕ) (a : MatrixMvPolynomialCondition D.n ℝ → Fin n → ℂ) (b : MatrixMvPolynomialCondition D.n ℝ → Fin n' → ℂ)
  (u : MatrixMvPolynomialCondition D.n ℝ → Fin r' → ℂ) S (B : ℝ), 0 ≤ B → 0 < k → 0 < k' → k + k' + n + n' ≤ Δ → SubringLamCondition_2 D M ((Δ + 2) ^ c) S → (∀ i, D.subringInProof_4 M k (a · i)) →
  (∀ i, D.subringInProof_4 M k' (b · i)) → LinearIndependent ℂ (fun i (y : D.X) => u y i) →
  (∀ f, D.subringInProof_4 M (k * k') f ↔ ∃ x, ∀ y ∈ D.X, f y = x ⬝ᵥ u y) → (∀ i, Int D.X Set.univ k' (u · i) a ∧ Int D.X Set.univ k (u · i) b) →
  (∃ I : Fin (existsFderivContDiff D + 1) → _, AlgebraicIndependentIntermediate D.X fun y => b y ∘ I) → (∀ y ∈ D.X, b y ≠ 0) →
  (∀ y ∈ S, CardCondition B (a y) ∧ CardCondition B (b y) ∧ CardCondition B (u y)) → ∃ d ρ : ℂ, d ≠ 0 ∧ PowLePowRightOneLeTwoCondition ((Δ + B + 2) ^ c) d ∧
    KeepKeepData D.X ((Δ + B + 2) ^ c) d k' k (fun y => ρ • a y) b
def ForAllDataIdealCondition : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : Dt) (X : ℕ), D.n ≤ n → IsStarProjectionCondition D → IsStarProjectionCondition D' → |(isKillingDistinct D'.L ℤ).det| ≤ X →
  ∃ (𝓓 : Finset (Σ E : Dt, Matrix (Fin E.n) (Fin D'.n) ℚ)) (q e : ℕ), 𝓓.card ≤ n ∧ 0 < q ∧ q ≤ (X + 2) ^ c ∧ 0 < e ∧ e ≤ n ∧
    (∀ α N, PrimeMatrixCondition D' D α N X → (∀ i k, (α i k).den ∣ N) → ∃ p ∈ 𝓓, ∃ η, p.1.subsemiringDep D η ∧ α = η * p.2 ∧ ∀ i k, (η i k).den ∣ q * N) ∧
    ∀ p ∈ 𝓓, IsStarProjectionCondition p.1 ∧ p.1.n = D.n ∧ PrimeMatrixCondition D' p.1 p.2 1 ((X + 2) ^ c) ∧ (∀ t' t B l' y, matrixInProof_7 p.1 p.2 t' t → KInProof D' B (t' 0) l' →
      aevalIff_2 l' y = y → submoduleAddSubmonoid D' B y → ∃ l, KInProof p.1 ((X + B + 2) ^ c) (t 0) l ∧ aevalIff_2 l (aevalIff_2 p.2 y) = aevalIff_2 p.2 y ∧
        submoduleAddSubmonoid p.1 ((X + B + 2) ^ c) (aevalIff_2 p.2 y)) ∧ ∃ j, D'.OpensDifferentiableAtToMulData j ∧ ∀ M w r (z : _ → Fin r → ℂ) Δ, RankMatrixCondition p.1 M w z Δ →
        (∀ i, D'.subringInProof_4 M (e * w) fun y => j y ^ w * z (aevalIff_2 p.2 y) i) ∧ ∀ M' k f, 0 < M' → D'.subringInProof_4 M' (e * w * k) f →
          Int D'.X Set.univ k f fun y => j y ^ w • z (aevalIff_2 p.2 y)
def IsAlgClosedAlgCondition : Prop := ∀ n w₀, 0 < w₀ → ∃ c : ℕ, ∀ (D : Dt) (X M : ℕ), D.n ≤ n → 2 ≤ existsFderivContDiff D → IsStarProjectionCondition D → |(isKillingDistinct D.L ℤ).det| ≤ X → 0 < M →
  3 ∣ M → M ≤ X → ∃ w, w₀ ∣ w ∧ ∀ r (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ), LinearIndependent ℂ (fun i (y : D.X) => z y i) →
    (∀ f, D.subringInProof_4 M w f ↔ D.OpensDifferentiableAtToMulData f ∧ ∃ a, ∀ y ∈ D.X, f y = a ⬝ᵥ z y) → (∀ i, D.subringInProof_4 M w (z · i)) → RankMatrixCondition D M w z ((X + 2) ^ c)
def SpanConditionCondition (S : EvenAevalIdentityValuationData) : Prop := (∀ D₀, ForAllDataMatrixCondition D₀ → IsStarProjectionCondition D₀ → 2 ≤ existsFderivContDiff D₀) → IsAlgClosedAlgCondition → AddSubgroupLinearIndependent S → MvPolynomialAnalyticOnNhdCondition S → SpanCondition → ProConditionRelativeInequalityAt → ValuationSubringOverCondition_4 → LamDetCondition → MvPolynomialExpCondition →
  ForAllDataIdealCondition → EtaleCoordinatesCondition S

end PureShimura.W
