module
public import P.SmallPlaneModels.BranchClasses.EtaleCoordinates

@[expose] public section

namespace Arithmetic.CurveReduction.RootParFinrankBoundJacData

open Polynomial NumberField

def PrimeDepCondition_15 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (R : Type) [CommRing R] (a b : R),
    (p : R) * depInProof_6 p a b = a ^ p + b ^ p - (a + b) ^ p

def PrimeDepCondition_2 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (R : Type) [CommRing R],
    (∀ (S : Type) [CommRing S] (f : R →+* S) (a b : R), f (depInProof_6 p a b) = depInProof_6 p (f a) (f b)) ∧
    (∀ a b : R, depInProof_6 p a b = depInProof_6 p b a) ∧
    (∀ c a b : R, depInProof_6 p (c * a) (c * b) = c ^ p * depInProof_6 p a b) ∧
    (∀ r b s : R, depInProof_6 p r b + depInProof_6 p s (r + b) = depInProof_6 p s r + depInProof_6 p (s + r) b) ∧
    ∀ b d : R, (depInProof_6 p (X - C b) (C d)).natDegree ≤ p

def ArithmeticCondition_151 : Prop := PrimeDepCondition_15 → PrimeDepCondition_2

def PrimeWittVectorCondition_35 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (x y : WittVector p R),
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + depInProof_6 p (x.coeff 0) (y.coeff 0) ∧
      (x * y).coeff 1 =
        x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 + p * x.coeff 1 * y.coeff 1

def ArithmeticCondition_479 : Prop := PrimeDepCondition_15 → PrimeWittVectorCondition_35

def PrimeWittVectorCondition_37 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (b ρ : WittVector p k), ρ.coeff 0 ≠ 0 →
    coeffDep p (b + ρ) - coeffDep p b = C (ρ.coeff 0 ^ p) *
      (C (powerSeriesCoeff p ρ) + (depInProof_6 p (X - 1 : k[X]) 1).comp (C (ρ.coeff 0)⁻¹ * (X - C (b.coeff 0))))

def ArithmeticCondition_344 : Prop := PrimeDepCondition_2 → PrimeWittVectorCondition_35 → PrimeWittVectorCondition_37

def PrimeCharPCondition_140 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (u y y' ρ : WittVector p k)
    (m n : ℕ), u.coeff 0 ≠ 0 → ρ * u ^ m = u ^ n * y → y * y' = u →
      u.coeff 0 ^ p * powerSeriesCoeff p ρ = ((n : k) - m) * u.coeff 1 + y'.coeff 0 ^ p * y.coeff 1

def ArithmeticCondition_478 : Prop := PrimeWittVectorCondition_35 → PrimeCharPCondition_140

def LevelCondition_2 : Prop :=
  ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : LevelSubmoduleMonoLevelData k A),
    (∀ (n : ℕ) (z : ℤ), (z : A) ∈ F.level n) ∧
    (∀ (m j : ℕ) (a : A), a ∈ F.level m → a ^ j ∈ F.level (j * m)) ∧
    ∀ (α : Type) (s : Finset α) (f : α → A) (e : α → ℕ), (∀ i ∈ s, f i ∈ F.level (e i)) →
      ∏ i ∈ s, f i ∈ F.level (∑ i ∈ s, e i)

def MonotoneCondition_4 : Prop :=
  ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : LevelSubmoduleMonoLevelData k A),
    Monotone (submoduleInProof_121 F) ∧ (1 : A[X]) ∈ submoduleInProof_121 F 0 ∧
      ∀ (m n : ℕ) (G H : A[X]), G ∈ submoduleInProof_121 F m → H ∈ submoduleInProof_121 F n →
        G * H ∈ submoduleInProof_121 F (m + n)

def LevelNatDegreeCondition : Prop :=
  ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : LevelSubmoduleMonoLevelData k A),
    (X : A[X]) ∈ submoduleInProof_121 F 1 ∧
    (∀ (n : ℕ) (a : A), a ∈ F.level n → C a ∈ submoduleInProof_121 F n) ∧
    (∀ (n : ℕ) (G : ℤ[X]), G.natDegree ≤ n → G.map (Int.castRingHom A) ∈ submoduleInProof_121 F n) ∧
    (∀ (n : ℕ) (b : A) (G : A[X]), b ∈ F.level 1 → G ∈ submoduleInProof_121 F n → G.eval b ∈ F.level n) ∧
    ∀ (n : ℕ) (b : A) (G : A[X]), b ∈ F.level 1 → G ∈ submoduleInProof_121 F n →
      G /ₘ (X - C b) ∈ submoduleInProof_121 F n

def LevelConditionCondition_2 : Prop := LevelCondition_2 → LevelNatDegreeCondition

def CardLevelCondition : Prop :=
  ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : LevelSubmoduleMonoLevelData k A) (α : Type)
    (s : Finset α) (b ν : α → A) (Q : A[X]) (r e e' : ℕ), s.card ≤ r → Q ∈ submoduleInProof_121 F e →
    (∀ i ∈ s, ν i ∈ F.level e') → (∀ i ∈ s, ν i * Q.eval (b i) = 1) →
      ∃ V ∈ submoduleInProof_121 F (r * (e + e')), (∏ i ∈ s, (X - C (b i))) ∣ 1 - V * Q

def MonotoneConditionCondition_13 : Prop := MonotoneCondition_4 → LevelNatDegreeCondition → CardLevelCondition

def PrimeCharPCondition_159 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k A : Type) [Field k] [CharP k p] [CommRing A] [Algebra k A]
    (F : LevelSubmoduleMonoLevelData k A) (P Q V : A[X]) (c e : ℕ), V ∈ submoduleInProof_121 F c →
    Q ∈ submoduleInProof_121 F e → P ∣ 1 - V * Q →
      ∃ V' ∈ submoduleInProof_121 F (4 * p * (c + e)), P ^ (p + 1) ∣ 1 - V' * Q ^ (p + 1)

def LevelConditionMonotoneCondition_2 : Prop := LevelCondition_2 → MonotoneCondition_4 → LevelNatDegreeCondition → PrimeCharPCondition_159

def LevelSingleCondition : Prop :=
  ∀ (k B : Type) [CommRing k] [CommRing B] [Algebra k B] (G : LevelSubmoduleMonoLevelData k B) (σ : Type)
    [Fintype σ] [DecidableEq σ] (n : σ → ℕ) (χ : σ → ℕ → B) (τ : (σ → ℕ) → B) (c₀ c₁ : ℕ),
    (∀ c i, i < n c → χ c i ∈ G.level c₀) →
    (∀ (β : σ → ℕ) (c : σ), τ (β + Pi.single c (n c)) =
      -∑ i ∈ Finset.range (n c), χ c i * τ (β + Pi.single c i)) →
    (∀ β : σ → ℕ, (∀ c, β c < n c) → τ β ∈ G.level c₁) →
      ∀ β : σ → ℕ, τ β ∈ G.level (c₁ + c₀ * ∑ c, β c)

def LevelCondition_3 : Prop :=
  (∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : LevelSubmoduleMonoLevelData k A) (L : List A)
    (G : A[X]) (n : ℕ), (∀ b ∈ L, b ∈ F.level 1) → G ∈ submoduleInProof_121 F n →
      evalInProof_5 L G ∈ F.level n) ∧
  ∀ (A A' : Type) [CommRing A] [CommRing A'] (f : A →+* A') (L : List A) (G : A[X]),
    f (evalInProof_5 L G) = evalInProof_5 (L.map f) (G.map f)

def LevelConditionCondition : Prop := LevelNatDegreeCondition → LevelCondition_3

def AlgebraMapProdCondition : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (R : K →ₗ[k] k) (x : K) (B : Set k),
    TranscendentalTranscendentalRegData k R x B → ∀ L : List k, L ≠ [] → (∀ b ∈ L, b ∈ B) →
      R (L.map fun b => x - algebraMap k K b).prod⁻¹ = if L.length = 1 then 1 else 0

def AevalCondition_14 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (R : K →ₗ[k] k) (x : K) (B : Set k),
    TranscendentalTranscendentalRegData k R x B → ∀ (L : List k) (G : k[X]), (∀ b ∈ L, b ∈ B) →
      R (aeval x G / aeval x (prodInProof_2 L)) = evalInProof_5 L G

def AevalConditionCondition_7 : Prop := AlgebraMapProdCondition → AevalCondition_14

def EvalAevalCondition : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (R : K →ₗ[k] k) (x : K) (B : Set k),
    TranscendentalTranscendentalRegData k R x B → ∀ (L : List k) (G V Q : k[X]), (∀ b ∈ L, b ∈ B) →
      (∀ b ∈ B, Q.eval b ≠ 0) → prodInProof_2 L ∣ 1 - V * Q →
        R (aeval x G / (aeval x (prodInProof_2 L) * aeval x Q)) = evalInProof_5 L (G * V)

def AevalConditionCondition_3 : Prop := AevalCondition_14 → EvalAevalCondition

def ResInjOnCondition : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (ι : Type) (res : k → K →ₗ[k] k) (t : K),
    (∀ c, TranscendentalTranscendentalRegData k (res c) t {c}) → ∀ (a : ι → k) (s : Finset ι) (b ρ : k),
      Set.InjOn a s → ρ ≠ 0 →
        TranscendentalTranscendentalRegData k (ρ⁻¹ • ∑ i ∈ s, res (a i)) ((t - algebraMap k K b) / algebraMap k K ρ)
          ((fun i => (a i - b) / ρ) '' s)

def AbsoluteValueInjectiveCondition : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Type) [Field L] (v : AbsoluteValue L ℝ)
    (a : ι → L), Function.Injective a →
      CardCondition_35 v a (Fintype.card ι) ∧ (IsNonarchimedean v → CardCondition_35 v a 1)

def AbsoluteValueInfinitePlaceCondition : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Type) [Field L] (v : AbsoluteValue L ℝ)
    (a : ι → L) (infinitePlaceInProof κ : ℝ), Function.Injective a → infinitePlaceInProof ≤ κ → CardCondition_35 v a infinitePlaceInProof →
    (∀ x y : L, v y ≤ infinitePlaceInProof * v x → v (x + y) ≤ κ * v x) →
      ∀ i, lamInProof (arithmeticInProof_121 v a κ) Finset.univ i

def AbsoluteValueInjectiveCondition_3 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Type) [Field L] (v : AbsoluteValue L ℝ)
    (a : ι → L), Function.Injective a → IsNonarchimedean v →
      ∀ i, lamInProof (arithmeticInProof_121 v a 1) Finset.univ i

def AbsoluteValueInjectiveCondition_2 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Type) [Field L] (v : AbsoluteValue L ℝ)
    (a : ι → L), Function.Injective a →
      ∀ i, lamInProof (arithmeticInProof_121 v a (Fintype.card ι + 1)) Finset.univ i

def InjectiveCondition_5 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
    (∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (r : ι × ι × ι × ι → R)
      (T : Finset ι) (i j l : ι), (arithmeticInProof_53 r T i j l).map f = arithmeticInProof_53 (f ∘ r) T i j l) ∧
    (∀ (k : Type) [Field k] (a : ι → k) (T : Finset ι) (i j l l' : ι), Function.Injective a →
      i ≠ j → i ∈ T → l ≠ l' →
        (arithmeticInProof_53 (arithmeticInProof_24 a) T i j l').eval (arithmeticInProof_24 a (l, i, j, i)) *
          (if l' ∈ T then arithmeticInProof_24 a (j, i, l, l') else arithmeticInProof_24 a (l', i, l', l)) = 1) ∧
    (∀ (k K : Type) [Field k] [Field K] [Algebra k K] (a : ι → k) (T : Finset ι) (i j l : ι)
      (t : K), Function.Injective a → i ≠ j → i ∈ T →
        aeval ((t - algebraMap k K (a i)) / algebraMap k K (a j - a i))
            (arithmeticInProof_53 (arithmeticInProof_24 a) T i j l) =
          if l ∈ T then (t - algebraMap k K (a l)) / algebraMap k K (a j - a i)
          else (algebraMap k K (a l) - t) / algebraMap k K (a l - a i)) ∧
    ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : LevelSubmoduleMonoLevelData k A)
      (r : ι × ι × ι × ι → A) (T : Finset ι) (i j l : ι),
      (l ∈ T → r (l, i, j, i) ∈ F.level 1) → (l ∉ T → r (j, i, l, i) ∈ F.level 1) →
        arithmeticInProof_53 r T i j l ∈ submoduleInProof_121 F 2

def PrimeCharPCondition_143 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (ι : Type) [Fintype ι]
    [DecidableEq ι] (Ω : Type) (F : LevelSubmoduleMonoLevelData k (Ω → k)) (a : ι → Ω → WittVector p k)
    (K : Ω → Type) [∀ ω, Field (K ω)] [∀ ω, Algebra k (K ω)] (t H : ∀ ω, K ω)
    (res : ∀ ω, k → K ω →ₗ[k] k) (ub : Ω → k) (Q : Set (ι × ι × ι × ι)) (n : ℕ),
    (∀ ω, Function.Injective fun l => (a l ω).coeff 0) →
    (∀ ω c, TranscendentalTranscendentalRegData k (res ω c) (t ω) {c}) →
    (∀ q ∈ Q, (fun ω => arithmeticInProof_24 (fun l => (a l ω).coeff 0) q) ∈ F.level 1) →
    ub ∈ F.level p →
    (∀ i j, i ≠ j → (fun ω => ub ω * powerSeriesCoeff p (a j ω - a i ω)) ∈ F.level (2 * p)) →
    (∀ T i j, EtaleCoordinates Q T i j → ∃ G ∈ submoduleInProof_121 F n, ∀ ω,
      H ω * algebraMap k (K ω) ((a j ω).coeff 0 - (a i ω).coeff 0) ^ (p + 1) *
          aeval ((t ω - algebraMap k (K ω) ((a i ω).coeff 0)) /
              algebraMap k (K ω) ((a j ω).coeff 0 - (a i ω).coeff 0))
            (mvPolynomialWittVector_6 (arithmeticInProof_24 fun l => (a l ω).coeff 0) T i j) ^ (p + 1) =
        aeval ((t ω - algebraMap k (K ω) ((a i ω).coeff 0)) /
            algebraMap k (K ω) ((a j ω).coeff 0 - (a i ω).coeff 0))
          (G.map (Pi.evalRingHom (fun _ => k) ω))) →
    ∀ T i, lamInProof Q T i →
      (fun ω => ub ω * ∑ l ∈ T, res ω ((a l ω).coeff 0)
          (H ω * aeval (t ω) (coeffDep p (a l ω) - coeffDep p (a i ω)))) ∈
        F.level (n + (20 * Fintype.card ι ^ 2 + 3) * p)

def LevelConditionMonotoneCondition : Prop :=
  PrimeDepCondition_2 → PrimeWittVectorCondition_35 → PrimeWittVectorCondition_37 → LevelCondition_2 → MonotoneCondition_4 →
    LevelNatDegreeCondition → CardLevelCondition → PrimeCharPCondition_159 → LevelCondition_3 → EvalAevalCondition →
      ResInjOnCondition → InjectiveCondition_5 → PrimeCharPCondition_143

def NumberFieldInfinitePlaceCondition_28 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (U q : ℕ), 0 < U → 0 < q →
    -(∑ v : InfinitePlace F, v.mult * Real.log (v ((U : F) / q)) +
        ∑ᶠ w : FinitePlace F, Real.log (w (1 / (U : F)))) =
      Module.finrank ℚ F * (Real.log q - 2 * Real.log U)

def LogCondition_14 : Prop :=
  ∀ (s x : ℝ) (R : ℕ), 0 < s → s < 1 → 0 < x → |Real.log x| ≤ R * |Real.log s| →
    ∃ e : ℤ, |e| ≤ R ∧ s ≤ x * s ^ (-e) ∧ x * s ^ (-e) ≤ 1

def NumberFieldFinitePlaceCondition_27 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (μ : Type) [Fintype μ] (x : μ → F)
    (S : Finset (FinitePlace F)) (C₁ J : ℝ) (R n : ℕ), 0 < R → 0 < n → (∀ m, x m ≠ 0) →
    (∀ m, Height.logHeight₁ (x m) ≤ C₁ * J) →
    ∃ U : ℕ, 0 < U ∧ n ∣ U ∧
      (∀ w ∈ S, w (U : F) < 1 ∧ ∀ m, |Real.log (w (x m))| ≤ R * |Real.log (w (U : F))|) ∧
      (∀ v : InfinitePlace F, 1 < v (U : F) ∧
        ∀ m, |Real.log (v (x m))| ≤ R * Real.log (v (U : F))) ∧
      Real.log U ≤ 2 * Fintype.card μ * C₁ * J / R +
        ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) + Real.log n + Real.log 3

def LamExpCondition_2 : Prop :=
  ∀ (k : ℕ) (lam δ J : ℝ), 0 < k → 0 < δ → 0 ≤ J → Real.exp (δ * J) ≤ lam →
    ∃ q : ℕ, 1 ≤ q ∧ lam ≤ (q : ℝ) ^ (2 * k) ∧ (q : ℝ) ^ (2 * k) ≤ 4 ^ k * lam ∧
      δ * J / (2 * k) ≤ Real.log q ∧
      ∀ C₀ : ℝ, 0 ≤ C₀ → Real.exp (C₀ * J) ≤ (q : ℝ) ^ ⌈2 * k * C₀ / δ⌉₊

def LogExpCondition : Prop :=
  ∀ (k : ℕ) (δ J : ℝ), 0 < k → 4 * k * Real.log 2 ≤ δ * J →
    ∃ q : ℕ, 2 ≤ q ∧ Real.exp (δ * J / (4 * k)) ≤ q ∧ (q : ℝ) ^ (2 * k) ≤ Real.exp (δ * J) ∧
      Real.exp (δ * J) ≤ (q : ℝ) ^ (4 * k)

def ArithmeticCondition_155 : Prop := LamExpCondition_2 ∧ LogExpCondition

end Arithmetic.CurveReduction.RootParFinrankBoundJacData
