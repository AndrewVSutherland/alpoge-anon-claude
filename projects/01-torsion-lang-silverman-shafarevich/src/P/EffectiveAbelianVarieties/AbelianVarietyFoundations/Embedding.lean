import P.EffectiveAbelianVarieties.AbelianVarietyFoundations.SmoothModelIsProperCondition
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Module Filter Additive Arithmetic.AbelianHeights Arithmetic.AbelianHeights.Neron
open Arithmetic.AbelianHeights.AbelianVariety (sectionValue)

abbrev Ground := IntermediateField ℚ (AlgebraicClosure ℚ)

variable {K : Ground} {A : AbelianVariety K} {m r : ℕ}

def SubalgebraCondition {R : Type} [CommRing R] {i : K →+* R} (P : A.points i) (U : A.toOver.left.Opens) : Prop := ⊤ ≤ (toMul P).left ⁻¹ᵁ U

structure Embedding (A : AbelianVariety K) (m : ℕ) where
  U : Fin m → A.toOver.left.Opens
  s : ∀ j, Fin m → Γ(A.toOver.left, U j)
  cover : ⨆ j, U j = ⊤
  self : ∀ j, s j j = 1
  inf : ∀ i j, U j ⊓ U i = A.toOver.left.basicOpen (s j i)
  mul : ∀ (R : Type) [Field R] (e : K →+* R) (P : A.points e) i j k, SubalgebraCondition P (U i) → SubalgebraCondition P (U j) →
    sectionValue (toMul P).left _ (s j k) = sectionValue (toMul P).left _ (s j i) * sectionValue (toMul P).left _ (s i k)
  inj : ∀ (R : Type) [Field R] (e : K →+* R) (P Q : A.points e) j, SubalgebraCondition P (U j) → SubalgebraCondition Q (U j) →
    (∀ i, sectionValue (toMul P).left _ (s j i) = sectionValue (toMul Q).left _ (s j i)) → P = Q

abbrev RationalPointInProof (A : AbelianVariety K) : Type := A.points (RingHom.id K)

def module (S : Set (RationalPointInProof A)) : AddSubgroup (RationalPointInProof A) :=
  .closure {Q | ∃ P ∈ S, ∃ f : A.toOver ⟶ A.toOver, IsMonHom f ∧ Q = ofMul (toMul P ≫ f)}

def GeneratesInProof (S : Set (RationalPointInProof A)) : Prop :=
  ∃ n : ℕ, n ≠ 0 ∧ ∀ O : A.toOver.left.Opens, Nonempty O → ∃ Q, n • Q ∈ module S ∧ SubalgebraCondition Q O

variable [NumberField K] (c : Embedding A m)

def Embedding.height (P : RationalPointInProof A) : ℝ :=
  (⨆ j, Height.logHeight fun i => sectionValue (toMul P).left _ (c.s j i)) / finrank ℚ K

def Embedding.canonInProof (P : RationalPointInProof A) : ℝ := limUnder atTop fun n : ℕ => c.height (n • P) / n ^ 2

def Embedding.idealMemAdjoin (P : Fin r → RationalPointInProof A) : ℝ :=
  (Matrix.of fun i j => (c.canonInProof (P i + P j) - c.canonInProof (P i) - c.canonInProof (P j)) / 2).det

def Below (A : AbelianVariety K) (H : ℝ) : Prop := 1 ≤ H ∧
  (∃ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.AlgebraicClosureIsInertiaAtCondition w) ∧
    ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ H) ∧
  ∀ ω : TopFormModel K A.functionField A.dim, ω.Regular →
    (Neron.Eventually K A.functionField fun L' K' _ _ _ _ _ => DegreeBelowInProof ω (smoothMultipliers L' (𝓞 L') (ω.algebraMapCoeff L' K')) H) ∧
    ω.eReal ≤ ((finrank ℚ K * H : ℝ) : EReal) ∧
    ∀ 𝒩 : SmoothModel A (𝓞 K), SmoothPlaces.SurjectiveLocallyQuasiFinite 𝒩 ∨ IsProper 𝒩.hom →
      DegreeBelowInProof ω (𝒩.multipliersInProof (ω.algebraMapCoeff K A.functionField)) H

def ForAllDataInProof (T : ∀ {K : Ground} [NumberField K] {A : AbelianVariety K} {m : ℕ}, Embedding A m → ℕ → Prop) : Prop :=
  ∀ (K : Ground) [NumberField K] (A : AbelianVariety K) (m : ℕ) (c : Embedding A m), T c (ack 32 (A.dim + finrank ℚ K))

def LangSilverman : Prop := ForAllDataInProof fun {_ _ A _} c B => A.dim ≠ 0 → ∀ P, GeneratesInProof {P} → Below A (B * c.canonInProof P)

def ForAllDataDimCondition_2 : Prop := ForAllDataInProof fun {_ _ A _} c B => A.dim ≠ 0 → ∀ t, GeneratesInProof {P | c.canonInProof P ≤ t} → Below A (B * t)

def HeightGap : Prop := ForAllDataInProof fun {_ _ A _} c B => (∀ P, ¬ IsOfFinAddOrder P → 1 ≤ B * c.canonInProof P) ∧
  ∀ (r T : ℕ) (Γ : AddSubgroup (RationalPointInProof A)), Module.rank ℤ Γ ≤ r →
    {P ∈ Γ | c.canonInProof P ≤ T}.encard ≤ (B * ((B * T).sqrt + 1) ^ r : ℕ)

def ForAllDataRationalPointCondition : Prop := ForAllDataInProof fun {_ _ A _} c B => ∀ (r : ℕ) (P : Fin r → RationalPointInProof A), LinearIndependent ℤ P →
  1 ≤ (B * r) ^ r * c.idealMemAdjoin P ∧ (A.dim ≠ 0 → GeneratesInProof (Set.range P) → Below A ((B * r) ^ r * c.idealMemAdjoin P))

def NumberFieldFinrankCondition_21 : Prop := ∀ (K : Ground) [NumberField K] (g : ℕ) (H : ℝ), ∃ l : List (AbelianVariety K),
  ∀ A : AbelianVariety K, A.dim = g → Below A H → ∃ A' ∈ l, ∃ f : A.toOver ≅ A'.toOver, IsMonHom f.hom

def CanonicalHeightLawsAndExistence : Prop := (ForAllDataInProof fun c _ => ∀ P, Tendsto (fun n : ℕ => c.height (n • P) / n ^ 2) atTop (nhds (c.canonInProof P)) ∧
    ∀ Q, c.canonInProof (P + Q) + c.canonInProof (P - Q) = 2 * c.canonInProof P + 2 * c.canonInProof Q) ∧
  ∀ (K : Ground) [NumberField K] (A : AbelianVariety K), (∃ m, Nonempty (Embedding A m)) ∧
    ∃ ω : TopFormModel K A.functionField A.dim, ω.Regular

end CanonicalHeights
