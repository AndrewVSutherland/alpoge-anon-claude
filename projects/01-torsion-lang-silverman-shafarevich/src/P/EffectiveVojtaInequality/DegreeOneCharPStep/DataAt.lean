module
public import P.EffectiveVojtaInequality.DegreeOneTransfer.Specialize

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.DegreeOneTransferLemmas.PrimeCharPCondition_33
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.V.DegreeOneTransfer

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ μ : Type} {d : ℕ}

def evalWittVector_6 (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K))
    (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) :
    Pt p ((β ⊕ Bool ⊕ μ × μ) × Fin d) (MatrixCoeffCarrier K n (ArithmeticCarrier_2 α β μ × Fin d)) := fun q =>
  eval₂ (WittVector.map C) (fun l => aevalIdentity p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => n) K (l, q.2))
    (mvPolynomialInProof_28 (den q.2) (num q.2) e u a E mon q.1)

def surjectiveIffValuation (G : ℕ → ℕ) : ℕ → Unit → MatrixCoeffCarrier K n (ArithmeticCarrier_2 α β μ × Fin d) := fun j _ =>
  (∏ i, grpOver p _ K (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^ (if j = 0 then 1 else G (j - 1))

def dataAt (k' : ℕ) (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K))
    (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) (τ : ArithmeticCarrier_2 α β μ → ℝ) (γ : ℕ → ℝ) (G : ℕ → ℕ) (j : ℕ) :
    Submodule K (MatrixCoeffCarrier K n (ArithmeticCarrier_2 α β μ × Fin d)) :=
  null (ι := ArithmeticCarrier_2 α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d) (φ := Unit) p K n k'
    (evalWittVector_6 p K n den num e u a E mon) (fun q => τ q.1) γ (surjectiveIffValuation p K n G) j

def grpOverInr (j : Fin 4) (i : Fin d) : MatrixCoeffCarrier K n (ArithmeticCarrier_2 α β μ × Fin d) :=
  grpOver p _ K (X ((.inr (.inl j) : ArithmeticCarrier_2 α β μ), i))

def evalWittVector_5 (den : Fin d → MvPolynomial α (WittVector p K)) (i : Fin d) : MatrixCoeffCarrier K n (ArithmeticCarrier_2 α β μ × Fin d) :=
  (eval₂ (WittVector.map C) (fun l => aevalIdentity p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => n) K ((.inl (.inl l) : ArithmeticCarrier_2 α β μ), i))
    (den i)).coeff 0 ^ p ^ (n - 1)

def grpOverRename (e : σ → α) (h : MvPolynomial σ K) (i : Fin d) : MatrixCoeffCarrier K n (ArithmeticCarrier_2 α β μ × Fin d) :=
  grpOver p _ K (rename (fun s => ((.inl (.inl (e s)) : ArithmeticCarrier_2 α β μ), i)) h)

def denInProof_3 (den : Fin d → MvPolynomial α (WittVector p K)) (E : ℕ) : MatrixCoeffCarrier K n (ArithmeticCarrier_2 α β μ × Fin d) :=
  ∏ i, (grpOverInr (β := β) (μ := μ) p K n 1 i * evalWittVector_5 (β := β) (μ := μ) p K n den i) ^ E

def coeffMon [Fintype μ] (mon : μ → σ →₀ ℕ) (h : MvPolynomial σ K) (b : μ) (i : Fin d) :
    MatrixCoeffCarrier K n (ArithmeticCarrier_2 α β μ × Fin d) :=
  ∑ j, h.coeff (mon j) • grpOver p _ K (X ((.inr (.inr (.inr (b, j, true))) : ArithmeticCarrier_2 α β μ), i))

def denCoeffMon [Fintype μ] (den : Fin d → MvPolynomial α (WittVector p K)) (mon : μ → σ →₀ ℕ) (h : Fin d → MvPolynomial σ K)
    (a' E : ℕ) (G : ℕ → ℕ) (b : Fin d → μ) : MatrixCoeffCarrier K n (ArithmeticCarrier_2 α β μ × Fin d) :=
  denInProof_3 (β := β) (μ := μ) p K n den E * ∏ i : Fin d, (coeffMon (β := β) p K n mon (h i) (b i) i ^ (a' + G i) *
    ∏ i' ∈ Finset.univ.erase i, grpOverInr (β := β) (μ := μ) p K n 3 i' ^ G i)
end

def PrimeCharPCondition_180 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n k : ℕ) {ι κ : Type}
  (r : Pt p κ (MatrixCoeffCarrier K n ι)) (q : κ), 0 < n → 1 ≤ k → (r q).coeff 0 ^ p ^ (n - 1) ∈ submoduleInProof_15 p K n k r

def PrimeCharPCondition_131 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
  [Fintype μ] (n d k a E : ℕ) (den : Fin d → MvPolynomial α (WittVector p K))
  (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ), 0 < n → 1 ≤ k →
  ∀ i : Fin d,
    grpOverInr (β := β) (μ := μ) p K n 1 i - grpOverInr (β := β) (μ := μ) p K n 0 i * evalWittVector_5 (β := β) (μ := μ) p K n den i ∈
        submoduleInProof_15 p K n k (evalWittVector_6 p K n den num e u a E mon) ∧
    grpOverInr (β := β) (μ := μ) p K n 2 i -
        grpOver p _ K (X ((.inl (.inl u) : ArithmeticCarrier_2 α β μ), i)) ^ a * grpOverInr (β := β) (μ := μ) p K n 1 i ^ E ∈
        submoduleInProof_15 p K n k (evalWittVector_6 p K n den num e u a E mon) ∧
    (∀ b j, grpOver p _ K (X ((.inr (.inr (.inr (b, j, true))) : ArithmeticCarrier_2 α β μ), i)) -
        (grpOver p _ K (X ((.inr (.inr (.inl b)) : ArithmeticCarrier_2 α β μ), i)) *
            grpOverRename (β := β) (μ := μ) p K n e (monomial (mon j) 1) i +
          grpOverInr (β := β) (μ := μ) p K n 3 i * grpOver p _ K (X ((.inr (.inr (.inr (b, j, false))) : ArithmeticCarrier_2 α β μ), i))) ∈
        submoduleInProof_15 p K n k (evalWittVector_6 p K n den num e u a E mon)) ∧
    ∀ k₀ ≤ k, (submoduleInProof_15 p K n k₀ (rel p K n (den i) (num i))).map
        (pull p K n (fun l : α ⊕ β => ((.inl l : ArithmeticCarrier_2 α β μ), i))).toLinearMap ≤
      submoduleInProof_15 p K n k (evalWittVector_6 p K n den num e u a E mon)

def PrimeCharPCondition_168 : Prop := ∀ (d N n k a a' κ E : ℕ), 0 < n → ∃ c₁ : ℕ, ∀ k' ≥ c₁,
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (mon : μ → σ →₀ ℕ) (τ : ArithmeticCarrier_2 α β μ → ℝ) (γ' t : ℝ) (γ : ℕ → ℝ) (G : ℕ → ℕ),
    (∀ i, (den i).totalDegree ≤ N) → (∀ l, 0 ≤ τ l ∧ τ l ≤ t) →
    (∀ i, SubmoduleDenCondition p K n (den i) (num i) e u (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ γ 0 →
    ∃ h : Fin d → MvPolynomial σ K, (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous κ) ∧
      denInProof_3 (β := β) (μ := μ) p K n den E * ∏ i, grpOverRename (β := β) (μ := μ) p K n e (h i) i ^ a' ∈
        (dataAt p K n k' den num e u a E mon τ γ G 1 ⊔ submoduleInProof_15 p K n k' (evalWittVector_6 p K n den num e u a E mon)) *
          submoduleDep p _ K 1 c₁

def PrimeCharPCondition_167 : Prop := ∀ (d N n a' κ E c₁ : ℕ), 0 < n → ∃ c₀ : ℕ, ∀ G : ℕ → ℕ, ∃ k₀ : ℕ, ∀ k' ≥ k₀,
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (a : ℕ) (mon : μ → σ →₀ ℕ) (h : Fin d → MvPolynomial σ K) (τ : ArithmeticCarrier_2 α β μ → ℝ) (t s : ℝ) (γ : ℕ → ℝ),
    (∀ i, (den i).totalDegree ≤ N) → Function.Injective mon → (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ i, (h i).IsHomogeneous κ) → (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1), ((a' + G i) * s + G i * (d - 1) * τ (.inr (.inl 3))) ≤ γ (j + 1)) →
    denInProof_3 (β := β) (μ := μ) p K n den E * ∏ i, grpOverRename (β := β) (μ := μ) p K n e (h i) i ^ a' ∈
      (dataAt p K n k' den num e u a E mon τ γ G 1 ⊔ submoduleInProof_15 p K n k' (evalWittVector_6 p K n den num e u a E mon)) *
        submoduleDep p _ K 1 c₁ →
    ∀ b : Fin d → μ, denCoeffMon (β := β) p K n den mon h a' E G b ∈ dataAt p K n k' den num e u a E mon τ γ G (d + 1)

def PrimeCharPCondition_184 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype μ]
  [DecidableEq μ] (n d κ a' E : ℕ) (den : Fin d → MvPolynomial α (WittVector p K)) (mon : μ → σ →₀ ℕ)
  (h : Fin d → MvPolynomial σ K) (G : ℕ → ℕ) (x : Pt p (ArithmeticCarrier_2 α β μ × Fin d) K), 0 < n →
  Function.Injective mon → (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous κ) →
  (∀ i, (x (.inr (.inl 1), i) * eval (fun l => x (.inl (.inl l), i)) (den i) * x (.inr (.inl 3), i) *
    (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det).coeff 0 ≠ 0) →
  ∃ b : Fin d → μ, ev K _ x (denCoeffMon (β := β) p K n den mon h a' E G b) ≠ 0

def ArithmeticVariantsCondition_61 : Prop := BallEtaleSizedIteratesData → PrimeCharPCondition_180 → PrimeCharPCondition_131
def ArithmeticVariantsCondition_81 : Prop := BallEtaleSizedIteratesData → PrimeCharPCondition_131 → PrimeCharPCondition_168
def ArithmeticVariantsCondition_70 : Prop := PrimeSubmoduleCondition_4 → PrimeCharPCondition_131 → PrimeCharPCondition_167

theorem descendMax (monInProof_4 : PrimeCharPCondition_180) (grpOverPrimes_2 : ArithmeticVariantsCondition_61) (one : ArithmeticVariantsCondition_81)
    (descend : ArithmeticVariantsCondition_70) (last : PrimeCharPCondition_184) : BirationalDataCondition_2 := by
  intro hGGIndepHspanHsize algebraicIndependentGtIdeal d N n k a a' κ E hn
  have hb := grpOverPrimes_2 hGGIndepHspanHsize monInProof_4
  obtain ⟨c₁, hc₁⟩ := one hGGIndepHspanHsize hb d N n k a a' κ E hn
  obtain ⟨c₀, hc₀⟩ := descend algebraicIndependentGtIdeal hb d N n a' κ E c₁ hn
  refine ⟨c₀, fun G => ?_⟩
  obtain ⟨k₀, hk₀⟩ := hc₀ G
  refine ⟨max k₀ c₁, fun k' hk' p _ K α β σ μ _ _ _ _ _ _ den num e u mon τ γ' t s γ hden hmonImpl hsurj hτ hs hkill hValueNonneg_24
    hγ x hx => ?_⟩
  by_contra hNeInProof
  push Not at hNeInProof
  obtain ⟨h, hh, hstart⟩ :=
    hc₁ k' (le_of_max_le_right hk') p K α β σ μ den num e u mon τ γ' t γ G hden hτ hkill hValueNonneg_24
  obtain ⟨b, hb'⟩ := last p K α β σ μ n d κ a' E den mon h G x hn hmonImpl hsurj hh hNeInProof
  exact hb' (hx _ (hk₀ k' (le_of_max_le_left hk') p K α β σ μ den num e u a mon h τ t s γ hden hmonImpl hsurj
    (fun i => (hh i).2) hτ hs hγ hstart b))

end Arithmetic.Variants.DegreeOneTransferLemmas.PrimeCharPCondition_33
