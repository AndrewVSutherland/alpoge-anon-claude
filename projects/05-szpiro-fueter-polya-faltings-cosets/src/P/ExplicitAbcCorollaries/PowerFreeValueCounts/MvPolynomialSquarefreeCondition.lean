module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.CastRingHomSeparableCondition

@[expose] public section

noncomputable section

open scoped Classical

namespace Corollaries.AlgebraMapCondition_6

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement Filter Topology

def PrimeCondition_39 (k : ℕ) (v : ℤ) : Prop := ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ k ∣ v)

def rangeFilter_26 (f : ℤ[X]) (q : ℕ) : ℕ :=
  ((Finset.range q).filter fun m : ℕ => (q : ℤ) ∣ f.eval (m : ℤ)).card

def rangeFilter_18 (f : ℤ[X]) (k p : ℕ) : ℝ :=
  1 - (rangeFilter_26 f (p ^ k) : ℝ) / ((p : ℝ) ^ k)

def rangeFilter_32 (f : ℤ[X]) (k z : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (z + 1)).filter Nat.Prime, rangeFilter_18 f k p

def rangeFilter_22 (f : ℤ[X]) (k : ℕ) : ℝ := ⨅ z : ℕ, rangeFilter_32 f k z

def iocFilter_2 (f : ℤ[X]) (k : ℕ) (X h : ℝ) : ℕ :=
  ((Finset.Ioc ⌊X⌋ ⌊X + h⌋).filter fun m : ℤ => PrimeCondition_39 k (f.eval m)).card

def piFinsetIco {n : ℕ} (a b : Fin n → ℤ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun i => Finset.Icc (a i) (b i)

def CorollariesCondition_13 {n : ℕ} (X η : ℝ) (a b : Fin n → ℤ) : Prop :=
  ∀ i, -X ≤ (a i : ℝ) ∧ (b i : ℝ) ≤ X ∧ X ^ η ≤ ((b i - a i + 1 : ℤ) : ℝ)

def piFinsetIco_3 (n q : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) q

def corollariesInProof_5 {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (q : ℕ) : ℕ :=
  ((piFinsetIco_3 n q).filter fun x => (q : ℤ) ∣ MvPolynomial.eval x F).card

def towerConstantsMax {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (k p : ℕ) : ℝ :=
  1 - (corollariesInProof_5 F (p ^ k) : ℝ) / ((p : ℝ) ^ k) ^ n

def rangeFilter_44 {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (z + 1)).filter Nat.Prime, towerConstantsMax F k p

def rangeFilter_37 {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (k : ℕ) : ℝ := ⨅ z : ℕ, rangeFilter_44 F k z

def filterPrimeCondition {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (k : ℕ) (a b : Fin n → ℤ) : ℕ :=
  ((piFinsetIco a b).filter fun x => PrimeCondition_39 k (MvPolynomial.eval x F)).card

def CastRingHomSeparableCondition_73 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k → ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ),
    ∃ X₀ : ℝ, ∀ X h : ℝ, X₀ ≤ X → X ^ η ≤ h → h ≤ X →
      |(iocFilter_2 f k X h : ℝ) - rangeFilter_22 f k * h| ≤ δ * h

def CorollariesCondition_593 : Prop := CastRingHomSeparableCondition_2 → CastRingHomSeparableCondition_73

def CastRingHomSeparableCondition_74 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    (0 < rangeFilter_22 f k ↔ ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ ((p : ℤ) ^ k ∣ f.eval m))

def CastRingHomSeparableCondition_69 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ ((p : ℤ) ^ k ∣ f.eval m)) → {m : ℤ | PrimeCondition_39 k (f.eval m)}.Infinite

def CorollariesCondition_662 : Prop := CastRingHomSeparableCondition_2 → CastRingHomSeparableCondition_69

def IocFilterCondition : Prop :=
  ∀ η > (0 : ℝ), η ≤ 1 → ∀ δ > (0 : ℝ), ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    |(((Finset.Ioc ⌊X⌋ ⌊X + X ^ η⌋).filter fun m : ℤ => Squarefree m).card : ℝ) - 6 / π ^ 2 * X ^ η|
      ≤ δ * X ^ η

def CorollariesCondition_86 : Prop := CastRingHomSeparableCondition_2 → IocFilterCondition

def SquarefreeCondition_4 : Prop :=
  ∀ η > (0 : ℝ), ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∃ m : ℤ, X < m ∧ (m : ℝ) ≤ X + X ^ η ∧ Squarefree m

def SquarefreeConditionCondition_7 : Prop := CastRingHomSeparableCondition_2 → SquarefreeCondition_4

def MvPolynomialSquarefreeCondition_15 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ), Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∀ k : ℕ, 2 ≤ k → ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ a b : Fin n → ℤ,
      CorollariesCondition_13 X η a b →
        |(filterPrimeCondition F k a b : ℝ) - rangeFilter_37 F k * (piFinsetIco a b).card| ≤ δ * (piFinsetIco a b).card

def SeparableConditionCondition_17 : Prop := SeparableCondition → MvPolynomialSquarefreeCondition_15

def FilterPrimeCondition {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (η : ℝ) : Prop :=
  ∀ δ > (0 : ℝ), ∃ z : ℕ, ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ a b : Fin n → ℤ, CorollariesCondition_13 X η a b →
    (((piFinsetIco a b).filter fun x =>
        ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ MvPolynomial.eval x F).card : ℝ)
      ≤ δ * (piFinsetIco a b).card

def IocFilterCondition_2 (f : ℤ[X]) (η : ℝ) : Prop :=
  ∀ δ > (0 : ℝ), ∃ z : ℕ, ∃ X₀ : ℝ, ∀ X h : ℝ, X₀ ≤ X → X ^ η ≤ h → h ≤ X →
    (((Finset.Ioc ⌊X⌋ ⌊X + h⌋).filter fun m : ℤ =>
        ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m).card : ℝ) ≤ δ * h

def rangeFilter_29 (k z : ℕ) : ℕ := ∏ p ∈ (Finset.range (z + 1)).filter Nat.Prime, p ^ k

def FilterCardCondition : Prop :=
  ∀ (n Q : ℕ), 0 < Q → ∀ P : (Fin n → ℤ) → Prop,
    (∀ x y : Fin n → ℤ, (∀ i, (Q : ℤ) ∣ x i - y i) → (P x ↔ P y)) →
      ∀ δ > (0 : ℝ), ∃ L : ℤ, ∀ a b : Fin n → ℤ, (∀ i, L ≤ b i - a i + 1) →
        |(((piFinsetIco a b).filter P).card : ℝ)
            - (((piFinsetIco_3 n Q).filter P).card : ℝ) / (Q : ℝ) ^ n * (piFinsetIco a b).card|
          ≤ δ * (piFinsetIco a b).card

def MvPolynomialRangeFilterCondition : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k z : ℕ),
    (((piFinsetIco_3 n (rangeFilter_29 k z)).filter fun x =>
        ∀ p : ℕ, p.Prime → p ≤ z → ¬ ((p : ℤ) ^ k ∣ MvPolynomial.eval x F)).card : ℝ)
      / (rangeFilter_29 k z : ℝ) ^ n = rangeFilter_44 F k z

def MvPolynomialTendstoCondition_2 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k : ℕ),
    Tendsto (fun z => rangeFilter_44 F k z) atTop (𝓝 (rangeFilter_37 F k))

def TendstoRangeFilterCondition : Prop :=
  ∀ (f : ℤ[X]) (k : ℕ), Tendsto (fun z => rangeFilter_32 f k z) atTop (𝓝 (rangeFilter_22 f k))

def MvPolynomialRangeFilterCondition_2 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k : ℕ), 2 ≤ k → ∀ η > (0 : ℝ), FilterPrimeCondition F η →
    ∀ δ > (0 : ℝ), ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ a b : Fin n → ℤ, CorollariesCondition_13 X η a b →
      |(filterPrimeCondition F k a b : ℝ) - rangeFilter_37 F k * (piFinsetIco a b).card| ≤ δ * (piFinsetIco a b).card

def CorollariesCondition_594 : Prop :=
  FilterCardCondition → MvPolynomialRangeFilterCondition → MvPolynomialTendstoCondition_2 → MvPolynomialRangeFilterCondition_2

def IocFilterRangeFilterCondition : Prop :=
  ∀ (f : ℤ[X]) (k : ℕ), 2 ≤ k → ∀ η > (0 : ℝ), IocFilterCondition_2 f η →
    ∀ δ > (0 : ℝ), ∃ X₀ : ℝ, ∀ X h : ℝ, X₀ ≤ X → X ^ η ≤ h → h ≤ X →
      |(iocFilter_2 f k X h : ℝ) - rangeFilter_22 f k * h| ≤ δ * h

def CorollariesCondition_581 : Prop :=
  FilterCardCondition → MvPolynomialRangeFilterCondition → TendstoRangeFilterCondition → IocFilterRangeFilterCondition

def CastRingHomSeparableCondition_78 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    ∃ (u v : ℤ[X]) (D : ℤ), D ≠ 0 ∧ u * f + v * derivative f = Polynomial.C D

def PrimeDerivativeCondition : Prop :=
  ∀ (f u v : ℤ[X]) (D : ℤ) (p k : ℕ), p.Prime → 1 ≤ k → u * f + v * derivative f = Polynomial.C D →
    ¬ ((p : ℤ) ∣ D) → rangeFilter_26 f (p ^ k) ≤ f.natDegree

def DerivativePolynomialCondition : Prop :=
  ∀ (f u v : ℤ[X]) (D : ℤ), u * f + v * derivative f = Polynomial.C D → ∀ (A : ℤ) (H z : ℕ), 1 ≤ z →
    (((Finset.Ioc A (A + H)).filter fun m : ℤ => ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℝ) ≤ (H : ℝ) / z ∧
        ¬ ((p : ℤ) ∣ D) ∧ (p : ℤ) ^ 2 ∣ f.eval m).card : ℝ) ≤ 2 * f.natDegree * H / z

def CorollariesCondition_31 : Prop := PrimeDerivativeCondition → DerivativePolynomialCondition

def IocRangeCondition_3 : Prop :=
  ∀ (S : Finset ℤ) (A : ℤ) (H l J j : ℕ), 0 < J → S ⊆ Finset.Ioc A (A + H) →
    (∀ m : ℤ, A - (J : ℤ) * l < m → m ≤ A + H →
      ((Finset.range J).filter fun i => m + (i : ℤ) * l ∈ S).card ≤ j) →
        (S.card : ℝ) * J ≤ j * ((H : ℝ) + J * l)

def CastRingHomSeparableCondition_88 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ l : ℕ, 0 < l ∧ ∀ J : ℕ,
    ((∏ i ∈ Finset.range J, f.comp (Polynomial.X + Polynomial.C ((i : ℤ) * l))).map
      (Int.castRingHom ℚ)).Separable

def CastRingHomSeparableCondition_86 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ η > (0 : ℝ), ∃ j₀ : ℕ, ∃ l : ℕ, 0 < l ∧
    ∀ J : ℕ, ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ m : ℤ, X / 2 ≤ m → (m : ℝ) ≤ 2 * X →
      ((Finset.range J).filter fun i => ∃ p : ℕ, p.Prime ∧ X ^ (η / 2) < p ∧
        (p : ℤ) ^ 2 ∣ f.eval (m + (i : ℤ) * l)).card ≤ j₀

def CorollariesCondition_683 : Prop := CastRingHomSeparableCondition_88 → CastRingHomSeparableCondition_2 → CastRingHomSeparableCondition_86

def CastRingHomSeparableCondition_75 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ η > (0 : ℝ), IocFilterCondition_2 f η

def CorollariesCondition_650 : Prop :=
  CastRingHomSeparableCondition_78 → DerivativePolynomialCondition → IocRangeCondition_3 → CastRingHomSeparableCondition_86 → CastRingHomSeparableCondition_75

def CorollariesCondition_698 : Prop :=
  CastRingHomSeparableCondition_78 → PrimeDerivativeCondition → TendstoRangeFilterCondition → CastRingHomSeparableCondition_74

def RangeFilterPolynomialCondition : Prop := rangeFilter_22 Polynomial.X 2 = 6 / π ^ 2

def PrimeConditionSquarefreeCondition : Prop := ∀ v : ℤ, PrimeCondition_39 2 v ↔ Squarefree v

def CorollariesCondition_582 : Prop :=
  CastRingHomSeparableCondition_73 → CastRingHomSeparableCondition_74 → CastRingHomSeparableCondition_69

def CorollariesCondition_640 : Prop :=
  CastRingHomSeparableCondition_73 → RangeFilterPolynomialCondition → PrimeConditionSquarefreeCondition → IocFilterCondition

def SquarefreeConditionCondition_9 : Prop :=
  IocFilterCondition → SquarefreeCondition_4

def MvPolynomialPrimeCondition_19 : Prop :=
  ∀ (n : ℕ) (R : MvPolynomial (Fin n) ℤ), ∃ c : ℝ, ∀ p : ℕ, p.Prime → (∃ s, ¬ ((p : ℤ) ∣ R.coeff s)) →
    ∀ a b : Fin n → ℤ, (∀ i, (p : ℤ) ≤ b i - a i + 1) →
      (((piFinsetIco a b).filter fun x => (p : ℤ) ∣ MvPolynomial.eval x R).card : ℝ)
        ≤ c * (piFinsetIco a b).card / p

def MvPolynomialFilterCondition_2 : Prop :=
  ∀ (n : ℕ) (R : MvPolynomial (Fin n) ℤ), R ≠ 0 → ∃ c : ℝ, ∀ L : ℤ, 0 < L → ∀ a b : Fin n → ℤ,
    (∀ i, L ≤ b i - a i + 1) →
      (((piFinsetIco a b).filter fun x => MvPolynomial.eval x R = 0).card : ℝ) ≤ c * (piFinsetIco a b).card / L

def MvPolynomialCastRingHomCondition_4 {n s : ℕ} (G : Fin s → MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ d : MvPolynomial (Fin n) ℚ, (∀ i, d ∣ MvPolynomial.map (Int.castRingHom ℚ) (G i)) → IsUnit d

def MvPolynomialFilterCondition (n : ℕ) : Prop :=
  ∀ (s : ℕ) (G : Fin s → MvPolynomial (Fin n) ℤ), MvPolynomialCastRingHomCondition_4 G → ∀ η > (0 : ℝ), ∃ c : ℝ,
    ∀ z : ℕ, 1 ≤ z → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ a b : Fin n → ℤ, CorollariesCondition_13 X η a b →
      (((piFinsetIco a b).filter fun x =>
          ∃ p : ℕ, p.Prime ∧ z < p ∧ ∀ i, (p : ℤ) ∣ MvPolynomial.eval x (G i)).card : ℝ)
        ≤ c * (piFinsetIco a b).card / z

def CorollariesCondition_491 : Prop := ∀ n, MvPolynomialFilterCondition n

def CorollariesCondition_490 : Prop := MvPolynomialFilterCondition 0

def MvPolynomialRenameCondition_6 : Prop :=
  ∀ (n s : ℕ) (G : Fin s → MvPolynomial (Fin (n + 1)) ℤ), MvPolynomialCastRingHomCondition_4 G →
    ∃ (u : Fin s → MvPolynomial (Fin (n + 1)) ℤ) (R : MvPolynomial (Fin n) ℤ), R ≠ 0 ∧
      ∑ i, u i * G i = MvPolynomial.rename Fin.succ R

def MvPolynomialCastRingHomCondition_5 : Prop :=
  ∀ (n s : ℕ) (G : Fin s → MvPolynomial (Fin (n + 1)) ℤ), MvPolynomialCastRingHomCondition_4 G →
    ∀ d : MvPolynomial (Fin n) ℚ,
      (∀ i j, d ∣ MvPolynomial.map (Int.castRingHom ℚ) ((MvPolynomial.finSuccEquiv ℤ n (G i)).coeff j)) →
        IsUnit d

def CorollariesCondition_569 : Prop := ∀ n, MvPolynomialFilterCondition n → MvPolynomialFilterCondition (n + 1)

def CorollariesCondition_507 : Prop :=
  MvPolynomialPrimeCondition_19 → MvPolynomialFilterCondition_2 → MvPolynomialRenameCondition_6 → MvPolynomialCastRingHomCondition_5 → CorollariesCondition_569

def NumberFieldAevalCondition : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (f : ℤ[X]) (α : K), f ≠ 0 → aeval α f = 0 →
    ht α ≤ log (∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)|)

def NumberFieldNatDegreeCondition_8 : Prop :=
  ∀ r : ℕ, ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (f : ℤ[X]) (α : K), f ≠ 0 → f.natDegree ≤ r →
    aeval α f = 0 → IntermediateField.adjoin ℚ {α} = ⊤ →
      log |(discr K : ℝ)| ≤ c * (1 + log (∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)|))

def NumberFieldPrimeCondition_35 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (f u v φ : ℤ[X]) (D : ℤ) (α : K) (m : ℤ) (p : ℕ), p.Prime →
    u * f + v * derivative f = Polynomial.C D → ¬ ((p : ℤ) ∣ D) → φ ∣ f →
      Irreducible (φ.map (Int.castRingHom ℚ)) → aeval α φ = 0 → (p : ℤ) ∣ φ.eval m → (p : ℤ) ^ 2 ∣ f.eval m →
        ∃ w : HeightOneSpectrum (𝓞 K),
          w.valuation K (p : K) < 1 ∧ w.valuation K (α - m) ≤ w.valuation K (p : K) ^ 2

def NumberFieldHeightOneSpectrum_130 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (x : K) (J : ℕ), (∀ i : ℕ, i < J → x ≠ (i : K)) →
    ∀ (I : Finset ℕ) (w : ℕ → HeightOneSpectrum (𝓞 K)) (y : ℕ → K), I ⊆ Finset.range J →
      (∀ i ∈ I, (w i).valuation K (y i) < 1 ∧ (w i).valuation K (x - i) ≤ (w i).valuation K (y i) ^ 2) →
        heightOneSpectrumValuation (∏ i ∈ Finset.range J, (Polynomial.X - Polynomial.C (i : ℚ))) x
          ≤ ((J : ℝ) + 1) * ht x + J * log (2 * J)
            - (∑ i ∈ I, log (Ideal.absNorm (w i).asIdeal)) / finrank ℚ K

def NatDegreeCoeffCondition_24 : Prop :=
  ∀ (r : ℕ) (a η : ℝ), 0 < η → ∃ j₀ : ℕ, ∀ J : ℕ, ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    ∀ (f u v : ℤ[X]) (D : ℤ), 1 ≤ f.natDegree → f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ a) →
      u * f + v * derivative f = Polynomial.C D → D ≠ 0 → ∀ m : ℤ, |(m : ℝ)| ≤ 2 * X →
        (∀ i : ℕ, i < J → f.eval (m + i) ≠ 0) →
          ((Finset.range J).filter fun i => ∃ p : ℕ, p.Prime ∧ X ^ (η / 2) < p ∧ ¬ ((p : ℤ) ∣ D) ∧
            (p : ℤ) ^ 2 ∣ f.eval (m + i)).card ≤ j₀

def SeparableConditionCondition_9 : Prop :=
  SeparableCondition → NumberFieldAevalCondition → NumberFieldNatDegreeCondition_8 → NumberFieldPrimeCondition_35 → NumberFieldHeightOneSpectrum_130 → NatDegreeCoeffCondition_24

def NatDegreeCoeffCondition_20 : Prop :=
  ∀ (r : ℕ) (a η : ℝ), 0 < η → ∀ δ > (0 : ℝ), ∃ z : ℕ, ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    ∀ (f u v : ℤ[X]) (D : ℤ), f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ a) →
      u * f + v * derivative f = Polynomial.C D → D ≠ 0 → ∀ A B : ℤ, -X ≤ (A : ℝ) → (B : ℝ) ≤ X →
        X ^ η ≤ ((B - A + 1 : ℤ) : ℝ) →
          (((Finset.Icc A B).filter fun m : ℤ => ∃ p : ℕ, p.Prime ∧ z < p ∧ ¬ ((p : ℤ) ∣ D) ∧
            (p : ℤ) ^ 2 ∣ f.eval m).card : ℝ) ≤ δ * ((B - A + 1 : ℤ) : ℝ)

def CorollariesCondition_526 : Prop := DerivativePolynomialCondition → IocRangeCondition_3 → NatDegreeCoeffCondition_24 → NatDegreeCoeffCondition_20

def MvPolynomialSquarefreeCondition_14 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin (n + 1)) ℤ), Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∃ (u v : Polynomial (MvPolynomial (Fin n) ℤ)) (D : MvPolynomial (Fin n) ℤ), D ≠ 0 ∧
      u * MvPolynomial.finSuccEquiv ℤ n F + v * derivative (MvPolynomial.finSuccEquiv ℤ n F) = Polynomial.C D

def MvPolynomialSquarefreeCondition_7 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin (n + 1)) ℤ), Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    (MvPolynomial.finSuccEquiv ℤ n F).IsPrimitive → ∀ η > (0 : ℝ), FilterPrimeCondition F η

def CorollariesCondition_637 : Prop := MvPolynomialSquarefreeCondition_14 → NatDegreeCoeffCondition_20 → CorollariesCondition_491 → MvPolynomialFilterCondition_2 → MvPolynomialSquarefreeCondition_7

def MvPolynomialSquarefreeCondition_10 : Prop :=
  ∀ n : ℕ, (∀ G : MvPolynomial (Fin n) ℤ, Squarefree (MvPolynomial.map (Int.castRingHom ℚ) G) →
      ∀ η > (0 : ℝ), FilterPrimeCondition G η) →
    ∀ F : MvPolynomial (Fin (n + 1)) ℤ, Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
      ∀ η > (0 : ℝ), FilterPrimeCondition F η

def CorollariesCondition_513 : Prop := MvPolynomialSquarefreeCondition_7 → CorollariesCondition_491 → MvPolynomialSquarefreeCondition_10

def MvPolynomialSquarefreeCondition_9 : Prop :=
  ∀ F : MvPolynomial (Fin 0) ℤ, Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∀ η > (0 : ℝ), FilterPrimeCondition F η

def MvPolynomialSquarefreeCondition_13 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ), Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∀ η > (0 : ℝ), FilterPrimeCondition F η

theorem succInProof_9 (h₀ : CorollariesCondition_490) (hs : CorollariesCondition_569) : CorollariesCondition_491 := by
  intro n
  induction n with
  | zero => exact h₀
  | succ n ih => exact hs n ih

theorem succInProof_12 (h₀ : MvPolynomialSquarefreeCondition_9) (hs : MvPolynomialSquarefreeCondition_10) : MvPolynomialSquarefreeCondition_13 := by
  intro n
  induction n with
  | zero => exact h₀
  | succ n ih => exact hs n ih

theorem corollariesInProof_364 (hs : IocFilterRangeFilterCondition) (ht : CastRingHomSeparableCondition_75) :
    CastRingHomSeparableCondition_73 :=
  fun f hf k hk η hη => hs f k hk η hη (ht f hf η hη)

theorem corollariesInProof_378 (hs : MvPolynomialRangeFilterCondition_2) (ht : MvPolynomialSquarefreeCondition_13) : MvPolynomialSquarefreeCondition_15 :=
  fun n F hF k hk η hη => hs n F k hk η hη (ht n F hF η hη)

theorem corollariesInProof_480 (hS : IocFilterRangeFilterCondition) (hB : CastRingHomSeparableCondition_78)
    (hM : DerivativePolynomialCondition) (hD : IocRangeCondition_3) (hP : CastRingHomSeparableCondition_88) (hT : CorollariesCondition_650)
    (hL : CorollariesCondition_683) : CorollariesCondition_593 :=
  fun hR => corollariesInProof_364 hS (hT hB hM hD (hL hP hR))

theorem succInProof_7 (hS : MvPolynomialRangeFilterCondition_2) (hM : DerivativePolynomialCondition) (hD : IocRangeCondition_3)
    (hH : NumberFieldAevalCondition) (hC : NumberFieldNatDegreeCondition_8) (hQ : NumberFieldPrimeCondition_35) (hU : NumberFieldHeightOneSpectrum_130)
    (hL : SeparableConditionCondition_9) (hF : CorollariesCondition_526) (hB : MvPolynomialSquarefreeCondition_14) (hE : CorollariesCondition_491) (hZImpl : MvPolynomialFilterCondition_2)
    (hP : CorollariesCondition_637) (h₀ : MvPolynomialSquarefreeCondition_9) (hI : CorollariesCondition_513) : SeparableConditionCondition_17 :=
  fun hR => corollariesInProof_378 hS
    (succInProof_12 h₀ (hI (hP hB (hF hM hD (hL hR hH hC hQ hU)) hE hZImpl) hE))

theorem corollariesInProof_349 (hK : CorollariesCondition_593) (hI : CorollariesCondition_582)
    (hP : CastRingHomSeparableCondition_74) : CorollariesCondition_662 :=
  fun hR => hI (hK hR) hP

theorem corollariesInProof_451 (hK : CorollariesCondition_593) (hF : CorollariesCondition_640)
    (hV : RangeFilterPolynomialCondition) (hT : PrimeConditionSquarefreeCondition) : CorollariesCondition_86 :=
  fun hR => hF (hK hR) hV hT

theorem corollariesInProof_475 (hS : CorollariesCondition_86)
    (hF : SquarefreeConditionCondition_9) : SquarefreeConditionCondition_7 :=
  fun hR => hF (hS hR)

end Corollaries.AlgebraMapCondition_6
