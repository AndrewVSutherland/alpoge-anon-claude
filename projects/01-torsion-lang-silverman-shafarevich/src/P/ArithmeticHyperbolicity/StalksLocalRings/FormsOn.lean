import P.ArithmeticHyperbolicity.StalksLocalRings.Local

noncomputable section

open MvPolynomial Arithmetic.V.SchemeSetting

namespace Arithmetic.Hyperbolic.Log.XNePrimeSpectrumTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K]

structure UltrafilterTendstoTendstoCharZero {s : ℕ} (Y₀ Y : Model k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d n : ℕ)
    (b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)) : Prop where
  trdeg : HasTrdeg k K n
  homogeneous : ∀ l, (g l).IsHomogeneous d
  smooth : ∀ b, Algebra.Smooth k (Y.chartImpl b)
  boxIdentity_2 : ∀ b, Y₀.chartImpl (b₀ b) ≤ Y.chartImpl b
  powerSeriesEqMvPolynomial : ∀ b (q : PrimeSpectrum (Y.chartImpl b)), q.asIdeal.IsMaximal →
    ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin s), LocalRingUnivCondition Y₀ Y g d (b₀ b) b q z a l

abbrev submoduleChart_4 {s : ℕ} (Y₀ Y : Model k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d : ℕ)
    (b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)) (b : Fin (Y.M + 1)) :
    Submodule (Y.chartImpl b) (DerivationCarrier k K) :=
  submoduleChart Y b (submoduleChart_2 Y₀ Y g d (b₀ b) b)

abbrev formsOnImpl {s : ℕ} (Y₀ Y : Model k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d : ℕ)
    (b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)) (b : Fin (Y.M + 1)) :
    Submodule (Y.chartImpl b) (Module.Dual K (DerivationCarrier k K)) :=
  submoduleChart_3 Y b (submoduleChart_4 Y₀ Y g d b₀ b)

structure ModelMvPolynomialDualIsHomogeneous {s : ℕ} (Y₀ Y : Model k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d : ℕ)
    (b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)) where
  R : ℕ
  P : ℕ
  S : ℕ
  e : ℕ
  kf : ℕ
  eB : ℕ
  ν : Fin R → DerivationCarrier k K
  ω : Fin P → Module.Dual K (DerivationCarrier k K)
  β : Fin S → K
  σ : Fin R → Fin (Y.M + 1) → MvPolynomial (Fin (Y.M + 1)) k
  θ : Fin R → Fin P → MvPolynomial (Fin (Y.M + 1)) k
  u : Fin P → MvPolynomial (Fin (Y.M + 1)) k
  B : Fin S → MvPolynomial (Fin (Y.M + 1)) k
  oneBound_16 : 1 ≤ e
  hOneLeEB : 1 ≤ eB
  isHomogeneousInProof_13 : ∀ i l, (σ i l).IsHomogeneous e
  isHomogeneousInProof_23 : ∀ i a, (θ i a).IsHomogeneous (e + kf)
  isHomogeneousInProof_19 : ∀ a, (u a).IsHomogeneous (kf + 1)
  isHomogeneousInProof_17 : ∀ l, (B l).IsHomogeneous eB
  hAevalIdentity : ∀ i l, aeval Y.x (σ i l) = arithmeticHyperbolic_3 (ν i) (Y.x l)
  hAevalIdentity_2 : ∀ i a, aeval Y.x (θ i a) = ω a (ν i)
  mulEqOne_37 : ∀ a, aeval Y.x (u a) = ω a (0, 1)
  hAevalIdentity_3 : ∀ l, aeval Y.x (B l) = β l
  hSubmoduleChartIdentity_2 : ∀ b, submoduleChart_4 Y₀ Y g d b₀ b =
    Submodule.span (Y.chartImpl b) (Set.range fun i => (Y.x b ^ (e - 1))⁻¹ • ν i)
  hFormsOnIdentity : ∀ b, formsOnImpl Y₀ Y g d b₀ b =
    Submodule.span (Y.chartImpl b) (Set.range fun a => (Y.x b ^ (kf + 1))⁻¹ • ω a)
  hSubmoduleChartIdentity : ∀ b, submoduleChart_2 Y₀ Y g d (b₀ b) b =
    Submodule.span (Y.chartImpl b) (Set.range fun l => (Y.x b ^ eB)⁻¹ • β l)
  comapBound : ∀ i l, ∃ A : Fin S → MvPolynomial (Fin (Y.M + 1)) k,
    (∀ l', (A l').IsHomogeneous (e - 1)) ∧
      aeval Y.x (∑ j, σ i j * pderiv j (B l)) = aeval Y.x (∑ l', A l' * B l')

end Arithmetic.Hyperbolic.Log.XNePrimeSpectrumTheory
