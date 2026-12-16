module

public import P.EllipticGaloisImages.WeierstrassAffinePoints.WeierstrassCurveToAffine

@[expose] public section

namespace Corollaries

open Real Filter Topology WeierstrassCurve

noncomputable def corollariesInProof_11 (L : PeriodPair) : ℂ := L.g₂ ^ 3 - 27 * L.g₃ ^ 2

def PeriodPairLatticeCondition_28 : Prop :=
  ∀ L : PeriodPair, corollariesInProof_11 L ≠ 0 ∧
    ∀ z ∉ L.lattice, (L.derivWeierstrassP z = 0 ↔ 2 * z ∈ L.lattice)

def CorollariesCondition_443 : Prop := PeriodPairLatticeCondition → PeriodPairLatticeCondition_28

def PeriodPairLatticeCondition_12 : Prop :=
  ∀ L : PeriodPair, ∀ z ∉ L.lattice, HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z ∧
    HasDerivAt L.derivWeierstrassP (6 * L.weierstrassP z ^ 2 - L.g₂ / 2) z

def PeriodPairTendstoCondition : Prop :=
  ∀ L : PeriodPair, Tendsto (fun z => z ^ 2 * L.weierstrassP z) (𝓝[≠] 0) (𝓝 1) ∧
    Tendsto (fun z => z ^ 3 * L.derivWeierstrassP z) (𝓝[≠] 0) (𝓝 (-2))

noncomputable def derivWeierstrassPWeierstrassP_2 (L : PeriodPair) (z w : ℂ) : ℂ :=
  (L.derivWeierstrassP z - L.derivWeierstrassP w) / (L.weierstrassP z - L.weierstrassP w)

def PeriodPairLatticeCondition_32 : Prop :=
  ∀ (L : PeriodPair) (z w : ℂ), z ∉ L.lattice → w ∉ L.lattice →
    L.weierstrassP z ≠ L.weierstrassP w →
      L.weierstrassP (z + w) = derivWeierstrassPWeierstrassP_2 L z w ^ 2 / 4 - L.weierstrassP z - L.weierstrassP w

def CorollariesCondition_327 : Prop :=
  PeriodPairLatticeCondition → PeriodPairLatticeCondition_12 → PeriodPairTendstoCondition → PeriodPairLatticeCondition_32

def PeriodPairLatticeCondition_30 : Prop :=
  ∀ (L : PeriodPair) (z w : ℂ), z ∉ L.lattice → w ∉ L.lattice →
    L.weierstrassP z ≠ L.weierstrassP w → L.derivWeierstrassP (z + w) =
      -(L.derivWeierstrassP z + derivWeierstrassPWeierstrassP_2 L z w * (L.weierstrassP (z + w) - L.weierstrassP z))

def CorollariesCondition_344 : Prop := PeriodPairLatticeCondition_12 → PeriodPairLatticeCondition_32 → PeriodPairLatticeCondition_30

noncomputable def weierstrassPInProof (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) : ℂ :=
  L.weierstrassP z - W.b₂ / 12

noncomputable def derivWeierstrassPWeierstrassP (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) : ℂ :=
  (L.derivWeierstrassP z - W.a₁ * weierstrassPInProof W L z - W.a₃) / 2

def WeierstrassCurvePeriodPairCondition_32 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), CorollariesCondition_2 W L →
    (∀ z ∉ L.lattice, W.toAffine.Nonsingular (weierstrassPInProof W L z) (derivWeierstrassPWeierstrassP W L z)) ∧
    ∀ x y : ℂ, W.toAffine.Equation x y → ∃ z ∉ L.lattice, weierstrassPInProof W L z = x ∧ derivWeierstrassPWeierstrassP W L z = y

def CorollariesCondition_414 : Prop := PeriodPairLatticeCondition → PeriodPairLatticeCondition_28 → WeierstrassCurvePeriodPairCondition_32

def WeierstrassCurvePeriodPairCondition_17 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair) (z w : ℂ), z ∉ L.lattice → w ∉ L.lattice →
    L.weierstrassP z ≠ L.weierstrassP w →
      weierstrassPInProof W L (z + w) = W.toAffine.addX (weierstrassPInProof W L z) (weierstrassPInProof W L w)
        (W.toAffine.slope (weierstrassPInProof W L z) (weierstrassPInProof W L w) (derivWeierstrassPWeierstrassP W L z) (derivWeierstrassPWeierstrassP W L w)) ∧
      derivWeierstrassPWeierstrassP W L (z + w) = W.toAffine.addY (weierstrassPInProof W L z) (weierstrassPInProof W L w) (derivWeierstrassPWeierstrassP W L z)
        (W.toAffine.slope (weierstrassPInProof W L z) (weierstrassPInProof W L w) (derivWeierstrassPWeierstrassP W L z) (derivWeierstrassPWeierstrassP W L w))

def CorollariesCondition_489 : Prop := PeriodPairLatticeCondition_32 → PeriodPairLatticeCondition_30 → WeierstrassCurvePeriodPairCondition_17

def CorollariesCondition_343 : Prop :=
  PeriodPairLatticeCondition → WeierstrassCurvePeriodPairCondition_32 → WeierstrassCurvePeriodPairCondition_17 → WeierstrassCurvePeriodPairCondition_2

def PeriodPairMeromorphicCondition : Prop :=
  ∀ (L : PeriodPair) (f g : ℂ → ℂ), Meromorphic f → Meromorphic g →
    (∀ l ∈ L.lattice, ∀ z, f (z + l) = f z) → (∀ l ∈ L.lattice, ∀ z, g (z + l) = g z) →
    (∀ z, meromorphicOrderAt g z ≠ ⊤) → (∀ z, meromorphicOrderAt g z ≤ meromorphicOrderAt f z) →
      ∃ c : ℂ, ∀ z, f =ᶠ[𝓝[≠] z] fun u => c * g u

def PrimeCharPCondition_78 : Prop :=
  ∀ (L : PeriodPair) (z : ℂ),
    (z ∈ L.lattice → meromorphicOrderAt L.derivWeierstrassP z = ((-3 : ℤ) : WithTop ℤ)) ∧
    (z ∉ L.lattice → 2 * z ∈ L.lattice → meromorphicOrderAt L.derivWeierstrassP z = 1) ∧
    (2 * z ∉ L.lattice → meromorphicOrderAt L.derivWeierstrassP z = 0)

def CorollariesCondition_322 : Prop := PeriodPairLatticeCondition_28 → PeriodPairLatticeCondition_12 → PrimeCharPCondition_78

def LatticeCondition (L L' : PeriodPair) (s : Finset ℂ) : Prop :=
  L.lattice ≤ L'.lattice ∧ (∀ t ∈ s, t ∈ L'.lattice ∧ t ∉ L.lattice) ∧
    (∀ t ∈ s, ∀ t' ∈ s, t - t' ∈ L.lattice → t = t') ∧
    ∀ z ∈ L'.lattice, z ∈ L.lattice ∨ ∃ t ∈ s, z - t ∈ L.lattice

def PeriodPairLatticeConditionCondition : Prop :=
  ∀ (L L' : PeriodPair) (s : Finset ℂ), LatticeCondition L L' s →
    ∀ x ∈ L'.lattice, ((s.card : ℂ) + 1) * x ∈ L.lattice

def PeriodPairLatticeConditionCondition_2 : Prop :=
  ∀ (L L' : PeriodPair) (s : Finset ℂ), LatticeCondition L L' s → Even s.card → ∀ z ∉ L'.lattice,
    L.derivWeierstrassP z * ∏ t ∈ s, L.derivWeierstrassP (z + t) =
      (∏ t ∈ s, L.derivWeierstrassP t) * L'.derivWeierstrassP z

def CorollariesCondition_351 : Prop :=
  PeriodPairMeromorphicCondition → PrimeCharPCondition_78 → PeriodPairTendstoCondition → PeriodPairLatticeConditionCondition → PeriodPairLatticeConditionCondition_2

def PeriodPairWeierstrassPCondition_2 : Prop :=
  ∀ (L : PeriodPair) (a b : ℂ), 2 * a ∈ L.lattice → 2 * b ∈ L.lattice → a ∉ L.lattice →
    b ∉ L.lattice → a + b ∉ L.lattice → ∀ z : ℂ, 2 * z ∉ L.lattice →
      L.derivWeierstrassP z * L.derivWeierstrassP (z + a) * L.derivWeierstrassP (z + b) *
        L.derivWeierstrassP (z + (a + b)) = corollariesInProof_11 L

def CorollariesCondition_37 : Prop :=
  PeriodPairLatticeCondition → PeriodPairLatticeCondition_28 → PeriodPairLatticeCondition_12 → PeriodPairTendstoCondition → PeriodPairMeromorphicCondition →
    PrimeCharPCondition_78 → PeriodPairWeierstrassPCondition_2

def CorollariesCondition_314 : Prop :=
  PeriodPairLatticeConditionCondition → PeriodPairLatticeConditionCondition_2 → PeriodPairWeierstrassPCondition_2 → PeriodPairLatticeCondition_5

def PeriodPairPrimeCondition_4 : Prop :=
  ∀ (L : PeriodPair) (p : ℕ) (t : ℂ), p.Prime → t ∉ L.lattice → (p : ℂ) * t ∈ L.lattice →
    ∃ L' : PeriodPair, ∀ z, z ∈ L'.lattice ↔ ∃ k : ℤ, z - k * t ∈ L.lattice

def PeriodPairLatticeCondition_29 : Prop :=
  ∀ (L : PeriodPair) (c : ℂ), c ≠ 0 → ∃ L' : PeriodPair, (∀ z, z ∈ L'.lattice ↔ c * z ∈ L.lattice) ∧
    corollariesInProof_11 L' = c ^ 12 * corollariesInProof_11 L

def WeierstrassCurvePeriodPairCondition_26 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair) (p : ℕ) (T : W.toAffine.Point), W.Δ ≠ 0 →
    CorollariesCondition_2 W L → p.Prime → 3 ≤ p → addOrderOf T = p →
      ∃ L' : PeriodPair, (∀ ω ∈ L'.lattice, (p : ℂ) * ω ∈ L.lattice) ∧
        corollariesInProof_11 L' * icoTwoCubic W p T = W.Δ

def CorollariesCondition_354 : Prop := WeierstrassCurvePeriodPairCondition_2 → PeriodPairLatticeCondition_5 → PeriodPairPrimeCondition_4 → WeierstrassCurvePeriodPairCondition_26

def WeierstrassCurveToAffineCondition_7 : Prop :=
  ∃ C : ℝ, ∀ (W : WeierstrassCurve ℂ) (p : ℕ) (T : W.toAffine.Point), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    addOrderOf T = p → 1 ≤ C * (p : ℝ) ^ 12 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖icoTwoCubic W p T‖

def CorollariesCondition_323 : Prop :=
  WeierstrassCurvePeriodPairCondition → WeierstrassCurvePeriodPairCondition_26 → PeriodPairLatticeCondition_15 → WeierstrassCurvePeriodPairCondition_3 → WeierstrassCurveToAffineCondition_7

def WeierstrassCurvePrimeCondition_14 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (p : ℕ), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    ∃ s : Finset W.toAffine.Point, (∀ T, T ∈ s ↔ addOrderOf T = p) ∧ s.card = p ^ 2 - 1 ∧
      (p : ℂ) ^ 12 * ∏ T ∈ s, twoCubic W (T.xRep 0) ^ 2 = W.Δ ^ (p ^ 2 - 1)

def CorollariesCondition_411 : Prop :=
  WeierstrassCurvePeriodPairCondition → WeierstrassCurvePeriodPairCondition_2 → PeriodPairLatticeCondition_5 → PeriodPairLatticeCondition_29 → WeierstrassCurvePrimeCondition_14

def CorollariesCondition_406 : Prop := WeierstrassCurveToAffineCondition_7 → WeierstrassCurvePrimeCondition_14 → WeierstrassCurvePrimeCondition_11

end Corollaries
