module

public import P.WittLinearExtension.TeichmullerWords.EvalEqZero
public import P.ResidueConePoints.PrimewiseSpans.OnePointZMod
public import P.ResidueConePoints.ProfileLinks.OnePointLeSum
public import P.ResidueConePoints.PrimewiseSpans.PowLeMatrix
public import P.GaloisReductionEstimates.EquivariantFamilies.SpanLeSum

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones


variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}

open Classical in
theorem onePointEqSpan (S : PrimePowerFiltrationSystem D) (hW : ZeroFreeHalfPlane.IooCondition) {n r : ℕ} (hn : 1 ≤ n) (hp : 3 < p) (hrp : r < p) {𝔅 : Type}
    [Fintype 𝔅] [DecidableEq 𝔅] {Z : MixedSampleSpace → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) {a : ℝ≥0} (ha : 0 < a)
    (b c : 𝔅 → ℕ → ℝ → ℝ≥0) (hb : ∀ β, ZeroFreeHalfPlane.MeasurableCondition n (b β)) (hc : ∀ β, ZeroFreeHalfPlane.MeasurableCondition n (c β))
    (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ windowRange p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (s : ℤ) :
    fibZMod p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
        (fun v => boxSum Finset.univ fun β => coneAevalIdentity S n (a • artinLSeries_2 r (b β) (c β)) (fun ω => Z ω β) (onePointZMod_34 v))
        (OnePoint.some (s : ZMod p)) =
      boxSum Finset.univ fun β => coneAevalIdentity S n ((3 * a) • matrixZModToNNReal r a (b β) (c β)) (fun ω => Z ω β) s := by
  haveI : Fact (1 < p) := ⟨by omega⟩
  have h1 : onePointZMod_34 (OnePoint.some (1 : ZMod p)) = 1 := by
    show (((1 : ZMod p).val : ℕ) : ℤ) = 1
    rw [ZMod.val_one]
    rfl
  have h2 : onePointZMod_34 (OnePoint.some (2 : ZMod p)) = 2 := by
    have : (2 : ZMod p).val = 2 := by
      rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    show (((2 : ZMod p).val : ℕ) : ℤ) = 2
    rw [this]
    rfl
  have h3 : onePointZMod_34 (OnePoint.some (3 : ZMod p)) = 3 := by
    have : (3 : ZMod p).val = 3 := by
      rw [show (3 : ZMod p) = ((3 : ℕ) : ZMod p) by norm_num, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    show (((3 : ZMod p).val : ℕ) : ℤ) = 3
    rw [this]
    rfl
  have hK : ∀ β i j μ, artinLSeries_2 r (b β) (c β) i j μ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * b β j μ + c β j μ :=
    fun _ _ _ _ => rfl
  have depInProof_136 : ∀ β i j μ, matrixZModToNNReal r a (b β) (c β) i j μ =
      c β j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * matrixZMod r i).toNNReal * b β j μ := fun _ _ _ _ => rfl
  have hN : radius (fibZMod p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => boxSum Finset.univ fun β => coneAevalIdentity S n (a • artinLSeries_2 r (b β) (c β)) (fun ω => Z ω β) (onePointZMod_34 v))
      (OnePoint.some (s : ZMod p))) ^ 2 ≤ ∑ β, radius (coneAevalIdentity S n ((3 * a) • matrixZModToNNReal r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 :=
    NodupConsNodupToListTheory.onePointLeSum S hW hn hp hrp hZImpl ha b c hb hc hb01 hbs hcb (fun β => artinLSeries_2 r (b β) (c β))
      (fun β => matrixZModToNNReal r a (b β) (c β)) hK depInProof_136 onePointZMod_34 h1 h2 h3 s
  have hP : ∀ β, radius (coneAevalIdentity S n ((3 * a) • matrixZModToNNReal r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 ≤ conePairing (fibZMod p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => boxSum Finset.univ fun β => coneAevalIdentity S n (a • artinLSeries_2 r (b β) (c β)) (fun ω => Z ω β) (onePointZMod_34 v))
      (OnePoint.some (s : ZMod p))) (coneAevalIdentity S n ((3 * a) • matrixZModToNNReal r a (b β) (c β)) (fun ω => Z ω β) s) := fun β =>
    NodupConsNodupToListTheory.powLeMatrix_29 S hW hn hp hrp hZImpl ha b c hb hc hb01 hbs hcb (fun β => artinLSeries_2 r (b β) (c β))
      (fun β => matrixZModToNNReal r a (b β) (c β)) hK depInProof_136 onePointZMod_34 h1 h2 h3 s β
  have hB : radius (boxSum Finset.univ fun β => coneAevalIdentity S n ((3 * a) • matrixZModToNNReal r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 ≤ ∑ β, radius (coneAevalIdentity S n ((3 * a) • matrixZModToNNReal r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 :=
    NodupConsNodupToListTheory.spanLeSum_3 S hW hn hp hrp hZImpl ha b c hb hc hb01 hbs hcb (fun β => artinLSeries_2 r (b β) (c β))
      (fun β => matrixZModToNNReal r a (b β) (c β)) hK depInProof_136 s
  have hI : ∑ β, conePairing (fibZMod p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => boxSum Finset.univ fun β => coneAevalIdentity S n (a • artinLSeries_2 r (b β) (c β)) (fun ω => Z ω β) (onePointZMod_34 v))
      (OnePoint.some (s : ZMod p))) (coneAevalIdentity S n ((3 * a) • matrixZModToNNReal r a (b β) (c β)) (fun ω => Z ω β) s) ≤ conePairing (fibZMod p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => boxSum Finset.univ fun β => coneAevalIdentity S n (a • artinLSeries_2 r (b β) (c β)) (fun ω => Z ω β) (onePointZMod_34 v))
      (OnePoint.some (s : ZMod p))) (boxSum Finset.univ fun β => coneAevalIdentity S n ((3 * a) • matrixZModToNNReal r a (b β) (c β)) (fun ω => Z ω β) s) :=
    ArithmeticProofFramework.ResidueGeometry.matrixBound_2 _ Finset.univ _
  have hS : ∑ β, radius (coneAevalIdentity S n ((3 * a) • matrixZModToNNReal r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 ≤ conePairing (fibZMod p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => boxSum Finset.univ fun β => coneAevalIdentity S n (a • artinLSeries_2 r (b β) (c β)) (fun ω => Z ω β) (onePointZMod_34 v))
      (OnePoint.some (s : ZMod p))) (boxSum Finset.univ fun β => coneAevalIdentity S n ((3 * a) • matrixZModToNNReal r a (b β) (c β)) (fun ω => Z ω β) s) :=
    (Finset.sum_le_sum fun β _ => hP β).trans hI
  have hd : dist (fibZMod p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => boxSum Finset.univ fun β => coneAevalIdentity S n (a • artinLSeries_2 r (b β) (c β)) (fun ω => Z ω β) (onePointZMod_34 v))
      (OnePoint.some (s : ZMod p))) (boxSum Finset.univ fun β => coneAevalIdentity S n ((3 * a) • matrixZModToNNReal r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 ≤ 0 := by
    rw [RadialMetricAction.integrableOnEqIoi]
    linarith
  have h0 : dist (fibZMod p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => boxSum Finset.univ fun β => coneAevalIdentity S n (a • artinLSeries_2 r (b β) (c β)) (fun ω => Z ω β) (onePointZMod_34 v))
      (OnePoint.some (s : ZMod p))) (boxSum Finset.univ fun β => coneAevalIdentity S n ((3 * a) • matrixZModToNNReal r a (b β) (c β)) (fun ω => Z ω β) s) = 0 :=
    le_antisymm (by nlinarith [dist_nonneg (x := fibZMod p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3} (fun v => boxSum Finset.univ fun β => coneAevalIdentity S n (a • artinLSeries_2 r (b β) (c β)) (fun ω => Z ω β) (onePointZMod_34 v)) (OnePoint.some (s : ZMod p))) (y := boxSum Finset.univ fun β => coneAevalIdentity S n ((3 * a) • matrixZModToNNReal r a (b β) (c β)) (fun ω => Z ω β) s)]) dist_nonneg
  exact dist_eq_zero.mp h0

end ArtinLSeries.GaloisConjugateShifts
