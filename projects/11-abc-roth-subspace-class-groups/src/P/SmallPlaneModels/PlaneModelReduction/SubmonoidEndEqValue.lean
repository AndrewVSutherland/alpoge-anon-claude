import P.SmallPlaneModels.PlaneModelReduction.ValueIdentity

noncomputable section
namespace ExplicitBounds.PlaneModelReduction
open Arithmetic Arithmetic.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero Arithmetic.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]

private theorem foldlEqValue (M : ModelInProof K δ Λ) (ι : K →+* AlgebraicNumbers) (submonoidEnd_2 : MvPolynomialPolynomialConstBallData Ω) (y : Ω)
    (hM : M.FilterCondition ι submonoidEnd_2 y)
    (l : List (ℕ × ℕ)) (A : (𝓞 K)[X][X]) (k : ℕ) :
    l.foldl (fun u (p : ℕ × ℕ) => (p.1 : Ω) * valueImpl ((algebraMap AlgebraicNumbers Ω).comp ι) submonoidEnd_2.t y
        (.C M.R) * submonoidEnd_2.d u +
        (p.2 : Ω) * submonoidEnd_2.d (valueImpl ((algebraMap AlgebraicNumbers Ω).comp ι) submonoidEnd_2.t y (.C M.R)) * u)
        (valueImpl ((algebraMap AlgebraicNumbers Ω).comp ι) submonoidEnd_2.t y A / valueImpl ((algebraMap AlgebraicNumbers Ω).comp ι) submonoidEnd_2.t y
            (.C M.Δ) ^ (k + 1)) =
      valueImpl ((algebraMap AlgebraicNumbers Ω).comp ι) submonoidEnd_2.t y (foldlInProof M l A k) /
        valueImpl ((algebraMap AlgebraicNumbers Ω).comp ι) submonoidEnd_2.t y (.C M.Δ) ^ (k + l.length + 1) := by
  induction l generalizing A k with
  | nil => simp [foldlInProof]
  | cons p l ih =>
    rw [List.foldl_cons, valueIdentity_11 M ι submonoidEnd_2 y hM, ih]
    simp only [foldlInProof, List.foldl_cons, List.length_cons]
    congr 2
    omega
theorem submonoidEndEqValue (M : ModelInProof K δ Λ) (ι : K →+* AlgebraicNumbers) (submonoidEnd_2 : MvPolynomialPolynomialConstBallData Ω) (y : Ω)
    (hM : M.FilterCondition ι submonoidEnd_2 y)
    (N m : ℕ) (A : (𝓞 K)[X][X]) :
    submonoidEnd_2.aevalElim (valueImpl ((algebraMap AlgebraicNumbers Ω).comp ι) submonoidEnd_2.t y (.C M.R)) N m
        (valueImpl ((algebraMap AlgebraicNumbers Ω).comp ι) submonoidEnd_2.t y A / valueImpl ((algebraMap AlgebraicNumbers Ω).comp ι) submonoidEnd_2.t y
            (.C M.Δ)) =
      valueImpl ((algebraMap AlgebraicNumbers Ω).comp ι) submonoidEnd_2.t y (foldlRange M N m A) /
        valueImpl ((algebraMap AlgebraicNumbers Ω).comp ι) submonoidEnd_2.t y (.C M.Δ) ^ (N * m + 1) := by
  have hlen : ((List.range N).flatMap fun e => (List.range m).map fun i => (e + 1, m - i)).length =
      N * m := by
    simp [List.length_flatMap, List.sum_replicate]
  have h := foldlEqValue M ι submonoidEnd_2 y hM ((List.range N).flatMap fun e => (List.range m).map fun i =>
      (e + 1, m - i)) A 0
  rw [hlen, zero_add, pow_one, zero_add] at h
  exact h

end ExplicitBounds.PlaneModelReduction
