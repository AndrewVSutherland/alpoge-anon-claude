module
public import P.BombieriLangHeights.ExplicitHeights.ExceptionalDistinct

@[expose] public section

noncomputable section
namespace Arithmetic.ExplicitHeights.PairConditionValuationCondition

open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm

theorem logHeightBound_20 (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K)
    (T : Fin P.n → Fin (P.M + 1)) (hT : AlgebraicIndependent ℚ (P.x ∘ T))
    (q : MvPolynomial (Fin (P.M + 1)) ℤ) (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ)
    (hq : aeval P.x q ≠ 0) (hp : ∀ i, aeval P.x q * f i = aeval P.x (p i)) (e : ℕ) :
    ∃ U : P.SubalgebraPairData f, ∀ (d : ℕ) (ε : ℝ) (err : ℝ → ℝ),
      (∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), finrank ℚ F = d →
        Specialises P.x y → ¬ Exceptional e (y ∘ T) → logHeight (fun i => aeval y (p i)) / d ≤
          m * P.heightOneSpectrumValuation y + (k + ε) * (logHeight y / d) + err (Real.log |(discr F : ℝ)|)) →
      P.NumberFieldFinrankCondition_43 m k U d ε err := by
  classical
  obtain ⟨U, hLogLeU, hU⟩ := exceptionalDistinct P f T hT e hq
  refine ⟨U, fun d ε err H F _ _ hd φ => ?_⟩
  let g : Fin (P.M + 1) → U.A := fun i => ⟨P.x i, U.singleMemAntidiagonalTupleMem i⟩
  have hvalImpl (r : MvPolynomial (Fin (P.M + 1)) ℤ) : ((aeval g r : U.A) : P.K) = aeval P.x r := by
    simpa [g] using
      DFunLike.congr_fun (comp_aeval g (U.A.val : U.A →ₐ[ℚ] P.K).toRingHom.toIntAlgHom) r
  have hφ (r : MvPolynomial (Fin (P.M + 1)) ℤ) : aeval (fun i => φ (g i)) r = φ (aeval g r) := by
    simpa using (DFunLike.congr_fun (comp_aeval g (φ : U.A →+* F).toIntAlgHom) r).symm
  have hsmulImpl : (fun i => aeval (fun j => φ (g j)) (p i)) =
      φ ⟨aeval P.x q, hLogLeU⟩ • fun i => φ ⟨f i, U.fMembership_4 i⟩ := by
    funext i
    rw [hφ, Pi.smul_apply, smul_eq_mul, ← map_mul]
    congr 1
    apply Subtype.ext
    rw [hvalImpl, ← hp]
    rfl
  have hy := H F (fun j => φ (g j)) hd (specialisesInProof P U φ) (hU F φ).2
  rwa [hsmulImpl, logHeight_smul_eq_logHeight _ (hU F φ).1] at hy

end Arithmetic.ExplicitHeights.PairConditionValuationCondition
