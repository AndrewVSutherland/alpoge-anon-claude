import P.EffectiveAbelianVarieties.UniformTorsionBounds.HImageDisjoint
import P.EffectiveAbelianVarieties.UniformTorsionBounds.ColApplyAct

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.TransposeMulSingleOneDotProductTheory
open Matrix
open SiegelModularVarieties (idealMvPowerSeries_2)
variable {g h : ℕ} {α : Type} [Fintype α]

theorem cardEqT {I : Type} [Fintype I] {f : I → Matrix α (idealMvPowerSeries_2 h) ℚ} {S : Matrix (idealMvPowerSeries_2 g) α ℚ}
    (H : ∀ x y, ∑ i, -((S * f i) *ᵥ x ⬝ᵥ J (Fin g) ℚ *ᵥ (S * f i) *ᵥ y) = -(x ⬝ᵥ J (Fin h) ℚ *ᵥ y)) :
    ∑ i, (f i)ᵀ * (Sᵀ * J (Fin g) ℚ * S) * f i = J (Fin h) ℚ := by
  ext a b
  have := H (Pi.single a 1) (Pi.single b 1)
  rw [Finset.sum_neg_distrib, neg_inj, mulVec_single_one (J _ _), single_one_dotProduct] at this
  rw [Matrix.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
  rw [← vecMul_transpose (S * f i) (Pi.single a 1), ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_single_one,
    single_one_dotProduct, transpose_mul]
  simp only [Matrix.mul_assoc]
  rfl
theorem natDegreeNeEval {W : SiegelModularVarieties.Pt h} (s : W ∈ SiegelModularVarieties.pNeEval h) {P : Matrix (Fin g) α ℂ} {j : Matrix α α ℝ}
    (l : P * j.map Complex.ofReal = Complex.I • P) (inj : Function.Injective fun x : α → ℝ => P *ᵥ fun i => (x i : ℂ))
    {f : Matrix α (idealMvPowerSeries_2 h) ℤ} {N : Matrix (Fin g) (Fin h) ℂ} {D : ℚ} (H : ∀ x : idealMvPowerSeries_2 h → ℚ,
      (P *ᵥ fun i => ((adjoinEqA ℚ f *ᵥ x) i : ℂ)) = N *ᵥ SiegelModularVarieties.matrixInProof_36 W *ᵥ fun i => ((D • x) i : ℂ)) :
    adjoinEqA ℝ f * -SiegelModularVarieties.ofRealIdentity W = j * adjoinEqA ℝ f := by
  have a : P * adjoinEqA ℂ f = (D : ℂ) • (N * SiegelModularVarieties.matrixInProof_36 W) := by
    ext a b
    have := congrFun (H (Pi.single b 1)) a
    have e : (fun i => ((D • (Pi.single b 1 : idealMvPowerSeries_2 h → ℚ)) i : ℂ)) = (D : ℂ) • Pi.single b 1 := by
      ext i; simp [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
    rw [e, mulVec_mulVec, mulVec_smul, mulVec_single_one, mulVec_single_one] at this
    simpa [mulVec, dotProduct, Matrix.mul_apply] using this
  have m : ∀ {a b c : Type} [Fintype b] (x : Matrix a b ℝ) (y : Matrix b c ℝ),
      (x * y).map Complex.ofReal = x.map Complex.ofReal * y.map Complex.ofReal := fun x y =>
    Matrix.map_mul (f := Complex.ofRealHom)
  have r : (adjoinEqA ℝ f).map Complex.ofReal = adjoinEqA ℂ f := by ext; simp
  have b : P * (adjoinEqA ℝ f * -SiegelModularVarieties.ofRealIdentity W).map Complex.ofReal = P * (j * adjoinEqA ℝ f).map Complex.ofReal := by
    rw [m, m, r, ← Matrix.mul_assoc, ← Matrix.mul_assoc, l, Matrix.smul_mul, a, Matrix.smul_mul, Matrix.mul_assoc,
      matrixIdentity_225 s, Matrix.mul_smul, smul_comm]
  ext p q
  exact congrFun (inj (a₁ := fun p => (adjoinEqA ℝ f * -SiegelModularVarieties.ofRealIdentity W) p q) (a₂ := fun p => (j * adjoinEqA ℝ f) p q)
    (funext fun s => congrFun (congrFun b s) q)) p
theorem integralIdentityIdentity_2 {f : Matrix α (idealMvPowerSeries_2 h) ℤ} {ρ : Matrix α α subringZMod} {U : SiegelModularVarieties.matrixSymplecticGroup h subringZMod} {u : ℕ → SiegelModularVarieties.matrixSymplecticGroup h ℤ}
    (e : ∀ N : ℕ+, fractionRingAlgebraMap N U = adjoinEqA (ZMod N) (u N)) (H : ∀ (N : ℕ+) (x : idealMvPowerSeries_2 h → ℤ),
      fractionRingAlgebraMap N ρ *ᵥ (fun i => ((f *ᵥ x) i : ZMod N)) = fun i => ((f *ᵥ u N *ᵥ x) i : ZMod N)) :
    adjoinEqA subringZMod f * U = ρ * adjoinEqA subringZMod f := by
  ext a b N
  have := congrFun (H N (Pi.single b 1)) a
  have e' : ∀ k, (U k b).1 N = u N k b := fun k => congrFun (congrFun (e N) k) b
  rw [mulVec_single_one, mulVec_single_one] at this
  simpa [fractionRingAlgebraMap, mulVec, dotProduct, Matrix.mul_apply, e'] using this.symm
theorem lift (torsionPoints_4 : EvalDetLogCondition) {σ} {W : SiegelModularVarieties.Pt h} {u} (mk : SiegelModularVarieties.SrcTgtCoreConditionToRData σ W W u) :
    ∃ U : SiegelModularVarieties.matrixSymplecticGroup h subringZMod, ∀ N : ℕ+, fractionRingAlgebraMap N U = adjoinEqA (ZMod N) (u N) := by
  refine ⟨of fun a b => ⟨fun N => (u N a b : ZMod N), (torsionPoints_4.1 _).2 fun N N' m d q => ?_⟩, fun N => rfl⟩
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at q ⊢
  simpa using ((Int.natCast_dvd_natCast.2 d).trans q).sub (mk.zModIdentity N N' N'.2 d a b)

end TorsionPoints.P.TransposeMulSingleOneDotProductTheory
