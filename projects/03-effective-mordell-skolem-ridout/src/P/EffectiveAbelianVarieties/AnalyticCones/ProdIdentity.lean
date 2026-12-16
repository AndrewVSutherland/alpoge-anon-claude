import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SpecMap
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AlgebraicNumbers2
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.IsOpenEmbeddingAway

open AlgebraicNumberSetting AllData ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix Module
noncomputable section
namespace ThetaConstants.repEqZero

variable {K M : snocLast} {A B C : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g : ℕ} {π : ZmultiplesCarrier (Fin g) →+ AllData.MatrixMvPolynomialMatrixZeroLocus A}
variable {l : ℕ}

theorem prodIdentity_92 {n n' ι : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype ι]
    {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ} {φ : ι → ZmultiplesCarrier n →ₗ[ℚ] ZmultiplesCarrier n'} {N : ℕ} (h : subsemiringDep Ω Ω' φ N)
    (mvPowerSeriesPderiv : subringMvPolynomial Ω) (isSymmInProof_34 : subringMvPolynomial Ω') : ∃ T : ι → V n → V n', (∀ i a, T i (existsEncArr a) = existsEncArr (φ i a)) ∧
      ∀ F, OpensDifferentiableAtToMulData Ω' 1 F → OpensDifferentiableAtToMulData Ω 1 (fun a => ∏ i, F (T i a)) ∧ ∀ w, (∀ i, algebraicIndependentEqZero 1 (existsEncArr (φ i w)) F = F) →
        algebraicIndependentEqZero 1 (existsEncArr w) (fun a => ∏ i, F (T i a)) = fun a => ∏ i, F (T i a) := by
  choose T hT using fun i => existsBasisFunProd (φ i)
  choose A hA using h.lin
  have s : ∀ x y, ∑ i, sym (T i x) (T i y) = sym x y := fun x y => denseRangeInProof_3.induction_on₂
    (p := fun x y => ∑ i, sym (T i x) (T i y) = sym x y)
    (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => by
      simp only [hT, symIdentity_11]
      exact_mod_cast h.sum a b) x y
  refine ⟨fun i => T i, hT, fun u hu => ⟨OpensDifferentiableAtToMulData.inlMemInr mvPowerSeriesPderiv (l := fun _ => 1) (fun _ => isSymmInProof_34)
    (fun _ => hu) (fun i => (T i).toLinearMap) A (fun i x => denseRangeInProof_3.induction_on
      (p := fun x => mapsToIdentity Ω' (T i x) = A i *ᵥ mapsToIdentity Ω x) x
      (isClosed_eq (by unfold ThetaCharacteristics.K.mapsToIdentity ofRealIdentity; fun_prop) (by unfold ThetaCharacteristics.K.mapsToIdentity ofRealIdentity; fun_prop)) fun a => by
        rw [hT, hA]) (by simpa using s), fun w hw => funext fun x => ?_⟩⟩
  rw [ThetaCharacteristics.K.algebraicIndependentEqZero, ← s, Complex.ofReal_sum, Finset.mul_sum,
    show ∀ f : ι → ℂ, ex (∑ i, f i) = ∏ i, ex (f i) from fun f => by
      rw [ex, Finset.mul_sum, Complex.exp_sum]; rfl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  beta_reduce
  rw [map_add, hT]
  exact congrFun (hw i) _

end ThetaConstants.repEqZero

end
