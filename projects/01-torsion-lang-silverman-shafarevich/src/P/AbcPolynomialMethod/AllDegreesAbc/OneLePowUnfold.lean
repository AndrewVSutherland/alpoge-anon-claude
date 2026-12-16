import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticAllDegreesFormCondition2
import P.AbcPolynomialMethod.AllDegreesAbc.HaveICharP2
import P.AbcPolynomialMethod.AllDegreesAbc.HaveICharP

noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open Arithmetic.E.ConstantHAbcStatementCondition (ArithmeticCarrier ArithmeticCarrier_3 inrInProof aevalIff_5 traceEqMul subfieldInProof_16 mvPolynomialInProof_53 inrInl_9 haveICharP_3 finsuppEqOne_2)

private theorem coeffMemAdd {σ ι : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m k' : ℕ)
    (hk : 1 ≤ k') (r : Pt p σ (idealMvPowerSeries K fun _ : ι => m + 1)) (i : σ) :
    ((r i).coeff 0) ^ p ^ m ∈ submoduleInProof_15 p K (m + 1) k' r := by
  let v : elimInr (fun _ : σ => m + 1) := ⟨(i, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : idealMvPowerSeries K (fun _ : σ => m + 1)).support = {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have hdegImpl := finsuppEqOne_2 (σ := σ) p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (depIffSupport_3 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact hdegImpl.ge
  · refine (depIffSupport (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [hdegImpl]
    exact_mod_cast hk
  · simp only [AlgHom.toLinearMap_apply, map_pow, depEqCoeff]
    rfl

private theorem relativeLogHeightEqSubfield {ι κ : Type} (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime]
    (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (E : κ → ℕ) (j : Fin s) :
    evalWittVector_2 p n (relativeLogHeightImpl n k τ E ρ u) (Sum.inr ((j, ()), 1)) =
      subfieldInProof_16 (κ := Empty) (φ := Unit) (s := s) p n k τ Empty.elim (mvPolynomialInProof_138 u) (Sum.inr ((j, ()), 1)) := by
  simp [evalWittVector_2, relativeLogHeightImpl, subfieldInProof_16, mvPolynomialInProof_53]

theorem oneLePowUnfold : PrimeMvPolynomialCondition_23 := by
  intro ι κ _ _ n s k hn hk τ u p _ ρ E j
  refine ⟨?_, fun a G => ?_⟩
  · have hkH : 1 ≤ traceEqMul k := by
      have h8Impl := Nat.one_le_pow 8 k hk
      unfold traceEqMul
      omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using
      coeffMemAdd p (ResidueGeometry.PrimeFieldClosure p) m (traceEqMul k) hkH (evalWittVector_2 p (m + 1) (relativeLogHeightImpl (m + 1) k τ E ρ u))
        (Sum.inr ((j, ()), 1))
  · rw [relativeLogHeightEqSubfield]
    exact haveICharP_3 ι Empty Unit n s k hn τ Empty.elim (mvPolynomialInProof_138 u) p j () a G

end Arithmetic.AllDegreesForm.WeightedHomogenization
