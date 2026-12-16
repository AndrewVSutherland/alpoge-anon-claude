module

public import P.Framework.PointHyperplaneModels.ModelAxioms.FpSpace

@[expose] public section

open Filter
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ContTwoTheory
variable {p : ℕ} [Fact p.Prime]

theorem addNeZero_3 : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (coordFunctional p 0) h
theorem addIdentity_239 : finsuppLinearCombination (e p 0 + e p 1) = coordFunctional p 0 + coordFunctional p 1 := by
  rw [addIdentity_67, finsuppLapplyIdentity_3, finsuppLapplyIdentity_3]
theorem addIdentityZMod : IsNonzeroFinitelySupported p (coordFunctional p 0 + coordFunctional p 1) :=
  addIdentity_239 (p := p) ▸ injectiveMono addNeZero_3
theorem addIdentity_188 : injectiveMono_2 (coordFunctional p 0 + coordFunctional p 1) = e p 0 + e p 1 :=
  addIdentity_239 (p := p) ▸ injectiveMonoEqU addNeZero_3
theorem iffSmulSmulInvMulCancel {c : ZMod p} (hc : c ≠ 0) {φ : FpDual p} : IsNonzeroFinitelySupported p (c • φ) ↔ IsNonzeroFinitelySupported p φ :=
  ⟨fun h => inv_smul_smul₀ hc φ ▸ h.smul (inv_ne_zero hc), fun h => h.smul hc⟩
theorem convLhsSmulNeZeroEq {c : ZMod p} (hc : c ≠ 0) {φ : FpDual p} (h : IsNonzeroFinitelySupported p φ) :
    injectiveMono_2 (c • φ) = c • injectiveMono_2 φ := by
  rw [← injectiveMonoEqU (smul_ne_zero hc (injectiveMonoNeZero h)), finsuppLapplyIfCongrEq, injectiveMonoIdentity_3 h]
theorem smulSomeEqIteEq (ι : ℕ ↪ ℕ) (c : ZMod p) (φ : FpDual p) : finsuppLcomapDomain ι (c • φ) = c • finsuppLcomapDomain ι φ := rfl

theorem valueNeZero_90 {v : FpSpace p} (hvImpl : v ≠ 0) : ∃ i, coordFunctional p i v ≠ 0 :=
  not_forall.1 fun h => hvImpl (Finsupp.ext h)

theorem valueNeZero_148 {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) : ∃ v, φ v ≠ 0 :=
  not_forall.1 fun h => hφ.1 (LinearMap.ext h)

theorem algebraMapMemCardIdentity {v : FpSpace p} {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) (h : φ v ≠ 0) :
    ∃ g : eventuallyFixingGL p, g.1 (e p 0) = v ∧ toLinearMapOnePoint g (coordFunctional p 0) = (φ v)⁻¹ • φ := by
  obtain ⟨g, hg⟩ := eventuallyFixingGL.derivationIdentity (n := 1) (fun _ => v) (fun _ => (φ v)⁻¹ • φ)
    (fun _ => hφ.smul (inv_ne_zero h)) (fun i j => by simp [Subsingleton.elim i j, h])
  exact ⟨g, hg 0⟩

theorem iciBound (ι : ℕ ↪ ℕ) : ∃ g : eventuallyFixingGL p,
    (∀ v ∈ [e p 0, e p 1, e p 0 + e p 1], g.1 v = zMod_14 ι v) ∧
    ∀ φ ∈ [coordFunctional p 0, coordFunctional p 1, coordFunctional p 0 + coordFunctional p 1], toLinearMapOnePoint g φ = finsuppLcomapDomain ι φ := by
  obtain ⟨g, hg⟩ := eventuallyFixingGL.derivationIdentity (n := 2) (fun i => e p (ι i)) (fun i => coordFunctional p (ι i))
    (fun _ => eventuallyGtAtTopMono _) (fun i j => by simp [Fin.val_inj])
  have h0 := hg 0
  have h1 := hg 1
  simp at h0 h1
  have a := h0.2.trans (finsuppLapplyIdentity ι 0).symm
  have b := h1.2.trans (finsuppLapplyIdentity ι 1).symm
  refine ⟨g, by simp [h0, h1], by simp [a, b]; exact congrArg₂ (· + ·) a b⟩

def matrixGeneralLinearGroup (p : ℕ) [Fact p.Prime] : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) :=
  .mkOfDetNeZero !![0, -1; 1, 0] (by simp)
theorem onePointEqZMod : matrixGeneralLinearGroup p • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) := by
  simp [OnePoint.smul_infty_eq_ite, matrixGeneralLinearGroup]
theorem zModEqOnePoint_2 : matrixGeneralLinearGroup p • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty := by
  simp [OnePoint.smul_some_eq_ite, matrixGeneralLinearGroup]
theorem onePointEqZMod_2 {s : ZMod p} (hs : s ≠ 0) :
    matrixGeneralLinearGroup p • (s : OnePoint (ZMod p)) = (-s⁻¹ : ZMod p) := by
  simp [OnePoint.smul_some_eq_ite, matrixGeneralLinearGroup, hs, neg_div]

theorem zModDistinct_2 (s : OnePoint (ZMod p)) :
    (∃ c : ZMod p, c ≠ 0 ∧ finsuppLinearCombination (pointVector s) = c • pointCovector (matrixGeneralLinearGroup p • s)) ∧
      ∃ c : ZMod p, c ≠ 0 ∧ pointCovector s = finsuppLinearCombination (c • pointVector (matrixGeneralLinearGroup p • s)) := by
  induction s using OnePoint.rec with
  | infty => exact ⟨⟨-1, by simp, by simp [onePointEqZMod, pointVector, pointCovector]⟩, 1, one_ne_zero, by
      simp [onePointEqZMod, pointVector, pointCovector]⟩
  | coe s =>
    rcases eq_or_ne s 0 with rfl | hs
    · exact ⟨⟨1, one_ne_zero, by simp [zModEqOnePoint_2, pointVector, pointCovector]⟩, -1, by simp,
        by simpa [zModEqOnePoint_2, pointVector, pointCovector] using (finsuppLapplyIfCongrEq (-1) (e p 1)).symm⟩
    · refine ⟨⟨-s, neg_ne_zero.2 hs, ?_⟩, s, hs, ?_⟩ <;>
        simp only [onePointEqZMod_2 hs, pointVector, pointCovector, addIdentity_67, finsuppLapplyIfCongrEq, finsuppLapplyIdentity_3, smul_add,
          smul_sub, smul_smul] <;> field_simp <;> module

end ArithmeticProofFramework.ResidueGeometry.ContTwoTheory
