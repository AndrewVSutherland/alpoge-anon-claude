module
public import P.ArithmeticVariants.EtaleCoordinateSystems.ArithmeticVariantsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.LogDerivativeLemmas.RenameSubfieldTheory
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives

namespace ArithmeticVariantsCondition_16

theorem evalEqAeval_8 {π ι A S : Type} [CommRing A] [CommRing S] (ψ : A →+* S) (c : π → A) (y : ι → S)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    eval₂ ψ y (aeval (Sum.elim (fun k => C (c k)) X) f) = aeval (Sum.elim (ψ ∘ c) y) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eq_intCast, map_intCast]
    exact map_intCast (eval₂Hom ψ y) a
  | add f g hf hg => simp [hf, hg]
  | mul_X f n hf => cases n <;> simp [hf]

theorem aevalIdentity_166 {π ι A S : Type} [CommRing A] [CommRing S] (ψ : A →+* S) (c : π → A)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    map ψ (aeval (Sum.elim (fun k => C (c k)) X) f) = aeval (Sum.elim (fun k => C (ψ (c k))) X) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f n hf => cases n <;> simp [hf]

theorem unfoldRingHomGt {ι R S : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S] (ψ : R →+* S)
    (T : Finset ι) (ρ : ι → MvPolynomial ι R) :
    mvPolynomialInProof_159 T (fun i => map ψ (ρ i)) = map ψ (mvPolynomialInProof_159 T ρ) := by
  unfold mvPolynomialInProof_159
  refine Eq.trans ?_ (RingHom.map_det (map ψ) _).symm
  congr 1
  funext i j
  exact pderiv_map

end ArithmeticVariantsCondition_16

open ArithmeticVariantsCondition_16 in
theorem hdownHlift : ArithmeticVariantsCondition_16 := by
  intro hdetImpl hdownImpl hlift K F π ι _ _ _ _ _ z p T ρ x hp hclos het
  classical
  let c : π → z.A := fun k => ⟨p k, hp k⟩
  let mvPolynomialAeval_75 : ι → MvPolynomial ι z.A := fun i => aeval (Sum.elim (fun k => C (c k)) X) (ρ i)
  have hvalImpl : (fun k => C (z.φ (c k))) = fun k => (C ((z.val ∘ p) k) : MvPolynomial ι F) := by
    funext k
    simp [c, PointImpl.val, hp k]
  have hmapImpl : (fun i => map z.φ (mvPolynomialAeval_75 i)) = fun i => TopologicalSpaceENNRealCondition.subst (z.val ∘ p) (ρ i) := by
    funext i
    simp only [mvPolynomialAeval_75, aevalIdentity_166, hvalImpl, TopologicalSpaceENNRealCondition.subst]
  have hComapAlgebraMap : ∀ f : MvPolynomial ι z.A, aeval x (map z.φ f) = eval₂ z.φ x f := by
    intro f
    simp [aeval_def, eval₂_map]
  have heval : ∀ i, eval₂ z.φ x (mvPolynomialAeval_75 i) = aeval x (TopologicalSpaceENNRealCondition.subst (z.val ∘ p) (ρ i)) := by
    intro i
    rw [← congrFun hmapImpl i, hComapAlgebraMap]
  set P := RingHom.ker (eval₂Hom z.φ x) with hP
  have hPprime : P.IsPrime := RingHom.ker_isPrime _
  have hmem : ∀ i ∉ T, mvPolynomialAeval_75 i ∈ P := by
    intro i hi
    rw [hP, RingHom.mem_ker, coe_eval₂Hom, heval i]
    exact het.1 i hi
  have hjacImpl : mvPolynomialInProof_159 T mvPolynomialAeval_75 ∉ P := by
    intro h
    rw [hP, RingHom.mem_ker, coe_eval₂Hom, ← hComapAlgebraMap, ← unfoldRingHomGt, hmapImpl] at h
    exact hdetImpl ι F F T _ x het h
  obtain ⟨q, hq, hqPImpl, hNormIdentity_4, hLogLePow_13⟩ := hdownImpl ι z.A T mvPolynomialAeval_75 P hPprime hmem hjacImpl
  obtain ⟨K', _, _, x', z', hloc, hA, hx, hzeroImpl, hind, hadj⟩ := hlift K F ι z T x q hq hclos hqPImpl hLogLePow_13
  refine ⟨K', inferInstance, inferInstance, x', z', hloc, hA, hx, fun i hi => ?_, hind, hadj⟩
  have h := hzeroImpl (mvPolynomialAeval_75 i) (hNormIdentity_4 i hi)
  rwa [evalEqAeval_8] at h

end Arithmetic.Variants.LogDerivativeLemmas.RenameSubfieldTheory
