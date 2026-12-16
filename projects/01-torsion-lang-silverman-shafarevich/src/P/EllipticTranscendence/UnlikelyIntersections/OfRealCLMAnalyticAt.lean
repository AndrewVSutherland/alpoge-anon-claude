import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.PhiPiecewise
import P.EllipticTranscendence.UnlikelyIntersections.ElimNoneElimSome
import P.EllipticTranscendence.UnlikelyIntersections.Derivation
import P.EllipticTranscendence.UnlikelyIntersections.ContinuousLinearMap

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularOptimalSubvarieties.B

open Filter Topology MvPolynomial
open UnlikelyIntersections.Z (subringInProof_2 IooCarrier)

noncomputable section

theorem aevalIdentity_408 {k F κ : Type} [Field k] [Field F] [Algebra k ℂ] [Algebra ℂ F] [Algebra k F]
    [IsScalarTower k ℂ F] [Fintype κ] (D : Derivation ℂ F F) (y : κ → F) (G : MvPolynomial κ k) :
    D (aeval y G) = ∑ j, aeval y (pderiv j G) * D (y j) := by
  classical
  induction G using MvPolynomial.induction_on with
  | C c => simp [IsScalarTower.algebraMap_apply k ℂ F]
  | add p q hp hq => simp [add_mul, Finset.sum_add_distrib, hp, hq]
  | mul_X p i hp =>
    simp only [pderiv_mul, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib, D.leibniz, hp, smul_eq_mul,
      Finset.mul_sum]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by ring
    · rw [Finset.sum_eq_single i (fun k _ hk => by simp [pderiv_X_of_ne hk.symm]) (by simp)]
      simp

def bindEqEval (s : IooCarrier) : subringInProof_2 →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : IooCarrier => ℂ) s).comp subringInProof_2.val

theorem iooCarrier_3 (s : IooCarrier) (f : subringInProof_2) : bindEqEval s f = (f : IooCarrier → ℂ) s := rfl

theorem fEqG_4 {f g : subringInProof_2} (h : ∀ s, bindEqEval s f = bindEqEval s g) : f = g := Subtype.ext (funext h)

theorem algebraMapNeZero_6 [IsDomain subringInProof_2] {f : subringInProof_2} (s : IooCarrier) (hs : bindEqEval s f ≠ 0) : algebraMap subringInProof_2 (FractionRing subringInProof_2) f ≠ 0 :=
  fun h => hs (by rw [(map_eq_zero_iff _ (IsFractionRing.injective subringInProof_2 (FractionRing subringInProof_2))).1 h, map_zero])

def subringInProof_301 (z : subringInProof_2) (hz : ∀ s, 0 < ((z : IooCarrier → ℂ) s).im) : subringInProof_2 := ⟨_, (UnlikelyIntersections.Z.e2MdifferentiableModularFormClass _ z.2 hz).1⟩
def subringInProof_216 (z : subringInProof_2) (hz : ∀ s, 0 < ((z : IooCarrier → ℂ) s).im) : subringInProof_2 := ⟨_, (UnlikelyIntersections.Z.e2MdifferentiableModularFormClass _ z.2 hz).2.1⟩
def ofRealCLMAnalyticAt_2 (z : subringInProof_2) (hz : ∀ s, 0 < ((z : IooCarrier → ℂ) s).im) : subringInProof_2 := ⟨_, (UnlikelyIntersections.Z.e2MdifferentiableModularFormClass _ z.2 hz).2.2.1⟩
def ofRealCLMAnalyticAt_3 (z : subringInProof_2) (hz : ∀ s, 0 < ((z : IooCarrier → ℂ) s).im) : subringInProof_2 := ⟨_, (UnlikelyIntersections.Z.e2MdifferentiableModularFormClass _ z.2 hz).2.2.2.1⟩
def ofRealCLMAnalyticAt : subringInProof_2 := ⟨fun s => ((s : ℝ) : ℂ), ⟨Complex.ofRealCLM, fun t _ => Complex.ofRealCLM.analyticAt t,
  fun t => (Complex.ofRealCLM_apply _).symm⟩⟩

theorem subringIdentity_28 (z : subringInProof_2) (hz : ∀ s, 0 < ((z : IooCarrier → ℂ) s).im) (s : IooCarrier) :
    bindEqEval s (subringInProof_301 z hz) = tA z s := rfl

theorem algebraMapIdentity_260 [IsDomain subringInProof_2] (D0Impl : Derivation ℂ (FractionRing subringInProof_2) (FractionRing subringInProof_2))
    (hD0 : ∀ f : subringInProof_2, ∃ g : subringInProof_2, (g : IooCarrier → ℂ) = UnlikelyIntersections.Z.vandermondeGtDet f ∧
      D0Impl (algebraMap subringInProof_2 (FractionRing subringInProof_2) f) = algebraMap subringInProof_2 (FractionRing subringInProof_2) g)
    (z : subringInProof_2) (hz : ∀ s, 0 < ((z : IooCarrier → ℂ) s).im) :
    D0Impl (algebraMap subringInProof_2 (FractionRing subringInProof_2) (subringInProof_216 z hz)) = D0Impl (algebraMap subringInProof_2 _ (subringInProof_301 z hz)) *
             (algebraMap subringInProof_2 (FractionRing subringInProof_2) (subringInProof_216 z hz) ^ 2 - algebraMap subringInProof_2 _ (ofRealCLMAnalyticAt_2 z hz)) ∧
      D0Impl (algebraMap subringInProof_2 (FractionRing subringInProof_2) (ofRealCLMAnalyticAt_2 z hz)) = D0Impl (algebraMap subringInProof_2 _ (subringInProof_301 z hz)) *
        (4 * (algebraMap subringInProof_2 (FractionRing subringInProof_2) (subringInProof_216 z hz) * algebraMap subringInProof_2 _ (ofRealCLMAnalyticAt_2 z hz) -
          algebraMap subringInProof_2 _ (ofRealCLMAnalyticAt_3 z hz))) ∧
      D0Impl (algebraMap subringInProof_2 (FractionRing subringInProof_2) (ofRealCLMAnalyticAt_3 z hz)) = D0Impl (algebraMap subringInProof_2 _ (subringInProof_301 z hz)) *
        (6 * (algebraMap subringInProof_2 (FractionRing subringInProof_2) (subringInProof_216 z hz) * algebraMap subringInProof_2 _ (ofRealCLMAnalyticAt_3 z hz) -
          algebraMap subringInProof_2 _ (ofRealCLMAnalyticAt_2 z hz) ^ 2)) := by
  have h5 := (UnlikelyIntersections.Z.e2MdifferentiableModularFormClass _ z.2 hz).2.2.2.2.1
  obtain ⟨gt, hgt, ht⟩ := hD0 (subringInProof_301 z hz)
  obtain ⟨gp, hgp, hp⟩ := hD0 (subringInProof_216 z hz)
  obtain ⟨algebraMapIffMul, hgq, hq⟩ := hD0 (ofRealCLMAnalyticAt_2 z hz)
  obtain ⟨grImpl, hgr, hr⟩ := hD0 (ofRealCLMAnalyticAt_3 z hz)
  rw [ht, hp, hq, hr]
  refine ⟨?_, ?_, ?_⟩
  · have e : gp = gt * (subringInProof_216 z hz ^ 2 - ofRealCLMAnalyticAt_2 z hz) := fEqG_4 fun s => by
      simp only [map_mul, map_sub, map_pow, iooCarrier_3]
      rw [congrFun hgp s, congrFun hgt s]
      exact (h5 s).1
    rw [e]; simp only [map_mul, map_sub, map_pow]
  · have e : algebraMapIffMul = gt * (4 * (subringInProof_216 z hz * ofRealCLMAnalyticAt_2 z hz - ofRealCLMAnalyticAt_3 z hz)) := fEqG_4 fun s => by
      simp only [map_mul, map_sub, map_ofNat, iooCarrier_3]
      rw [congrFun hgq s, congrFun hgt s]
      exact (h5 s).2.1
    rw [e]; simp only [map_mul, map_sub, map_ofNat]
  · have e : grImpl = gt * (6 * (subringInProof_216 z hz * ofRealCLMAnalyticAt_3 z hz - ofRealCLMAnalyticAt_2 z hz ^ 2)) := fEqG_4 fun s => by
      simp only [map_mul, map_sub, map_ofNat, map_pow, iooCarrier_3]
      rw [congrFun hgr s, congrFun hgt s]
      exact (h5 s).2.2.1
    rw [e]; simp only [map_mul, map_sub, map_ofNat, map_pow]

theorem algebraMapNeZero_16 [IsDomain subringInProof_2] (z : subringInProof_2) (hz : ∀ s, 0 < ((z : IooCarrier → ℂ) s).im) (s0 : IooCarrier) :
    algebraMap subringInProof_2 (FractionRing subringInProof_2) (ofRealCLMAnalyticAt_2 z hz) ^ 3 - algebraMap subringInProof_2 _ (ofRealCLMAnalyticAt_3 z hz) ^ 2 ≠ 0 := by
  rw [← map_pow, ← map_pow, ← map_sub]
  refine algebraMapNeZero_6 s0 ?_
  simp only [map_sub, map_pow]
  exact sub_ne_zero.2 ((UnlikelyIntersections.Z.e2MdifferentiableModularFormClass _ z.2 hz).2.2.2.2.1 s0).2.2.2.1

theorem algebraMapIdentity_13 [IsDomain subringInProof_2] (z : subringInProof_2) (hz : ∀ s, 0 < ((z : IooCarrier → ℂ) s).im) (s0 : IooCarrier) (padicAlgCl_2 : subringInProof_2)
    (iooCarrier_5 : ∀ s, (padicAlgCl_2 : IooCarrier → ℂ) s = UnlikelyIntersections.upperHalfPlaneOfComplex ((z : IooCarrier → ℂ) s)) :
    1728 * algebraMap subringInProof_2 (FractionRing subringInProof_2) (ofRealCLMAnalyticAt_2 z hz) ^ 3 /
      (algebraMap subringInProof_2 (FractionRing subringInProof_2) (ofRealCLMAnalyticAt_2 z hz) ^ 3 - algebraMap subringInProof_2 _ (ofRealCLMAnalyticAt_3 z hz) ^ 2) =
        algebraMap subringInProof_2 _ padicAlgCl_2 := by
  have hxj : 1728 * ofRealCLMAnalyticAt_2 z hz ^ 3 = padicAlgCl_2 * (ofRealCLMAnalyticAt_2 z hz ^ 3 - ofRealCLMAnalyticAt_3 z hz ^ 2) := fEqG_4 fun s => by
    simp only [map_mul, map_sub, map_pow, map_ofNat, iooCarrier_3, iooCarrier_5]
    have h4 := ((UnlikelyIntersections.Z.e2MdifferentiableModularFormClass _ z.2 hz).2.2.2.2.1 s).2.2.2.1
    have h5 := ((UnlikelyIntersections.Z.e2MdifferentiableModularFormClass _ z.2 hz).2.2.2.2.1 s).2.2.2.2
    simp only [UnlikelyIntersections.jInvariant] at h5
    exact (div_eq_iff (sub_ne_zero.2 h4)).1 h5
  rw [div_eq_iff (algebraMapNeZero_16 z hz s0)]
  have := congrArg (algebraMap subringInProof_2 (FractionRing subringInProof_2)) hxj
  simpa only [map_mul, map_sub, map_pow, map_ofNat] using this

end

end ModularOptimalSubvarieties.B
