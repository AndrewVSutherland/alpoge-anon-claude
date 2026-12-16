import P.PadicFrobeniusMethod.WeightSupportedMatrices.AlgebIdentity
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.ConstantCoeffPowerSeries
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubring
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.hInlGt
open Matrix FrobeniusMatrices MvPowerSeries
theorem matrixSubring_14 (hP : MvPolynomialTopCondition_42) (hO : MvPolynomialTopCondition_82) (hH : MvPolynomialTopCondition_76) : MvPolynomialSubringCondition_6 := fun c₀ s => by
  obtain ⟨c1, -, h1⟩ := hP _ _ s.H s.hH.1
  obtain ⟨c2, -, h2⟩ := hO _ _ s.H s.hH.1
  obtain ⟨c3Impl, -, h3⟩ := hH s
  obtain ⟨ofNatCond, c0, h4⟩ := matrixSubring_2 s.hH.1
  refine ⟨c1 + c2 + c3Impl + ofNatCond + s.s.N * (s.s.N * (3 * c₀)), by omega, ?_⟩
  rintro p e rfl hc r Λ N b h h' G G' Γ ⟨G₀, G₀', γ, -, -, -, pr, ar, u, u'⟩
  have hp := e.v.hp.1
  have w := finsuppLeN e.tosubmoduleInProof_7
  have W := r.finrankEqSubmodule.1.1
  obtain ⟨O, natDegreeEqQ, valuationBound, sat⟩ := r.ringHomDFunLike
  replace h1 := h1 Λ p e.μ hp (by omega) w
  have a := ((h1 _ _ N G₀ G₀' γ W pr).2.2 1 r.φ₁ G G' Γ r.finrankEqSubmodule.1 ar).1
  have a' : Pair p e.H e.μ Λ r.φ N (G.map r.ι) (G'.map r.ι) (Γ.map r.ι) := ⟨⟨comapIdentity_4 a.wn.1 _, comapIdentity_4 a.wn.2 _⟩, mvPolynomialInProof_73 a.up _, mvPolynomialInProof_41 a.mvPolynomialNeAeval _ r.finrankEqSubmodule.2.1⟩
  have un : ∀ G : FlipCondition _ (SubmoduleSystemMatrixCondition 1 e.W), ¬ (p : SubmoduleSystemMatrixCondition 1 e.W) ∣ coeffEqSum e.H e.μ G → IsUnit (coeffEqSum e.H e.μ (G.map r.ι)) := fun G u =>
    isUnitInProof_30 valuationBound ((Ideal.span_singleton_le_iff_mem _).2 (arithmeticEqMvPolynomial O)) fun t => u (sat _ ((Ideal.mem_span_singleton.1 t).trans (r.ι.map_det _).symm.dvd))
  obtain ⟨Z, z, F⟩ := h2 Λ p e.μ hp (by omega) w r.O r.φ N _ _ _ O natDegreeEqQ
    (fun a h => Ideal.mem_span_singleton.1 (valuationBound.isPrime.mem_of_pow_mem p (Ideal.mem_span_singleton.2 h))) a' (un G u) (un G' u')
  have up := (h1 _ _ N _ _ _ O a').1.up
  rw [succMatrixEq r.finrankEqSubmodule.2.1] at F up
  obtain ⟨⟨k, q1Impl⟩, q2Impl⟩ := valuationEqOne_2 r.ι (((h4 p e.μ hp (by omega) w).2 _ _ W.2 (Ideal.mem_span_singleton_self _)).map C) O.1
    (fun i e => z i (right_ne_zero_of_mul e)) F up
  obtain ⟨a, s, e1, e2, e3Impl⟩ := val r.ι sat O.1 (fun t => valuationBound.ne_top (Ideal.span_singleton_eq_top.2 t)) q1Impl
  obtain ⟨j, hj⟩ := not_forall.1 fun t => e2 ((map_natCast C p).symm.dvd.trans (mvPowerSeriesIff.2 t))
  refine ⟨j, ⟨Z, z, F, fun i => (h3 p e rfl (by omega) r).2 s j (Z i) hj (e3Impl _ (q2Impl i)) j le_rfl⟩, fun d1 d2 => ?_⟩
  have := detIdentity_25 (matrixInProof_40 e.H e.μ e.W) (matrixIdentity_640 e.H e.μ (C : e.W →+* SubmoduleSystemMatrixCondition 1 e.W)) (matrixAdjugate (matrixInProof_497 (polynomialRingHomExtEq r.finrankEqSubmodule.1.2.2.1 r.finrankEqSubmodule.1.2.2.2) hp.two_le (submonoidCharZero r.φ₁ G) rfl (fun _ => rfl)
    (fun i j => botIffIntermediateField.2 (d1 i j)) (fun i j => botIffIntermediateField.2 (d2 i j)) N))
  refine (curBound W.1 (Eq.mp (congrArg (matrixInProof_16 _) e1) this) hj).trans ?_
  rw [← mul_assoc, ← mul_assoc, mul_assoc e.s.N]
  exact Nat.mul_le_mul_right _ le_add_self
end PureShimura.PadicFrobenius.hInlGt
