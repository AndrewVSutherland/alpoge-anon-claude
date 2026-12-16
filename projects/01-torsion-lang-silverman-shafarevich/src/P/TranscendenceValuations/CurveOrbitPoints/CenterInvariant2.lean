import P.TranscendenceValuations.CurveOrbitPoints.ToMvPolynomialMulSinglePow
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace ProjectiveDynamics.submoduleBinaryPolynomial
open MvPolynomial IntermediateField FunctionFieldHeights Matrix ProjectiveDynamics.CurveOrbitUltraproduct
open ProjectiveDynamics.W (aevalEquivEqMinpoly mapBindMvPolynomialEq subalgebraCondition_2 evalIdentity_51 aevalIdentity_51 toAffinePoint algebraMapIdentity_11)
noncomputable section
variable {κ K W : Type} [Field κ] [IsAlgClosed κ] [CharZero κ] [Field K] [IsAlgClosed K] [CharZero K] [Field W]
  [IsAlgClosed W] [CharZero W] [Algebra κ K] [Algebra K W] [Algebra κ W] [IsScalarTower κ K W]
  {f g : EncPrimrecCondition κ 2} {b m m' e : ℕ} {ι ι' : Fin 3 → addSubmonoidInProof K 1} {q q' : addSubmonoidInProof K 2} {t : Fin 2 → W} {x x' : Fin 3 → W}

def AevalNormCondition (J : (Fin 2 → W) → Fin 3 → W) (H : addSubmonoidInProof κ 2) : Prop := ∀ s i, s i = 0 → aeval (J s) H = 0
set_option maxHeartbeats 800000 in
theorem centerInvariant (I : IdealValuationSubringCondition) (B : SpanAdjoinCondition) (d2 : 2 ≤ f.d) (p : PrImpl m ι q) (w : submoduleInProof_12 f b ι) (p' : PrImpl m' ι' q') (l : ℕ) (e0 : 0 < e)
    (k : ∀ s : Fin 2 → W, (f.pow l).eNNRealIdentity (mvPolynomialEqAeval ι s) = mvPolynomialEqAeval ι' (s ^ e)) (ht : AlgebraicIndependent K t) {u : Fin 2 → W}
    (hu : u ^ e = t) (θ : W →ₐ[κ] W) (bi : Function.Bijective θ)
    (d : aevalEquivEqMinpoly θ (map (algebraMap K W) q) ∣ up W (f.pow l) (map (algebraMap K W) q))
    (hx : (f.pow l).eNNRealIdentity (θ ∘ mvPolynomialEqAeval ι t) = mvPolynomialEqAeval ι t) : ∃ j : Fin 3 → addSubmonoidInProof W 1, (∀ s : Fin 2 → W, (f.pow l).eNNRealIdentity (mvPolynomialEqAeval j s) = mvPolynomialEqAeval ι (s ^ e)) ∧
      mvPolynomialEqAeval j u = θ ∘ mvPolynomialEqAeval ι t ∧ ∀ H : addSubmonoidInProof κ 2, AevalNormCondition (W := W) (mvPolynomialEqAeval j) H ↔ AevalNormCondition (W := W) (mvPolynomialEqAeval ι) H := by
  obtain ⟨β, hβ⟩ : ∃ β, β = (θ : W →+* W).comp (algebraMap K W) := ⟨_, rfl⟩
  have evalEqSuccAbove : ∀ (ι : Fin 3 → addSubmonoidInProof K 1) (s : Fin 2 → W), mvPolynomialEqAeval (fun i => map β (ι i)) (θ ∘ s) = θ ∘ mvPolynomialEqAeval ι s := fun ι s =>
    funext fun i => (eval_map _ _ _).trans (hβ ▸ (eval₂_comp_left (θ : W →+* W) _ s _).symm)
  have sj : ∀ s : Fin 2 → W, ∃ s', θ ∘ s' = s := bi.2.comp_left
  have finrankEqSubmodule : ∀ s : Fin 2 → W, θ ∘ (s ^ e) = (θ ∘ s) ^ e := fun s => funext fun i => map_pow θ (s i) e
  have evalIdentity : ∀ (F : Fin 3 → addSubmonoidInProof W 1) (G : addSubmonoidInProof W 2) x, eval x (bind₁ F G) = eval (mvPolynomialEqAeval F x) G := fun F G x => aeval_bind₁ x F G
  have P0 := (B K m ι q p).2.2.2.1 W
  have colIdentityMemValuationSubring : PrImpl m' (fun i => map β (ι' i)) (map β q') := by
    have := (B K m' ι' q' p').2.2.2.1
    exact @this W _ _ β.toAlgebra
  have z : bind₁ (fun i => map β (ι' i)) (map (algebraMap K W) q) = 0 := MvPolynomial.funext fun s => by
    obtain ⟨s, rfl⟩ := sj s
    obtain ⟨r, rfl⟩ := pNeNatDegree e0 s
    obtain ⟨c, d⟩ := d
    rw [evalIdentity, evalEqSuccAbove, ← k, ← rootCompAevalApplyEq, ← aevalIdentity_51, d, map_mul, evalIdentity_51, on p, map_zero, map_zero, zero_mul]
  have as := colIdentityMemValuationSubring.prime.associated_of_dvd P0.prime (((B W _ _ _ colIdentityMemValuationSubring).1 _ (natDegreeIdentity P0).1).1 z)
  obtain rfl : m' = m := (natDegreeIdentity colIdentityMemValuationSubring).2.symm.trans ((le_antisymm (totalDegree_le_of_dvd_of_isDomain as.dvd P0.prime.ne_zero)
    (totalDegree_le_of_dvd_of_isDomain as.symm.dvd colIdentityMemValuationSubring.prime.ne_zero)).trans (natDegreeIdentity P0).2)
  obtain ⟨M, M0, hM⟩ := (B W _ _ _ P0).2.2.1 _ ⟨⟨colIdentityMemValuationSubring.hom.1, P0.hom.2⟩, colIdentityMemValuationSubring.nz, P0.prime, z⟩
  simp only [algebraMapIdentity_96] at hM
  obtain ⟨n, ζ, hZeroGe_4, hζ⟩ := mulSingleDistinct d2 w l e0 k
  obtain ⟨π, μ, hμ⟩ := mono I B w ht M0 (z := θ ∘ Pi.mulSingle 0 ζ) (fun c => hZeroGe_4 (by simpa using bi.1 c)) n fun s => by
    obtain ⟨s, rfl⟩ := sj s
    rw [← hM, ← hM, evalEqSuccAbove, rootCompAevalApplyEq, ← hζ 0, ← rootCompAevalApplyEq, ← evalEqSuccAbove]
    exact congrArg (fun y => (f.pow n).eNNRealIdentity (mvPolynomialEqAeval _ y)) (funext fun i => (map_mul θ (Pi.mulSingle (M := fun _ => W) 0 ζ i) (s i)).symm)
  have k' : ∀ s : Fin 2 → W, (f.pow l).eNNRealIdentity (mvPolynomialEqAeval (fun i => map β (ι i)) s) = mvPolynomialEqAeval ι (M *ᵥ s ^ e) := fun s => by
    obtain ⟨s, rfl⟩ := sj s
    rw [evalEqSuccAbove, rootCompAevalApplyEq, k, ← evalEqSuccAbove, hM, finrankEqSubmodule]
  rw [← evalEqSuccAbove, k'] at hx
  obtain ⟨Δ, hAevalGt, hΔ⟩ := inj (W := W) I B p
  have t0 : ∀ i, t i ≠ 0 := ht.ne_zero
  have u0 : ∀ i, u i ≠ 0 := fun i c => t0 i (by rw [← hu, Pi.pow_apply, c, zero_pow e0.ne'])
  obtain ⟨c, hc⟩ : ∃ c : W, M *ᵥ (θ ∘ t) ^ e = c • t := ⟨_ / t 0, funext (Fin.forall_fin_two.2
    ⟨(div_mul_cancel₀ _ (t0 0)).symm, by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, hΔ _ _ (mt (ht.eq_zero_of_aeval_eq_zero _) hAevalGt) hx,
        mul_div_cancel_right₀ _ (t0 0)]⟩)⟩
  obtain ⟨i, hi⟩ := not_forall.1 fun c => t0 0 (congrFun (P0.nz t c) 0)
  have c1 : c ^ m' = 1 := mul_right_cancel₀ (b := mvPolynomialEqAeval ι t i) (fun c => hi ((congrFun (algebraMapIdentity_96 ι t) i).trans c))
    ((congrFun ((depIdentityEq p.hom.1 c t).symm.trans (by rw [← hc, hx])) i).trans (one_mul _).symm)
  obtain ⟨a, ha⟩ : ∃ a : Fin 2 → W, ∀ i, a i * u (π.symm i) = θ (t i) := ⟨_, fun i => div_mul_cancel₀ _ (u0 _)⟩
  have a0 : ∀ i, a i ≠ 0 := fun i => left_ne_zero_of_mul ((ha i).trans_ne ((map_ne_zero θ).2 (t0 i)))
  have pj : ∀ s : Fin 2 → W, mvPolynomialEqAeval (fun i => bind₁ (fun k => C (a k) * X (π.symm k)) (map β (ι i))) s
      = mvPolynomialEqAeval (fun i => map β (ι i)) fun k => a k * s (π.symm k) := fun s => funext fun i =>
    (aeval_bind₁ s _ _).trans (by simp only [map_mul, aeval_X, aeval_C]; rfl)
  have polynomialMvPolynomial : ∀ (y : Fin 3 → W) (H : addSubmonoidInProof κ 2), aeval (θ ∘ y) H = 0 ↔ aeval y H = 0 := fun y H =>
    (comp_aeval_apply y θ H).congr_left.symm.trans (map_eq_zero θ)
  refine ⟨_, fun s => ?_, (pj u).trans ((congrArg _ (funext ha)).trans (evalEqSuccAbove ι t)), fun H => ⟨fun h s i z => ?_, fun h s i z => ?_⟩⟩
  · rw [pj, k', ← one_smul W (mvPolynomialEqAeval ι (s ^ e)), ← c1, ← depIdentityEq p.hom.1]
    refine congrArg _ (funext fun i => mul_right_cancel₀ (t0 i) ?_)
    have := congrFun hc i
    rw [hμ, Pi.pow_apply, Function.comp_apply, ← ha, π.symm_apply_apply, mul_pow, show u i ^ e = t i from congrFun hu i,
      Pi.smul_apply, smul_eq_mul] at this
    rw [hμ, Pi.pow_apply, π.symm_apply_apply, mul_pow, Pi.smul_apply, smul_eq_mul, Pi.pow_apply]
    linear_combination s i ^ e * this
  · have := h (fun k => θ (s (π k)) / a (π k)) (π.symm i) (by simp [z])
    rw [pj] at this
    simp only [π.apply_symm_apply, mul_div_cancel₀ _ (a0 _)] at this
    exact (polynomialMvPolynomial _ H).1 ((congrArg (aeval · H) (evalEqSuccAbove ι s)).symm.trans this)
  · obtain ⟨s', e'⟩ := sj fun k => a k * s (π.symm k)
    rw [pj, ← e', evalEqSuccAbove, polynomialMvPolynomial]
    exact h s' (π i) (by simpa [z] using congrFun e' (π i))

end
end ProjectiveDynamics.submoduleBinaryPolynomial
