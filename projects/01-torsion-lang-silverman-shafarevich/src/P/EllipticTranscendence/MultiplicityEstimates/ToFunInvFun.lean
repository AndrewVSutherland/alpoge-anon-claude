import Mathlib
import P.EllipticTranscendence.PeriodLattices.PeriodPairLattice
import P.EllipticTranscendence.MultiplicityEstimates.GeneralPosition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod.CoeProdEquivOfIsComplProdEquivOfIsTheory

open IsogenyEstimates.TranscendenceMethod IsogenyEstimates.TranscendenceMethod.Z

noncomputable section

def toFunInvFun_24 (J : Finset (Fin 4)) : subringMvPowerSeries_2 J ≃ₗ[ℂ] (J → ℂ) where
  toFun v := fun i => (v : Fin 4 → ℂ) i
  invFun g := ⟨fun i => if h : i ∈ J then g ⟨i, h⟩ else 0, fun i hi => dif_neg hi⟩
  map_add' v w := rfl
  map_smul' c v := rfl
  left_inv v := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ J
    · simp [hi]
    · simp [hi, v.2 i hi]
  right_inv g := by
    funext i
    simp [i.2]

theorem finrankEqCard_5 (J : Finset (Fin 4)) : Module.finrank ℂ (subringMvPowerSeries_2 J) = J.card := by
  rw [(toFunInvFun_24 J).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

theorem pMembership_30 (J : Finset (Fin 4)) (P : Submodule ℂ (Fin 4 → ℂ)) (hP : P ≤ subringMvPowerSeries_2 J) :
    ∃ u : Fin J.card → Fin 4 → ℂ, Module.finrank ℂ P ≤ J.card ∧ LinearIndependent ℂ u ∧
      (∀ j, u j ∈ subringMvPowerSeries_2 J) ∧ ∀ j : Fin J.card, (j : ℕ) < Module.finrank ℂ P → u j ∈ P := by
  set P' : Submodule ℂ (subringMvPowerSeries_2 J) := P.comap (subringMvPowerSeries_2 J).subtype with hP'
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl P'
  have ha : Module.finrank ℂ P' = Module.finrank ℂ P :=
    (Submodule.comapSubtypeEquivOfLe hP).finrank_eq
  let matrixInProof_86 := Module.finBasis ℂ P'
  let bQ := Module.finBasis ℂ Q
  let B := (matrixInProof_86.prod bQ).map (Submodule.prodEquivOfIsCompl P' Q hQ)
  have hab : Module.finrank ℂ P' + Module.finrank ℂ Q = J.card := by
    rw [← finrankEqCard_5 J, Module.finrank_eq_card_basis B]
    simp
  let B' := B.reindex (finSumFinEquiv.trans (finCongr hab))
  refine ⟨fun j => ((B' j : subringMvPowerSeries_2 J) : Fin 4 → ℂ), ?_, ?_, fun j => (B' j).2, ?_⟩
  · rw [← ha, ← hab]
    exact Nat.le_add_right _ _
  · exact B'.linearIndependent.map' (subringMvPowerSeries_2 J).subtype (Submodule.ker_subtype _)
  · intro j hj
    rw [← ha] at hj
    have hj' : (finSumFinEquiv.trans (finCongr hab)).symm j = Sum.inl ⟨j, hj⟩ := by
      rw [Equiv.symm_apply_eq]
      ext
      simp
    have hmem : (B' j : subringMvPowerSeries_2 J) ∈ P' := by
      simp only [B', Module.Basis.reindex_apply, hj', B, Module.Basis.map_apply, Module.Basis.prod_apply,
        Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply, Submodule.coe_prodEquivOfIsCompl',
        Submodule.coe_zero, add_zero]
      exact (matrixInProof_86 ⟨j, hj⟩).2
    exact hmem

end

end IsogenyEstimates.TranscendenceMethod.CoeProdEquivOfIsComplProdEquivOfIsTheory

namespace IsogenyEstimates.TranscendenceMethod.CoeProdEquivOfIsComplProdEquivOfIsTheory

open IsogenyEstimates.TranscendenceMethod IsogenyEstimates.TranscendenceMethod.Z

theorem projBound_2 {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (subringMvPowerSeries_2 J) V)
    (W : Submodule ℂ (Fin 4 → ℂ)) : W.map (proj h) ≤ subringMvPowerSeries_2 J := by
  rintro _ ⟨w, -, rfl⟩
  exact (Submodule.projectionOnto (subringMvPowerSeries_2 J) V h w).2

theorem projMembership {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (subringMvPowerSeries_2 J) V)
    (w : Fin 4 → ℂ) : proj h w ∈ subringMvPowerSeries_2 J :=
  (Submodule.projectionOnto (subringMvPowerSeries_2 J) V h w).2

theorem ringHomBound_11 (projectionOntoInProof_2 : AlgDerivCondition) {l : ℂ} (Λ : PeriodPairMatrixPrimData l) :
    idealAddSubmonoid_2 Λ ≤ RingHom.ker (MvPolynomial.aeval Λ.valuationBound_7) := by
  intro b hb
  rw [RingHom.mem_ker]
  exact projectionOntoInProof_2 l Λ _ (latticeConditionGt Λ) b hb

end IsogenyEstimates.TranscendenceMethod.CoeProdEquivOfIsComplProdEquivOfIsTheory

namespace IsogenyEstimates.TranscendenceMethod

open IsogenyEstimates.TranscendenceMethod.Z IsogenyEstimates.TranscendenceMethod.CoeProdEquivOfIsComplProdEquivOfIsTheory

theorem qIdentityRingHom : IsogenyEstimates.TranscendenceMethod.Z.PeriodPairCondition_2 := by
  intro projectionOntoInProof_3 projectionOntoInProof_2 projectionOntoInProof_4 projectionOntoInProof_9 projectionOntoInProof_7 projectionOntoInProof_6 projectionOntoInProof_5 projectionOntoInProof_8 hPowEqPowLePowRight_6 hPowEqPowMul_3 hinj haddImpl carrierInProof_18 l Λ D T hT F hF hdegImpl hvan hβ
  obtain ⟨r, -, p, hp, hIp, hpq, e, he, c, qIdentity⟩ :=
    projectionOntoInProof_3 (fun r => idealAddSubmonoid Λ F (r * ((144 * D) ^ 2 + 1))) (RingHom.ker (MvPolynomial.aeval Λ.valuationBound_7))
      (RingHom.ker_isPrime _)
      (fun r _ => supLeSupLeftIdealLe Λ F (Nat.mul_le_mul_right _ (Nat.le_succ r)))
      (by
        refine sup_le (ringHomBound_11 projectionOntoInProof_2 Λ) ?_
        rw [Ideal.span_le]
        rintro b ⟨κ, hκ, rfl⟩
        exact RingHom.mem_ker.mpr (hvan κ (hκ.trans_lt hT)))
  have hIr : idealAddSubmonoid Λ F (r * ((144 * D) ^ 2 + 1)) ≤ p :=
    (supLeSupLeftIdealLe Λ F (Nat.mul_le_mul_right _ (Nat.le_succ r))).trans hIp
  have hPBound_11 : idealAddSubmonoid_2 Λ ≤ p := le_sup_left.trans hIr
  have hFNotMemP : mvPolynomialAddSubmonoid F ∈ p :=
    hIp (Ideal.mem_sup_right (Ideal.subset_span ⟨fun _ => 0, by simp, rfl⟩))
  have hNeInProof : (ZsImpl Λ p).Nonempty :=
    ⟨fun i => Λ.periodPair_14 i / 2, latticeConditionGt Λ, fun b hb => RingHom.mem_ker.mp (hpq hb)⟩
  refine hPowEqPowMul_3 l Λ D (Stab Λ p) (projectionOntoInProof_4 l Λ p F hF hFNotMemP hNeInProof) hβ ?_
  intro J h Γ hΓ hdist
  obtain ⟨p1, hgen⟩ := projectionOntoInProof_6 l Λ p hp J Γ
  obtain ⟨u, hPowEqOne_2, hLinearIndependentIdentity_8, hPMembershipProjBound_2, hPMembershipProjBound⟩ := pMembership_30 J _ (projBound_2 h Λ.subgroupAdicCompletion)
  have hValuationIdentityIdentity_27 : ∀ γ ∈ Γ, γ ∈ subringMvPowerSeries_2 J := by
    intro γ hγ
    obtain ⟨la, -, rfl⟩ := hΓ γ hγ
    exact projMembership h la
  refine hPowEqPowLePowRight_6 hinj l Λ D ((144 * D) ^ 2 + 1) c (sig Λ h) J u Γ p1
    (addSubmonoidInProof_8 Λ F D (r * ((144 * D) ^ 2 + 1)) p J Γ p1) (Nat.le_add_left _ _) rfl hPowEqOne_2 hPMembershipProjBound_2 hLinearIndependentIdentity_8
    hValuationIdentityIdentity_27 hdist hgen.1 (fun γ hγ i hi => (hgen.2 i hi).1 γ hγ)
    (projectionOntoInProof_9 l Λ F D (r * ((144 * D) ^ 2 + 1)) p J Γ p1 hdegImpl) ?_
  intro γ hγ
  rw [projectionOntoInProof_7 haddImpl l Λ F D (r * ((144 * D) ^ 2 + 1)) p J Γ p1 u hdegImpl hPMembershipProjBound_2 hValuationIdentityIdentity_27 hgen γ hγ]
  exact ⟨fun f hf => projectionOntoInProof_5 l Λ F ((144 * D) ^ 2 + 1) r p J h Γ p1 u hIp hPMembershipProjBound hΓ γ hγ f hf,
    fun k => projectionOntoInProof_8 carrierInProof_18 hinj l Λ F (r * ((144 * D) ^ 2 + 1)) c p e J h Γ p1 u hp hPBound_11 hIr he qIdentity
      hNeInProof rfl hPMembershipProjBound_2 hLinearIndependentIdentity_8 hΓ hgen γ hγ k⟩

end IsogenyEstimates.TranscendenceMethod

namespace IsogenyEstimates.TranscendenceMethod.CoeProdEquivOfIsComplProdEquivOfIsTheory

open IsogenyEstimates.TranscendenceMethod IsogenyEstimates.TranscendenceMethod.U

theorem zNotMemLattice_5 (L : PeriodPair) (c z : ℂ) (h : toAffinePoint_17 L c (weierstrassCurve_5 L c) z ≠ 0) :
    z ∉ L.lattice ∧ (weierstrassCurve_5 L c).toAffine.Nonsingular (periodPairWeierstrassP_2 L c z) (periodPairDerivWeierstrassP L z) := by
  by_contra hc
  apply h
  simp only [toAffinePoint_17, dif_neg hc]

end IsogenyEstimates.TranscendenceMethod.CoeProdEquivOfIsComplProdEquivOfIsTheory

namespace IsogenyEstimates.TranscendenceMethod

open IsogenyEstimates.TranscendenceMethod.U IsogenyEstimates.TranscendenceMethod.CoeProdEquivOfIsComplProdEquivOfIsTheory WeierstrassCurve.Affine

theorem projectionOntoInProof (h : PeriodPairLatticeCondition_13) : IsogenyEstimates.TranscendenceMethod.Z.PeriodPairLatticeCondition_10 := h

theorem derivWeierstrassPSqPeriodPair (h : PeriodPairLatticeCondition_11) : IsogenyEstimates.TranscendenceMethod.Z.PeriodPairLatticeCondition_16 := by
  intro L x y hxy
  obtain ⟨z, hz, hx⟩ := h L x
  have hsq := L.derivWeierstrassP_sq z hz
  rw [hx] at hsq
  have hfac : (PeriodPair.derivWeierstrassP L z - y) * (PeriodPair.derivWeierstrassP L z + y) = 0 := by
    linear_combination hsq - hxy
  rcases mul_eq_zero.mp hfac with h1 | h1
  · exact ⟨z, hz, hx, by linear_combination h1⟩
  · refine ⟨-z, by simpa using hz, by rw [L.weierstrassP_neg, hx], ?_⟩
    rw [L.derivWeierstrassP_neg]
    linear_combination -h1

theorem keyInProof_4 (h : U2Impl) : IsogenyEstimates.TranscendenceMethod.Z.PeriodPairLatticeCondition_26 := by
  intro L a b ha hb hab hNeInProof
  obtain ⟨hMatrixNonneg_4, hkerImpl, -⟩ := h L 0
  have key := hMatrixNonneg_4 a b
  have Ha := zNotMemLattice_5 L 0 a (fun h0 => ha ((hkerImpl a).mp h0))
  have CoeffWeightedHomogeneousComponent := zNotMemLattice_5 L 0 b (fun h0 => hb ((hkerImpl b).mp h0))
  have Hab := zNotMemLattice_5 L 0 (a + b) (fun h0 => hab ((hkerImpl (a + b)).mp h0))
  have hx : periodPairWeierstrassP_2 L 0 a ≠ periodPairWeierstrassP_2 L 0 b := by simpa [periodPairWeierstrassP_2] using hNeInProof
  simp only [toAffinePoint_17, dif_pos Ha, dif_pos CoeffWeightedHomogeneousComponent, dif_pos Hab] at key
  rw [Point.add_of_X_ne hx] at key
  simp only [Point.some.injEq] at key
  have k1Impl := key.1
  rw [slope_of_X_ne hx] at k1Impl
  simp only [addX, periodPairWeierstrassP_2, periodPairDerivWeierstrassP, weierstrassCurve_5] at k1Impl
  have hd : PeriodPair.weierstrassP L a - PeriodPair.weierstrassP L b ≠ 0 := sub_ne_zero.mpr hNeInProof
  simp only [zero_div, sub_zero, zero_mul, add_zero] at k1Impl
  rw [k1Impl]
  field_simp
  ring

end IsogenyEstimates.TranscendenceMethod
