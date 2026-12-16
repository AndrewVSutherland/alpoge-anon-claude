import Mathlib
import P.EllipticTranscendence.MultiplicityEstimates.Submodule

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod.MvPowerSeriesMaxSynthPendingDepthTheory

open MvPowerSeries IsogenyEstimates.TranscendenceMethod IsogenyEstimates.TranscendenceMethod.Z IsogenyEstimates.TranscendenceMethod.MaxSynthPendingDepthCodisjointIffTheory IsogenyEstimates.TranscendenceMethod.DerivWeierstrassPSqDerivTheory

noncomputable section

theorem sumIdentity_637 {m : ℕ} (u : Fin m → Fin 4 → ℂ) (hli : LinearIndependent ℂ u) (t : Fin m → ℂ) :
    ∃ d : Fin 4 → ℂ, ∀ k, ∑ i, u k i * d i = t k := by
  set U : Matrix (Fin m) (Fin 4) ℂ := Matrix.of u with hU
  have hrank : U.rank = m := by
    rw [Matrix.rank_eq_finrank_span_row]
    have : Set.range U.row = Set.range u := rfl
    rw [this, finrank_span_eq_card hli, Fintype.card_fin]
  have htop : LinearMap.range U.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact hrank
  obtain ⟨d, hd⟩ := LinearMap.range_eq_top.mp htop t
  refine ⟨d, fun k => ?_⟩
  have := congrFun hd k
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, U] using this

variable {l : ℂ} (Λ : PeriodPairMatrixPrimData l) {m : ℕ}

theorem coeffEqPeriodPair (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (i : Fin 4) (k : Fin m) (c : ℂ) :
    coeff (Finsupp.single k 1) (polynomialInProof_2 Λ u w (nodeInProof i - MvPolynomial.C c)) =
      u k i * PeriodPair.derivWeierstrassP (Λ.detEqFromCols i) (w i) := by
  rw [coeffEqMvPolynomial_7, map_sub, mulIdentity_247, show (MvPolynomial.C c : addSubmonoidInProof) = algebraMap ℂ addSubmonoidInProof c from rfl,
    Derivation.map_algebraMap, sub_zero, map_smul, map_mul, eisensteinSeriesUpperHalfPlane, MvPolynomial.aeval_X, natAddIdentity_3]
  simp only [PeriodPairMatrixPrimData.derivWeierstrassPInProof, smul_eq_mul, map_ofNat]
  ring

theorem constantCoeffEqZero_11 (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (i : Fin 4) :
    constantCoeff (polynomialInProof_2 Λ u w (nodeInProof i - MvPolynomial.C (Λ.inlEqValueNonpos i (w i)))) = 0 := by
  rw [constantCoeffEqMvPolynomial, map_sub, nodeInProof, MvPolynomial.aeval_X, castAddIdentity, MvPolynomial.aeval_C]
  simp

theorem sumMemMvPolynomial (hinj : PeriodPairLatticeCondition_10) (J : Finset (Fin 4)) (u : Fin m → Fin 4 → ℂ)
    (hu : ∀ j, u j ∈ subringMvPowerSeries_2 J) (hli : LinearIndependent ℂ u) (w : Fin 4 → ℂ)
    (hw : ∀ i ∈ J, 2 * w i ∉ (Λ.detEqFromCols i).lattice) :
    ∀ r ∈ idealMvPowerSeries_4 m, ∃ c : Fin 4 → ℂ,
      r - ∑ i ∈ J, c i • polynomialInProof_2 Λ u w (nodeInProof i - MvPolynomial.C (Λ.inlEqValueNonpos i (w i))) ∈ idealMvPowerSeries_4 m ^ 2 := by
  intro r hr
  obtain ⟨d, hd⟩ := sumIdentity_637 u hli (fun k => coeff (Finsupp.single k 1) r)
  refine ⟨fun i => d i / PeriodPair.derivWeierstrassP (Λ.detEqFromCols i) (w i), fMemPow_2 _ ?_ ?_⟩
  · have hz : ∀ (c : ℂ) (i : Fin 4),
        constantCoeff (c • polynomialInProof_2 Λ u w (nodeInProof i - MvPolynomial.C (Λ.inlEqValueNonpos i (w i)))) = 0 := fun c i => by
      rw [smul_eq_C_mul, map_mul, constantCoeffEqZero_11, mul_zero]
    rw [map_sub, map_sum]
    simp only [hz, Finset.sum_const_zero, sub_zero]
    exact hr
  · intro k
    rw [map_sub, map_sum]
    simp only [coeff_smul, coeffEqPeriodPair]
    have h1 : ∑ i ∈ J, d i / PeriodPair.derivWeierstrassP (Λ.detEqFromCols i) (w i) *
        (u k i * PeriodPair.derivWeierstrassP (Λ.detEqFromCols i) (w i)) = ∑ i ∈ J, u k i * d i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have := periodPairNeZero_5 hinj _ _ (hw i hi)
      field_simp
    have h2 : ∑ i ∈ J, u k i * d i = ∑ i, u k i * d i := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      rw [hu k i hi, zero_mul]
    rw [h1, h2, hd k, sub_self]

theorem submoduleMembership_152 (hinj : PeriodPairLatticeCondition_10) (J : Finset (Fin 4)) (u : Fin m → Fin 4 → ℂ)
    (hu : ∀ j, u j ∈ subringMvPowerSeries_2 J) (hli : LinearIndependent ℂ u) (w : Fin 4 → ℂ)
    (hw : ∀ i ∈ J, 2 * w i ∉ (Λ.detEqFromCols i).lattice) :
    ∀ (n : ℕ) (f : MvPowerSeries (Fin m) ℂ), ∃ q ∈ submoduleInProof J (2 * n), f - polynomialInProof_2 Λ u w q ∈ idealMvPowerSeries_4 m ^ n :=
  powMembership_26 (polynomialInProof_2 Λ u w) (polynomialIdentity_30 Λ u w) (submoduleInProof J) (addSubmonoidMemSubmodule J) (monotoneSubmodule_4 J) (mulMemSubmodule_7 J) J
    (fun i => nodeInProof i - MvPolynomial.C (Λ.inlEqValueNonpos i (w i)))
    (fun i hi => Submodule.sub_mem _ (submoduleMembership_112 J i hi) (mvPolynomialMemSubmodule_4 J 2 _))
    (fun i _ => RingHom.mem_ker.mpr (constantCoeffEqZero_11 Λ u w i))
    (sumMemMvPolynomial Λ hinj J u hu hli w hw)

theorem powMembership_45 (hinj : PeriodPairLatticeCondition_10) (J : Finset (Fin 4)) (u : Fin m → Fin 4 → ℂ)
    (hu : ∀ j, u j ∈ subringMvPowerSeries_2 J) (hli : LinearIndependent ℂ u) (Γ : Finset (Fin 4 → ℂ))
    (p1 : Fin 4 → ℂ) (hMem_48 : ∀ γ ∈ Γ, γ ∈ subringMvPowerSeries_2 J)
    (hdist : ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ addSubgroupInProof_27 Λ J → γ = γ')
    (h2 : ∀ γ ∈ Γ, ∀ i ∈ J, 2 * (p1 i + γ i) ∉ (Λ.detEqFromCols i).lattice) (n : ℕ)
    (t : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ) :
    ∃ q ∈ submoduleInProof J (2 * n + 3 * n * Γ.card), ∀ γ ∈ Γ, t γ - polynomialInProof_2 Λ u (p1 + γ) q ∈ idealMvPowerSeries_4 m ^ n := by
  classical
  have hsep : ∀ γ γ' : Fin 4 → ℂ, ∃ g ∈ submoduleInProof J 3, γ ∈ Γ → γ' ∈ Γ → γ ≠ γ' →
      polynomialInProof_2 Λ u (p1 + γ') g ∈ idealMvPowerSeries_4 m ∧ constantCoeff (polynomialInProof_2 Λ u (p1 + γ) g) = 1 := by
    intro γ γ'
    by_cases hc : γ ∈ Γ ∧ γ' ∈ Γ ∧ γ ≠ γ'
    · obtain ⟨i, hi, hxy⟩ := addDistinct_4 Λ hinj J p1 γ γ' (hMem_48 γ hc.1) (hMem_48 γ' hc.2.1)
        (fun i hi => zNotMemLattice _ _ (h2 γ hc.1 i hi))
        (fun i hi => zNotMemLattice _ _ (h2 γ' hc.2.1 i hi)) (hdist γ hc.1 γ' hc.2.1) hc.2.2
      have key : ∃ V ∈ submoduleInProof J 3, MvPolynomial.aeval (Λ.maxLeRange (p1 + γ)) V ≠
          MvPolynomial.aeval (Λ.maxLeRange (p1 + γ')) V := by
        rcases hxy with h | h
        · refine ⟨nodeInProof i, monotoneSubmodule_4 J (by norm_num) (submoduleMembership_112 J i hi), ?_⟩
          rw [nodeInProof, MvPolynomial.aeval_X, MvPolynomial.aeval_X, castAddIdentity, castAddIdentity]
          exact h
        · refine ⟨eisensteinSeriesUpperHalfPlane i, submoduleMembership_94 J i hi, ?_⟩
          rw [eisensteinSeriesUpperHalfPlane, MvPolynomial.aeval_X, MvPolynomial.aeval_X, natAddIdentity_3, natAddIdentity_3]
          exact h
      obtain ⟨V, hV, hNeInProof⟩ := key
      set a := MvPolynomial.aeval (Λ.maxLeRange (p1 + γ)) V with ha
      set b := MvPolynomial.aeval (Λ.maxLeRange (p1 + γ')) V with hb
      refine ⟨MvPolynomial.C (a - b)⁻¹ * (V - MvPolynomial.C b), ?_, fun _ _ _ => ⟨?_, ?_⟩⟩
      · have := mulMemSubmodule_7 J 0 3 (MvPolynomial.C (a - b)⁻¹) (V - MvPolynomial.C b) (mvPolynomialMemSubmodule_4 J 0 _)
          (Submodule.sub_mem _ hV (mvPolynomialMemSubmodule_4 J 3 b))
        simpa using this
      · show _ ∈ RingHom.ker constantCoeff
        rw [RingHom.mem_ker, constantCoeffEqMvPolynomial, map_mul, map_sub, MvPolynomial.aeval_C,
          MvPolynomial.aeval_C, ← hb]
        simp
      · rw [constantCoeffEqMvPolynomial, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_C, ← ha]
        simp only [Algebra.algebraMap_self, RingHom.id_apply]
        exact inv_mul_cancel₀ (sub_ne_zero.mpr hNeInProof)
    · exact ⟨1, monotoneSubmodule_4 J (Nat.zero_le 3) (addSubmonoidMemSubmodule J), fun h1 h2' h3 => absurd ⟨h1, h2', h3⟩ hc⟩
  choose G monicInProof_33 hG using hsep
  set e : (Fin 4 → ℂ) → addSubmonoidInProof := fun γ => ∏ γ' ∈ Γ.erase γ, G γ γ' ^ n with he
  have hSubmoduleEqBy_4 : ∀ γ, e γ ∈ submoduleInProof J (3 * n * Γ.card) := by
    intro γ
    have := prodMemSubmodule_5 J (3 * n) (Γ.erase γ) _ (fun γ' _ => powMemSubmodule_14 J 3 _ (monicInProof_33 γ γ') n)
    exact monotoneSubmodule_4 J (Nat.mul_le_mul_left _ (Finset.card_erase_le)) this
  have hPolynomialEqBy_8 : ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → polynomialInProof_2 Λ u (p1 + γ') (e γ) ∈ idealMvPowerSeries_4 m ^ n := by
    intro γ hγ γ' hγ' hNeInProof
    have hmem : γ' ∈ Γ.erase γ := Finset.mem_erase.mpr ⟨hNeInProof.symm, hγ'⟩
    rw [he]
    simp only
    rw [map_prod, ← Finset.mul_prod_erase _ _ hmem]
    refine Ideal.mul_mem_right _ _ ?_
    rw [map_pow]
    exact Ideal.pow_mem_pow (hG γ γ' hγ hγ' hNeInProof).1 n
  have hIsUnitEqBy_37 : ∀ γ ∈ Γ, IsUnit (polynomialInProof_2 Λ u (p1 + γ) (e γ)) := by
    intro γ hγ
    refine isUnit_iff_constantCoeff.mpr ?_
    rw [he]
    simp only
    rw [map_prod, map_prod, Finset.prod_eq_one]
    · exact isUnit_one
    · intro γ' hγ'
      rw [map_pow, map_pow, (hG γ γ' hγ (Finset.mem_of_mem_erase hγ')
        (Finset.ne_of_mem_erase hγ').symm).2, one_pow]
  have hloc : ∀ γ, ∃ q ∈ submoduleInProof J (2 * n), γ ∈ Γ →
      t γ - polynomialInProof_2 Λ u (p1 + γ) q * polynomialInProof_2 Λ u (p1 + γ) (e γ) ∈ idealMvPowerSeries_4 m ^ n := by
    intro γ
    by_cases hγ : γ ∈ Γ
    · have hU := hIsUnitEqBy_37 γ hγ
      obtain ⟨q, hq, hqm⟩ := submoduleMembership_152 Λ hinj J u hu hli (p1 + γ) (fun i hi => h2 γ hγ i hi) n
        (t γ * ↑hU.unit⁻¹)
      refine ⟨q, hq, fun _ => ?_⟩
      have : t γ - polynomialInProof_2 Λ u (p1 + γ) q * polynomialInProof_2 Λ u (p1 + γ) (e γ) =
          (t γ * ↑hU.unit⁻¹ - polynomialInProof_2 Λ u (p1 + γ) q) * polynomialInProof_2 Λ u (p1 + γ) (e γ) := by
        rw [sub_mul, mul_assoc, IsUnit.val_inv_mul, mul_one]
      rw [this]
      exact Ideal.mul_mem_right _ _ hqm
    · exact ⟨0, Submodule.zero_mem _, fun h => absurd h hγ⟩
  choose Q isMaximalInProof_12 hQ using hloc
  refine ⟨∑ hValuePos_30 ∈ Γ, Q hValuePos_30 * e hValuePos_30, Submodule.sum_mem _ fun hValuePos_30 _ =>
    mulMemSubmodule_7 J _ _ _ _ (isMaximalInProof_12 hValuePos_30) (hSubmoduleEqBy_4 hValuePos_30), fun γ hγ => ?_⟩
  rw [map_sum, ← Finset.add_sum_erase _ _ hγ, map_mul]
  rw [show ∀ x y z : MvPowerSeries (Fin m) ℂ, x - (y + z) = (x - y) - z from fun x y z => by ring]
  refine Ideal.sub_mem _ (hQ γ hγ) (Ideal.sum_mem _ fun hValuePos_30 hValueNonneg_24 => ?_)
  rw [map_mul]
  exact Ideal.mul_mem_left _ _ (hPolynomialEqBy_8 hValuePos_30 (Finset.mem_of_mem_erase hValueNonneg_24) γ hγ
    (Finset.ne_of_mem_erase hValueNonneg_24))

end

end IsogenyEstimates.TranscendenceMethod.MvPowerSeriesMaxSynthPendingDepthTheory
