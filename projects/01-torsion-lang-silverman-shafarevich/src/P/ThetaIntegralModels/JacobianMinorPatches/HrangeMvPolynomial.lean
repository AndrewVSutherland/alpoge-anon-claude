module
public import P.ThetaIntegralModels.JacobianMinorPatches.AlgebraMapCondition

public section

noncomputable section

namespace Arithmetic.AbelianHeights.MinorPatches

open Arithmetic.CharZeroOpensCondition

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ} {y : ι → K}

private theorem fieldMembership_2 (P : DerivDerivationVolumeMinorData B ν g y) (hy : ∀ a, y a ≠ 0) (E : Fin g → ν)
    (i : Fin g) {f : K} (hf : f ∈ submoduleLeSum B y) : P.field E i f ∈ submoduleLeSum B y := by
  unfold submoduleLeSum at *
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨a, c⟩, rfl⟩ := hx
    exact chartBound B y c (P.fieldMemChart hy E i (chartMembership y a c))
  | algebraMap r => simp
  | add x z _ _ hx hz =>
    rw [map_add]
    exact add_mem hx hz
  | mul x z hx' hz' hx hz =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hz) (mul_mem hz' hx)

private def derivationInProof_84 (P : DerivDerivationVolumeMinorData B ν g y) : Derivation B (submoduleLeSum B y) (Fin g → K) where
  toFun t j := P.deriv j t
  map_add' a b := by ext j; simp
  map_smul' r a := by ext j; simp
  map_one_eq_zero' := by ext j; simp
  leibniz' a b := by ext j; simp [Subalgebra.smul_def]

private theorem derivationEqDeriv (P : DerivDerivationVolumeMinorData B ν g y) (t : submoduleLeSum B y) :
    derivationInProof_84 P t = fun j => P.deriv j t :=
  rfl

private abbrev mvPolynomialInProof_225 (P : DerivDerivationVolumeMinorData B ν g y) : Ω[submoduleLeSum B y⁄B] →ₗ[submoduleLeSum B y] Fin g → K :=
  (derivationInProof_84 P).liftKaehlerDifferential

private theorem mvPolynomialEqDeriv (P : DerivDerivationVolumeMinorData B ν g y) (t : submoduleLeSum B y) :
    mvPolynomialInProof_225 P (KaehlerDifferential.D B (submoduleLeSum B y) t) = fun j => P.deriv j t :=
  (derivationInProof_84 P).liftKaehlerDifferential_comp_D t

private theorem injectiveMvPolynomial_10 (P : DerivDerivationVolumeMinorData B ν g y) (hP : DerivKaehlerDifferentialCondition P) :
    Function.Injective (mvPolynomialInProof_225 P) := by
  refine (injective_iff_map_eq_zero _).mpr fun ω hω => ?_
  have hmem : ω ∈ Submodule.span (submoduleLeSum B y) (Set.range (KaehlerDifferential.D B (submoduleLeSum B y))) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  obtain ⟨n, u, v, rfl⟩ := Submodule.mem_span_set'.mp hmem
  choose w hw using fun i => (v i).2
  simp only [← hw] at hω ⊢
  refine hP n u w fun j => ?_
  have h := congrFun hω j
  simpa [map_sum, mvPolynomialEqDeriv, derivationEqDeriv, Subalgebra.smul_def] using h


private theorem chartEqX (P : DerivDerivationVolumeMinorData B ν g y) {c : ι} {x : Fin g → K}
    (hx : x ∈ Submodule.span (chartImpl B y c) (Set.range fun a j => P.deriv j (y a / y c))) :
    ∃ (m : ℕ) (u v : Fin m → submoduleLeSum B y),
      (∀ i, (u i : K) ∈ chartImpl B y c ∧ (v i : K) ∈ chartImpl B y c) ∧
        mvPolynomialInProof_225 P (∑ i, u i • KaehlerDifferential.D B (submoduleLeSum B y) (v i)) = x := by
  obtain ⟨n, f, w, hw⟩ := Submodule.mem_span_set'.mp hx
  choose a ha using fun i => (w i).2
  refine ⟨n, fun i => ⟨f i, chartBound B y c (f i).2⟩,
    fun i => ⟨y (a i) / y c, subsetAdjoinMem_2 B y (a i) c⟩,
    fun i => ⟨(f i).2, chartMembership y (a i) c⟩, ?_⟩
  rw [← hw]
  ext j
  simp [map_sum, derivationEqDeriv, Subalgebra.smul_def, ← ha]

private theorem fieldEqAlgebraMap_2 (P : DerivDerivationVolumeMinorData B ν g y) (E : Fin g → ν) (f : K)
    (j : Fin g) :
    ∑ i, P.field E i f * P.carrierInProof_2 (E i) j = algebraMap B K (P.minor E) * P.deriv j f := by
  have h := congrFun (P.matrixEqSuccAbove E fun j => P.deriv j f) j
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [DerivDerivationVolumeMinorData.field]

private theorem algebraMapIdentity_570 (P : DerivDerivationVolumeMinorData B ν g y) (E : Fin g → ν) (k i : Fin g) :
    algebraMap B K (P.minor (Function.update E k (E i))) =
      if i = k then algebraMap B K (P.minor E) else 0 := by
  split_ifs with h
  · rw [h, Function.update_eq_self]
  · rw [P.hAlgebraMapEqVolume]
    refine mul_eq_zero_of_right _ (Matrix.det_zero_of_row_eq h ?_)
    ext l
    simp [Function.update_of_ne h, Function.update_self]

private theorem sumEqAlgebraMap_7 (P : DerivDerivationVolumeMinorData B ν g y) (E : Fin g → ν) (k : Fin g)
    (c : Fin g → K) :
    ∑ j, P.polynomialMvPolynomial_7 E k j * ∑ i, c i * P.carrierInProof_2 (E i) j = c k * algebraMap B K (P.minor E) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm _ (c _), ← Finset.mul_sum, P.sumEqAlgebraMap_2,
    algebraMapIdentity_570]
  simp

private theorem unitEqOne {u : B} (hu : IsUnit u) (i : Fin g) :
    arithmeticAbelianHeights_10 u i * arithmeticAbelianHeights_10 (↑hu.unit⁻¹ : B) i = 1 := by
  unfold arithmeticAbelianHeights_10
  split_ifs <;> simp

theorem hrangeMvPolynomial : IsUnitMinorCondition := by
  intro B K ι ν _ _ _ _ g y P E hy hu hP
  have hinj := injectiveMvPolynomial_10 P hP
  obtain ⟨c₀⟩ := ‹Nonempty ι›
  have hrange : ∀ e, ∃ ω, mvPolynomialInProof_225 P ω = P.carrierInProof_2 e := fun e =>
    have ⟨_, _, _, _, h⟩ := chartEqX P (P.submoduleMembership_52 hy c₀ e)
    ⟨_, h⟩
  choose ω hω using hrange
  set A := algebraMap B K
  set lamGt : B := ↑hu.unit⁻¹
  let s : Fin g → B := fun i => arithmeticAbelianHeights_10 (P.minor E) i * lamGt
  let lamGt_33 : Fin g → B := fun i => arithmeticAbelianHeights_10 lamGt i
  let e : Fin g → Ω[submoduleLeSum B y⁄B] := fun i => s i • ω (E i)
  have hEuclideanDomainIdentity : ∀ i, mvPolynomialInProof_225 P (e i) = s i • P.carrierInProof_2 (E i) := fun i => by
    simp [e, hω]
  have hMulMemAdjoin : ∀ i, lamGt_33 i * s i = lamGt := fun i => by
    linear_combination lamGt * unitEqOne hu i
  have hsuImpl : ∀ i, s i * (P.minor E * lamGt_33 i) = 1 := fun i => by
    linear_combination arithmeticAbelianHeights_10 (P.minor E) i * lamGt_33 i * hu.val_inv_mul +
      unitEqOne hu i
  let coeff : submoduleLeSum B y → Fin g → submoduleLeSum B y := fun v i =>
    ⟨lamGt_33 i • P.field E i v, Subalgebra.smul_mem _ (fieldMembership_2 P hy E i v.2) _⟩
  have hcoeff : ∀ v i, (coeff v i : K) = A (lamGt_33 i) * P.field E i v := fun v i =>
    Algebra.smul_def _ _
  have hD : ∀ v, KaehlerDifferential.D B (submoduleLeSum B y) v = ∑ i, coeff v i • e i := by
    intro v
    apply hinj
    rw [mvPolynomialEqDeriv]
    ext j
    simp only [map_sum, LinearMap.map_smul, hEuclideanDomainIdentity, Finset.sum_apply, Pi.smul_apply]
    simp only [Algebra.smul_def]
    calc P.deriv j v = ∑ i, A lamGt * (P.field E i v * P.carrierInProof_2 (E i) j) := by
          rw [← Finset.mul_sum, fieldEqAlgebraMap_2, ← mul_assoc, ← map_mul, hu.val_inv_mul,
            map_one, one_mul]
      _ = _ := Finset.sum_congr rfl fun i _ => by
          change _ = (coeff v i : K) * _
          rw [hcoeff, ← hMulMemAdjoin i, map_mul]
          ring
  have hli : LinearIndependent (submoduleLeSum B y) e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have h := congrArg (fun ω => ∑ j, P.polynomialMvPolynomial_7 E k j * mvPolynomialInProof_225 P ω j) hc
    simp only [map_sum, LinearMap.map_smul, hEuclideanDomainIdentity, Finset.sum_apply, Pi.smul_apply, map_zero,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h
    simp only [Algebra.smul_def] at h
    have hk := sumEqAlgebraMap_7 P E k fun i => algebraMap (submoduleLeSum B y) K (c i) * A (s i)
    have h2 : algebraMap (submoduleLeSum B y) K (c k) * A (s k) * A (P.minor E) = 0 := by
      rw [← hk]
      simpa only [mul_assoc] using h
    have h' := congrArg (· * A (lamGt_33 k)) h2
    simp only [zero_mul] at h'
    rw [mul_assoc, mul_assoc, ← map_mul, ← map_mul, hsuImpl, map_one, mul_one] at h'
    exact Subtype.ext h'
  have hspImpl : ⊤ ≤ Submodule.span (submoduleLeSum B y) (Set.range e) := by
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    rw [hD v]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨Module.Basis.mk hli hspImpl, fun v i => ?_, fun c a => ?_⟩
  · have h : KaehlerDifferential.D B (submoduleLeSum B y) v =
        ∑ i, coeff v i • Module.Basis.mk hli hspImpl i := by
      simp only [Module.Basis.mk_apply, hD v]
    rw [h, Module.Basis.repr_sum_self, hcoeff, ← mul_assoc, ← map_mul, unitEqOne,
      map_one, one_mul]
  · obtain ⟨m, u, v, hmem, hvalImpl⟩ :=
      chartEqX P (Submodule.smul_of_tower_mem _ (s a) (P.submoduleMembership_52 hy c (E a)))
    refine ⟨m, u, v, hmem, ?_⟩
    rw [Module.Basis.mk_apply]
    exact hinj (by rw [hEuclideanDomainIdentity, hvalImpl])

end Arithmetic.AbelianHeights.MinorPatches
