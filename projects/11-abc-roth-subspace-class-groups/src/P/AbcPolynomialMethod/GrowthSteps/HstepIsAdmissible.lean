import P.AbcPolynomialMethod.GrowthSteps.IsAdmissible
import P.AbcPolynomialMethod.GrowthSteps.PolynomialLocalization

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.GrowthSteps
open Arithmetic Arithmetic.V ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.V.EffectiveForm
  NumberFieldAbc.GrowthSteps.WittVectorCondition_3
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

section Main

private theorem isAdmissibleInProof_4 {g g' : ℕ} (hg : g ≤ g') {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ}
    {𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ Unit} {I : Ideal (MvPolynomial γ ℤ)} (h : IsAdmissibleImpl g 𝓜 I) : IsAdmissibleImpl
        g' 𝓜 I := by
  unfold IsAdmissibleImpl EffectiveFormSteps.CardArithmeticCondition NatDegreeBoundedDegreeCondition Bounded at *
  obtain ⟨h1, h2, hb1, hb2, ⟨coeffInProof_53, realInProof_35⟩, hBernoulliEqBernoulli'EqZeroOfOdd, hVAddEqB⟩ := h
  have hp : 2 ^ g ≤ 2 ^ g' := Nat.pow_le_pow_right two_pos hg
  exact ⟨h1, h2, hb1.trans hg, ⟨hb2.1.trans hg, hb2.2.trans hp⟩,
    ⟨coeffInProof_53.trans hg, fun k => ⟨(realInProof_35 k).1.trans hg, (realInProof_35 k).2.trans hp⟩⟩,
    fun f => ⟨(hBernoulliEqBernoulli'EqZeroOfOdd f).1.trans hg, fun k => ⟨((hBernoulliEqBernoulli'EqZeroOfOdd f).2 k).1.trans hg, ((hBernoulliEqBernoulli'EqZeroOfOdd f).2 k).2.trans hp⟩⟩,
    fun β => ⟨(hVAddEqB β).1.trans hg, (hVAddEqB β).2.trans hp⟩⟩

private theorem powBoundInProof_231 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (x : ℕ) :
    (x + 2) ^ 4 ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  unfold arithmeticInProof
  have h4 : 4 ≤ (a + 10) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ a + 10) 2)
  calc (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h4

private theorem mulLeAdd_27 {a : ℕ} {G G' : ℕ → ℕ} (hstepImpl : MatrixTranslateIsSymmPhaseCases a G G') {g d E : ℕ}
    (torsionPoints : d ≤ g) (hE : E ≤ G (2 * g)) :
    d * G (2 * g) ≤ G' g ∧ E * g + d * G (2 * g) + d * (E * g + g) ≤ G' g := by
  have hG := hstepImpl.1
  have hPowLeX_3 : ∀ x, x ≤ (x + 2) ^ 4 := fun x =>
    le_trans (Nat.le_add_right x 2) (Nat.le_self_pow (by norm_num) _)
  have hle : ∀ x, x ≤ G x := fun x => (hPowLeX_3 x).trans (powBoundInProof_231 hG x)
  have h2g : 2 * g ≤ G g := by
    refine le_trans ?_ (powBoundInProof_231 hG g)
    calc 2 * g ≤ (g + 2) * (g + 2) := by nlinarith
      _ = (g + 2) ^ 2 := by ring
      _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hby : G (2 * g) ≤ G (G g) := hG.1 h2g
  have hgy : g ≤ G (G g) := (hle g).trans (hle _)
  have hF : G (G (G g)) ≤ G' g := by
    have hmono : Monotone fun k => G^[k] g := monotone_nat_of_le_succ fun k => by
      simp only [Function.iterate_succ_apply']
      exact hle _
    have h3 : G^[3] g = G (G (G g)) := rfl
    rw [← h3]
    exact (hmono (by norm_num : 3 ≤ 9)).trans (hstepImpl.2 g)
  generalize G (G g) = y at hby hgy hF
  generalize G (2 * g) = b at hby hE ⊢
  have hy4Impl : y * y + y * y + y * (y * y + y) ≤ (y + 2) ^ 4 := by
    have : (y + 2) ^ 4 = y * y * y * y + 8 * (y * y * y) + 24 * (y * y) + 32 * y + 16 := by ring
    rw [this]
    nlinarith [Nat.zero_le (y * y * y * y)]
  have polynomialEval_19 := powBoundInProof_231 hG y
  have h1 : E * g ≤ y * y := Nat.mul_le_mul (hE.trans hby) hgy
  have h2 : d * b ≤ y * y := Nat.mul_le_mul (torsionPoints.trans hgy) hby
  have h3 : d * (E * g + g) ≤ y * (y * y + y) :=
    Nat.mul_le_mul (torsionPoints.trans hgy) (Nat.add_le_add h1 hgy)
  constructor <;> omega

theorem hstepIsAdmissible : WittVectorCondition_3 := by
  intro a G G' hstepImpl hJC γ Φ _ _ s 𝓜 I n g hV hn hna p _ c hc P hP hgen
  classical
  have hV2 : IsAdmissibleImpl (2 * g) 𝓜 I := isAdmissibleInProof_4 (by omega) hV
  obtain ⟨hM, hAdjoinRoot_9, hB⟩ := hV
  unfold EffectiveFormSteps.CardArithmeticCondition NatDegreeBoundedDegreeCondition Bounded at hB
  obtain ⟨E, hE, hJImpl⟩ := hJC γ Φ s 𝓜 I n (2 * g) hV2 hn hna
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1 : 0 < m + 1 := Nat.succ_pos m
  set d := 𝓜.W.natDegree with hd
  have torsionPoints : d ≤ g := hB.2.2.1.1
  have hdl : 𝓜.dl.totalDegree ≤ g := hB.2.1.1
  obtain ⟨hMulIdentityEqSqrt, hPb⟩ := mulLeAdd_27 hstepImpl torsionPoints hE
  set b := G (2 * g) with hb
  set w : ℝ := (p : ℝ) / (p : ℝ) ^ (m + 1) with hw
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 1 := by
    rw [hw, div_le_one (by positivity)]
    calc (p : ℝ) = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℝ) ^ (m + 1) := pow_le_pow_right₀ hp1 (by omega)
  have hX : ∀ {ι : Type} (i : ι),
      (X (WittVectorCondition_3.elimInr_2 hm1 i) : idealMvPowerSeries (PrimeFieldClosure p) fun _ : ι => m + 1) ∈ submoduleDep p _ _ 1 w :=
    fun i => by
      rw [hw, ← WittVectorCondition_3.elimInrEqPow (p := p) hm1 i]
      exact WittVectorCondition_3.depMembership_6 _
  obtain ⟨a₁, a₂, b₁, e₁, hK⟩ := hAdjoinRoot_9
  set subfieldInProof_132 : idealMvPowerSeries (PrimeFieldClosure p) (fun _ : Φ => m + 1) :=
    X (WittVectorCondition_3.elimInr_2 hm1 a₁) - X (WittVectorCondition_3.elimInr_2 hm1 a₂) with hLeMulOfOneLeLeftIdentity
  have hDifferentiableAtEqDifferentiable : subfieldInProof_132 ∈ submoduleDep p _ _ 1 w := Submodule.sub_mem _ (hX a₁) (hX a₂)
  have hQ : ∀ i : Fin d,
      P * subfieldInProof_132 ^ (i : ℕ) ∈ submoduleDep p (fun _ : Φ => m + 1) (PrimeFieldClosure p) 1 ((2 * g : ℕ) : ℝ) := fun i => by
    refine WittVectorCondition_3.qMemDep_3 ?_ (mulMemDep hP (powMemDep hDifferentiableAtEqDifferentiable i))
    have hi : ((i : ℕ) : ℝ) ≤ g := by exact_mod_cast (i.2.le.trans torsionPoints)
    have : ((i : ℕ) : ℝ) * w ≤ g := (mul_le_of_le_one_right (by positivity) hw1).trans hi
    push_cast
    linarith
  choose M hMdImpl hMatrixDistinct using fun i : Fin d => hJImpl p c hc (P * subfieldInProof_132 ^ (i : ℕ)) (hQ i)
  simp only [Nat.add_sub_cancel] at hMatrixDistinct
  obtain ⟨subalgebraInProof_6, hMulEqOne_2⟩ : ∃ subalgebraInProof_6 : Matrix (Fin d) (Fin d) (idealMvPowerSeries (PrimeFieldClosure p) fun _ : Fin s => m + 1),
      ∀ i j, M i j = subalgebraInProof_6 i j :=
    ⟨Matrix.of M, fun _ _ => rfl⟩
  simp only [hMulEqOne_2] at hMdImpl hMatrixDistinct
  let pull : (idealMvPowerSeries (PrimeFieldClosure p) fun _ : Fin s => m + 1) →ₐ[PrimeFieldClosure p] idealMvPowerSeries (PrimeFieldClosure p) fun _ : Φ => m + 1 :=
    aeval fun u => X (WittVectorCondition_3.elimInr_26 (𝓜.fr 𝓜.root) u)
  have hnInProof : ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] (T : Pt p (Fin s) S)
      (Θ : WittVector p S) (v : Pt p Φ S), IsPointWittVectorCondition 𝓜 p c T Θ v →
      (∀ Q, ev (PrimeFieldClosure p) _ v (pull Q) = ev (PrimeFieldClosure p) _ T Q) ∧ ev (PrimeFieldClosure p) _ v subfieldInProof_132 = Θ.coeff 0 := by
    intro S _ _ T Θ v hptImpl
    have hsatImpl : AevalCondition_3 I fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g) :=
      WittVectorCondition_3.mapZeroAevalDefGt (WittVector.map (algebraMap (PrimeFieldClosure p) S)) hc
    have hH := hM (WittVector p S) _ T Θ v hsatImpl hptImpl.1 hptImpl.2.1 hptImpl.2.2
    have hK' := hK (WittVector p S) _ T Θ v hsatImpl hptImpl.1 hptImpl.2.1 hptImpl.2.2
    refine ⟨fun Q => ?_, ?_⟩
    · have h : (ev (PrimeFieldClosure p) (fun _ : Φ => m + 1) v).comp pull = ev (PrimeFieldClosure p) _ T :=
        MvPolynomial.algHom_ext fun u => by
          simp only [AlgHom.comp_apply, pull, aeval_X]
          rw [depEqCoeff, depEqCoeff]
          exact congrArg (fun z => WittVector.coeff z u.1.2) (hH.2.2.1 u.1.1)
      exact DFunLike.congr_fun h Q
    · rw [hLeMulOfOneLeLeftIdentity, map_sub, depEqCoeff, depEqCoeff, ← hK'.1, ← WittVector.constantCoeff_apply, map_sub]
      rfl
  set δ := WittVectorCondition_3.depthInProof_2 p (m + 1) hm1 c 𝓜.dl with hδ
  have hSubfieldWittVector : ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] (T : Pt p (Fin s) S) (Θ : WittVector p S)
      (v : Pt p Φ S), IsPointWittVectorCondition 𝓜 p c T Θ v → IsUnit (ev (PrimeFieldClosure p) _ T δ) := fun S _ _ T Θ v hptImpl => by
    rw [hδ, WittVectorCondition_3.subfieldEqDerivation]
    exact hptImpl.1.map (WittVector.constantCoeff (p := p) (R := S))
  by_cases hValueNonneg : δ = 0
  · refine ⟨1, WittVectorCondition_3.qMemDep_3
      (by positivity) WittVectorCondition_3.depMembership_2, 0, Submodule.zero_mem _, one_ne_zero, ?_⟩
    intro S _ _ T Θ v hptImpl
    have hu := hSubfieldWittVector S T Θ v hptImpl
    rw [hValueNonneg, map_zero] at hu
    have : Subsingleton S := subsingleton_of_zero_eq_one (isUnit_zero_iff.1 hu)
    exact Subsingleton.elim _ _
  set χ := subalgebraInProof_6.charpoly with hχ
  have hHasFDerivAtEqDifferentiableAt : ∀ k, χ.coeff k ∈ submoduleDep p _ _ 1 ((d : ℝ) * b) :=
    WittVectorCondition_3.charpolyMemDep subalgebraInProof_6 (Nat.cast_nonneg _) fun i j => hMdImpl i j
  have hMulEqLeMulOfOneLeRight : δ ∈ submoduleDep p _ _ 1 ((g : ℝ) * w) := by
    have hEvalIdentity_3 : δ = eval₂ (Int.castRingHom _)
        (Sum.elim
            (fun g => C ((c g).coeff 0)) fun i => X (WittVectorCondition_3.elimInr_2 hm1 i)) 𝓜.dl := rfl
    have h := WittVectorCondition_3.evalMemDep (p := p) 𝓜.dl
      (Sum.elim
          (fun g => C ((c g).coeff 0)) fun i => X (WittVectorCondition_3.elimInr_2 hm1 i)) hw0 fun i => by
        cases i with
        | inl g => exact WittVectorCondition_3.qMemDep_3 hw0 (WittVectorCondition_3.depMembership_5 _)
        | inr i => exact hX i
    rw [hEvalIdentity_3]
    exact WittVectorCondition_3.qMemDep_3 (mul_le_mul_of_nonneg_right (by exact_mod_cast hdl) hw0) h
  have hpd : ∀ {x : ℝ} {Q : idealMvPowerSeries (PrimeFieldClosure p) fun _ : Fin s => m + 1}, Q ∈ submoduleDep p _ _ 1 x →
      pull Q ∈ submoduleDep p (fun _ : Φ => m + 1) (PrimeFieldClosure p) 1 x := fun hQ =>
    WittVectorCondition_3.aevalMemDep _
        (fun u => by rw [← WittVectorCondition_3.elimInrIdentity_2 (𝓜.fr 𝓜.root) u]; exact WittVectorCondition_3.depMembership_6 _) hQ
  set Dt := pull δ ^ (E * p ^ m) with hDt
  have hSubmoduleDepEqBy_6 : Dt ∈ submoduleDep p _ _ 1 ((E : ℝ) * g) := by
    refine WittVectorCondition_3.qMemDep_3 (le_of_eq ?_) (powMemDep (hpd hMulEqLeMulOfOneLeRight) (E * p ^ m))
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    rw [hw]
    field_simp
    push_cast
    ring
  set P' := -(Dt * ∑ k ∈ Finset.range d, pull (χ.coeff (k + 1)) * (Dt * P) ^ k) with hP'
  have hCoeffEqInvMulCancel : P' ∈ submoduleDep p _ _ 1 ((E : ℝ) * g + ((d : ℝ) * b + d * (E * g + g))) := by
    refine Submodule.neg_mem _ (mulMemDep hSubmoduleDepEqBy_6 (Submodule.sum_mem _ fun k hk => ?_))
    have hk : (k : ℝ) ≤ d := by exact_mod_cast (Finset.mem_range.1 hk).le
    refine WittVectorCondition_3.qMemDep_3 ?_ (mulMemDep (hpd (hHasFDerivAtEqDifferentiableAt (k + 1))) (powMemDep (mulMemDep hSubmoduleDepEqBy_6 hP) k))
    have : (0 : ℝ) ≤ E * g + g := by positivity
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hk this)
  refine ⟨χ.coeff 0, WittVectorCondition_3.qMemDep_3 (by exact_mod_cast hMulIdentityEqSqrt) (hHasFDerivAtEqDifferentiableAt 0), P',
    WittVectorCondition_3.qMemDep_3 (by exact_mod_cast (le_of_eq_of_le (by ring) hPb)) hCoeffEqInvMulCancel, ?_, ?_⟩
  · have hdetImpl : subalgebraInProof_6.det ≠ 0 := by
      obtain ⟨ComapIdentitySubmoduleCondition_2, wittVectorAdjoinRoot, valuationIff_5, hValuationIff_10, hTuImpl, hMulLeU⟩ := WittVectorCondition_3.isPointEqAdjoinRoot 𝓜 hm1 c hM hc
      have : IsDomain (Localization.Away δ) :=
        IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hValueNonneg)
      have hpu := hnInProof _ ComapIdentitySubmoduleCondition_2 wittVectorAdjoinRoot valuationIff_5 hValuationIff_10
      have mulLeAdd : ∀ i : Fin d, ((mvPolynomialInProof_13 (fun g => WittVector.map
          (algebraMap (PrimeFieldClosure p) (AdjoinRoot (WittVectorCondition_3.polynomialLocalization 𝓜 hm1 c))) (c g)) ComapIdentitySubmoduleCondition_2 𝓜.dl).coeff 0
              ^
            (E * p ^ m) *
            ev (PrimeFieldClosure p) _ valuationIff_5 P) * AdjoinRoot.root _ ^ (i : ℕ) =
          ∑ j : Fin d, algebraMap (Localization.Away δ) _ (algebraMap _ _ (subalgebraInProof_6 i j)) *
            AdjoinRoot.root _ ^ (j : ℕ) := fun i => by
        have h := hMatrixDistinct i _ ComapIdentitySubmoduleCondition_2 wittVectorAdjoinRoot valuationIff_5 hValuationIff_10
        rw [map_mul, map_pow, hpu.2, hMulLeU] at h
        simp only [hTuImpl] at h
        rw [mul_assoc]
        exact h
      generalize hyuImpl : ((mvPolynomialInProof_13 (fun g => WittVector.map
          (algebraMap (PrimeFieldClosure p) (AdjoinRoot (WittVectorCondition_3.polynomialLocalization 𝓜 hm1 c))) (c g)) ComapIdentitySubmoduleCondition_2 𝓜.dl).coeff 0
              ^
            (E * p ^ m) *
            ev (PrimeFieldClosure p) _ valuationIff_5 P) = hLogBound_4 at mulLeAdd
      have hmonImpl := WittVectorCondition_3.monicInProof_4 𝓜 hm1 c
      have hdim : (AdjoinRoot.powerBasis' hmonImpl).dim = d := by
        rw [AdjoinRoot.powerBasis'_dim, WittVectorCondition_3.polynomialLocalization, (𝓜.monic.1.map _).natDegree_map,
          𝓜.monic.1.natDegree_map]
      let bs := (AdjoinRoot.powerBasis' hmonImpl).basis.reindex (finCongr hdim)
      have hbs : ∀ k : Fin d, bs k = AdjoinRoot.root _ ^ (k : ℕ) := fun k => by
        simp [bs, Module.Basis.reindex_apply, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
      have hmat : Algebra.leftMulMatrix bs hLogBound_4 =
          (subalgebraInProof_6.map (algebraMap _ (Localization.Away δ))).transpose := by
        ext k j
        rw [Algebra.leftMulMatrix_eq_repr_mul, hbs j, mulLeAdd j]
        have : ∑ l : Fin d, algebraMap (Localization.Away δ) (AdjoinRoot (WittVectorCondition_3.polynomialLocalization 𝓜
            hm1 c))
              (algebraMap _ _ (subalgebraInProof_6 j l)) * AdjoinRoot.root _ ^ (l : ℕ) =
            ∑ l, (algebraMap _ (Localization.Away δ) (subalgebraInProof_6 j l)) • bs l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hbs l, Algebra.smul_def]
        rw [this, Module.Basis.repr_sum_self]
        rfl
      have hnorm :
          Algebra.norm (Localization.Away δ) hLogBound_4 = algebraMap _ (Localization.Away δ) subalgebraInProof_6.det := by
        rw [Algebra.norm_eq_matrix_det bs, hmat, Matrix.det_transpose, RingHom.map_det]
        rfl
      have hNeInProof := WittVectorCondition_3.normNeZero 𝓜 hm1 c hValueNonneg ComapIdentitySubmoduleCondition_2 hTuImpl hLogBound_4 fun Ω _ _ ψ hinj => by
        have hmapImpl := WittVectorCondition_3.isPointGt_2 𝓜 (WittVector.map (ψ : _ →+* Ω)) hValuationIff_10
        have hc' : (fun g => WittVector.map (ψ : _ →+* Ω)
            (WittVector.map (algebraMap (PrimeFieldClosure p) (AdjoinRoot (WittVectorCondition_3.polynomialLocalization 𝓜 hm1 c))) (c
                g))) =
            fun g => WittVector.map (algebraMap (PrimeFieldClosure p) Ω) (c g) := by
          funext g
          ext j
          simp only [WittVector.map_coeff, RingHom.coe_coe, AlgHom.commutes]
        rw [hc'] at hmapImpl
        have hP0 := hgen Ω _ _ _ hmapImpl hinj
        have h1 : ψ (ev (PrimeFieldClosure p) _ ComapIdentitySubmoduleCondition_2 δ) =
            ev (PrimeFieldClosure p) _ (fun i => WittVector.map (ψ : _ →+* Ω) (ComapIdentitySubmoduleCondition_2 i)) δ :=
          subfieldIdentity ψ ComapIdentitySubmoduleCondition_2 δ
        rw [hδ, WittVectorCondition_3.subfieldEqDerivation, WittVectorCondition_3.subfieldEqDerivation] at h1
        rw [← hyuImpl, map_mul, map_pow, h1, subfieldIdentity]
        have hu := hmapImpl.1.map (WittVector.constantCoeff (p := p) (R := Ω))
        exact mul_ne_zero (pow_ne_zero _ hu.ne_zero) hP0
      intro h0
      apply hNeInProof
      rw [hnorm, h0, map_zero]
    intro h0
    apply hdetImpl
    rw [Matrix.det_eq_sign_charpoly_coeff, ← hχ, h0, mul_zero]
  · intro S _ _ T Θ v hptImpl
    obtain ⟨hpullImpl, algebraMapInProof_168⟩ := hnInProof S T Θ v hptImpl
    have hPeriodPairIdentity_4 : ev (PrimeFieldClosure p) _ v Dt =
        (mvPolynomialInProof_13 (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)) T 𝓜.dl).coeff 0 ^
          (E * p ^ m) := by
      rw [hDt, map_pow, hpullImpl, hδ, WittVectorCondition_3.subfieldEqDerivation]
    have mulLeAdd : ∀ i : Fin d, ∑ j, ev (PrimeFieldClosure p) _ T (subalgebraInProof_6 i j) * Θ.coeff 0 ^ (j : ℕ) =
        ((mvPolynomialInProof_13 (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)) T 𝓜.dl).coeff 0 ^
          (E * p ^ m) *
          ev (PrimeFieldClosure p) _ v P) * Θ.coeff 0 ^ (i : ℕ) := fun i => by
      rw [← hMatrixDistinct i S T Θ v hptImpl, map_mul, map_pow, algebraMapInProof_168]
      ring
    generalize (mvPolynomialInProof_13
        (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)) T 𝓜.dl).coeff 0 ^
        (E * p ^ m) = D
      at mulLeAdd hPeriodPairIdentity_4
    rcases Nat.eq_zero_or_pos d with hd0Impl | hDPos
    · have hW1Impl : 𝓜.W = 1 := (Polynomial.Monic.natDegree_eq_zero 𝓜.monic.1).1 hd0Impl
      have h1 := congrArg (fun z : WittVector p S => z.coeff 0) hptImpl.2.1
      simp only [hW1Impl, evalMvPolynomial, Polynomial.eval₂_one, WittVector.one_coeff_zero,
        WittVector.zero_coeff] at h1
      have : Subsingleton S := subsingleton_of_zero_eq_one h1.symm
      exact Subsingleton.elim _ _
    set w' : Fin d → S := fun j => Θ.coeff 0 ^ (j : ℕ) with hw'
    have periodPair : (subalgebraInProof_6.map (ev (PrimeFieldClosure p) (fun _ : Fin s => m + 1) T).toRingHom).mulVec w' =
        (D * ev (PrimeFieldClosure p) _ v P) • w' := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hw']
      exact mulLeAdd i
    have hCLeH_2 := WittVectorCondition_3.polynomialEqEval_6 _ w' _ periodPair
      (subalgebraInProof_6.map (ev (PrimeFieldClosure p) (fun _ : Fin s => m + 1) T).toRingHom).charpoly
    rw [Matrix.aeval_self_charpoly, Matrix.zero_mulVec, Matrix.charpoly_map] at hCLeH_2
    have h0 := congrFun hCLeH_2 ⟨0, hDPos⟩
    have hlt : (χ.map (ev (PrimeFieldClosure p) (fun _ : Fin s => m + 1) T).toRingHom).natDegree < d + 1 :=
      lt_of_le_of_lt Polynomial.natDegree_map_le
        (by rw [hχ, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega)
    rw [← hχ] at h0
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, hw', pow_zero, mul_one] at h0
    rw [Polynomial.eval_eq_sum_range' hlt, Finset.sum_range_succ'] at h0
    simp only [Polynomial.coeff_map, pow_zero, mul_one, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at h0
    have hs : ∑ k ∈ Finset.range d,
        ev (PrimeFieldClosure p) _ T (χ.coeff (k + 1)) * (D * ev (PrimeFieldClosure p) _ v P) ^ (k + 1) =
        (D * ev (PrimeFieldClosure p) _ v P) *
          ∑ k ∈ Finset.range d, ev (PrimeFieldClosure p) _ T (χ.coeff (k + 1)) * (D * ev (PrimeFieldClosure p) _ v P) ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hP']
    simp only [map_neg, map_mul, map_sum, map_pow, hpullImpl, hPeriodPairIdentity_4]
    linear_combination (-1 : S) * h0 - hs

end Main

end ExplicitBounds.NumberFieldAbc.GrowthSteps
