module
public import P.AbcRelativeForms.GrowthFunctionSizes.ArithmeticCondition
public import P.EffectiveVojtaInequality.WittTaylorExpansion.NilradicalMemNilradical
public import P.EffectiveVojtaInequality.WittTaylorExpansion.WittVector
public import P.AbcRelativeForms.TaylorHenselLifting.IsHomogeneousEqMatrix

@[expose] public section

noncomputable section
namespace Arithmetic.V.GrowthSteps
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.V Arithmetic.V.FinitePlaceCoreTheory Arithmetic.V.WittTaylorExpansion
  Arithmetic.V.WittTaylorExpansion.EvalAddOfSqEqZeroIdealsTheory Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.ModelProximityRelations
open Arithmetic.WittVectorMethod.Core (ModelInProof rowInProof)
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier)

private theorem monomialEqWittVector (hfix : PrimeMvPolynomialCondition) (hlift : PolynomialMonicCondition_2)
    {γ Φ B : Type} [Fintype Φ] {s : ℕ} (𝓜 : ModelInProof γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (hH : AevalConditionIsUnitCondition 𝓜 I) (hC : AevalConditionIsUnitCondition_2 𝓜 I) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (n t : ℕ) (c : γ → WittVector p K) (hn : 0 < n) (hc : AevalCondition_2 I c) :
    ∃ ρ : Pt p Φ (idealMvPowerSeries (MatrixCoeffCarrier K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧
        ∀ J, ((ρ f).coeff j).coeff J ∈ submoduleDep p _ K 1 (univSup_7 𝓜 * asIdealEqP p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : Pt p (Fin s) A) (Θ : WittVector p A)
        (v : Pt p Φ A), IsPointInProof 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : ProjectiveVarietiesCondition fun _ : Fin s => n, t ≤ asIdealEqP p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (carrierInProof : WittVector p A) (v' : Pt p Φ A),
          IsPointInProof 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) carrierInProof v' ∧
          ∀ f, rowInProof n (v' f) (v f * (1 + WittVector.map
            (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f))) := by
  obtain ⟨fa, fa', fb, ringHomEqMatrix, hC⟩ := hC
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  set hDifferentiableAtEqBy := depInProof_4 p (fun _ : Φ => m + 1) K (m + 1) Finset.univ
  have hNatDegreeLeG : Monotone hDifferentiableAtEqBy.F := WittVectorDegrees.monotoneMvPolynomial _
  set v₀ : Pt p Φ (MatrixCoeffCarrier K (m + 1) Φ) := aevalIdentity p (fun _ : Φ => m + 1) K
  set c₀ : γ → WittVector p (MatrixCoeffCarrier K (m + 1) Φ) :=
    fun g => WittVector.map (algebraMap K (MatrixCoeffCarrier K (m + 1) Φ)) (c g) with wittVectorAlgebraMap_4
  have hv₀ : ∀ f, v₀ f ∈ (wittVector_33 hDifferentiableAtEqBy m).F 1 := fun f =>
    (depMembership_3 (p := p) (dep := fun _ : Φ => m + 1) (K := K) (n := m + 1) Finset.univ f m).of_eqImpl
      (by simp)
  have hc₀ : ∀ g, c₀ g ∈ (wittVector_33 hDifferentiableAtEqBy m).F 1 := fun g =>
    monotoneWittVector_2 hNatDegreeLeG m zero_le_one (WittVectorDegrees.AnalyticAtCondition.coeffEqSupport (S := MatrixCoeffCarrier K (m + 1) Φ) (fun x => by
      rw [MvPolynomial.algebraMap_eq]; exact WittVectorDegrees.mvPolynomialMembership _ x) (c g))
  have hT₀ : ∀ i, v₀ (𝓜.fr 𝓜.root i) ∈ (wittVector_33 hDifferentiableAtEqBy m).F 1 := fun i => hv₀ _
  have cardInProof_129 : v₀ fa - v₀ fa' ∈ (wittVector_33 hDifferentiableAtEqBy m).F 1 := sub_mem (hv₀ fa) (hv₀ fa')
  have hcoefImpl : ∀ N : MvPolynomial (Unit ⊕ Fin s) (WittVector p (MatrixCoeffCarrier K (m + 1) Φ)),
      N ∈ (mvPolynomialInProof_29 (wittVector_33 hDifferentiableAtEqBy m) (fun _ : Unit ⊕ Fin s => 0) 0).F (maxSupportSup 𝓜) →
        ∀ a, WittVectorDegrees.AnalyticAtCondition hDifferentiableAtEqBy (maxSupportSup 𝓜) m (N.coeff a) := fun N hN a => by
    have := (mvPolynomialIffCoeff _ _ _ N).1 hN a
    rwa [zero_mul, add_zero] at this
  obtain ⟨η, hη⟩ := hfix p (MatrixCoeffCarrier K (m + 1) Φ) Unit (Fin s) hDifferentiableAtEqBy m (maxSupportSup 𝓜) t
    (fun _ => mvPolynomialInProof_144 𝓜 c₀ (fun i => v₀ (𝓜.fr 𝓜.root i)) (v₀ fa - v₀ fa') (v₀ ringHomEqMatrix)) hNatDegreeLeG
    (fun _ => hcoefImpl _ (mvPolynomialMembership_11 𝓜 (wittVector_33 hDifferentiableAtEqBy m) (monotoneWittVector_2 hNatDegreeLeG m) hc₀ hT₀ cardInProof_129
      (hv₀ ringHomEqMatrix)))
    (fun _ a ha => mvPolynomialMembership_10 𝓜 _ _ _ _ a ha)
  obtain ⟨η', existsCongr⟩ := hfix p (MatrixCoeffCarrier K (m + 1) Φ) Unit (Fin s) hDifferentiableAtEqBy m (maxSupportSup 𝓜) t
    (fun _ => mvPolynomialInProof_152 𝓜 c₀ (fun i => v₀ (𝓜.fr 𝓜.root i)) (v₀ fb)) hNatDegreeLeG
    (fun _ => hcoefImpl _ (mvPolynomialMembership_9 𝓜 (wittVector_33 hDifferentiableAtEqBy m) (monotoneWittVector_2 hNatDegreeLeG m) hc₀ hT₀ (hv₀ fb)))
    (fun _ a ha => mvPolynomialMembership_8 𝓜 _ _ _ a ha)
  set isUnitInProof_125 := aevalIdentity p (fun _ : Fin s => m + 1) (MatrixCoeffCarrier K (m + 1) Φ) with aevalIdentity_911
  set toAffinePoint_15 : WittVector p (MatrixCoeffCarrier K (m + 1) Φ) →+*
      WittVector p (idealMvPowerSeries (MatrixCoeffCarrier K (m + 1) Φ) fun _ : Fin s => m + 1) :=
    WittVector.map C with hWittVectorEqToRingHom
  set ρ : Pt p Φ (idealMvPowerSeries (MatrixCoeffCarrier K (m + 1) Φ) fun _ : Fin s => m + 1) := fun f => matrixZMod 𝓜 (toAffinePoint_15 ∘ c₀)
    (fun i => toAffinePoint_15 (v₀ (𝓜.fr 𝓜.root i))) (toAffinePoint_15 (v₀ fa - v₀ fa')) (toAffinePoint_15 (v₀ fb)) (toAffinePoint_15 ∘ v₀) isUnitInProof_125
    (η ()) (η' ()) f
    with faInProof_2
  refine ⟨ρ, ?_, ?_⟩
  · set Ψ := mvPolynomialInProof_29 hDifferentiableAtEqBy (depInProof_2 p : elimInr (fun _ : Fin s => m + 1) → ℕ) (2 * (maxSupportSup 𝓜 : ℤ))
    have hΨ : Monotone Ψ.F := monotoneMvPolynomial_2 hNatDegreeLeG _ _
    have hC' : ∀ {w γ'}, w ∈ (wittVector_33 hDifferentiableAtEqBy m).F γ' → toAffinePoint_15 w ∈ (wittVector_33 Ψ m).F γ' := fun hw j hj => by
      change (toAffinePoint_15 _).coeff j ∈ Ψ.F _
      rw [hWittVectorEqToRingHom, WittVector.map_coeff]; exact mvPolynomialMembership_4 _ _ (hw j hj)
    have hWittVectorIdentity_6 : ∀ i, isUnitInProof_125 i ∈ (wittVector_33 Ψ m).F 0 := fun i j hj => by
      have h : (isUnitInProof_125 i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by simp [aevalIdentity_911, aevalIdentity, hj]
      change (isUnitInProof_125 i).coeff j ∈ Ψ.F _
      rw [h, zero_mul]
      exact mvPolynomialMembership_3 hNatDegreeLeG _ (by positivity) _
    have hFaInProof_2 : ∀ ζ : Pt p Unit (idealMvPowerSeries (MatrixCoeffCarrier K (m + 1) Φ) fun _ : Fin s => m + 1), (∀ j ≤ m, ∀ J,
        ((ζ ()).coeff j).coeff J ∈ hDifferentiableAtEqBy.F (2 * (maxSupportSup 𝓜 : ℤ) * ∑ k, (mapDomainEqDegree p J k : ℤ))) →
          ζ () ∈ (wittVector_33 Ψ m).F 0 := fun ζ h j hj J => by
      have hs : (∑ k, (mapDomainEqDegree p J k : ℤ)) = (Finsupp.weight (depInProof_2 p) J : ℤ) := by
        rw [← sumEqFinsupp, Nat.cast_sum]
      have := h j hj J
      rw [hs] at this
      simpa using this
    have hWittVectorIdentity_7 : ∀ f, ρ f ∈ (wittVector_33 Ψ m).F (1 + (supportSup_3 (𝓜.el f) + 1)) := fun f =>
      matrixZModMemSupportSup 𝓜 (wittVector_33 Ψ m) (monotoneWittVector_2 hΨ m) (fun g => hC' (hc₀ g)) (fun i => hC' (hT₀ i))
        (hC' cardInProof_129)
        (hC' (hv₀ fb)) (fun f => hC' (hv₀ f)) hWittVectorIdentity_6 (hFaInProof_2 η fun j hj => (hη () j hj).2.1)
        (hFaInProof_2 η' fun j hj => (existsCongr () j hj).2.1) f
    set G := depInProof_28 p (MatrixCoeffCarrier K (m + 1) Φ) (Fin s) (m + 1) with circleMapInProof_7
    have htop : ∀ w, w ∈ (wittVector_33 (p := p) G m).F 0 := fun w j _ => by
      simpa using pMemDep_2 (w.coeff j)
    set idealWittVector_3 := idealInProof_14 (wittVector_33 G m) htop (-1)
    have hIntegerIdentity_2 : ∀ i, isUnitInProof_125 i ∈ idealWittVector_3 := fun i j hj => aevalIdentityMemDep_2 i hj
    have hFaInProof : ∀ ζ : Pt p Unit (idealMvPowerSeries (MatrixCoeffCarrier K (m + 1) Φ) fun _ : Fin s => m + 1), (∀ j ≤ m,
        (ζ ()).coeff j ∈ submoduleDep_3 p (fun _ : Fin s => m + 1) (MatrixCoeffCarrier K (m + 1) Φ) 1 ((p : ℝ) ^ j / p ^ m)) →
          ζ () ∈ idealWittVector_3 := fun ζ h j hj => pMemDep_3 (h j hj)
    have hMulEqMulMem : ∀ f, ρ f ∈ idealWittVector_3 := fun f => matrixZModMemI 𝓜 idealWittVector_3 _ _ _ _ _ hIntegerIdentity_2
      (hFaInProof η fun j hj => (hη () j hj).1) (hFaInProof η' fun j hj => (existsCongr () j hj).1) f
    intro f j hj
    have hj' : j ≤ m := Nat.le_of_lt_succ hj
    have hG : ∀ a ∈ ((ρ f).coeff j).support, p ^ j ≤ Finsupp.weight (depInProof_2 p) a := by
      have h1 := hMulEqMulMem f j hj'
      have h2 : (ρ f).coeff j ∈ (WittVectorDegrees.mvPolynomialInProof_14 (MatrixCoeffCarrier K (m + 1) Φ) fun v : elimInr (fun _ : Fin s => m + 1) =>
          -(depInProof_2 p v : ℤ)).F (-((p ^ j : ℕ) : ℤ)) := by simpa [circleMapInProof_7, depInProof_28] using h1
      exact (WittVectorDegrees.mvPolynomialIff_3).1 h2
    have hpj : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
    refine ⟨?_, fun J => ?_⟩
    · by_contra h0
      have := hG 0 (mem_support_iff.2 h0)
      rw [map_zero] at this
      omega
    · by_cases hJImpl : J ∈ ((ρ f).coeff j).support
      swap
      · rw [notMem_support_iff.1 hJImpl]; exact zero_mem _
      have hw : ((p ^ j : ℕ) : ℤ) ≤ (Finsupp.weight (depInProof_2 p) J : ℤ) := by
        exact_mod_cast hG J hJImpl
      have hjd : (supportSup_3 (𝓜.el f) : ℤ) ≤
          (Finset.univ.sup fun f => supportSup_3 (𝓜.el f) : ℕ) := by
        exact_mod_cast Finset.le_sup (f := fun f => supportSup_3 (𝓜.el f)) (Finset.mem_univ f)
      have hmem : ((ρ f).coeff j).coeff J ∈
          hDifferentiableAtEqBy.F ((univSup_7 𝓜 * Finsupp.weight (depInProof_2 p) J : ℕ) : ℤ) := by
        refine hNatDegreeLeG ?_ (hWittVectorIdentity_7 f j hj' J)
        push_cast at hw ⊢
        simp only [univSup_7]
        push_cast
        have e1 := mul_le_mul_of_nonneg_left hw
          (by positivity : (0 : ℤ) ≤ (supportSup_3 (𝓜.el f) : ℤ) + 2)
        have e2 := mul_le_mul_of_nonneg_right (by linarith : (supportSup_3 (𝓜.el f) : ℤ) + 2 ≤
          ((Finset.univ.sup fun f => supportSup_3 (𝓜.el f) : ℕ) : ℤ) + 2)
          (by positivity : (0 : ℤ) ≤ (Finsupp.weight (depInProof_2 p) J : ℤ))
        nlinarith
      have hValuationEqBy_2 := (WittVectorDegrees.mvPolynomialIffPolynomialCondition (w := depInProof_3 p (m + 1) (Finset.univ : Finset Φ))).1 hmem
      rw [submoduleDep, mem_restrictSupport_iff]
      intro a ha
      have h1 := hValuationEqBy_2 a (Finset.mem_coe.1 ha)
      have h2 := finsuppEqPow (p := p) (dep := fun _ : Φ => m + 1) (n := m + 1) (fun _ => le_rfl)
        Finset.univ a
      have h3 := powEqFinsupp (p := p) J
      have hind : valuationLtOne_2 (Finset.univ : Finset Φ) = 1 := funext fun l => by simp [valuationLtOne_2]
      rw [hind] at h2
      change asIdealEqP p 1 a ≤ (univSup_7 𝓜 : ℝ) * asIdealEqP p 1 J
      have hpn : (0 : ℝ) < (p : ℝ) ^ (m + 1) := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
      have h4 : (Finsupp.weight (depInProof_3 p (m + 1) (Finset.univ : Finset Φ)) a : ℝ) ≤
          univSup_7 𝓜 * (Finsupp.weight (depInProof_2 p) J : ℝ) := by exact_mod_cast h1
      have h5 : asIdealEqP p 1 a * (p : ℝ) ^ (m + 1) ≤
          ((univSup_7 𝓜 : ℝ) * asIdealEqP p 1 J) * (p : ℝ) ^ (m + 1) := by
        rw [← h2, mul_assoc, h3]
        have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
        nlinarith
      exact le_of_mul_le_mul_right h5 hpn
  · intro A _ _ T ε Θ v hP hε
    rcases subsingleton_or_nontrivial A with hA | hA
    · have : Subsingleton (WittVector p A) :=
        ⟨fun x y => WittVector.ext fun _ => Subsingleton.elim _ _⟩
      exact ⟨Θ, v,
        ⟨isUnit_of_subsingleton _, Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
        fun _ _ _ => Subsingleton.elim _ _⟩
    have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
    set isAdicCompleteIdeal_2 : γ → WittVector p A := fun g => WittVector.map (algebraMap K A) (c g) with hCNotMemAdjoin
    set aevalEqEval_4 : MatrixCoeffCarrier K (m + 1) Φ →+* A := (ev K (fun _ : Φ => m + 1) v).toRingHom with hMulEqMapMul_3
    set E : (idealMvPowerSeries (MatrixCoeffCarrier K (m + 1) Φ) fun _ : Fin s => m + 1) →+* A :=
      eval₂Hom aevalEqEval_4 fun x => (ε x.1.1).coeff x.1.2 with hE
    set tr : WittVector p A →+* TruncatedWittVector p (m + 1) A := WittVector.truncate (m + 1)
    have hsatImpl : AevalCondition_2 I isAdicCompleteIdeal_2 := fun q hq => by
      have h := congrArg (WittVector.map (algebraMap K A)) (hc q hq)
      rw [map_zero] at h
      rw [← h, aeval_eq_eval₂Hom, aeval_eq_eval₂Hom, ← RingHom.comp_apply, comp_eval₂Hom,
        RingHom.ext_int ((WittVector.map (algebraMap K A)).comp (algebraMap ℤ _)) (algebraMap ℤ _)]
    obtain ⟨-, hinv, oneLeExpExp, -, -⟩ := hH (WittVector p A) isAdicCompleteIdeal_2 T Θ v hsatImpl hP.1 hP.2.1 hP.2.2
    obtain ⟨hPowEqMulLeMulOfNonnegRight, hb, he⟩ := hC (WittVector p A) isAdicCompleteIdeal_2 T Θ v hsatImpl hP.1 hP.2.1 hP.2.2
    have s1 : ∀ w, WittVector.map E (toAffinePoint_15 w) = WittVector.map aevalEqEval_4 w := fun w =>
      WittVector.ext fun j => by simp [hE, hWittVectorEqToRingHom, WittVector.map_coeff]
    have s2 : ∀ g, WittVector.map aevalEqEval_4 (c₀ g) = isAdicCompleteIdeal_2 g := fun g =>
      WittVector.ext fun j => by simp [wittVectorAlgebraMap_4, hCNotMemAdjoin, hMulEqMapMul_3, WittVector.map_coeff]
    have s3Impl : ∀ f, tr (WittVector.map aevalEqEval_4 (v₀ f)) = tr (v f) := fun f =>
      wittVectorIdentity_2 (K := K) (dep := fun _ : Φ => m + 1) v f
    have s4Impl : ∀ i, tr (WittVector.map E (isUnitInProof_125 i)) = tr (ε i) := fun i =>
      wittVectorIdentity_10 aevalEqEval_4 ε i
    have synthInstanceCheckSynthOrder : tr (v fa) - tr (v fa') = tr Θ := by rw [← map_sub, hPowEqMulLeMulOfNonnegRight]
    have hkill : ∀ P ∈ submoduleDep_3 p (fun _ : Fin s => m + 1) (MatrixCoeffCarrier K (m + 1) Φ) 1 t, E P = 0 :=
        fun P hP => by
      rw [P.as_sum, map_sum]
      refine Finset.sum_eq_zero fun J hJImpl => ?_
      have hdegImpl : (t : ℝ) ≤ asIdealEqP p 1 J := ((mem_restrictSupport_iff _).1 hP) (Finset.mem_coe.2 hJImpl)
      have h0 := hε J hdegImpl
      simp only [ev, aeval_monomial, map_one, one_mul] at h0
      rw [hE, eval₂Hom_monomial, h0, mul_zero]
    have isNilpotentInProof_21 : ∀ x : elimInr (fun _ : Fin s => m + 1), IsNilpotent ((ε x.1.1).coeff x.1.2) :=
      isNilpotentCoeff (K := K) ε hε
    have hSupportDistinct : ∀ P : idealMvPowerSeries (MatrixCoeffCarrier K (m + 1) Φ) (fun _ : Fin s => m + 1), (∀ a ∈ P.support, a ≠ 0) →
        IsNilpotent (E P) := fun P hP => by
      have hspanImpl : P ∈ Ideal.span (X '' Set.univ) := mem_ideal_span_X_image.2 fun a ha => by
        obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (hP a ha)
        exact ⟨i, Set.mem_univ _, by simpa using hi⟩
      have hle : Ideal.span (X '' Set.univ) ≤ (nilradical A).comap E :=
          Ideal.span_le.2 fun _ ⟨x, _, hx⟩ => by
        rw [← hx]
        change E (X x) ∈ nilradical A
        rw [hE, eval₂Hom_X']
        exact mem_nilradical.2 (isNilpotentInProof_21 x)
      exact mem_nilradical.1 (hle hspanImpl)
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have isNilpotentCoeff_2 : IsNilpotent ((WittVector.map E (η ())).coeff 0) := by
      rw [WittVector.map_coeff]
      refine hSupportDistinct _ fun a ha h0 => ?_
      have h := ((mem_restrictSupport_iff _).1 (hη () 0 (Nat.zero_le m)).1) (Finset.mem_coe.2 ha)
      subst h0
      have hd0Impl : asIdealEqP p 1 (0 : ProjectiveVarietiesCondition fun _ : Fin s => m + 1) = 0 := by simp [asIdealEqP]
      have : (0 : ℝ) < (p : ℝ) ^ 0 / p ^ m := div_pos (by simp) (pow_pos hp0 m)
      simp only [Set.mem_ofPred_eq, hd0Impl] at h
      linarith
    have hSubmoduleMatrixEqBy : ∀ (ζ : Pt p Unit (idealMvPowerSeries (MatrixCoeffCarrier K (m + 1) Φ) fun _ : Fin s => m + 1))
        (N : MvPolynomial (Unit ⊕ Fin s) (WittVector p (MatrixCoeffCarrier K (m + 1) Φ))),
        (∀ j ≤ m, (ζ () - eval₂ toAffinePoint_15 (Sum.elim ζ isUnitInProof_125) N).coeff j ∈ submoduleDep_3 p _ (MatrixCoeffCarrier K (m + 1) Φ) 1 t) →
          tr (WittVector.map E (ζ ())) =
            eval₂Hom ((tr.comp (WittVector.map E)).comp toAffinePoint_15)
              (fun i => (tr.comp (WittVector.map E)) (Sum.elim ζ isUnitInProof_125 i)) N :=
      fun ζ N h => by
        have h1 : tr (WittVector.map E (ζ () - eval₂ toAffinePoint_15 (Sum.elim ζ isUnitInProof_125) N)) = tr 0 :=
          WittVectorDegrees.wittVectorIffCoeff.2 fun j hj => by
            rw [WittVector.map_coeff, WittVector.zero_coeff]; exact hkill _ (h j hj)
        rw [map_sub, map_sub, map_zero, sub_eq_zero] at h1
        rw [h1, ← comp_eval₂Hom]
        rfl
    have algebraMapInProof_165 : tr (WittVector.map E (η ())) = tr (-v ringHomEqMatrix * (evalDerivation isAdicCompleteIdeal_2 (fun i => T i + ε i)
        (Θ + WittVector.map E (η ())) 𝓜.W - evalDerivation isAdicCompleteIdeal_2 T Θ 𝓜.W -
        evalDerivation isAdicCompleteIdeal_2 T Θ (Polynomial.derivative 𝓜.W) * WittVector.map E (η ()))) := by
      rw [hSubmoduleMatrixEqBy η _ fun j hj => (hη () j hj).2.2, evalEqMatrix_2]
      simp only [map_mul, map_neg, map_sub, map_add, elimIdentity, Function.comp_def,
        RingHom.comp_apply, Sum.elim_inl, Sum.elim_inr, s1, s2, s3Impl, s4Impl, oneLeExpExp, synthInstanceCheckSynthOrder]
    have hWittVectorEqDerivation : tr (WittVector.map E (η' ())) = tr (-v fb * (derivationInProof_2 isAdicCompleteIdeal_2 (fun i => T i + ε i) 𝓜.dl -
        derivationInProof_2 isAdicCompleteIdeal_2 T 𝓜.dl) * (v fb + WittVector.map E (η' ()))) := by
      rw [hSubmoduleMatrixEqBy η' _ fun j hj => (existsCongr () j hj).2.2, evalEqDerivation_2]
      simp only [map_mul, map_neg, map_sub, map_add, wittVectorEqDerivation, Function.comp_def,
        RingHom.comp_apply, Sum.elim_inl, Sum.elim_inr, s1, s2, s3Impl, s4Impl, oneLeExpExp]
    have hMem_27 : ∀ f, tr (WittVector.map E (ρ f)) = tr (matrixZMod 𝓜 isAdicCompleteIdeal_2 T Θ (v fb) v ε
        (WittVector.map E (η ())) (WittVector.map E (η' ())) f) := fun f => by
      simp only [faInProof_2, matrixZModIdentity_7, Function.comp_def, s1, s2, s3Impl, s4Impl, oneLeExpExp, map_sub, synthInstanceCheckSynthOrder]
    obtain ⟨carrierInProof, v', hP', hEqImpl⟩ := existsWittVectorIsPoint 𝓜 hlift m fb ringHomEqMatrix hP hinv hb he
      (fun i => isNilpotentInProof_21 ⟨(i, 0), Nat.succ_pos m⟩) isNilpotentCoeff_2 algebraMapInProof_165 hWittVectorEqDerivation
    refine ⟨carrierInProof, v', hP', fun f => ?_⟩
    have h := hEqImpl f
    rw [addIffWittVector] at h ⊢
    rw [h, map_mul, map_mul, map_add, map_add, map_one, hMem_27]

private theorem mulBoundInProof_67 {σ : Type} {g : ℕ} {a : Polynomial (MvPolynomial σ ℤ)}
    (h : NatDegreeBoundedDegreeCondition g a) : supportSup_3 a ≤ 2 * g :=
  Finset.sup_le fun k hk => by
    have h1 := (h.2 k).1
    have h2 := Polynomial.le_natDegree_of_mem_supp k hk
    have h3 := h.1
    omega

private theorem polynomialLeMul_2 {σ : Type} {g : ℕ}
    {a : Polynomial (MvPolynomial σ ℤ)} (h : NatDegreeBoundedDegreeCondition g a) :
    supportSup_3 (Polynomial.derivative a) ≤ 2 * g :=
  Finset.sup_le fun k hk => by
    have hNeInProof : a.coeff (k + 1) ≠ 0 := fun h0 => by
      simp [Polynomial.mem_support_iff, Polynomial.coeff_derivative, h0] at hk
    have h1 : ((Polynomial.derivative a).coeff k).totalDegree ≤ g := by
      rw [Polynomial.coeff_derivative]
      refine (totalDegree_mul _ _).trans ?_
      have : ((k : MvPolynomial σ ℤ) + 1) = C ((k : ℤ) + 1) := by simp
      rw [this, totalDegree_C, add_zero]
      exact (h.2 (k + 1)).1
    have h2 := Polynomial.le_natDegree_of_ne_zero hNeInProof
    have h3 := h.1
    omega

private theorem addBound_97 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s g : ℕ}
    {𝓜 : ModelInProof γ s Φ B} (h : CardBoundedDegreeCondition g 𝓜) : univSup_7 𝓜 ≤ 6 * g + 6 := by
  obtain ⟨-, hdl, hW, hOneIdentity_13, -⟩ := h
  have he : Finset.univ.sup (fun f => supportSup_3 (𝓜.el f)) ≤ 2 * g :=
    Finset.sup_le fun f _ => mulBoundInProof_67 (hOneIdentity_13 f)
  have hf : maxSupportSup 𝓜 ≤ 2 * g + 2 := by
    have := mulBoundInProof_67 hW
    have := polynomialLeMul_2 hW
    have := hdl.1
    simp only [maxSupportSup]
    omega
  simp only [univSup_7]
  omega

private theorem addBound_89 {a : ℕ} {G G' : ℕ → ℕ} (hG : MatrixTranslateIsSymmPhaseCases a G G') (g : ℕ) :
    6 * g + 6 ≤ G' g := by
  obtain ⟨⟨hmono, hcastInProof⟩, hitImpl⟩ := hG
  have toIntegerInProof : ∀ b, (b + 2) ^ 3 ≤ G b := fun b => by
    refine le_trans ?_ (hcastInProof b)
    have h3 : 3 ≤ (a + 10) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (a + 10))
    calc (b + 2) ^ 3 ≤ (a + b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3
  have hle : ∀ b, b ≤ G b := fun b =>
    (le_trans (by omega) (Nat.le_self_pow (by norm_num) (b + 2))).trans (toIntegerInProof b)
  have hPowEqHmono : G^[1] g ≤ G^[9] g := hmono.monotone_iterate_of_le_map (hle g) (by norm_num)
  have aevalEqEvalEval : 6 * g + 6 ≤ (g + 2) ^ 3 := by
    ring_nf; nlinarith [Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
  calc 6 * g + 6 ≤ (g + 2) ^ 3 := aevalEqEvalEval
    _ ≤ G g := toIntegerInProof g
    _ = G^[1] g := rfl
    _ ≤ G^[9] g := hPowEqHmono
    _ ≤ G' g := hitImpl g

theorem HeightResidueShortCoversData.addBoundNatDegree : IntermediateFieldSubmoduleMatrixData ModelIdealCondition := by
  intro a G G' hG γ Φ B _ _ _ s 𝓜 I g hH hC hB
  exact ⟨univSup_7 𝓜, (addBound_97 hB).trans (addBound_89 hG g),
    monomialEqWittVector hsuppWittVector PolynomialMonicCondition_2.natDegreeInProof 𝓜 I hH hC⟩

end Arithmetic.V.GrowthSteps
