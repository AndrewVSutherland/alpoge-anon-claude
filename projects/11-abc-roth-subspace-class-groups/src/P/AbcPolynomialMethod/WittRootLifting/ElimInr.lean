import P.AbcPolynomialMethod.WittRootLifting.IsAlgClosedSubfieldCondition
import P.AbcPolynomialMethod.WittRootLifting.WittVectorCharP
import P.AbcPolynomialMethod.WittRootLifting.AdjointEqAdj
import P.AbcPolynomialMethod.WittRootLifting.BaseChangeToAffine
import P.AbcPolynomialMethod.WittRootLifting.CoeffEqAdd
import P.AbcPolynomialMethod.WittRootLifting.WittVectorEqInjective
import P.AbcPolynomialMethod.NumberFieldAtomBounds.MonomialMemSubmoduleDep
import P.AbcPolynomialMethod.WittRootLifting.PrimeCharPCondition
import P.AbcPolynomialMethod.WittRootLifting.SubmoduleMemMap
import P.AbcPolynomialMethod.WittRootLifting.SumMemSubmodule
import P.AbcPolynomialMethod.WittRootLifting.WittVector

section

noncomputable section

namespace ExplicitBounds.elimIdentity_128

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Polynomial

variable {γ ι : Type}

theorem derivationIdentity_2 {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (c : γ → S)
    (x : ι → S) : f.comp (mvPolynomialInProof_13 c x) = mvPolynomialInProof_13 (f ∘ c) (f ∘ x) :=
  MvPolynomial.ringHom_ext
      (fun _ => by simp [mvPolynomialInProof_13]) fun i => by cases i <;> simp [mvPolynomialInProof_13]

theorem mvPolynomialAeval_2 {S T : Type} [CommRing S] [CommRing T] (f : S →+* T)
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (h : AevalCondition_3 I c) : AevalCondition_3 I
        (f ∘ c) :=
  fun g hg => by
    simpa [MvPolynomial.comp_aeval_apply, Function.comp_def] using congrArg f.toIntAlgHom (h g hg)

theorem evalNeZero_11 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {Ω : Type}
    [Field Ω] [Algebra K Ω] {n : ℕ} (hn : 0 < n) (x : Pt p ι Ω)
    (hx : Function.Injective (ev K (fun _ : ι => n) x)) {κ : Type} (e : κ → ι) (θ : ι)
    (he : ∀ l, e l ≠ θ) (c : γ → K) (W : (MvPolynomial (γ ⊕ κ) ℤ)[X]) (hW : W.Monic) :
    W.eval₂ (mvPolynomialInProof_13 (algebraMap K Ω ∘ c)
        fun l => (x (e l)).coeff 0) ((x θ).coeff 0) ≠ 0 := by
  classical
  let v : ι → idealMvPowerSeries K fun _ : ι => n := fun l => MvPolynomial.X ⟨(l, 0), hn⟩
  let h : MvPolynomial (γ ⊕ κ) ℤ →+* idealMvPowerSeries K
      fun _ : ι => n := mvPolynomialInProof_13 (MvPolynomial.C ∘ c) (v ∘ e)
  let φ : idealMvPowerSeries K (fun _ : ι => n) →ₐ[K] (idealMvPowerSeries K fun _ : ι => n)[X] :=
    MvPolynomial.aeval fun w => if w = ⟨(θ, 0), hn⟩ then X else C (MvPolynomial.X w)
  have hφ : (φ : idealMvPowerSeries K (fun _ : ι => n) →+* (idealMvPowerSeries K fun _ : ι => n)[X]).comp h = C.comp h := by
    refine MvPolynomial.ringHom_ext (fun _ => by simp [h, mvPolynomialInProof_13]) fun i => ?_
    rcases i with g | l
    · simp [h, mvPolynomialInProof_13, φ]
    · have hNeInProof : (⟨(e l, 0), hn⟩ : elimInr fun _ : ι => n) ≠ ⟨(θ, 0), hn⟩ := fun h' =>
        he l (congrArg (fun w : elimInr fun _ : ι => n => w.1.1) h')
      simp only [h, mvPolynomialInProof_13, RingHom.coe_comp, Function.comp_apply,
          MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X, Sum.elim_inr, v]
      exact (MvPolynomial.aeval_X _ _).trans (ite_eq_right_iff.2 fun h' => (hNeInProof h').elim)
  have hQ : (φ : idealMvPowerSeries K (fun _ : ι => n) →+* (idealMvPowerSeries K fun _ : ι => n)[X]) (W.eval₂ h (v θ)) =
      W.map h := by
    have hX : (φ : idealMvPowerSeries K (fun _ : ι => n) →+* (idealMvPowerSeries K fun _ : ι => n)[X]) (v θ) = X :=
      (MvPolynomial.aeval_X _ _).trans (ite_eq_left_iff.2 fun h' => (h' rfl).elim)
    rw [Polynomial.hom_eval₂, hφ, ← Polynomial.eval₂_map, hX, Polynomial.eval₂_C_X]
  have hNeInProof : W.eval₂ h (v θ) ≠ 0 := fun h0 => (hW.map h).ne_zero (by rw [← hQ, h0, map_zero])
  have logHeightLeFinrank : (ev K (fun _ : ι => n) x : idealMvPowerSeries K (fun _ : ι => n) →+* Ω) (W.eval₂ h (v θ)) =
      W.eval₂ (mvPolynomialInProof_13 (algebraMap K Ω ∘ c) fun l => (x (e l)).coeff 0) ((x θ).coeff 0) := by
    rw [Polynomial.hom_eval₂]
    congr 1
    · refine MvPolynomial.ringHom_ext (fun _ => by simp [h, mvPolynomialInProof_13]) fun i => ?_
      rcases i with g | l
      · simp [h, mvPolynomialInProof_13, ev]
      · simp only [h, mvPolynomialInProof_13, RingHom.coe_comp, Function.comp_apply,
          MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_X, Sum.elim_inr, v]
        exact MvPolynomial.aeval_X _ _
    · exact MvPolynomial.aeval_X _ _
  rw [← logHeightLeFinrank]
  exact (map_ne_zero_iff _ hx).2 hNeInProof

def elimInr_17 {ζ : Type} (n : ℕ) (v : elimInr fun _ : ζ => n) : elimInr fun _ : Option ζ => n :=
  ⟨(some v.1.1, v.1.2), v.2⟩

private theorem injectiveElimInr_5 {ζ : Type} (n : ℕ) : Function.Injective (elimInr_17 (ζ := ζ) n) := by
  rintro ⟨⟨a, j⟩, ha⟩ ⟨⟨b, l⟩, hb⟩ h
  cases h
  rfl

theorem mvPolynomialMembership_13 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ}
    {k : ℝ} {R : idealMvPowerSeries K fun _ : ζ => n} (hR : R ∈ submoduleDep p _ K 1 k) :
    MvPolynomial.rename (elimInr_17 n) R ∈ submoduleDep p _ K 1 k := by
  classical
  refine depIffSupport.2 fun b hb => ?_
  rw [MvPolynomial.support_rename_of_injective (injectiveElimInr_5 n), Finset.mem_image] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  refine le_of_eq_of_le ?_ (depIffSupport.1 hR a ha)
  rw [asIdealEqP, asIdealEqP, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj (injectiveElimInr_5 n)]
  rfl

private theorem powEqOne_6 (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Nat.cast_pow, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn, div_self (pow_ne_zero _ hp)]

theorem mvPolynomialMembership_6 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ}
    (hn : 0 < n) (w : ζ) :
    (MvPolynomial.X ⟨(w, 0), hn⟩ : idealMvPowerSeries K fun _ : ζ => n) ^ p ^ (n - 1) ∈ submoduleDep p _ K 1 1 := by
  have h := powMemDep (depMembership_6 p K (⟨(w, 0), hn⟩ : elimInr fun _ : ζ => n)) (p ^ (n - 1))
  simp only [natDegreeBound, zero_add, pow_one] at h
  rwa [powEqOne_6 p hn] at h

theorem coeffNeZero_16 (p : ℕ) [Fact p.Prime] {Ω : Type} [Field Ω] {N : ℕ}
    (ε : Fin N → WittVector p Ω) (h0 : ∀ i, (ε i).coeff 0 ≠ 0)
    (hinj : Function.Injective fun i => (ε i).coeff 0) (i : Fin N) :
    (derivativeEval ε i).coeff 0 ≠ 0 := by
  have e : (derivativeEval ε i).coeff 0 =
      (derivative (∏ j, (X - C ((ε j).coeff 0)))).eval ((ε i).coeff 0) * (ε i).coeff 0 := by
    change WittVector.constantCoeff (derivativeEval ε i) = _
    rw [derivativeEval, map_mul, ← Polynomial.eval₂_hom, ← Polynomial.eval_map,
      ← Polynomial.derivative_map]
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  rw [e]
  refine mul_ne_zero ((Polynomial.separable_prod_X_sub_C_iff.2 hinj).eval₂_derivative_ne_zero
    (RingHom.id Ω) ?_) (h0 i)
  change (∏ j, (X - C ((ε j).coeff 0))).eval ((ε i).coeff 0) = 0
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem submoduleDepMembership_26 (N M n k : ℕ) (hn : 0 < n) :
    ∃ E k' : ℕ, 0 < E ∧ k ≤ k' ∧ ∀ (γ σ ν ζ φ : Type) (𝒜 : MvPolynomialPolynomialMonicRootData γ (σ ⊕ ν) ζ φ)
      (I : Ideal (MvPolynomial γ ℤ)) τ ℬ, 𝒜.W.natDegree = N →
      (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) → 𝒜.IsIntegralAlgebraMapCondition I → MvPolynomialAevalCondition_6 E τ →
      MvPolynomialNatDegreeValuesWittData 𝒜 M τ ℬ → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (ResidueGeometry.PrimeFieldClosure p)) f Q₀,
      AevalCondition_3 I c → IsAlgClosedSubfieldCondition 𝒜 p n k c f Q₀ →
      ∃ R' ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 k', ℬ.NumberFieldFormConditionCondition p n c f Q₀ R' := by
  obtain ⟨E, k₁, hE, trace⟩ := adjointEqAdj N M n (k + 1) hn
  refine ⟨E, max k (k₁ + 1), hE, le_max_left _ _, ?_⟩
  intro γ σ ν ζ φ 𝒜 I τ ℬ hN hM etaleLam hτ hℬ p _ c f Q₀ hc fibre
  subst hN
  refine baseChangeToAffine γ σ (Option ν) _ φ ℬ p n c f Q₀ ((max k (k₁ + 1) : ℕ) : ℝ) hn hℬ.trivial ?_
  intro Ω _ _ _ x β subringInProof_16 c' hinj hD insertOnePoint hβ
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (ResidueGeometry.PrimeFieldClosure p) Ω).injective p
  obtain ⟨u, hu, hValuationEqOne, hf⟩ :=
    hℬ.values (WittVector p Ω) c' x (WittVector.isUnit_of_coeff_zero_ne_zero _ hD)
  obtain ⟨hLatticeEqBy, hWittVector_20, hWittVector_19⟩ := hf f
  obtain ⟨hSubring_5, hSubring_3, hSubring_4, hArithmeticActionIdentity⟩ := hWittVector_19 subringInProof_16 insertOnePoint
  let cc : WittVector p Ω →+* Ω := WittVector.constantCoeff
  let x' : Pt p (σ ⊕ ν) Ω := x ∘ Sum.map id some
  let χ := mvPolynomialInProof_13 c' x'
  let ϑ := x (.inr none)
  have hlev : cc.comp χ = mvPolynomialInProof_13 (cc ∘ c') (cc ∘ x') := derivationIdentity_2 cc c' x'
  have hc0 : AevalCondition_3 I (cc ∘ c') :=
    mvPolynomialAeval_2 (cc.comp (WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) Ω))) hc
  have hD0 : cc (χ 𝒜.D) ≠ 0 := (hValuationEqOne.map cc).ne_zero
  have hsep : ((𝒜.W.map χ).map cc).Separable := by
    rw [Polynomial.map_map, hlev, Polynomial.separable_def]
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed Ω Ω _ _).2 fun a => ?_
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map, Polynomial.eval_map,
      Polynomial.eval_map]
    by_contra! h
    exact etaleLam Ω (cc ∘ c') (cc ∘ x') a hc0 (by rwa [← hlev]) h.1 h.2
  obtain ⟨carrierInProof_13, hMonic, hInjectiveEqCoeff⟩ := wittVectorConstantCoeff p Ω (𝒜.W.map χ) (𝒜.monic.map χ) hsep
  have hdegImpl : (𝒜.W.map χ).natDegree = 𝒜.W.natDegree := 𝒜.monic.natDegree_map χ
  set Θ : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => carrierInProof_13 (finCongr hdegImpl.symm i)
  have hW : 𝒜.W.map χ = ∏ i, (X - C (Θ i)) :=
    hMonic.trans (Fintype.prod_equiv (finCongr hdegImpl) _ _ fun i => rfl)
  have hInjectiveEqFinCongr : Function.Injective fun i => cc (Θ i) := hInjectiveEqCoeff.comp (finCongr hdegImpl.symm).injective
  have hu0 : cc u ≠ 0 := fun h0 => by simpa [h0] using congrArg cc hu
  have hEvalDerivationEqZero : cc ((𝒜.W.map χ).eval ϑ) ≠ 0 := by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, hlev,
      show cc ∘ c' = algebraMap (ResidueGeometry.PrimeFieldClosure p) Ω ∘ fun g => (c g).coeff 0 from
        funext fun g => WittVector.map_coeff _ _ _]
    exact evalNeZero_11 p (ResidueGeometry.PrimeFieldClosure p) hn x hinj (Sum.map id some) (.inr none)
      (by rintro (l | l) <;> simp) (fun g => (c g).coeff 0) 𝒜.W 𝒜.monic
  have hValueNonneg_21 : cc ((∏ i, (X - C (Θ i))).eval ϑ * u) ≠ 0 := by
    rw [← hW, map_mul]
    exact mul_ne_zero hEvalDerivationEqZero hu0
  obtain ⟨hε, hcoefImpl, hexpImpl⟩ := ExplicitBounds.EsymmEqMultisetEsymmComplEqUnivTheory.evalUniv Θ ϑ u (by rwa [← hW])
    fun h0 => hValueNonneg_21 (by rw [h0, map_zero])
  set ε : Fin 𝒜.W.natDegree → WittVector p Ω :=
    fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u
  have hε0 : ∀ i, cc (ε i) ≠ 0 := fun i h0 => hValueNonneg_21 (by rw [← hε i, map_mul, h0, zero_mul])
  have hInjectiveEqBy_3 : Function.Injective fun i => cc (ε i) := by
    intro i j hij
    have hi := congrArg cc (hε i)
    have hj := congrArg cc (hε j)
    rw [map_mul, map_sub] at hi hj
    dsimp only at hij
    exact hInjectiveEqFinCongr (sub_right_inj.1 (mul_left_cancel₀ (hε0 i) (by rw [hi, hij, hj])))
  rw [hW] at hSubring_5 hSubring_3 hSubring_4
  have hCoeffEqSubring : ∀ j : Fin 𝒜.W.natDegree, (∏ i, (X - C (ε i))).coeff j = subringInProof_16 (.inl j) :=
    fun j => (hcoefImpl j j.2).trans (hSubring_5 j).symm
  obtain ⟨R, aevalCoeff_5, hR⟩ := fibre Ω x' hD0
  set Dv := hValuationEqOne.unit
  set wittVector_121 := hLatticeEqBy.unit
  have hDv : (Dv : WittVector p Ω) = χ 𝒜.D := hValuationEqOne.unit_spec
  have hWittVectorEqEval : (wittVector_121 : WittVector p Ω) = ((𝒜.β f).map χ).eval ϑ := hLatticeEqBy.unit_spec
  set EvalElimCondition : Fin 𝒜.W.natDegree → Pt p ζ Ω := fun i w => ↑Dv⁻¹ * ((𝒜.z f w).map χ).eval (Θ i)
  set Z' : Fin 𝒜.W.natDegree → Option ζ → WittVector p Ω :=
    fun i o => o.elim (↑wittVector_121⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) (EvalElimCondition i)
  have oneLeExpExp : ∀ i, evalMvPolynomial c' x' (Θ i) 𝒜.W = 0 := fun i => by
    rw [evalMvPolynomial, ← Polynomial.eval_map, hW, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hAlgebraicIndependentGt : ∀ i w, χ 𝒜.D * EvalElimCondition i w = evalMvPolynomial c' x' (Θ i) (𝒜.z f w) := fun i w => by
    rw [← hDv, Units.mul_inv_cancel_left, Polynomial.eval_map]
    rfl
  have hTrueIdentity : ∀ i, χ 𝒜.D * (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = evalMvPolynomial c' x' (Θ i) (𝒜.β
      f) :=
    fun i => by
      rw [← hDv, Units.mul_inv_cancel_left, Polynomial.eval_map]
      rfl
  have hβ' : β = ↑Dv⁻¹ * ↑wittVector_121 := by
    have := hWittVector_20 β hβ
    rw [← hDv, ← hWittVectorEqEval] at this
    rw [← this, Units.inv_mul_cancel_left]
  have filterInProof_54 : cc β ≠ 0 := by rw [hβ']; exact ((Dv⁻¹ * wittVector_121).isUnit.map cc).ne_zero
  have hEvalIdentity_9 : ∀ i, cc (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = cc (Z' i none) * cc β := fun i => by
    rw [← map_mul, hβ']
    refine congrArg cc ?_
    change _ = (↑wittVector_121⁻¹ * ((𝒜.β f).map χ).eval (Θ i) : WittVector p Ω) * _
    rw [eq_comm, mul_comm, mul_assoc, Units.mul_inv_cancel_left]
  set R' : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : Option ζ => n) :=
    MvPolynomial.rename (elimInr_17 n) R * MvPolynomial.X ⟨(none, 0), hn⟩ ^ p ^ (n - 1)
  have hSubmoduleDepEqBy_2 : R' ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 ((k + 1 : ℕ) : ℝ) := by
    push_cast
    exact mulMemDep (mvPolynomialMembership_13 p _ aevalCoeff_5) (mvPolynomialMembership_6 p _ hn none)
  have logHeightLeFinrank : ∀ i, ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Option ζ => n) (Z' i) R' =
      ev (ResidueGeometry.PrimeFieldClosure p) _ (EvalElimCondition i) R * cc (Z' i none) ^ p ^ (n - 1) := fun i => by
    rw [map_mul, map_pow]
    congr 1
    · exact MvPolynomial.aeval_rename _ _ _
    · exact congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)
  have hy : ∀ i, ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹ =
      ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Option ζ => n) (Z' i) R' := fun i => by
    have hCastSuccIdentity_2 : ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ =
        cc (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) ^ p ^ (n - 1) * ev (ResidueGeometry.PrimeFieldClosure p) _ (EvalElimCondition i) R :=
      hR (Θ i) _ (EvalElimCondition i) (oneLeExpExp i) (hAlgebraicIndependentGt i) (hTrueIdentity i)
    rw [logHeightLeFinrank, hCastSuccIdentity_2, hEvalIdentity_9 i, mul_pow, mul_right_comm (_ ^ _) (cc β ^ _),
      mul_inv_cancel_right₀ (pow_ne_zero _ filterInProof_54), mul_comm]
  have hPowEqSubring : ∀ i w, ε i ^ M * Z' i w = ∑ j, subringInProof_16 (.inr (.inl (w, j))) * ε i ^ (M - j) := by
    rintro i (_ | w)
    · exact ExplicitBounds.EsymmEqMultisetEsymmComplEqUnivTheory.powEqSum_3 wittVector_121 (ε i) _ _ _
        (hexpImpl M ((𝒜.β f).map χ) i (Polynomial.natDegree_map_le.trans (hM f).1)) hSubring_4
    · exact ExplicitBounds.EsymmEqMultisetEsymmComplEqUnivTheory.powEqSum_3 Dv (ε i) _ _ _
        (hexpImpl M ((𝒜.z f w).map χ) i (Polynomial.natDegree_map_le.trans ((hM f).2 w))) (hSubring_3 w)
  have key := trace p (ResidueGeometry.PrimeFieldClosure p) _ (Option ζ) Ω subringInProof_16 ε Z' (fun w j => .inr (.inl (w, j))) R' _
    (coeffNeZero_16 p ε hε0 hInjectiveEqBy_3) (fun j hj => ⟨.inl ⟨j, hj⟩, hCoeffEqSubring ⟨j, hj⟩⟩)
    hPowEqSubring hSubmoduleDepEqBy_2 hy
  have hTU : cc (∑ i, derivativeEval ε i ^ E) * cc (subringInProof_16 (.inr (.inr ()))) = 1 := by
    rw [← map_mul, ← hτ (WittVector p Ω) ε, funext hCoeffEqSubring, hArithmeticActionIdentity, map_one]
  have hU : cc (subringInProof_16 (.inr (.inr ()))) ^ p ^ (n - 1) ∈ submoduleInProof_17 p (ResidueGeometry.PrimeFieldClosure p) n subringInProof_16 1 := by
    have := powMemMul
      (oneMulInProof (p := p) (ResidueGeometry.PrimeFieldClosure p) n subringInProof_16 (.inr (.inr ())) 0 hn) (p ^ (n - 1))
    rwa [one_mul, zero_add, pow_one, powEqOne_6 p hn] at this
  refine ⟨_, monotoneInProof_3 p (ResidueGeometry.PrimeFieldClosure p) n subringInProof_16 ?_ (mulMemAdd hU key), ?_⟩
  · push_cast
    linarith [le_max_right (k : ℝ) (k₁ + 1)]
  · change _ = cc β ^ p ^ (n - 1) * (cc (subringInProof_16 (.inr (.inr ()))) ^ p ^ (n - 1) *
      (cc (∑ i, derivativeEval ε i ^ E) ^ p ^ (n - 1) * _))
    rw [← mul_assoc (cc (subringInProof_16 _) ^ _), ← mul_pow, mul_comm (cc (subringInProof_16 _)), hTU, one_pow, one_mul,
      mul_comm _ (cc β ^ p ^ (n - 1))⁻¹, mul_inv_cancel_left₀ (pow_ne_zero _ filterInProof_54)]

end ExplicitBounds.elimIdentity_128
