module
public import P.EffectiveVojtaInequality.WittTaylorExpansion.HasseDerivWittVector
public import P.AbcPolynomialMethod.NumberFieldAtomBounds.MonomialMemSubmoduleDep

@[expose] public section

noncomputable section
namespace Arithmetic.V.UniformlyEncardCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Polynomial

variable {γ ι : Type}

theorem derivationIdentity_2 {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (c : γ → S) (x : ι → S) :
    f.comp (derivationInProof_2 c x) = derivationInProof_2 (f ∘ c) (f ∘ x) :=
  MvPolynomial.ringHom_ext (fun _ => by simp [derivationInProof_2]) fun i => by cases i <;> simp [derivationInProof_2]

theorem mvPolynomialAeval_2 {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → S} (h : AevalCondition_2 I c) : AevalCondition_2 I (f ∘ c) := by
  have e : ∀ g : MvPolynomial γ ℤ, MvPolynomial.aeval (f ∘ c) g = f (MvPolynomial.aeval c g) := fun g => by
    induction g using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp [ha, hb]
    | mul_X a i ha => simp [ha]
  exact fun g hg => by rw [e, h g hg, map_zero]

theorem evalNeZero_11 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {Ω : Type} [Field Ω] [Algebra K Ω]
    {n : ℕ} (hn : 0 < n) (x : Pt p ι Ω) (hx : Function.Injective (ev K (fun _ : ι => n) x)) {κ : Type}
    (e : κ → ι) (θ : ι) (he : ∀ l, e l ≠ θ) (c : γ → K) (W : Polynomial (MvPolynomial (γ ⊕ κ) ℤ))
    (hW : W.Monic) :
    W.eval₂ (derivationInProof_2 (algebraMap K Ω ∘ c) fun l => (x (e l)).coeff 0) ((x θ).coeff 0) ≠ 0 := by
  classical
  let v : ι → idealMvPowerSeries K fun _ : ι => n := fun l => MvPolynomial.X ⟨(l, 0), hn⟩
  let h : MvPolynomial (γ ⊕ κ) ℤ →+* idealMvPowerSeries K fun _ : ι => n := derivationInProof_2 (MvPolynomial.C ∘ c) (v ∘ e)
  let φ : idealMvPowerSeries K (fun _ : ι => n) →ₐ[K] Polynomial (idealMvPowerSeries K fun _ : ι => n) :=
    MvPolynomial.aeval fun w => if w = ⟨(θ, 0), hn⟩ then X else C (MvPolynomial.X w)
  have hφ : (φ : idealMvPowerSeries K (fun _ : ι => n) →+* Polynomial (idealMvPowerSeries K fun _ : ι => n)).comp h = C.comp h := by
    refine MvPolynomial.ringHom_ext (fun _ => by simp [h, derivationInProof_2]) fun i => ?_
    rcases i with g | l
    · simp [h, derivationInProof_2, φ]
    · have hNeInProof : (⟨(e l, 0), hn⟩ : elimInr fun _ : ι => n) ≠ ⟨(θ, 0), hn⟩ := fun h' =>
        he l (congrArg (fun w : elimInr fun _ : ι => n => w.1.1) h')
      simp only [h, derivationInProof_2, RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X, Sum.elim_inr, v]
      exact (MvPolynomial.aeval_X _ _).trans (if_neg hNeInProof)
  have hQ : (φ : idealMvPowerSeries K (fun _ : ι => n) →+* Polynomial (idealMvPowerSeries K fun _ : ι => n)) (W.eval₂ h (v θ)) = W.map h := by
    rw [Polynomial.hom_eval₂, hφ, ← Polynomial.eval₂_map]
    have hX : (φ : idealMvPowerSeries K (fun _ : ι => n) →+* Polynomial (idealMvPowerSeries K fun _ : ι => n)) (v θ) = X :=
      (MvPolynomial.aeval_X _ _).trans (if_pos rfl)
    rw [hX, Polynomial.eval₂_C_X]
  have hNeInProof : W.eval₂ h (v θ) ≠ 0 := fun h0 => (hW.map h).ne_zero (by rw [← hQ, h0, map_zero])
  have logHeightLeFinrank : (ev K (fun _ : ι => n) x : idealMvPowerSeries K (fun _ : ι => n) →+* Ω) (W.eval₂ h (v θ)) =
      W.eval₂ (derivationInProof_2 (algebraMap K Ω ∘ c) fun l => (x (e l)).coeff 0) ((x θ).coeff 0) := by
    rw [Polynomial.hom_eval₂]
    congr 1
    · refine MvPolynomial.ringHom_ext (fun _ => by simp [h, derivationInProof_2]) fun i => ?_
      rcases i with g | l
      · simp [h, derivationInProof_2, ev]
      · simp only [h, derivationInProof_2, RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_X, Sum.elim_inr, v]
        exact MvPolynomial.aeval_X _ _
    · exact MvPolynomial.aeval_X _ _
  rw [← logHeightLeFinrank]
  exact (map_ne_zero_iff _ hx).2 hNeInProof

def elimInr_17 {ζ : Type} (n : ℕ) (v : elimInr fun _ : ζ => n) : elimInr fun _ : Option ζ => n :=
  ⟨(some v.1.1, v.1.2), v.2⟩

theorem injectiveElimInr_5 {ζ : Type} (n : ℕ) : Function.Injective (elimInr_17 (ζ := ζ) n) := by
  rintro ⟨⟨a, j⟩, ha⟩ ⟨⟨b, l⟩, hb⟩ h
  simp only [elimInr_17, Subtype.mk.injEq, Prod.mk.injEq, Option.some.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem mvPolynomialMembership_13 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ} {k : ℝ}
    {R : idealMvPowerSeries K fun _ : ζ => n} (hR : R ∈ submoduleDep p _ K 1 k) : MvPolynomial.rename (elimInr_17 n) R ∈ submoduleDep p _ K 1 k := by
  classical
  refine depIffSupport.2 fun b hb => ?_
  rw [MvPolynomial.support_rename_of_injective (injectiveElimInr_5 n), Finset.mem_image] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  refine le_of_eq_of_le ?_ (depIffSupport.1 hR a ha)
  rw [asIdealEqP, asIdealEqP, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj (injectiveElimInr_5 n)]
  rfl

theorem powEqOne_6 (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Nat.cast_pow, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn, div_self (pow_ne_zero _ hp)]

theorem mvPolynomialMembership_6 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ} (hn : 0 < n) (w : ζ) :
    (MvPolynomial.X ⟨(w, 0), hn⟩ : idealMvPowerSeries K fun _ : ζ => n) ^ p ^ (n - 1) ∈ submoduleDep p _ K 1 1 := by
  have h1 : (MvPolynomial.X ⟨(w, 0), hn⟩ : idealMvPowerSeries K fun _ : ζ => n) ∈ submoduleDep p _ K 1 ((p : ℝ) / (p : ℝ) ^ n) := by
    refine depIffSupport.2 fun a ha => le_of_eq ?_
    rw [depIffSupport_2.1 (SupportMonomialSubsetWeightTheory.depMembership_12 (p := p) (K := K) 1 ⟨(w, 0), hn⟩) a ha]
    simp [natDegreeBound]
  have := powMemDep h1 (p ^ (n - 1))
  rwa [powEqOne_6 p hn] at this

theorem powMemMul_9 (bGt : PrimeCharPCondition_2) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) {a : ℝ} {s : S}
    (hs : s ∈ submoduleInProof_17 p K n x a) (m : ℕ) : s ^ m ∈ submoduleInProof_17 p K n x (m * a) := by
  obtain ⟨-, h1, hmul, -⟩ := bGt p K n η S x
  induction m with
  | zero => simpa using h1
  | succ m ih =>
    have := hmul _ _ _ _ ih hs
    rwa [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]

theorem powEqSum_2 {S : Type} [CommRing S] {M : ℕ} (v : Sˣ) (ε A : S) (B Z : Fin (M + 1) → S)
    (hA : ε ^ M * A = ∑ j, B j * ε ^ (M - j)) (hZImpl : ∀ j, (v : S) * Z j = B j) :
    ε ^ M * (↑v⁻¹ * A) = ∑ j, Z j * ε ^ (M - j) := by
  have e : ∀ j, Z j = ↑v⁻¹ * B j := fun j => by rw [← hZImpl j, Units.inv_mul_cancel_left]
  simp_rw [e, mul_assoc, ← Finset.mul_sum, ← hA]
  ring

theorem expBoundNeZero (p : ℕ) [Fact p.Prime] {Ω : Type} [Field Ω] {N : ℕ} (ε : Fin N → WittVector p Ω)
    (h0 : ∀ i, (ε i).coeff 0 ≠ 0) (hinj : Function.Injective fun i => (ε i).coeff 0) (i : Fin N) :
    (expBound ε i).coeff 0 ≠ 0 := by
  have hm : (∏ j, (X - C (ε j))).map (WittVector.constantCoeff : WittVector p Ω →+* Ω) =
      ∏ j, (X - C ((ε j).coeff 0)) := by
    simp [Polynomial.map_prod]
  have e : (expBound ε i).coeff 0 =
      (derivative (∏ j, (X - C ((ε j).coeff 0)))).eval ((ε i).coeff 0) * (ε i).coeff 0 := by
    change WittVector.constantCoeff (expBound ε i) = _
    rw [expBound, map_mul, ← Polynomial.eval₂_hom, ← Polynomial.eval_map, ← Polynomial.derivative_map, hm]
    rfl
  rw [e]
  refine mul_ne_zero ?_ (h0 i)
  refine (Polynomial.separable_prod_X_sub_C_iff.2 hinj).eval₂_derivative_ne_zero (RingHom.id Ω) ?_
  change (∏ j, (X - C ((ε j).coeff 0))).eval ((ε i).coeff 0) = 0
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem bGtTrace : ArithmeticCondition_593 := by
  intro bGt trace expansion wittVectorConstantCoeff specIdentity N M n k hn
  obtain ⟨E, k₁, hE, tr⟩ := trace N M n (k + 1) hn
  refine ⟨E, max k (k₁ + 1), hE, le_max_left _ _, ?_⟩
  intro γ σ ν ζ φ 𝒜 I τ ℬ hN hM etaleLam hτ hℬ p _ c f Q₀ hc fibre
  subst hN
  refine specIdentity γ σ (Option ν) (Base 𝒜.W.natDegree M ζ) φ ℬ p n c f Q₀ ((max k (k₁ + 1) : ℕ) : ℝ) hn
    hℬ.trivial ?_
  intro Ω _ _ _ x β subringInProof_16 c' hinj hD insertOnePoint hβ
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap (ResidueGeometry.PrimeFieldClosure p) Ω).injective p
  have hunit : IsUnit (derivationInProof_2 c' x ℬ.D) := WittVector.isUnit_of_coeff_zero_ne_zero _ hD
  obtain ⟨u, hu, hValuationEqOne, hf⟩ := hℬ.values (WittVector p Ω) c' x hunit
  obtain ⟨hLatticeEqBy, hWittVector_20, hWittVector_19⟩ := hf f
  obtain ⟨hSubring_5, hSubring_3, hSubring_4, hArithmeticActionIdentity⟩ := hWittVector_19 subringInProof_16 insertOnePoint
  set cc : WittVector p Ω →+* Ω := WittVector.constantCoeff with hcc
  set x' : Pt p (σ ⊕ ν) Ω := x ∘ Sum.map id some with hx'
  set χ := derivationInProof_2 c' x' with hχ
  set ϑ := x (.inr none) with hValuePos_4
  have hlev : cc.comp χ = derivationInProof_2 (cc ∘ c') (cc ∘ x') := derivationIdentity_2 cc c' x'
  have hc0 : AevalCondition_2 I (cc ∘ c') :=
    mvPolynomialAeval_2 (cc.comp (WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) Ω))) hc
  have hD0 : cc (χ 𝒜.D) ≠ 0 := (hValuationEqOne.map cc).ne_zero
  have hsep : ((𝒜.W.map χ).map cc).Separable := by
    rw [Polynomial.map_map, hlev, Polynomial.separable_def]
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed Ω Ω _ _).2 fun a => ?_
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval_map]
    by_contra! h
    have hRatFuncIdentity_2 : derivationInProof_2 (cc ∘ c') (cc ∘ x') 𝒜.D ≠ 0 := by rw [← hlev]; exact hD0
    exact etaleLam Ω (cc ∘ c') (cc ∘ x') a hc0 hRatFuncIdentity_2 h.1 h.2
  obtain ⟨carrierInProof_13, hMonic, hInjectiveEqCoeff⟩ := wittVectorConstantCoeff p Ω (𝒜.W.map χ) (𝒜.monic.map χ) hsep
  have hdegImpl : (𝒜.W.map χ).natDegree = 𝒜.W.natDegree := 𝒜.monic.natDegree_map χ
  set Θ : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => carrierInProof_13 (finCongr hdegImpl.symm i) with hΘ
  have hW : 𝒜.W.map χ = ∏ i, (X - C (Θ i)) :=
    hMonic.trans (Fintype.prod_equiv (finCongr hdegImpl) _ _ fun i => rfl)
  have hInjectiveEqFinCongr : Function.Injective fun i => cc (Θ i) := hInjectiveEqCoeff.comp (finCongr hdegImpl.symm).injective
  have hu0 : cc u ≠ 0 := fun h0 => by
    have := congrArg cc hu
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have hEvalDerivationEqZero : cc ((𝒜.W.map χ).eval ϑ) ≠ 0 := by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, hlev]
    have e1 : cc ∘ c' = algebraMap (ResidueGeometry.PrimeFieldClosure p) Ω ∘ fun g => (c g).coeff 0 :=
      funext fun g => WittVector.map_coeff _ _ _
    rw [e1]
    exact evalNeZero_11 p (ResidueGeometry.PrimeFieldClosure p) hn x hinj (Sum.map id some) (.inr none)
      (by rintro (l | l) <;> simp) (fun g => (c g).coeff 0) 𝒜.W 𝒜.monic
  have hValueNonneg_21 : cc ((∏ i, (X - C (Θ i))).eval ϑ * u) ≠ 0 := by
    rw [← hW, map_mul]
    exact mul_ne_zero hEvalDerivationEqZero hu0
  have hu' : u * (derivative (∏ i, (X - C (Θ i)))).eval ϑ = 1 := by rw [← hW]; exact hu
  obtain ⟨hε, hcoefImpl, hexpImpl⟩ := expansion (WittVector p Ω) 𝒜.W.natDegree Θ ϑ u hu'
    fun h0 => hValueNonneg_21 (by rw [h0, map_zero])
  set ε : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u with univErase_21
  have hε0 : ∀ i, cc (ε i) ≠ 0 := fun i h0 => hValueNonneg_21 (by rw [← hε i, map_mul, h0, zero_mul])
  have hInjectiveEqBy_3 : Function.Injective fun i => cc (ε i) := by
    intro i j hij
    have hi := congrArg cc (hε i)
    have hj := congrArg cc (hε j)
    rw [map_mul, map_sub] at hi hj
    dsimp only at hij
    have : cc ϑ - cc (Θ i) = cc ϑ - cc (Θ j) := mul_left_cancel₀ (hε0 i) (by rw [hi, hij, hj])
    exact hInjectiveEqFinCongr (sub_right_inj.1 this)
  have hwt : ∀ i, (expBound ε i).coeff 0 ≠ 0 := expBoundNeZero p ε hε0 hInjectiveEqBy_3
  rw [hW] at hSubring_5 hSubring_3 hSubring_4
  have hCoeffEqSubring : ∀ j : Fin 𝒜.W.natDegree, (∏ i, (X - C (ε i))).coeff j = subringInProof_16 (.inl j) := fun j =>
    (hcoefImpl j j.2).trans (hSubring_5 j).symm
  have hDx : (derivationInProof_2 c' x' 𝒜.D).coeff 0 ≠ 0 := hD0
  obtain ⟨R, aevalCoeff_5, hR⟩ := fibre Ω x' hDx
  set Dv := hValuationEqOne.unit with hDv
  set wittVector_121 := hLatticeEqBy.unit with hWittVectorEqEval
  have hWittVectorEqUnitSpec : (Dv : WittVector p Ω) = χ 𝒜.D := hValuationEqOne.unit_spec
  have hWittVectorEqEval_2 : (wittVector_121 : WittVector p Ω) = ((𝒜.β f).map χ).eval ϑ := hLatticeEqBy.unit_spec
  set EvalElimCondition : Fin 𝒜.W.natDegree → Pt p ζ Ω := fun i w => ↑Dv⁻¹ * ((𝒜.z f w).map χ).eval (Θ i) with natDegreeEval_2
  set Z' : Fin 𝒜.W.natDegree → Option ζ → WittVector p Ω :=
    fun i o => o.elim (↑wittVector_121⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) (EvalElimCondition i) with evalInProof_36
  have oneLeExpExp : ∀ i, evalDerivation c' x' (Θ i) 𝒜.W = 0 := fun i => by
    rw [evalDerivation, ← Polynomial.eval_map, hW, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hAlgebraicIndependentGt : ∀ i w, χ 𝒜.D * EvalElimCondition i w = evalDerivation c' x' (Θ i) (𝒜.z f w) := fun i w => by
    rw [← hWittVectorEqUnitSpec, natDegreeEval_2]
    simp only [Units.mul_inv_cancel_left]
    rw [Polynomial.eval_map]
    rfl
  have hTrueIdentity : ∀ i, χ 𝒜.D * (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = evalDerivation c' x' (Θ i) (𝒜.β f) :=
    fun i => by
      rw [← hWittVectorEqUnitSpec, Units.mul_inv_cancel_left, Polynomial.eval_map]
      rfl
  have hβ' : β = ↑Dv⁻¹ * ↑wittVector_121 := by
    have := hWittVector_20 β hβ
    rw [← hWittVectorEqUnitSpec, ← hWittVectorEqEval_2] at this
    rw [← this, Units.inv_mul_cancel_left]
  have filterInProof_54 : cc β ≠ 0 := by rw [hβ']; exact ((Dv⁻¹ * wittVector_121).isUnit.map cc).ne_zero
  have hEvalIdentity_9 : ∀ i, cc (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = cc (Z' i none) * cc β := fun i => by
    have e : (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ i) : WittVector p Ω) = Z' i none * β := by
      simp only [hβ', evalInProof_36, Option.elim]
      calc (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ i) : WittVector p Ω)
          = ↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ i) * (↑wittVector_121⁻¹ * ↑wittVector_121) := by rw [Units.inv_mul, mul_one]
        _ = _ := by ring
    rw [e, map_mul]
  set R' : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : Option ζ => n) :=
    MvPolynomial.rename (elimInr_17 n) R * MvPolynomial.X ⟨(none, 0), hn⟩ ^ p ^ (n - 1) with hR'
  have hSubmoduleDepEqBy_2 : R' ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 ((k + 1 : ℕ) : ℝ) := by
    push_cast
    exact mulMemDep (mvPolynomialMembership_13 p _ aevalCoeff_5) (mvPolynomialMembership_6 p _ hn none)
  have logHeightLeFinrank : ∀ i, ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Option ζ => n) (Z' i) R' =
      ev (ResidueGeometry.PrimeFieldClosure p) _ (EvalElimCondition i) R * cc (Z' i none) ^ p ^ (n - 1) := fun i => by
    rw [hR', map_mul, map_pow]
    congr 1
    · exact MvPolynomial.aeval_rename _ _ _
    · exact congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)
  have hCastSuccIdentity_2 : ∀ i, ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ =
      cc (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) ^ p ^ (n - 1) * ev (ResidueGeometry.PrimeFieldClosure p) _ (EvalElimCondition i) R := fun i => by
    have h3 := hTrueIdentity i
    have h2 := hAlgebraicIndependentGt i
    have h1 := oneLeExpExp i
    exact hR (Θ i) _ (EvalElimCondition i) h1 h2 h3
  have hy : ∀ i, ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹ =
      ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Option ζ => n) (Z' i) R' := fun i => by
    rw [logHeightLeFinrank, hCastSuccIdentity_2 i, hEvalIdentity_9 i, mul_pow]
    calc cc (Z' i none) ^ p ^ (n - 1) * cc β ^ p ^ (n - 1) * ev (ResidueGeometry.PrimeFieldClosure p) _ (EvalElimCondition i) R *
          (cc β ^ p ^ (n - 1))⁻¹
        = ev (ResidueGeometry.PrimeFieldClosure p) _ (EvalElimCondition i) R * cc (Z' i none) ^ p ^ (n - 1) *
          (cc β ^ p ^ (n - 1) * (cc β ^ p ^ (n - 1))⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ filterInProof_54), mul_one]
  have hPowEqSubring : ∀ i w, ε i ^ M * Z' i w = ∑ j, subringInProof_16 (.inr (.inl (w, j))) * ε i ^ (M - j) := by
    intro i w
    cases w with
    | none =>
      exact powEqSum_2 wittVector_121 (ε i) _ _ _
        (hexpImpl M ((𝒜.β f).map χ) i (Polynomial.natDegree_map_le.trans (hM f).1)) hSubring_4
    | some w =>
      exact powEqSum_2 Dv (ε i) _ _ _
        (hexpImpl M ((𝒜.z f w).map χ) i (Polynomial.natDegree_map_le.trans ((hM f).2 w))) (hSubring_3 w)
  have key := tr p (ResidueGeometry.PrimeFieldClosure p) (Base 𝒜.W.natDegree M ζ) (Option ζ) Ω subringInProof_16 ε Z' (fun w j => .inr (.inl (w, j)))
    R' _ hwt (fun j hj => ⟨.inl ⟨j, hj⟩, hCoeffEqSubring ⟨j, hj⟩⟩) hPowEqSubring hSubmoduleDepEqBy_2 hy
  have hTU : cc (∑ i, expBound ε i ^ E) * cc (subringInProof_16 (.inr (.inr ()))) = 1 := by
    rw [← map_mul, ← hτ (WittVector p Ω) ε]
    have hfunImpl : (fun j : Fin 𝒜.W.natDegree => (∏ i, (X - C (ε i))).coeff j) = fun j => subringInProof_16 (.inl j) :=
      funext hCoeffEqSubring
    rw [hfunImpl, hArithmeticActionIdentity, map_one]
  obtain ⟨mono, -, hmul, hgen, -⟩ := bGt p (ResidueGeometry.PrimeFieldClosure p) n (Base 𝒜.W.natDegree M ζ) Ω subringInProof_16
  have hU : cc (subringInProof_16 (.inr (.inr ()))) ^ p ^ (n - 1) ∈ submoduleInProof_17 p (ResidueGeometry.PrimeFieldClosure p) n subringInProof_16 1 := by
    have h0 := hgen (.inr (.inr ())) 0 hn
    have := powMemMul_9 bGt p (ResidueGeometry.PrimeFieldClosure p) n subringInProof_16 h0 (p ^ (n - 1))
    rwa [one_mul, zero_add, pow_one, powEqOne_6 p hn] at this
  refine ⟨cc (subringInProof_16 (.inr (.inr ()))) ^ p ^ (n - 1) * ((∑ i, expBound ε i ^ E).coeff 0 ^ p ^ (n - 1) *
    (ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹)), ?_, ?_⟩
  · refine mono ?_ (hmul _ _ _ _ hU key)
    rw [Nat.cast_max]
    push_cast
    linarith [le_max_right (k : ℝ) (k₁ + 1)]
  · change _ = cc β ^ p ^ (n - 1) * (cc (subringInProof_16 (.inr (.inr ()))) ^ p ^ (n - 1) *
      (cc (∑ i, expBound ε i ^ E) ^ p ^ (n - 1) * _))
    symm
    calc cc β ^ p ^ (n - 1) * (cc (subringInProof_16 (.inr (.inr ()))) ^ p ^ (n - 1) *
          (cc (∑ i, expBound ε i ^ E) ^ p ^ (n - 1) *
            (ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹)))
        = (cc (∑ i, expBound ε i ^ E) * cc (subringInProof_16 (.inr (.inr ())))) ^ p ^ (n - 1) *
          ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1) * (cc β ^ p ^ (n - 1))⁻¹) := by
          ring
      _ = _ := by rw [hTU, one_pow, one_mul, mul_inv_cancel₀ (pow_ne_zero _ filterInProof_54), mul_one]

end Arithmetic.V.UniformlyEncardCondition
