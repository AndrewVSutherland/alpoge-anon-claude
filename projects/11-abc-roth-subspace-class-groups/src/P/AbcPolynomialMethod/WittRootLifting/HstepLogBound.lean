import P.AbcPolynomialMethod.Specialization.ArithmeticCondition
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta
import P.AbcPolynomialMethod.WittRootLifting.TruncateAway
import P.AbcPolynomialMethod.WittRootLifting.ElimInr
import P.AbcPolynomialMethod.WittRootLifting.CoeffEqAdd

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.GrowthSteps
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Polynomial
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

private def inlInProof_32 {σ ι ψ : Type} (n : ℕ) (v : elimInr fun _ : σ => n) : elimInr fun _ : (σ ⊕ ι) ⊕ ψ => n :=
  ⟨(.inl (.inl v.1.1), v.1.2), v.2⟩

private def inrInl_15 {ι φ ζ : Type} (n : ℕ) (f : φ) (v : elimInr fun _ : ζ => n) :
    elimInr fun _ : ι ⊕ (φ × ζ ⊕ φ) => n :=
  ⟨(.inr (.inl (f, v.1.1)), v.1.2), v.2⟩

private def mvPolynomialInProof_55 {ι φ ζ : Type} (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) (f : φ)
    (R : idealMvPowerSeries (PrimeFieldClosure p) fun _ : ζ => n) : idealMvPowerSeries (PrimeFieldClosure p) fun _ : ι ⊕ (φ × ζ ⊕ φ) => n :=
  MvPolynomial.X ⟨(.inr (.inr f), 0), hn⟩ ^ p ^ (n - 1) * MvPolynomial.rename (inrInl_15 n f) R

private theorem mvPolynomialIdentity_32 {ι κ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (PrimeFieldClosure p) S]
    {n : ℕ} (z : Pt p κ S) (g : elimInr (fun _ : ι => n) → elimInr fun _ : κ => n)
    (Q : idealMvPowerSeries (PrimeFieldClosure p) fun _ : ι => n) :
    ev (PrimeFieldClosure p) _ z (MvPolynomial.rename g Q) =
      MvPolynomial.aeval (fun v => (z (g v).1.1).coeff (g v).1.2) Q :=
  MvPolynomial.aeval_rename _ _ _

private theorem arithmeticIdentity_2 {ι φ ζ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (PrimeFieldClosure p) S]
    {n : ℕ} (hn : 0 < n) (x : Pt p ι S) (Z : φ → Pt p ζ S) (β : φ → WittVector p S) (f : φ)
    (R : idealMvPowerSeries (PrimeFieldClosure p) fun _ : ζ => n) :
    ev (PrimeFieldClosure p) _ (NumberFieldAbc.NumberFieldAbelianVarietyCondition.elimInProof_46 x Z β) (mvPolynomialInProof_55 p hn f R) =
        mvPolynomialIteratedPreimage (β f) R (Z f) := by
  rw [mvPolynomialInProof_55, map_mul, map_pow, mvPolynomialIdentity_32]
  exact congrArg₂ (· * ·) (congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)) rfl

private theorem arithmeticEqInl {σ ι φ ζ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (PrimeFieldClosure p) S]
    {n : ℕ} (x : Pt p (σ ⊕ ι) S) (Z : φ → Pt p ζ S) (β : φ → WittVector p S)
    (Q : idealMvPowerSeries (PrimeFieldClosure p) fun _ : σ => n) :
    ev (PrimeFieldClosure p) _ (NumberFieldAbc.NumberFieldAbelianVarietyCondition.elimInProof_46 x Z β) (MvPolynomial.rename (inlInProof_32 n) Q) =
      ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) Q :=
  mvPolynomialIdentity_32 _ _ _

private theorem wittVectorAlgebraMap_3 {γ σ ν ζ φ : Type} [Nonempty φ] {𝒜 : MvPolynomialPolynomialMonicRootData γ (σ ⊕ ν) ζ φ}
    {I : Ideal (MvPolynomial γ ℤ)} {M E n k k' : ℕ} {τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ}
    {ℬ : MvPolynomialPolynomialMonicRootData γ (σ ⊕ Option ν) (elimIdentity_128.arithmeticAbelianHeights_4 𝒜.W.natDegree M ζ) φ} (hn : 0 < n)
    (hM : ∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) (etaleLam : 𝒜.IsIntegralAlgebraMapCondition I)
    (hτ : elimIdentity_128.MvPolynomialAevalCondition_6 E τ) (hℬ : elimIdentity_128.MvPolynomialNatDegreeValuesWittData 𝒜 M τ ℬ)
    (tr : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type) [Field Ω]
      [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin 𝒜.W.natDegree → WittVector p Ω)
      (Z : Fin 𝒜.W.natDegree → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η)
      (R : idealMvPowerSeries K fun _ : ζ => n), (∀ i, (elimIdentity_128.derivativeEval ε i).coeff 0 ≠ 0) →
      (∀ j < 𝒜.W.natDegree, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) →
      R ∈ submoduleDep p _ K 1 ((k + 1 : ℕ) : ℝ) →
      ∑ i, (elimIdentity_128.derivativeEval ε i).coeff 0 ^ (E * p ^ (n - 1)) * ev K _ (Z i) R ∈
          elimIdentity_128.submoduleInProof_17 p K n x k')
    {p : ℕ} [Fact p.Prime] {c : γ → WittVector p (PrimeFieldClosure p)} (hc : AevalCondition_3 I c) {m : ℕ}
    (A : Fin m → idealMvPowerSeries (PrimeFieldClosure p) fun _ : σ => n) (R : Fin m → φ → idealMvPowerSeries (PrimeFieldClosure p) fun _ : ζ => n)
    (hR : ∀ i f, R i f ∈ submoduleDep p _ _ 1 k) (hh : MvPolynomial σ (PrimeFieldClosure p))
    (H : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeFieldClosure p) S] (x : Pt p (σ ⊕ ν) S)
      (Θ : WittVector p S) (β : φ → WittVector p S) (Z : φ → Pt p ζ S),
      let c' := fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)
      (mvPolynomialInProof_13 c' x 𝒜.D).coeff 0 ≠ 0 → evalMvPolynomial c' x Θ 𝒜.W = 0 →
      (∀ f i, mvPolynomialInProof_13 c' x 𝒜.D * Z f i = evalMvPolynomial c' x Θ (𝒜.z f i)) →
      (∀ f, mvPolynomialInProof_13 c' x 𝒜.D * β f = evalMvPolynomial c' x Θ (𝒜.β f)) →
      ∃ q : Fin m → S, (∀ i f, q i = mvPolynomialIteratedPreimage (β f) (R i f) (Z f)) ∧
        ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (grpOver p (fun _ : σ => n) _ hh) =
          ∑ i, ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (A i) * q i)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (PrimeFieldClosure p) Ω] (x : Pt p (σ ⊕ Option ν) Ω)
    (hinj : Function.Injective (ev (PrimeFieldClosure p) (fun _ : σ ⊕ Option ν => n) x))
    (hD : (mvPolynomialInProof_13
        (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) Ω) (c g)) x ℬ.D).coeff 0 ≠ 0) :
    ∃ q : Fin m → Ω, (∀ i f (subringInProof_16 : Pt p (elimIdentity_128.arithmeticAbelianHeights_4 𝒜.W.natDegree M ζ) Ω) (β : WittVector
        p Ω),
      (∀ w, mvPolynomialInProof_13 (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) Ω) (c g)) x ℬ.D * subringInProof_16 w =
        evalMvPolynomial (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) Ω) (c g)) x 0 (ℬ.z f w)) →
      mvPolynomialInProof_13 (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) Ω) (c g)) x ℬ.D * β =
        evalMvPolynomial (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) Ω) (c g)) x 0 (ℬ.β f) →
      ∃ P ∈ submoduleDep p
          (fun _ : elimIdentity_128.arithmeticAbelianHeights_4 𝒜.W.natDegree M ζ => n) (PrimeFieldClosure p) 1 ((k' + 1 : ℕ) : ℝ),
        q i = mvPolynomialIteratedPreimage β P subringInProof_16) ∧
      ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (grpOver p (fun _ : σ => n) _ hh) =
        ∑ i, ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (A i) * q i := by
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (PrimeFieldClosure p) Ω).injective p
  set c' : γ → WittVector p Ω := fun g => WittVector.map (algebraMap (PrimeFieldClosure p) Ω) (c g) with hc'
  have hunit : IsUnit (mvPolynomialInProof_13 c' x ℬ.D) := WittVector.isUnit_of_coeff_zero_ne_zero _ hD
  obtain ⟨u, hu, hValuationEqOne, hf⟩ := hℬ.values (WittVector p Ω) c' x hunit
  set cc : WittVector p Ω →+* Ω := WittVector.constantCoeff with hcc
  set x' : Pt p (σ ⊕ ν) Ω := x ∘ Sum.map id some with hx'
  set χ := mvPolynomialInProof_13 c' x' with hχ
  set ϑ := x (.inr none) with hValuePos_4
  have hlev : cc.comp χ = mvPolynomialInProof_13 (cc ∘ c') (cc ∘ x') := elimIdentity_128.derivationIdentity_2 cc c' x'
  have hc0 : AevalCondition_3 I (cc ∘ c') :=
    elimIdentity_128.mvPolynomialAeval_2 (cc.comp (WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) Ω))) hc
  have hD0 : cc (χ 𝒜.D) ≠ 0 := (hValuationEqOne.map cc).ne_zero
  have hsep : ((𝒜.W.map χ).map cc).Separable := by
    rw [Polynomial.map_map, hlev, Polynomial.separable_def]
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed Ω Ω _ _).2 fun a => ?_
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map, Polynomial.eval_map,
      Polynomial.eval_map]
    by_contra! h
    have hRatFuncIdentity_2 : mvPolynomialInProof_13 (cc ∘ c') (cc ∘ x') 𝒜.D ≠ 0 := by rw [← hlev]; exact hD0
    exact etaleLam Ω (cc ∘ c') (cc ∘ x') a hc0 hRatFuncIdentity_2 h.1 h.2
  obtain ⟨carrierInProof_13, hMonic, hInjectiveEqCoeff⟩ := elimIdentity_128.wittVectorConstantCoeff p Ω (𝒜.W.map χ) (𝒜.monic.map χ) hsep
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
    exact elimIdentity_128.evalNeZero_11 p (ResidueGeometry.PrimeFieldClosure p) hn x hinj (Sum.map id some)
        (.inr none)
      (by rintro (l | l) <;> simp) (fun g => (c g).coeff 0) 𝒜.W 𝒜.monic
  have hValueNonneg_21 : cc ((∏ i, (X - C (Θ i))).eval ϑ * u) ≠ 0 := by
    rw [← hW, map_mul]
    exact mul_ne_zero hEvalDerivationEqZero hu0
  have hu' : u * (derivative (∏ i, (X - C (Θ i)))).eval ϑ = 1 := by rw [← hW]; exact hu
  obtain ⟨hε, hcoefImpl, hexpImpl⟩ := EsymmEqMultisetEsymmComplEqUnivTheory.evalUniv Θ ϑ u hu'
    fun h0 => hValueNonneg_21 (by rw [h0, map_zero])
  set ε : Fin 𝒜.W.natDegree → WittVector p Ω :=
    fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u with univErase_21
  have hε0 : ∀ i, cc (ε i) ≠ 0 := fun i h0 => hValueNonneg_21 (by rw [← hε i, map_mul, h0, zero_mul])
  have hInjectiveEqBy_3 : Function.Injective fun i => cc (ε i) := by
    intro i j hij
    have hi := congrArg cc (hε i)
    have hj := congrArg cc (hε j)
    rw [map_mul, map_sub] at hi hj
    dsimp only at hij
    have : cc ϑ - cc (Θ i) = cc ϑ - cc (Θ j) := mul_left_cancel₀ (hε0 i) (by rw [hi, hij, hj])
    exact hInjectiveEqFinCongr (sub_right_inj.1 this)
  have hwt : ∀ i, (elimIdentity_128.derivativeEval ε i).coeff 0 ≠ 0 :=
      elimIdentity_128.coeffNeZero_16 p ε hε0 hInjectiveEqBy_3
  have hDx : (mvPolynomialInProof_13 c' x' 𝒜.D).coeff 0 ≠ 0 := hD0
  set Dv := hValuationEqOne.unit with hDv
  have hWittVectorEqUnitSpec : (Dv : WittVector p Ω) = χ 𝒜.D := hValuationEqOne.unit_spec
  have oneLeExpExp : ∀ i, evalMvPolynomial c' x' (Θ i) 𝒜.W = 0 := fun i => by
    rw [evalMvPolynomial, ← Polynomial.eval_map, hW, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hAlgebraicIndependentGt : ∀ j f w,
      χ 𝒜.D * (↑Dv⁻¹ * ((𝒜.z f w).map χ).eval (Θ j)) = evalMvPolynomial c' x' (Θ j) (𝒜.z f w) :=
    fun j f w => by rw [← hWittVectorEqUnitSpec, Units.mul_inv_cancel_left, Polynomial.eval_map]; rfl
  have hTrueIdentity : ∀ j f, χ 𝒜.D * (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ j)) = evalMvPolynomial c' x' (Θ j)
      (𝒜.β f) :=
    fun j f => by rw [← hWittVectorEqUnitSpec, Units.mul_inv_cancel_left, Polynomial.eval_map]; rfl
  have H1 := fun j => H Ω x' (Θ j) (fun f => ↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ j))
    (fun f w => ↑Dv⁻¹ * ((𝒜.z f w).map χ).eval (Θ j)) hDx (oneLeExpExp j)
  have H2 : ∀ j, _ := fun j => H1 j (fun f w => hAlgebraicIndependentGt j f w) (fun f => hTrueIdentity j f)
  choose qjImpl hqjImpl hSumMemRange_4 using H2
  have hSubringIdentity_10 : ∀ (subringInProof_16 : Pt p (elimIdentity_128.arithmeticAbelianHeights_4 𝒜.W.natDegree M ζ) Ω) f, (∀ w, mvPolynomialInProof_13
      c' x ℬ.D * subringInProof_16 w =
      evalMvPolynomial c' x 0 (ℬ.z f w)) →
      ∀ j : Fin 𝒜.W.natDegree, (∏ i, (X - C (ε i))).coeff j = subringInProof_16 (.inl j) := by
    intro subringInProof_16 f insertOnePoint j
    obtain ⟨-, -, hWittVector_19⟩ := hf f
    obtain ⟨hSubring_5, -, -, -⟩ := hWittVector_19 subringInProof_16 insertOnePoint
    rw [hW] at hSubring_5
    exact (hcoefImpl j j.2).trans (hSubring_5 j).symm
  have hTU : ∀ (subringInProof_16 : Pt p (elimIdentity_128.arithmeticAbelianHeights_4 𝒜.W.natDegree M ζ) Ω) f, (∀ w, mvPolynomialInProof_13 c' x
      ℬ.D * subringInProof_16 w =
      evalMvPolynomial c' x 0 (ℬ.z f w)) → cc (∑ i, elimIdentity_128.derivativeEval ε i ^ E) * cc (subringInProof_16
          (.inr (.inr ()))) = 1 := by
    intro subringInProof_16 f insertOnePoint
    obtain ⟨-, -, hWittVector_19⟩ := hf f
    obtain ⟨-, -, -, hArithmeticActionIdentity⟩ := hWittVector_19 subringInProof_16 insertOnePoint
    rw [← map_mul, ← hτ (WittVector p Ω) ε, funext (hSubringIdentity_10 subringInProof_16 f insertOnePoint), hArithmeticActionIdentity, map_one]
  obtain ⟨f₀⟩ := ‹Nonempty φ›
  obtain ⟨AddSubgroupCondition, hIsUnitIdentity⟩ := hunit
  have hWittVectorIdentity_12 : ∀ w, mvPolynomialInProof_13 c' x ℬ.D * ((↑AddSubgroupCondition⁻¹ : WittVector p Ω) * evalMvPolynomial c' x 0
      (ℬ.z f₀ w)) =
      evalMvPolynomial c' x 0 (ℬ.z f₀ w) := fun w => by rw [← hIsUnitIdentity, Units.mul_inv_cancel_left]
  have hsWImpl : cc (∑ i, elimIdentity_128.derivativeEval ε i ^ E) ≠ 0 := fun h0 => by
    have := hTU _ f₀ hWittVectorIdentity_12
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have hExpBoundIdentity_2 : cc (∑ i, elimIdentity_128.derivativeEval ε i ^ E) ^ p ^ (n - 1) =
      ∑ j, (elimIdentity_128.derivativeEval ε j).coeff 0 ^ (E * p ^ (n - 1)) := by
    rw [map_sum, sum_pow_char_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_pow, pow_mul]
    rfl
  refine ⟨fun i => (cc (∑ i, elimIdentity_128.derivativeEval ε i ^ E) ^ p ^ (n - 1))⁻¹ *
    ∑ j, (elimIdentity_128.derivativeEval ε j).coeff 0 ^ (E * p ^ (n - 1)) * qjImpl j i, ?_, ?_⟩
  · intro i f subringInProof_16 β insertOnePoint hβ
    obtain ⟨hLatticeEqBy, hWittVector_20, hWittVector_19⟩ := hf f
    obtain ⟨hSubring_5, hSubring_3, hSubring_4, -⟩ := hWittVector_19 subringInProof_16 insertOnePoint
    rw [hW] at hSubring_5 hSubring_3 hSubring_4
    set wittVector_121 := hLatticeEqBy.unit with hWittVectorEqEval
    have hWittVectorEqEval_2 : (wittVector_121 : WittVector p Ω) = ((𝒜.β f).map χ).eval ϑ := hLatticeEqBy.unit_spec
    set Z' : Fin 𝒜.W.natDegree → Option ζ → WittVector p Ω := fun j o => o.elim
      (↑wittVector_121⁻¹ * ((𝒜.β f).map χ).eval (Θ j)) fun w => ↑Dv⁻¹ * ((𝒜.z f w).map χ).eval (Θ j) with evalInProof_36
    have hβ' : β = ↑Dv⁻¹ * ↑wittVector_121 := by
      have := hWittVector_20 β hβ
      rw [← hWittVectorEqUnitSpec, ← hWittVectorEqEval_2] at this
      rw [← this, Units.inv_mul_cancel_left]
    have hEvalIdentity_9 : ∀ j, (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω).coeff 0 =
        (Z' j none).coeff 0 * β.coeff 0 := fun j => by
      have e : (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω) = Z' j none * β := by
        simp only [hβ', evalInProof_36, Option.elim]
        calc (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω)
            = ↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ j) * (↑wittVector_121⁻¹ * ↑wittVector_121) := by rw [Units.inv_mul, mul_one]
          _ = _ := by ring
      rw [e, WittVector.mul_coeff_zero]
    set R' : idealMvPowerSeries (PrimeFieldClosure p) (fun _ : Option ζ => n) :=
      MvPolynomial.rename (elimIdentity_128.elimInr_17 n) (R i f) * MvPolynomial.X ⟨(none, 0), hn⟩ ^ p ^ (n
          - 1)
      with hR'
    have hSubmoduleDepEqBy_2 : R' ∈ submoduleDep p _ (PrimeFieldClosure p) 1 ((k + 1 : ℕ) : ℝ) := by
      push_cast
      exact mulMemDep (elimIdentity_128.mvPolynomialMembership_13 p _ (hR i f)) (elimIdentity_128.mvPolynomialMembership_6 p _
          hn none)
    have hy : ∀ j, qjImpl j i = β.coeff 0 ^ p ^ (n - 1) * ev (PrimeFieldClosure p) (fun _ : Option ζ => n) (Z' j) R' :=
        fun j => by
      have e1 : ev (PrimeFieldClosure p) (fun _ : Option ζ => n) (Z' j) R' =
          ev (PrimeFieldClosure p) (fun _ : ζ => n) (fun w => (↑Dv⁻¹ : WittVector p Ω) *
          ((𝒜.z f w).map χ).eval (Θ j)) (R i f) * (Z' j none).coeff 0 ^ p ^ (n - 1) := by
        rw [hR', map_mul, map_pow]
        congr 1
        · exact MvPolynomial.aeval_rename _ _ _
        · exact congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)
      rw [hqjImpl j i f, mvPolynomialIteratedPreimage, hEvalIdentity_9 j, e1, mul_pow]
      ring
    have hPowEqSubring : ∀ j w, ε j ^ M * Z' j w = ∑ l, subringInProof_16 (.inr (.inl (w, l))) * ε j ^ (M - l) := by
      intro j w
      cases w with
      | none =>
        exact EsymmEqMultisetEsymmComplEqUnivTheory.powEqSum_3 wittVector_121 (ε j) _ _ _
          (hexpImpl M ((𝒜.β f).map χ) j (Polynomial.natDegree_map_le.trans (hM f).1)) hSubring_4
      | some w =>
        exact EsymmEqMultisetEsymmComplEqUnivTheory.powEqSum_3 Dv (ε j) _ _ _
          (hexpImpl M ((𝒜.z f w).map χ) j (Polynomial.natDegree_map_le.trans ((hM f).2 w))) (hSubring_3 w)
    have key := tr p (PrimeFieldClosure p) (elimIdentity_128.arithmeticAbelianHeights_4 𝒜.W.natDegree M ζ) (Option ζ) Ω subringInProof_16 ε Z'
      (fun w j => .inr (.inl (w, j)))
      R' hwt (fun j hj => ⟨.inl ⟨j, hj⟩, hSubringIdentity_10 subringInProof_16 f insertOnePoint ⟨j, hj⟩⟩) hPowEqSubring hSubmoduleDepEqBy_2
    obtain ⟨P₁, hP₁, hFamIdentity⟩ := Submodule.mem_map.1 key
    refine ⟨MvPolynomial.X ⟨(.inr (.inr ()), 0), hn⟩ ^ p ^ (n - 1) * P₁, ?_, ?_⟩
    · have := mulMemDep (elimIdentity_128.mvPolynomialMembership_6 p (PrimeFieldClosure p) hn (.inr (.inr ()) :
        elimIdentity_128.arithmeticAbelianHeights_4 𝒜.W.natDegree M ζ)) hP₁
      convert this using 2
      push_cast
      ring
    · have hX : ev (PrimeFieldClosure p) (fun _ : elimIdentity_128.arithmeticAbelianHeights_4 𝒜.W.natDegree M ζ => n) subringInProof_16
          (MvPolynomial.X ⟨(.inr (.inr ()), 0), hn⟩) = (subringInProof_16 (.inr (.inr ()))).coeff 0 :=
        MvPolynomial.aeval_X _ _
      have ht : (subringInProof_16 (.inr (.inr ()))).coeff 0 ^ p ^ (n - 1) =
          (cc (∑ i, elimIdentity_128.derivativeEval ε i ^ E) ^ p ^ (n - 1))⁻¹ := by
        rw [← inv_pow, ← eq_inv_of_mul_eq_one_right (hTU subringInProof_16 f insertOnePoint)]
        rfl
      rw [mvPolynomialIteratedPreimage, map_mul, map_pow, hX, ht]
      erw [hFamIdentity]
      simp only [hy, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
  · have e : ∀ j, ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (grpOver p (fun _ : σ => n) _ hh) =
        ∑ i, ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (A i) * qjImpl j i := hSumMemRange_4
    symm
    calc ∑ i, ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (A i) *
          ((cc (∑ i, elimIdentity_128.derivativeEval ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (elimIdentity_128.derivativeEval ε j).coeff 0 ^ (E * p ^ (n - 1)) * qjImpl j i)
        = (cc (∑ i, elimIdentity_128.derivativeEval ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (elimIdentity_128.derivativeEval ε j).coeff 0 ^ (E * p ^ (n - 1)) *
          ∑ i, ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (A i) * qjImpl j i := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ = (cc (∑ i, elimIdentity_128.derivativeEval ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (elimIdentity_128.derivativeEval ε j).coeff 0 ^ (E * p ^ (n - 1)) *
          ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (grpOver p (fun _ : σ => n) _ hh) := by
          simp only [← e]
      _ = _ := by
          rw [← Finset.sum_mul, ← hExpBoundIdentity_2, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hsWImpl), one_mul]

private theorem impCastLe_2 {γ σ ν ζ φ : Type} [Nonempty φ] {𝒜 : MvPolynomialPolynomialMonicRootData γ (σ ⊕ ν) ζ
    φ}
    {I : Ideal (MvPolynomial γ ℤ)} {M E n k k' kt e : ℕ} {τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ}
    {ℬ : MvPolynomialPolynomialMonicRootData γ (σ ⊕ Option ν) (elimIdentity_128.arithmeticAbelianHeights_4 𝒜.W.natDegree M ζ) φ} (hn : 0 < n)
        (hk : k ≤ kt)
    (hk' : k' + 1 ≤ kt)
    (hM : ∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) (etaleLam : 𝒜.IsIntegralAlgebraMapCondition I)
    (hτ : elimIdentity_128.MvPolynomialAevalCondition_6 E τ) (hℬ : elimIdentity_128.MvPolynomialNatDegreeValuesWittData 𝒜 M τ ℬ)
    (tr : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type) [Field Ω]
      [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin 𝒜.W.natDegree → WittVector p Ω)
      (Z : Fin 𝒜.W.natDegree → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η)
      (R : idealMvPowerSeries K fun _ : ζ => n), (∀ i, (elimIdentity_128.derivativeEval ε i).coeff 0 ≠ 0) →
      (∀ j < 𝒜.W.natDegree, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) →
      R ∈ submoduleDep p _ K 1 ((k + 1 : ℕ) : ℝ) →
      ∑ i, (elimIdentity_128.derivativeEval ε i).coeff 0 ^ (E * p ^ (n - 1)) * ev K _ (Z i) R ∈
          elimIdentity_128.submoduleInProof_17 p K n x k')
    {p : ℕ} [Fact p.Prime] {c : γ → WittVector p (PrimeFieldClosure p)} (hc : AevalCondition_3 I c)
    (imp : SubfieldMvPolynomialCondition 𝒜 p n k e c) : SubfieldMvPolynomialCondition ℬ p n kt e c := by
  obtain ⟨m, A, R, hh, h0, he, supportCoeff_37, H⟩ := imp
  have hA : ∀ i, A i ∈ submoduleDep p _ (PrimeFieldClosure p) 1 ((kt : ℕ) : ℝ) := fun i =>
    depIffSupport.2 fun a ha => (depIffSupport.1 (supportCoeff_37 i).1 a ha).trans (Nat.cast_le.2 hk)
  rcases NumberFieldAbc.NumberFieldAbelianVarietyCondition.wittVectorNeDerivation ℬ hℬ.trivial p n hn c with
    hzeroImpl | ⟨Ω, _, _, _, x₀, Z₀, β₀, hinj, hFactorialIdentity, dependsOnInProof_13, hβ₀, hG⟩
  · refine ⟨m, A, fun _ _ => 0, hh, h0, he, fun i => ⟨hA i, fun _ => Submodule.zero_mem _⟩, ?_⟩
    intro S _ _ _ x Θ β Z _ hD
    exact absurd (hzeroImpl S x) hD
  obtain ⟨q₀, hq₀, hInfinitePlaceEqLog⟩ :=
    wittVectorAlgebraMap_3 hn hM etaleLam hτ hℬ tr hc A R (fun i f => (supportCoeff_37 i).2 f) hh H Ω x₀ hinj hFactorialIdentity
  choose P hP realInProof_31 using fun i f => hq₀ i f (Z₀ f) (β₀ f) (dependsOnInProof_13 f) (hβ₀ f)
  obtain ⟨f₀⟩ := ‹Nonempty φ›
  refine ⟨m, A, P, hh, h0, he, fun i => ⟨hA i, fun f =>
    depIffSupport.2 fun a ha => (depIffSupport.1 (hP i f) a ha).trans (Nat.cast_le.2 hk')⟩, ?_⟩
  intro S _ _ _ x Θ β Z _ hD hΘ hZImpl hβ
  have key := fun G hG₀ => hG G hG₀ S x Θ Z β hD hΘ hZImpl hβ
  refine ⟨fun i => mvPolynomialIteratedPreimage (β f₀) (P i f₀) (Z f₀), fun i f => ?_, ?_⟩
  · have := key (mvPolynomialInProof_55 p hn f₀ (P i f₀) - mvPolynomialInProof_55 p hn f (P i f))
      (by rw [map_sub, arithmeticIdentity_2, arithmeticIdentity_2, ← realInProof_31, ← realInProof_31, sub_self])
    rwa [map_sub, arithmeticIdentity_2, arithmeticIdentity_2, sub_eq_zero] at this
  · have := key (MvPolynomial.rename (inlInProof_32 n) (grpOver p _ _ hh) -
        ∑ i, MvPolynomial.rename (inlInProof_32 n) (A i) * mvPolynomialInProof_55 p hn f₀ (P i f₀))
      (by simp only [map_sub, map_sum, map_mul, arithmeticEqInl, arithmeticIdentity_2, ← realInProof_31]; rw [hInfinitePlaceEqLog, sub_self])
    simpa only [map_sub, map_sum, map_mul, arithmeticEqInl, arithmeticIdentity_2, sub_eq_zero] using this

private theorem coeffIdentity_4 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (w : WittVector p S)
    (m : ℕ) :
    (w ^ m).coeff 0 = w.coeff 0 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

private theorem MonotoneCondition.addBound_4 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (b : ℕ) : b + 2 ≤ G b := by
  have h1 : a + b + 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
  have h2 := hG.2 b
  unfold arithmeticInProof at h2
  omega

private theorem MonotoneCondition.addBound_125 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (b : ℕ) : 2 * b + 4 ≤ G b := by
  have h0 : 2 * b + 4 ≤ (b + 2) ^ 2 := by nlinarith
  have h1 : (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have he : 2 ≤ (a + 10) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2)
  have h2 : (a + b + 2) ^ 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) he
  have h3 : (a + b + 2) ^ (a + 10) ^ 2 ≤ G b := hG.2 b
  exact h0.trans (h1.trans (h2.trans h3))

private theorem MonotoneCondition.monotoneGtPow {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (b : ℕ) :
    Monotone fun i => G^[i] b := by
  refine monotone_nat_of_le_succ fun i => ?_
  rw [Function.iterate_succ_apply']
  exact (Nat.le_add_right _ 2).trans (hG.addBound_4 _)

private theorem MatrixTranslateIsSymmPhaseCases.logBound_15 {a : ℕ} {G G' : ℕ → ℕ} (h : MatrixTranslateIsSymmPhaseCases a G G') (b : ℕ) :
    G (b + 1) + b + 1 ≤ G' b := by
  have hG := h.1
  have e3Impl : G^[3] b = G (G (G b)) := rfl
  have h3 : G^[3] b ≤ G^[9] b := hG.monotoneGtPow b (by norm_num)
  have hb1 : G (b + 1) ≤ G (G b) := hG.1 ((Nat.le_add_right _ 1).trans (hG.addBound_4 b))
  have hy : G b + 2 ≤ G (G b) := hG.addBound_4 _
  have hb : b + 2 ≤ G b := hG.addBound_4 b
  have hd := hG.addBound_125 (G (G b))
  have := h.2 b
  omega

theorem hstepLogBound : ArithmeticCondition_29 := by
  intro a G G' hstepImpl htrImpl N M n k hna hn
  obtain ⟨E, k₀, naturalInProof_42, hE, tr⟩ := htrImpl N M n (k + 1) hna hn
  refine ⟨E, k + k₀ + 1, ?_, hE, by omega, ?_⟩
  · have := hstepImpl.logBound_15 (N + M + k)
    have e : N + M + (k + 1) = N + M + k + 1 := by omega
    rw [e] at naturalInProof_42
    omega
  intro γ σ ν ζ φ _ _ 𝒜 I τ ℬ hN hM etaleLam hτ hℬ p _ c e hc imp
  subst hN
  refine impCastLe_2 (k' := k₀) (kt := k + k₀ + 1) hn (by omega) (by omega) hM etaleLam hτ hℬ ?_
    hc imp
  intro p _ K _ _ η ζ' Ω _ _ x ε Z b R hw hcoefImpl hexpImpl hR
  have key := tr p K η ζ' Ω x ε Z b R hw hcoefImpl hexpImpl hR
  convert key using 2 with i
  rw [coeffIdentity_4, pow_mul]

end ExplicitBounds.NumberFieldAbc.GrowthSteps
