module
public import P.SerreUniformityBounds.JInvariantValuations.ArithmeticVariantsCondition2

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

namespace ArithmeticVariantsCondition_75

open Corollaries AbcStatement IsDedekindDomain NumberField WeierstrassCurve Matrix
open scoped Classical

section FiniteDimensionalSubalgebraCondition

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem vAddEqZero_5 : vAdd v (1 : K) = 0 := by
  simp [vAdd]

theorem vAddIdentity_2 {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : vAdd v (a * b) = vAdd v a + vAdd v b := by
  rw [vAdd, vAdd, vAdd, map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 ha)
    ((Valuation.ne_zero_iff _).2 hb)]
  ring

theorem vAddIdentity_5 {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ≠ 0) :
    vAdd v (∏ i ∈ s, f i) = ∑ i ∈ s, vAdd v (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [vAddEqZero_5]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      vAddIdentity_2 v (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem vAddEqZero_11 {x : K} (hx : v.valuation K x = 1) (n : ℕ) :
    vAdd v (x ^ n) = 0 := by
  simp [vAdd, map_pow, hx]

end FiniteDimensionalSubalgebraCondition

theorem valuationIdentity_36 {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    [IsGalois F K] (w : HeightOneSpectrum (𝓞 F)) :
    ∃ (w' : HeightOneSpectrum (𝓞 K)) (e : ℕ), e ∣ Module.finrank F K ∧
      ∀ x : F, vAdd w' (algebraMap F K x) = e * vAdd w x := by
  obtain ⟨⟨P, hPp, hPl⟩⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 K)))
  have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot P
  let w' : HeightOneSpectrum (𝓞 K) := ⟨P, hPp, hP0⟩
  have : w'.asIdeal.LiesOver w.asIdeal := hPl
  refine ⟨w', w.asIdeal.ramificationIdx' w'.asIdeal, ?_, fun x => ?_⟩
  · let : MulSemiringAction Gal(K/F) (𝓞 K) := IsIntegralClosure.MulSemiringAction (𝓞 F) F K (𝓞 K)
    have := IsGaloisGroup.of_isFractionRing Gal(K/F) (𝓞 F) (𝓞 K) F K
    have hmapImpl : Ideal.map (algebraMap (𝓞 F) (𝓞 K)) w.asIdeal ≠ ⊥ := by
      rw [Ne, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)]
      exact w.ne_bot
    rw [Ideal.ramificationIdx'_eq_ramificationIdx' _ _ hmapImpl,
      ← Ideal.ramificationIdxIn_eq_ramificationIdx w.asIdeal w'.asIdeal Gal(K/F),
      ← IsGalois.card_aut_eq_finrank,
      ← Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn w.asIdeal (𝓞 K) Gal(K/F)]
    exact (dvd_mul_right _ _).mul_left _
  · rw [vAdd, vAdd, ← HeightOneSpectrum.valuation_liesOver K w w' x, WithZero.log_pow]
    simp

section Action

variable {F : Type} [Field F]

theorem mulIdentity_240 (W : WeierstrassCurve F) (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (T : AlgebraMapCarrier W) : pointsAlgebraicClosure W (σ * τ) T = pointsAlgebraicClosure W σ (pointsAlgebraicClosure W τ T) := by
  simp only [pointsAlgebraicClosure]
  rw [Affine.Point.map_map]
  rfl

theorem tIdentity_9 (W : WeierstrassCurve F) (T : AlgebraMapCarrier W) : pointsAlgebraicClosure W 1 T = T := by
  cases T <;> rfl

theorem valueEqZero_1056 {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve F}
    (e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W) (a : Fin 2 → ZMod p) : p • e a = 0 := by
  rw [← map_nsmul]
  have : p • a = 0 := by ext i; simp
  rw [this, map_zero]

theorem tIdentity_37 (wittVector_115 : PrimeMatrixCondition_19) {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hN : CorollariesCondition_9 W p) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (hσ : ∀ T : AlgebraMapCarrier W, p • T = 0 → pointsAlgebraicClosure W (σ ^ p) T = T) :
    ∀ T : AlgebraMapCarrier W, p • T = 0 → pointsAlgebraicClosure W σ T = T := by
  obtain ⟨e, J, ⟨hinj, hsurj⟩, hJImpl, hact⟩ := hN
  have hex : ∀ a, ∃ b, e b = pointsAlgebraicClosure W σ (e a) := fun a => by
    obtain ⟨b, hb⟩ := hsurj (pointsAlgebraicClosure W σ (e a))
      (by rw [← map_nsmul, valueEqZero_1056, map_zero])
    exact ⟨b, hb⟩
  choose φ hφ using hex
  have haddImpl : ∀ a b, φ (a + b) = φ a + φ b := fun a b =>
    hinj (by rw [hφ, map_add, map_add, map_add, hφ, hφ])
  let mvPolynomialEval_46 := (AddMonoidHom.mk' φ haddImpl).toZModLinearMap p
  let g : Matrix (Fin 2) (Fin 2) (ZMod p) := (LinearMap.toMatrix' mvPolynomialEval_46)ᵀ
  have hg : ∀ a, a ᵥ* g = φ a := fun a => by
    simp only [g, Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec]; rfl
  have periodPair : ∀ M N : Matrix (Fin 2) (Fin 2) (ZMod p), (∀ a, a ᵥ* M = a ᵥ* N) → M = N := by
    intro M N h
    have : Mᵀ = Nᵀ := Matrix.toLin'.injective (LinearMap.ext fun a => by
      simp only [Matrix.toLin'_apply, ← Matrix.vecMul_transpose, Matrix.transpose_transpose, h])
    simpa using congrArg Matrix.transpose this
  obtain ⟨s, hs⟩ := hact σ
  have hcomm : g * J = J * g ∨ g * J = -(J * g) := by
    have key : ∀ a, a ᵥ* (J * g) = (s : ℤ) • (a ᵥ* (g * J)) := fun a => by
      apply hinj
      rw [← Matrix.vecMul_vecMul, hg, hφ, hs a (φ a) (hφ a).symm, ← Matrix.vecMul_vecMul, hg,
        map_zsmul]
    rcases Int.units_eq_one_or s with rfl | rfl
    · left; exact (periodPair _ _ fun a => by simpa using key a).symm
    · right
      have : J * g = -(g * J) := periodPair _ _ fun a => by simpa [Matrix.vecMul_neg] using key a
      rw [this, neg_neg]
  have hiterImpl : ∀ k a, e (φ^[k] a) = pointsAlgebraicClosure W (σ ^ k) (e a) ∧ a ᵥ* g ^ k = φ^[k] a := by
    intro k
    induction k with
    | zero => intro a; simp [tIdentity_9]
    | succ k ih =>
      intro a
      refine ⟨?_, ?_⟩
      · rw [Function.iterate_succ_apply', hφ, (ih a).1, ← mulIdentity_240, ← pow_succ']
      · rw [pow_succ, ← Matrix.vecMul_vecMul, (ih a).2, hg, Function.iterate_succ_apply']
  have hgp : g ^ p = 1 := periodPair _ _ fun a => by
    rw [(hiterImpl p a).2, Matrix.vecMul_one]
    exact hinj (by rw [(hiterImpl p a).1, hσ _ (valueEqZero_1056 e a)])
  have hg1 := wittVector_115 p hp2 J g hJImpl hcomm hgp
  intro T hT
  obtain ⟨a, rfl⟩ := hsurj T hT
  rw [← hφ, ← hg, hg1, Matrix.vecMul_one]

theorem finrankDivisibility_2 (wittVector_115 : PrimeMatrixCondition_19) {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hN : CorollariesCondition_9 W p) (L : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F L] [IsGalois F L]
    (hfix : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      σ ∈ L.fixingSubgroup ↔ ∀ T : AlgebraMapCarrier W, p • T = 0 → pointsAlgebraicClosure W σ T = T) :
    ¬ p ∣ Module.finrank F L := by
  intro hdvd
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card] at hdvd
  obtain ⟨τ, hτ⟩ := exists_prime_orderOf_dvd_card p hdvd
  let σ := τ.liftNormal (AlgebraicClosure F)
  have hOneLeAlgebraMap : ∀ x : L, σ (x : AlgebraicClosure F) = ((τ x : L) : AlgebraicClosure F) :=
    fun x => AlgEquiv.liftNormal_commutes τ (AlgebraicClosure F) x
  have hpowImpl : ∀ k (x : L), (σ ^ k) (x : AlgebraicClosure F) = ((τ ^ k) x : AlgebraicClosure F) := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ, AlgEquiv.mul_apply, hOneLeAlgebraMap, ih, pow_succ, AlgEquiv.mul_apply]
  have hCardEqLeAddRight : σ ^ p ∈ L.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    rw [hpowImpl p ⟨x, hx⟩, ← hτ, pow_orderOf_eq_one]
    rfl
  have hσ : σ ∈ L.fixingSubgroup := (hfix σ).2 (tIdentity_37 wittVector_115 hp2 hN σ ((hfix _).1 hCardEqLeAddRight))
  have hτ1 : τ = 1 := AlgEquiv.ext fun x => Subtype.ext <| by
    rw [← hOneLeAlgebraMap]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ x x.2
  rw [hτ1, orderOf_one] at hτ
  exact (Fact.out : p.Prime).one_lt.ne hτ

end Action

section Transfer

variable {F K M : Type} [Field F] [Field K] [Field M] [Algebra F K] [Algebra F M] [Algebra K M]
  [IsScalarTower F K M] (W : WeierstrassCurve F)

theorem baseChangeIdentity_9 : (W.baseChange K).map (algebraMap K M) = W.baseChange M :=
  WeierstrassCurve.map_baseChange W (IsScalarTower.toAlgHom F K M)

theorem weierstrassCurveAffine (Q : (W.baseChange K).toAffine.Point) :
    (Affine.Point.map (W' := W) (IsScalarTower.toAlgHom F K M) Q).xRep 0 =
      algebraMap K M (Q.xRep 0) := by
  cases Q with
  | zero => exact (map_one (algebraMap K M)).symm
  | some x y h => simp [Affine.Point.map_some]

theorem algebraMapEqBaseChange (p : ℕ) (P : (W.baseChange K).toAffine.Point) :
    algebraMap K M (icoTwoCubic (W.baseChange K) p P) =
      icoTwoCubic (W.baseChange M) p
        (Affine.Point.map (W' := W) (IsScalarTower.toAlgHom F K M) P) := by
  have hb₂ : (W.baseChange M).b₂ = algebraMap K M (W.baseChange K).b₂ := by
    rw [← baseChangeIdentity_9 (K := K), map_b₂]
  have hNormLtOne : (W.baseChange M).b₄ = algebraMap K M (W.baseChange K).b₄ := by
    rw [← baseChangeIdentity_9 (K := K), map_b₄]
  have hNormLtOne_2 : (W.baseChange M).b₆ = algebraMap K M (W.baseChange K).b₆ := by
    rw [← baseChangeIdentity_9 (K := K), map_b₆]
  have hΔ : (W.baseChange M).Δ = algebraMap K M (W.baseChange K).Δ := by
    rw [← baseChangeIdentity_9 (K := K), map_Δ]
  simp only [icoTwoCubic, twoCubic, map_div₀, map_pow, map_prod, map_add, map_mul, map_ofNat,
    ← map_nsmul, weierstrassCurveAffine, hb₂, hNormLtOne, hNormLtOne_2, hΔ]

end Transfer

theorem existsBaseChangeToAffine_2 {F : Type} [Field F] [CharZero F] {W : WeierstrassCurve F} {p : ℕ}
    (L : IntermediateField F (AlgebraicClosure F))
    (hfix : ∀ σ ∈ L.fixingSubgroup, ∀ T : AlgebraMapCarrier W, p • T = 0 → pointsAlgebraicClosure W σ T = T)
    (T : AlgebraMapCarrier W) (hT : p • T = 0) : ∃ P : (W.baseChange L).toAffine.Point,
      Affine.Point.map (W' := W) (IsScalarTower.toAlgHom F L (AlgebraicClosure F)) P = T := by
  cases T with
  | zero => exact ⟨0, rfl⟩
  | some x y h =>
    have hmem : ∀ z, (∀ σ ∈ L.fixingSubgroup, σ z = z) → z ∈ L := fun z hz => by
      rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
      exact hz
    have hxy : ∀ σ ∈ L.fixingSubgroup, σ x = x ∧ σ y = y := fun σ hσ => by
      have := hfix σ hσ _ hT
      simp only [pointsAlgebraicClosure, Affine.Point.map_some, Affine.Point.some.injEq] at this
      exact this
    let x' : L := ⟨x, hmem x fun σ hσ => (hxy σ hσ).1⟩
    let y' : L := ⟨y, hmem y fun σ hσ => (hxy σ hσ).2⟩
    have hns : (W.baseChange L).toAffine.Nonsingular x' y' :=
      (W.toAffine.baseChange_nonsingular (IsScalarTower.toAlgHom F L (AlgebraicClosure F)).injective
        x' y').mp h
    exact ⟨.some x' y' hns, rfl⟩

end ArithmeticVariantsCondition_75

open Corollaries AbcStatement IsDedekindDomain NumberField WeierstrassCurve ArithmeticVariantsCondition_75
open scoped Classical

theorem primeHprod : ArithmeticVariantsCondition_75 := by
  intro indepInProof_39 hTB eReal_10 wittVector_115 F _ _ W p hΔ hp hPBound_4 hN w hwp hj
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by omega
  obtain ⟨e, he, hprodImpl⟩ := hTB F W p hΔ hp3
  obtain ⟨L, _, _, hfix⟩ := eReal_10 F W p hΔ hp3
  have : NumberField L := NumberField.of_module_finite F L
  have hPrimeNatAbs := finrankDivisibility_2 wittVector_115 (by omega) hN L hfix
  obtain ⟨w', E, hE, hordImpl⟩ := valuationIdentity_36 (K := L) w
  have hE0 : E ≠ 0 := by
    rintro rfl
    exact Module.finrank_pos.ne' (zero_dvd_iff.1 hE)
  have hFinrankEqBy : ¬ p ∣ E := fun h => hPrimeNatAbs (h.trans hE)
  choose P hP using fun v : Fin 2 → ZMod p =>
    existsBaseChangeToAffine_2 L (fun σ hσ => (hfix σ).1 hσ) (e v) (valueEqZero_1056 e v)
  have hBaseChangeEqAlgebraMap : (W.baseChange L).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, map_Δ]
    exact (map_ne_zero _).2 hΔ
  have hjL : jInv (W.baseChange L) = algebraMap F L (jInv W) := by
    simp only [jInv, WeierstrassCurve.baseChange, map_c₄, map_Δ, map_div₀, map_pow]
  have hAddOrderOfIdentity_9 : ∀ v, v ≠ 0 → addOrderOf (P v) = p := by
    intro v hvImpl
    rw [← addOrderOf_injective _ (Affine.Point.map_injective
      (W' := W) (IsScalarTower.toAlgHom F L (AlgebraicClosure F))) (P v), hP v]
    refine addOrderOf_eq_prime (valueEqZero_1056 e v) fun h0 => hvImpl (he.1 ?_)
    rw [h0, map_zero]
  set S := Finset.univ.erase (0 : Fin 2 → ZMod p) with hSdef
  have hr0 : ∀ v ∈ S, icoTwoCubic (W.baseChange L) p (P v) ≠ 0 := fun v hvImpl =>
    (indepInProof_39 L (W.baseChange L) p (P v) hBaseChangeEqAlgebraMap hp hp3
      (by convert hAddOrderOfIdentity_9 v (Finset.ne_of_mem_erase hvImpl))).1
  have hUnivIdentity_26 : algebraMap F L ((p : F) ^ (12 * (p - 1))) *
      ∏ v ∈ S, icoTwoCubic (W.baseChange L) p (P v) = 1 := by
    apply (algebraMap L (AlgebraicClosure F)).injective
    rw [map_mul, map_prod, map_one, ← IsScalarTower.algebraMap_apply, map_pow, map_natCast, ← hprodImpl]
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [algebraMapEqBaseChange W p (P v), ← hP v]
    congr!
  have hsum : ∑ v ∈ S, vAdd w' (icoTwoCubic (W.baseChange L) p (P v)) = 0 := by
    have h := congrArg (vAdd w') hUnivIdentity_26
    rw [vAddIdentity_2 _ ((map_ne_zero _).2 (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)))
      (Finset.prod_ne_zero_iff.2 hr0), vAddIdentity_5 _ _ _ hr0, hordImpl,
      vAddEqZero_11 w hwp, mul_zero, zero_add, vAddEqZero_5] at h
    exact h
  have hValuationEqBy_27 : vAdd w' (jInv (W.baseChange L)) = E * vAdd w (jInv W) := by rw [hjL, hordImpl]
  have hneg : E * vAdd w (jInv W) < 0 :=
    mul_neg_of_pos_of_neg (by exact_mod_cast Nat.pos_of_ne_zero hE0) hj
  by_contra hContradiction_5
  have hallImpl : ∀ v ∈ S, vAdd w' (icoTwoCubic (W.baseChange L) p (P v)) ≤
      ((p : ℤ) - 1) * (E * vAdd w (jInv W)) := by
    intro v hvImpl
    have hloc := ((indepInProof_39 L (W.baseChange L) p (P v) hBaseChangeEqAlgebraMap hp hp3
      (by convert hAddOrderOfIdentity_9 v (Finset.ne_of_mem_erase hvImpl))).2 w').2 (by rw [hValuationEqBy_27]; exact hneg)
    rw [hValuationEqBy_27] at hloc
    rcases hloc with h | h
    · exact h
    · exfalso
      apply hContradiction_5
      have hdvd : (p : ℤ) ∣ ((p : ℤ) - 1) * ((E : ℤ) * vAdd w (jInv W)) :=
        ⟨-vAdd w' (icoTwoCubic (W.baseChange L) p (P v)), by linarith⟩
      have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases hpr.dvd_or_dvd hdvd with h1 | h1
      · have h2 : (p : ℤ) ∣ 1 := by simpa using dvd_sub (dvd_refl (p : ℤ)) h1
        have := Int.eq_one_of_dvd_one (by positivity) h2
        omega
      · rcases hpr.dvd_or_dvd h1 with h2 | h2
        · exact absurd (Int.natCast_dvd_natCast.mp h2) hFinrankEqBy
        · exact h2
  have hle := Finset.sum_le_sum hallImpl
  rw [hsum, Finset.sum_const, nsmul_eq_mul] at hle
  have hS : (0 : ℤ) < S.card := by
    have : Pi.single 0 1 ∈ S := by simp [hSdef]
    exact_mod_cast Finset.card_pos.2 ⟨_, this⟩
  have hp1 : (0 : ℤ) < (p : ℤ) - 1 := by
    have : (20 : ℤ) ≤ p := by exact_mod_cast hPBound_4
    linarith
  nlinarith [mul_neg_of_pos_of_neg hp1 hneg]

end Arithmetic.Variants.ModularFormHeights
