module
public import P.EffectiveFunctionFields.DivisorialForms.Sized
import P.EffectiveFunctionFields.DivisorialForms.Subalgebra
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SizedThetaPresentations
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Fintype
open scoped Nat

variable {g M : ℕ}

private theorem bStrictBound {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b < G b :=
  calc b < b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem powLePowLeftPowLePowRightLe_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : 4 ≤ G b :=
  calc 4 = 2 ^ 2 := rfl
    _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (h : a ≤ b)
    (hx : AlgOfSize a y x) : AlgOfSize b y x := by
  obtain ⟨H, hH, hb, h0⟩ := hx
  exact ⟨H, hH, (boundedDegree_2 (Option τ) (Option τ) a b H H).1 h hb, h0⟩

private theorem boundedDegreeMvPolynomial_2 {σ : Type} (b : ℕ) : Bounded b (1 : MvPolynomial σ ℤ) := by
  have h := (boundedDegree_2 σ σ b b 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using h

private theorem boundedDegreeMvPolynomial_64 {b : ℕ} (hb : 3 ≤ b) :
    Bounded b (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) ℤ) := by
  have h1 : ∀ i : Fin 3, Bounded 1 (X i : MvPolynomial (Fin 3) ℤ) := (boundedDegree_2 (Fin 3) (Fin 3) 1 1 0 0).2.2.1
  have h2 := (boundedDegree_2 (Fin 3) (Fin 3) 1 1 (X 0) (X 1)).2.2.2.2.2.2.1 (h1 0) (h1 1)
  have h3 := (boundedDegree_2 (Fin 3) (Fin 3) 2 1 (X 0 * X 1) (X 2)).2.2.2.2.2.2.1 h2 (h1 2)
  exact (boundedDegree_2 (Fin 3) (Fin 3) 3 b _ 0).1 hb h3

private theorem etaleInProof_5 {R S : Type*} [CommRing R] [CommRing S] [Subsingleton S]
    (f : R →+* S) : f.Etale := by
  let := f.toAlgebra
  exact RingHom.etale_algebraMap.2 inferInstance

open LocalizationMapSubsingletonKaehlerTheory in
private theorem aevalGtAlgebraMap_5 {K σ ι : Type} [Field K] [CharZero K] (v : σ → K) (e : ι → σ)
    (t : MvPolynomial σ ℤ) (I : Ideal (MvPolynomial σ ℤ)) (hI : ∀ p, p ∈ I ↔ aeval v p = 0)
    (hu : aeval v t ≠ 0) (a : ℤ) (ha : a ≠ 0)
    (het : (aeval fun i => algebraMap (MvPolynomial σ ℤ ⧸ I) (Localization.Away (Ideal.Quotient.mk I (C a * t)))
      (Ideal.Quotient.mk I (X (e i))) : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom.Etale)
    (N : ℕ) (hN : N ≠ 0)
    (hsmImpl : Function.Injective (v ∘ e) → Algebra.FormallySmooth (subalgebraInProof_16 (v ∘ e)) (subalgebraInProof_155 v e t) →
      Algebra.Smooth (subringInProof_59 N (v ∘ e)) (subalgebraInProof_156 v e t N)) :
    (aeval fun i => algebraMap (MvPolynomial σ ℤ ⧸ I)
      (Localization.Away (Ideal.Quotient.mk I (C (N : ℤ) * t)))
      (Ideal.Quotient.mk I (X (e i))) : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom.Etale := by
  have hEa : (mvPolynomialSubalgebra_2 v e t a.natAbs).Etale := (aevalIffNatAbs v e t I hI a ha hu).1 het
  have hinj := injectiveAeval_4 v e t a.natAbs hEa
  have hInjectiveEqBy_7 : Function.Injective (v ∘ e) := fun i j h => X_injective (R := ℤ) (hinj (by simpa using h))
  have := formallyEtaleSubalgebra v e t a.natAbs hEa hinj
  have := hsmImpl hInjectiveEqBy_7 inferInstance
  have hU := formallyUnramifiedSubalgebra v e t N
  have hEt : Algebra.Etale (subringInProof_59 N (v ∘ e)) (subalgebraInProof_156 v e t N) :=
    Algebra.Etale.iff_formallyUnramified_and_smooth.2 ⟨hU, inferInstance⟩
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN
  have hcomp : mvPolynomialSubalgebra_2 v e t N = (algebraMap (subringInProof_59 N (v ∘ e)) (subalgebraInProof_156 v e t N)).comp (mvPolynomialInProof_559 v e N) :=
    fIdentity_12 fun i => Subtype.ext (by
      change (mvPolynomialSubalgebra_2 v e t N (X i) : K) = (mvPolynomialInProof_559 v e N (X i) : K)
      rw [aevalIdentity_320, mvPolynomialEqAeval_27])
  have hθ : (mvPolynomialSubalgebra_2 v e t N).Etale := by
    rw [hcomp]
    exact RingHom.Etale.stableUnderComposition _ _ (mvPolynomialNatAbs v e (N : ℤ) hN' hinj)
      (RingHom.etale_algebraMap.2 hEt)
  exact (aevalIffNatAbs v e t I hI (N : ℤ) hN' hu).2 hθ

theorem aevalGtAlgebraMap {G : ℕ → ℕ} (hG : ValuationCondition G) (hT : ArithmeticAbelianHeightsCondition_8 G) {P : GenRootAlgebraMapWeightedData g M}
    {s B : ℕ} (hP : LevelSizedElimConeData P s) (hsB : s ≤ B) (hgood : ArithmeticAbelianHeightsCondition_13 g M)
    {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.CardCarrier ℤ)
    (hW : ∀ f, aeval P.cardCarrier (W f) = c * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_3 M f))
    (hsizeInProof_2 : ∀ f, Bounded B (W f)) (D : (Fin g → CharZeroDerivationRankGermData g M) → MvPolynomial P.CardCarrier ℤ)
    (hD : ∀ E, aeval P.cardCarrier (D E) = c * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_4 M E))
    (hDb : ∀ E, Bounded B (D E)) {r : ℕ} (ch : Fin r → MvPolynomial P.CardCarrier ℤ)
    (hch : ∀ k, ∃ n : (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) → ℤ, (∀ σ, n σ ≠ 0 → ArithmeticAbelianHeightsCondition_9 σ) ∧
      aeval P.cardCarrier (ch k) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_6 M n))
    (boundedDegree_144 : ∀ k, Bounded B (ch k))
    (etaleInProof_14 : ∀ f, (W f).IsWeightedHomogeneous P.expBound (arithmeticAbelianHeights_2 g))
    (isHomogeneousTotalDegree_4 : ∀ E, (D E).IsWeightedHomogeneous P.expBound (g + 2))
    (etaleInProof_15 : ∀ k, (ch k).IsWeightedHomogeneous P.expBound (4 ^ g))
    (N : ℕ) (hN : (G^[3] B)! ∣ N) :
    ∀ k f E, (aeval fun i : arithmeticAbelianHeights_4 g => algebraMap P.adjoinRootMaximalIdeal
      (Localization.Away (Ideal.Quotient.mk P.idealIdentity_3 (C (N : ℤ) * (ch k * D E * W f))))
      (Ideal.Quotient.mk P.idealIdentity_3 (X (Sum.inl (f i)))) : MvPolynomial (arithmeticAbelianHeights_4 g) ℤ →ₐ[ℤ]
      Localization.Away (Ideal.Quotient.mk P.idealIdentity_3 (C (N : ℤ) * (ch k * D E * W f)))).toRingHom.Etale := by
  classical
  intro k f E
  have toSInProof : SizeCalculus.AlgOfSizeQuotOfSizeCondition G := hT.1.1.2.1
  have hSA : FamFormallySmoothCondition G := hT.2.2.2.2.2.1
  let v : P.CardCarrier → SubalgebraOpensCarrier g := fun l => fractionRingSubalgebraOpens g (P.cardCarrier l)
  have hI : ∀ p, p ∈ P.idealIdentity_3 ↔ aeval v p = 0 := by
    intro p
    rw [P.idealIffAeval, ← LocalizationMapSubsingletonKaehlerTheory.mvPolynomialIdentity_7 (fractionRingSubalgebraOpens g) P.cardCarrier p,
      map_eq_zero_iff _ (fractionRingSubalgebraOpens g).injective]
    exact Iff.rfl
  by_cases hz : Ideal.Quotient.mk P.idealIdentity_3 (C (N : ℤ) * (ch k * D E * W f)) = 0
  · have : Subsingleton (Localization.Away (Ideal.Quotient.mk P.idealIdentity_3 (C (N : ℤ) * (ch k * D E * W f)))) :=
      IsLocalization.subsingleton
        (M := Submonoid.powers (Ideal.Quotient.mk P.idealIdentity_3 (C (N : ℤ) * (ch k * D E * W f))))
        (by rw [hz]; exact Submonoid.mem_powers 0)
    exact etaleInProof_5 _
  have inlInr : N ≠ 0 := by
    rintro rfl
    apply hz
    simp
  have hu : aeval v (ch k * D E * W f) ≠ 0 := by
    intro h
    apply hz
    rw [Ideal.Quotient.eq_zero_iff_mem, hI, map_mul, h, mul_zero]
  obtain ⟨a, m, chartImpl, eqn, Δ, ha, -, -, -, -, -, -, het⟩ := P.mvPolynomialNeEqn hgood.2.2.2.1 hgood.2.2.2.2.1
    hgood.2.2.2.2.2.2.2.1 hc W etaleInProof_14 hW D isHomogeneousTotalDegree_4 hD ch etaleInProof_15 hch
  refine aevalGtAlgebraMap_5 v (fun i => Sum.inl (f i)) (ch k * D E * W f) P.idealIdentity_3 hI hu a ha (het k f E)
    N inlInr fun hinj hfsImpl => ?_
  obtain ⟨τ, _, y, hy, finInfLeD⟩ := hP.sized
  let MatrixMulApplyCondition : FieldCharZeroCharZeroQuotData := { K := SubalgebraOpensCarrier g, τ := τ, y := y, indep := hy }
  have hbasisApply : B < G B := bStrictBound hG B
  have liftInProof_38 : G B ≤ G (G B) := hG.1 hbasisApply.le
  have h4 : 4 ≤ G B := powLePowLeftPowLePowRightLe_3 hG B
  have hcard : card P.CardCarrier ≤ s := by
    have := finInfLeD.2.1
    rw [card_sum] at this
    omega
  have hvalImpl : ∀ l, AlgOfSize B y (v l) := fun l => algOfSize hsB (finInfLeD.2.2 (Sum.inl l))
  have hform : ∀ F : MvPolynomial P.CardCarrier ℤ, Bounded B F → AlgOfSize (G B) y (aeval v F) := fun F hF =>
    (toSInProof MatrixMulApplyCondition B P.CardCarrier).1 v (aeval v F) hvalImpl ⟨F, 1, hF, boundedDegreeMvPolynomial_2 B, by simp, by simp⟩
  have hinv : AlgOfSize (G (G B)) y (aeval v (ch k * D E * W f))⁻¹ := by
    have e : aeval ![aeval v (ch k), aeval v (D E), aeval v (W f)] (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) ℤ) =
        aeval v (ch k * D E * W f) := by
      simp [map_mul]
    refine (toSInProof MatrixMulApplyCondition (G B) (Fin 3)).1 ![aeval v (ch k), aeval v (D E), aeval v (W f)] _ ?_
      ⟨1, X 0 * X 1 * X 2, boundedDegreeMvPolynomial_2 _, boundedDegreeMvPolynomial_64 (by omega), by rw [e]; exact hu, ?_⟩
    · intro j
      fin_cases j
      exacts [hform _ (boundedDegree_144 k), hform _ (hDb E), hform _ (hsizeInProof_2 f)]
    · rw [e, map_one]
      exact mul_inv_cancel₀ hu
  refine hSA MatrixMulApplyCondition (G (G B)) (arithmeticAbelianHeights_4 g) (Option P.CardCarrier) _ _ ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ hfsImpl N inlInr hN
  · exact le_trans finInfLeD.1 (by omega)
  · exact le_trans (card_le_of_injective _ hinj.of_comp) (by omega)
  · intro i
    exact algOfSize (by omega) (hvalImpl _)
  · exact le_trans finInfLeD.1 (by omega)
  · rw [card_option]
    omega
  · intro o
    cases o with
    | none => exact hinv
    | some l => exact algOfSize (by omega) (hvalImpl l)

end Arithmetic.AbelianHeights.SizedThetaPresentations
