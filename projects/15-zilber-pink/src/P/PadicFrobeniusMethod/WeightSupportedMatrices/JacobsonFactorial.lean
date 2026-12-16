import P.PadicFrobeniusMethod.FormalEtaleness.MvPowerSeriesIsRegular
import P.PadicFrobeniusMethod.WeightSupportedMatrices.SubmoduleSystem
import P.PadicFrobeniusMethod.WeightSupportedMatrices.HomExtOfCompEq
import P.PadicFrobeniusMethod.WeightSupportedMatrices.MonotoneMapIsLocalHom

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.GMemOfEqOfMemTheory
open Matrix PadicFrobenius PadicFrobenius.FrobeniusMatrices
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Lie (IsUnitCondition)
open ChevalleyGroups (G submoduleInProof_7 StdIsUnitSepData)
variable {n l p c : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ : ChevalleyGroups.LtImpl l} {A B : Type} [CommRing A] [CommRing B] {g g' : FlipCondition n A}

theorem isUnitFactorial_2 (hp : p.Prime) (h : c < p) (j : (p : A) ∈ (⊥ : Ideal A).jacobson) : IsUnit (c.factorial : A) := by
  obtain ⟨u, v, e⟩ : IsCoprime (p : A) c.factorial :=
    Nat.Coprime.cast (hp.coprime_iff_not_dvd.2 fun d => (hp.dvd_factorial.1 d).not_gt h)
  have := Ideal.mem_jacobson_bot.1 j (-u)
  rw [show (p : A) * -u + 1 = v * c.factorial by linear_combination -e] at this
  exact isUnit_of_mul_isUnit_right this
theorem isUnitFactorial {c' : ℕ} (h : c' ≤ c) (u : IsUnit (c.factorial : A)) : IsUnit (c'.factorial : A) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial h)) u
theorem isUnitFactorial_3 (u : IsUnit (c.factorial : A)) (f : A →+* B) : IsUnit (c.factorial : B) := map_natCast f _ ▸ u.map f
theorem subalgebraSubring (u : IsUnit (c.factorial : A)) : ChevalleyGroups.SubringLamCondition c (⊤ : Subring A) := let ⟨b, e⟩ := u.exists_left_inv; ⟨b, trivial, e⟩
theorem arithmeticEqMvPolynomial (P : IsRegularIsAdicCompleteCondition p A) : (p : A) ∈ (⊥ : Ideal A).jacobson :=
  haveI := P.2; IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton_self _)
theorem topIff_2 : DerivationSubmoduleDiagonalCondition H ⊤ g ↔ IsUnitCondition H.L g := ⟨fun h => h.1, fun h => ⟨h, fun _ _ _ => trivial⟩⟩
theorem mapMatrixInProof_2 (a : IsUnitCondition H.L g) (f : A →+* B) : IsUnitCondition H.L (g.map f) := (aevalIdentity_7 (topIff_2.2 a) f).1
theorem submoduleIff_23 {S} : g ∈ submoduleInProof_7 H A S ↔ submoduleAddSubmonoid H S g := forall₂_congr fun _ _ => not_imp_comm
theorem subalgebraIff {v} : v ∈ ChevalleyGroups.evalGt ⊤ μ ↔ v ⬝ᵥ μ = 0 := ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
theorem emptyMembership (γ : ChevalleyGroups.TwoFamGenSymData H A) (h : g ∈ G H Λ ⊤) : g⁻¹ ∈ G H Λ ⊤ :=
  let ⟨_, a, e, _⟩ := γ.mulEqOne h; inv_eq_right_inv e ▸ a
theorem lieSubmoduleIff (γ : ChevalleyGroups.TwoFamGenSymData H A) (h : g ∈ G H Λ ⊤) : DerivationSubmoduleDiagonalCondition H Λ g := ⟨γ.lieInProof_4 h, submoduleIff_23.1 (γ.submoduleBound_2 h).2⟩

structure polynomialInProof_3 (H : SingleSubmoduleSpanCoprimeData n l) (c : ℕ) : Prop where
  existsIsUnitFactorial : ∀ (R : Type) [CommRing R], IsUnit (c.factorial : R) → StdIsUnitSepData H R ∧ ChevalleyGroups.Decompositions.StdIsUnitSepKaData H R
  loc : ∀ (R : Type) [CommRing R] [IsLocalRing R], IsUnit (c.factorial : R) → ∀ g : FlipCondition n R, IsUnitCondition H.L g →
    ∀ (F : Type) [Field F] (f : R →+* F), g.map f ∈ G H ⊤ (⊤ : Subring F) → g ∈ G H ⊤ (⊤ : Subring R)
theorem mulIdentity_5 (h : ChevalleyGroups.SubfieldCountableCondition) (σ : ChevalleyGroups.Std H) : ∃ c, 0 < c ∧ polynomialInProof_3 H c := by
  obtain ⟨c, c0, hc⟩ := h n l H σ
  obtain ⟨𝒟, -, hD⟩ := hc ⊤
  obtain ⟨c', -, existsIsUnitFactorial⟩ := σ.existsIsUnitFactorial
  refine ⟨c + c', by omega, existsIsUnitFactorial _ (by omega), fun R _ _ u g a F _ f hf => ?_⟩
  have γ := (existsIsUnitFactorial _ (by omega) R u).1
  have v : IsUnit (c.factorial : R) := isUnitFactorial (by omega) u
  obtain ⟨δ, ⟨d, k, hk, e⟩, -⟩ := (hD R (subalgebraSubring v) g).1 a
  obtain ⟨δ₁, ⟨d₁, k₁, hk₁, e₁⟩, -⟩ := (hD R (subalgebraSubring v) 1).1 (isUnitOneDiagonal (Λ := ⊤)).1
  rw [ChevalleyGroups.valuationIdentityIdentity_5 γ.two] at hk hk₁
  have t : ∀ {δ : FlipCondition n ℤ} {g k : FlipCondition n R}, (c.factorial : R) • g = δ.map Int.cast * k →
      (c.factorial : F) • g.map f = δ.map Int.cast * k.map f := fun e => Matrix.ext fun i j => by
    simpa [mul_apply] using congrArg f (congrFun₂ e i j)
  obtain rfl : δ = δ₁ := ((hD F (subalgebraSubring (isUnitFactorial_3 v f)) _).1 (mapMatrixInProof_2 a f)).unique
    ⟨d, _, ChevalleyGroups.valuationIdentityIdentity_5 (γ.map f).two ▸ ChevalleyGroups.mapMatrixMemTop f γ.two hk, t e⟩
    ⟨d₁, _, ChevalleyGroups.valuationIdentityIdentity_5 (γ.map f).two ▸ mul_mem (ChevalleyGroups.mapMatrixMemTop f γ.two hk₁) hf, by
      rw [RingHom.mapMatrix_apply, ← Matrix.mul_assoc, ← t e₁, Matrix.map_one _ (map_zero f) (map_one f), smul_mul_assoc, one_mul]⟩
  obtain ⟨k', hk', e', -⟩ := γ.toTwoFamGenSymData.mulEqOne hk₁
  have : g = k' * k := gIdentity_2 v.isRegular (by
    rw [e, ← one_mul (k' * k), ← smul_mul_assoc, e₁, mul_assoc, ← mul_assoc k₁, e', one_mul])
  exact this ▸ mul_mem hk' hk
theorem polynomialInProof_3.mono (κ : polynomialInProof_3 H c) {c' : ℕ} (h : c ≤ c') : polynomialInProof_3 H c' :=
  ⟨fun R _ u => κ.existsIsUnitFactorial R (isUnitFactorial h u), fun R _ _ u => κ.loc R (isUnitFactorial h u)⟩
theorem subMembership [IsLocalRing A] (γ : StdIsUnitSepData H A) (δ : ChevalleyGroups.Decompositions.StdIsUnitSepKaData H A) (h : g ∈ G H ⊤ ⊤) (a : DerivationSubmoduleDiagonalCondition H (ChevalleyGroups.evalGt ⊤ μ) g) :
    g ∈ G H (ChevalleyGroups.evalGt ⊤ μ) ⊤ := by
  have s := submoduleIff_23.2 a.2
  obtain ⟨u, hu, u', hu', m, hm, e⟩ := γ.xMemIntegralBound δ h (ChevalleyGroups.isUnitLead_2 (ν := μ) (mul_nonsing_inv _ (analyticAtGtDet a))
    (.inr (ChevalleyGroups.gMembership_3 (ChevalleyGroups.monotoneInProof_6 s fun v z => (subalgebraIff.1 z).ge)).2))
  obtain ⟨v, hvImpl, -, e'⟩ := γ.toTwoFamGenSymData.invInv hu
  have smImpl := (γ.toTwoFamGenSymData.submoduleBound_2 hm).2
  have : g - m = m * (u' - 1) - (v - 1) * g := by
    rw [sub_mul, e, ← mul_assoc, ← mul_assoc, e']; noncomm_ring
  rw [sub_eq_zero.1 (ChevalleyGroups.lBound (S' := {w | w ⬝ᵥ μ ≠ 0}) (sub_mem s smImpl) (this ▸ sub_mem
    (ChevalleyGroups.mulMemSubmodule smImpl (γ.toTwoFamGenSymData.lamIff.1 hu').2 fun x a y b => ?_) (ChevalleyGroups.mulMemSubmodule (γ.toTwoFamGenSymData.lamIff.1 hvImpl).2 s fun x a y b => ?_))
    fun v a b => b (subalgebraIff.1 a))]
  · exact hm
  · have := subalgebraIff.1 a; have := b.2; simp only [Set.mem_setOf_eq, add_dotProduct]; omega
  · have := subalgebraIff.1 b; have := a.2; rw [dotProduct_neg] at this; simp only [Set.mem_setOf_eq, add_dotProduct]; omega
theorem polynomialInProof_3.mvPolynomialEqAdjoin [IsDomain A] (κ : polynomialInProof_3 H c) (u : IsUnit (c.factorial : A)) (a : IsUnitCondition H.L g) {F : Type} [Field F] (f : A →+* F) :
    g.map f ∈ G H ⊤ ⊤ ↔ g.map (algebraMap A (FractionRing A)) ∈ G H ⊤ ⊤ := by
  haveI := RingHom.ker_isPrime f
  let R := Localization.AtPrime (RingHom.ker f)
  have v := isUnitFactorial_3 u (algebraMap A R)
  have t : ∀ (K : Type) [Field K] (s : A →+* K), (∀ y : (RingHom.ker f).primeCompl, IsUnit (s y)) →
      (g.map s ∈ G H ⊤ ⊤ ↔ g.map (algebraMap A R) ∈ G H ⊤ ⊤) := fun K _ s hs => by
    have e : (g.map (algebraMap A R)).map (IsLocalization.lift hs) = g.map s := Matrix.ext fun i j => IsLocalization.lift_eq hs _
    exact e ▸ ⟨κ.loc R v _ (mapMatrixInProof_2 a _) K _, ChevalleyGroups.mapMatrixMemTop _ (κ.existsIsUnitFactorial R v).1.two⟩
  exact (t F f fun y => Ne.isUnit y.2).trans (t _ _ fun y => Ne.isUnit fun z => y.2 (by
    rw [(injective_iff_map_eq_zero _).1 (IsFractionRing.injective A _) _ z]; exact zero_mem _)).symm
theorem polynomialInProof_3.adjoinMembership_2 (κ : polynomialInProof_3 H c) (u : IsUnit (c.factorial : A)) (a : IsUnitCondition H.L g) {Q : Ideal A} (q : Q.IsPrime) {F F' : Type} [Field F]
    [Field F'] {f : A →+* F} {f' : A →+* F'} (e : ∀ x ∈ Q, f x = 0) (e' : ∀ x ∈ Q, f' x = 0) (h : g.map f ∈ G H ⊤ ⊤) :
    g.map f' ∈ G H ⊤ ⊤ :=
  (κ.mvPolynomialEqAdjoin (isUnitFactorial_3 u (Ideal.Quotient.mk Q)) (mapMatrixInProof_2 a (Ideal.Quotient.mk Q)) (Ideal.Quotient.lift Q f' e')).2
    ((κ.mvPolynomialEqAdjoin (isUnitFactorial_3 u (Ideal.Quotient.mk Q)) (mapMatrixInProof_2 a (Ideal.Quotient.mk Q)) (Ideal.Quotient.lift Q f e)).1 h)

theorem evalEqZero_2 (h : ChevalleyGroups.SubfieldCountableCondition) : SubalgebraForAllDataCondition_2 := fun _ _ _ σ => let ⟨c, c0, κ⟩ := mulIdentity_5 h σ
  ⟨c, c0, fun _ _ _ hp hc _ _ _ _ _ j a _ _ f hf =>
    ⟨a, fun _ _ f' => (κ.mvPolynomialEqAdjoin (isUnitFactorial_2 hp hc j) a f').2 ((κ.mvPolynomialEqAdjoin (isUnitFactorial_2 hp hc j) a f).1 hf)⟩⟩

end PureShimura.PadicEtaleCharts.GMemOfEqOfMemTheory
