import P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialConditionMonicCondition
import P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOver
import P.AbcPolynomialMethod.WittCoordinatePolynomials.EvalEqZero
import P.AbcPolynomialMethod.DerivativeIdealElimination.Comp
import P.AbcPolynomialMethod.DerivativeIdealElimination.PderivEqZero

section

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittCoordinateVanishing
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

private theorem weightIdentity {σ : Type} (w : σ → ℕ) (β : σ →₀ ℕ) :
    ((weight w β : ℕ) : ℝ) = weight (fun v => (w v : ℝ)) β := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, Nat.cast_add, ha, hb]
  | single v k => rw [weight_single, weight_single, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul]

private theorem finsuppIdentity_6 {σ φ : Type} (w : σ → ℕ) (f : φ → σ) (β : φ →₀ ℕ) :
    weight w (β.mapDomain f) = weight (w ∘ f) β := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mapDomain_add, map_add, map_add, ha, hb]
  | single v k => rw [mapDomain_single, weight_single, weight_single, Function.comp_apply]

private theorem weightEqPow {p : ℕ} [Fact p.Prime] {r m : ℕ} (a : ProjectiveVarietiesCondition (depInProof r (m + 1))) :
    ((weight (fun v : elimInr (depInProof r (m + 1)) => p ^ v.1.2) a : ℕ) : ℝ) = (p : ℝ) ^ m * asIdealEqP p 1 a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [asIdealEqP]
  | add a b ha hb => rw [map_add, Nat.cast_add, ha, hb, mLeAdd, mul_add]
  | single v k =>
    have hvImpl : v.1.2 ≤ m := Nat.lt_succ_iff.1 v.2
    rw [weight_single, FinsuppWeightTheory.finsuppEqMul, natDegreeBound, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
    show (k : ℝ) * (p : ℝ) ^ v.1.2 = (p : ℝ) ^ m * (k * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1)))
    rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]
    generalize v.1.2 = j at hvImpl ⊢
    rw [← Nat.add_sub_cancel' hvImpl, pow_add]
    field_simp

theorem hshiftHcoeff : ArithmeticCondition_67 := by
  intro hdetImpl hshift p _ K _ _ r m S Q c γ δ e hS hQ hδ hLe_74 he rangeInProof_117
  classical
  obtain ⟨τ, hτ, hcoeff⟩ := hshift p K r (m + 1) S hS
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hpmImpl : 0 < p ^ m := pow_pos hp0 m
  have hPowIdentity_61 : (0 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast hpmImpl
  set w : elimInr (depInProof r (m + 1)) → ℕ := fun v => p ^ v.1.2
  set f : {v // v ∉ S} ↪ elimInr (depInProof r (m + 1)) := Function.Embedding.subtype (· ∉ S) with hf
  set ex : {v // v ∉ S} → ℕ := fun v => (γ + 1) * p ^ (m - v.1.1.2)
  set U : Submodule K (idealMvPowerSeries K (depInProof r (m + 1))) :=
    Submodule.span K ((fun I => D p K I Q) '' {I : ProjectiveVarietiesCondition (depInProof r (m + 1)) | asIdealEqP p 1 I ≤ c})
  have hIdealDepEqHQ : ∀ Q' ∈ U, Q' ∈ idealDep p c Q := fun Q' hQ' =>
    (Submodule.span_le (p := (idealDep p c Q).restrictScalars K)).2
      (by rintro _ ⟨I, hI, rfl⟩; exact FinsuppWeightTheory.supportedMembership_3 hI Q) hQ'
  have hSubmoduleDepEqHQ : ∀ Q' ∈ U, Q' ∈ submoduleDep p (depInProof r (m + 1)) K 1 γ := fun Q' hQ' =>
    (Submodule.span_le (p := submoduleDep p (depInProof r (m + 1)) K 1 γ)).2 (by
      rintro _ ⟨I, -, rfl⟩ a ha
      have : asIdealEqP p 1 a ≤ γ - asIdealEqP p 1 I := depMembership I hQ ha
      show asIdealEqP p 1 a ≤ γ
      linarith [FinsuppWeightTheory.valueNonneg_32 (p := p) I]) hQ'
  have hrange : (Set.range f)ᶜ = S := by
    ext v
    simp [hf]
  have hfd : MvPolynomialSubmoduleShiftData w f τ U ex (γ * p ^ m) ((γ + 1) * p ^ m) := by
    refine ⟨hτ, Submodule.fg_span ((depBound_4 (p := p) c).image _), fun Q' hQ' a ha => ?_, ?_,
        fun v => ?_, ?_⟩
    · have h1 : asIdealEqP p 1 a ≤ γ := hSubmoduleDepEqHQ Q' hQ' ha
      have h3 : ((weight w a : ℕ) : ℝ) ≤ ((γ * p ^ m : ℕ) : ℝ) := by
        rw [weightEqPow, Nat.cast_mul, Nat.cast_pow, mul_comm (γ : ℝ)]
        exact mul_le_mul_of_nonneg_left h1 hPowIdentity_61.le
      exact_mod_cast h3
    · exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self γ) hpmImpl
    · have hvImpl : v.1.1.2 ≤ m := Nat.lt_succ_iff.1 v.1.2
      show (γ + 1) * p ^ (m - v.1.1.2) * p ^ v.1.1.2 = (γ + 1) * p ^ m
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hvImpl]
    · obtain ⟨R, hR, hR0Impl, hRS⟩ := rangeInProof_117
      refine ⟨R, ?_, hR0Impl, by rwa [hrange]⟩
      refine (Ideal.span_le.2 ?_) hR
      rintro _ ⟨I, hI, rfl⟩
      exact Ideal.subset_span (Submodule.subset_span ⟨I, hI, rfl⟩)
  have hlt : δ * p ^ m < (γ + 1) * p ^ m := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le hLe_74) hpmImpl
  have hJImpl : ∀ Q' ∈ U, ∀ β, weight (w ∘ f) β ≤ δ * p ^ m → (τ Q').coeff β ∈ idealDep p (c + δ) Q := by
    intro Q' hQ' β hβ
    rw [hcoeff]
    refine FinsuppWeightTheory.idealDepBound ?_ Q (idealDepMembership_2 (hIdealDepEqHQ Q' hQ') _)
    have h2 : weight (w ∘ f) β = weight w (β.mapDomain Subtype.val) := (finsuppIdentity_6 w _ β).symm
    have h3 : ((weight (w ∘ f) β : ℕ) : ℝ) ≤ ((δ * p ^ m : ℕ) : ℝ) := by exact_mod_cast hβ
    rw [h2, weightEqPow, Nat.cast_mul, Nat.cast_pow, mul_comm (δ : ℝ)] at h3
    linarith [le_of_mul_le_mul_left h3 hPowIdentity_61]
  obtain ⟨R, hR0Impl, hRS, hIdealEqSubmonoid, hIsWeightedHomogeneousGtOne⟩ :=
    hdetImpl (elimInr (depInProof r (m + 1))) {v // v ∉ S} K w f τ U ex _ _ (δ * p ^ m)
        (idealDep p (c + δ) Q) hfd hlt hJImpl
  set A : Set ({v // v ∉ S} →₀ ℕ) := {β | weight (w ∘ f) β ≤ δ * p ^ m} with hA
  set k := Fintype.card {v // v ∉ S}
  have hk : Sᶜ.ncard = k := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_eq_fintype_card
  set wr : {v // v ∉ S} → ℝ := fun v => (((w ∘ f) v : ℕ) : ℝ) with hwr
  have hPosIffNeZeroIdentity : ∀ v, 0 < wr v := fun v => by
    show (0 : ℝ) < ((p ^ v.1.1.2 : ℕ) : ℝ)
    exact_mod_cast pow_pos hp0 _
  set T : ℝ := ((δ * p ^ m : ℕ) : ℝ) with hTdef
  have hT : 0 < T := by
    rw [hTdef]
    exact_mod_cast Nat.mul_pos hδ hpmImpl
  have hMvPolynomialIdentity_6 : A = {β | weight wr β ≤ T} := by
    ext β
    simp only [hA, Set.mem_ofPred_eq, hTdef, hwr, ← weightIdentity, Nat.cast_le]
  have hfin : A.Finite := hMvPolynomialIdentity_6 ▸ finsuppBound_2 hPosIffNeZeroIdentity T
  have hsub : {β : {v // v ∉ S} →₀ ℕ | weight wr β < T} ⊆ A :=
      fun β hβ => hMvPolynomialIdentity_6 ▸ (le_of_lt hβ : weight wr β ≤ T)
  have hcountImpl := cardLeFinsupp hPosIffNeZeroIdentity hT
  have hρ : (({β : {v // v ∉ S} →₀ ℕ | weight wr β < T}).ncard : ℝ) ≤ A.ncard := by
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  have hP : 0 < ∏ v, wr v := Finset.prod_pos fun v _ => hPosIffNeZeroIdentity v
  have prodMulDistribHprod : ((∏ v, ex v : ℕ) : ℝ) * ∏ v, wr v = (((γ + 1) * p ^ m : ℕ) : ℝ) ^ k := by
    have h : (∏ v, ex v) * ∏ v, (w ∘ f) v = ((γ + 1) * p ^ m) ^ k := by
      rw [← Finset.prod_mul_distrib]
      simp only [Function.comp_apply]
      rw [Finset.prod_congr rfl fun v _ => hfd.box v, Finset.prod_const, Finset.card_univ]
    simp only [hwr]
    rw [← Nat.cast_prod, ← Nat.cast_mul, h, Nat.cast_pow]
  have hgeImpl : (((γ + 1) * p ^ m : ℕ) : ℝ) ≤ e * T := by
    have h : (γ + 1) * p ^ m ≤ e * (δ * p ^ m) := by
      calc (γ + 1) * p ^ m ≤ e * δ * p ^ m := Nat.mul_le_mul_right _ he
        _ = e * (δ * p ^ m) := by ring
    rw [hTdef]
    exact_mod_cast h
  have h1 : T ^ k ≤ A.ncard * (k.factorial * ∏ v, wr v) := by
    rw [div_le_iff₀ (by positivity)] at hcountImpl
    exact hcountImpl.trans (mul_le_mul_of_nonneg_right hρ (by positivity))
  have hmainImpl : ((∏ v, ex v : ℕ) : ℝ) ≤ k.factorial * e ^ k * A.ncard := by
    refine le_of_mul_le_mul_right ?_ hP
    rw [prodMulDistribHprod]
    calc (((γ + 1) * p ^ m : ℕ) : ℝ) ^ k ≤ (e * T) ^ k := pow_le_pow_left₀ (by positivity) hgeImpl k
      _ = e ^ k * T ^ k := mul_pow _ _ _
      _ ≤ e ^ k * (A.ncard * (k.factorial * ∏ v, wr v)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = k.factorial * e ^ k * A.ncard * ∏ v, wr v := by ring
  refine ⟨A.ncard, R, (Set.ncard_pos hfin).2 ⟨0, by simp [hA]⟩, hR0Impl, by rwa [hrange] at hRS,
      hIdealEqSubmonoid, ?_⟩
  intro a ha
  have h3 : ((weight w a : ℕ) : ℝ) ≤ ((γ * p ^ m * ∏ v, ex v : ℕ) : ℝ) := by exact_mod_cast hIsWeightedHomogeneousGtOne a ha
  rw [weightEqPow, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow] at h3
  show asIdealEqP p 1 a ≤ ((γ * Sᶜ.ncard.factorial * e ^ Sᶜ.ncard * A.ncard : ℕ) : ℝ)
  rw [hk]
  push_cast
  refine le_of_mul_le_mul_left ?_ hPowIdentity_61
  calc (p : ℝ) ^ m * asIdealEqP p 1 a ≤ γ * p ^ m * ((∏ v, ex v : ℕ) : ℝ) := h3
    _ ≤ γ * p ^ m * (k.factorial * e ^ k * A.ncard) :=
        mul_le_mul_of_nonneg_left hmainImpl (by positivity)
    _ = (p : ℝ) ^ m * (γ * k.factorial * e ^ k * A.ncard) := by ring

end Arithmetic.WittCoordinateVanishing

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittCoordinateVanishing
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ} {q : Ideal (idealMvPowerSeries K (depInProof r n))}

private theorem mapAddAddMem {θ : ℝ} {A B : idealMvPowerSeries K (depInProof r n)} (hA : ArithmeticCondition_40 p q θ A)
    (hB : ArithmeticCondition_40 p q θ B) :
    ArithmeticCondition_40 p q θ (A + B) := fun I hI => by
  rw [map_add]
  exact q.add_mem (hA I hI) (hB I hI)

private theorem idealSumMem {s t : ℝ} {A B : idealMvPowerSeries K (depInProof r n)} (hA : ArithmeticCondition_40 p q s A)
    (hB : ArithmeticCondition_40 p q t B) :
    ArithmeticCondition_40 p q (s + t) (A * B) := by
  classical
  intro I hI
  rw [mulEqHasAntidiagonal]
  refine Ideal.sum_mem _ fun x hx => ?_
  have hdegImpl : asIdealEqP p 1 x.1 + asIdealEqP p 1 x.2 = asIdealEqP p 1 I := by
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, mLeAdd]
  by_cases h₁ : asIdealEqP p 1 x.1 ≤ s
  · exact Ideal.mul_mem_right _ _ (hA _ h₁)
  · exact Ideal.mul_mem_left _ _ (hB _ (by linarith))

theorem baseExistsEqAddOfLe : PrimeIdealCondition := by
  intro p _ K _ r n q Q R c δ ρ hρ hq hR
  have base : ∀ A ∈ idealDep p c Q, ArithmeticCondition_40 p q δ A := fun A hA I hI =>
    hq (FinsuppWeightTheory.idealDepBound (by linarith) Q (FinsuppWeightTheory.idealDepMembership hA I))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hρ
  induction k generalizing R with
  | zero => simpa using base R (by simpa using hR)
  | succ k ih =>
    rw [pow_succ] at hR
    have h : ArithmeticCondition_40 p q ((k + 1 : ℕ) * δ + δ) R :=
      Submodule.mul_induction_on hR (fun a ha b hb =>
          idealSumMem (ih a (Nat.succ_pos k) ha) (base b hb))
        fun x y hx hy => mapAddAddMem hx hy
    convert h using 2
    push_cast
    ring

end Arithmetic.WittCoordinateVanishing

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittCoordinateVanishing

variable {σ A : Type} [CommRing A]

private theorem coeffEqWeightedHomogeneous (w : σ → ℝ) (F G : MvPolynomial σ A) (m n : ℝ)
    (hF : ∀ x ∈ F.support, m ≤ weight w x) (hG : ∀ y ∈ G.support, n ≤ weight w y) (c : σ →₀ ℕ)
    (hc : weight w c = m + n) :
    (F * G).coeff c = (weightedHomogeneousComponent w m F * weightedHomogeneousComponent w n
        G).coeff c := by
  classical
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun idealQuotient hxy => ?_
  have hsum : weight w idealQuotient.1 + weight w idealQuotient.2 = m + n := by
    rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hxy, hc]
  rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
  by_cases hx : F.coeff idealQuotient.1 = 0
  · simp [hx]
  by_cases hy : G.coeff idealQuotient.2 = 0
  · simp [hy]
  have h1 := hF _ (MvPolynomial.mem_support_iff.mpr hx)
  have h2 := hG _ (MvPolynomial.mem_support_iff.mpr hy)
  simp [show weight w idealQuotient.1 = m by linarith, show weight w idealQuotient.2 = n by linarith]

private theorem weightBound [IsDomain A] (w : σ → ℝ) (F G : MvPolynomial σ A) (a : σ →₀ ℕ)
    (ha : a ∈ F.support) (b : σ →₀ ℕ) (hb : b ∈ G.support) :
    ∃ c ∈ (F * G).support, weight w c ≤ weight w a + weight w b := by
  classical
  obtain ⟨a₀, ha₀, hminImpl⟩ := F.support.exists_min_image (weight w) ⟨a, ha⟩
  obtain ⟨b₀, hb₀, hSupportExistsMinImage⟩ := G.support.exists_min_image (weight w) ⟨b, hb⟩
  set F₀ := weightedHomogeneousComponent w (weight w a₀) F
  set G₀ := weightedHomogeneousComponent w (weight w b₀) G
  have hF₀ : F₀ ≠ 0 := fun h => by
    have := congrArg (fun P : MvPolynomial σ A => P.coeff a₀) h
    rw [coeff_weightedHomogeneousComponent] at this
    simp at this
    exact MvPolynomial.mem_support_iff.mp ha₀ this
  have hG₀ : G₀ ≠ 0 := fun h => by
    have := congrArg (fun P : MvPolynomial σ A => P.coeff b₀) h
    rw [coeff_weightedHomogeneousComponent] at this
    simp at this
    exact MvPolynomial.mem_support_iff.mp hb₀ this
  obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr
      (mt MvPolynomial.support_eq_empty.mp (mul_ne_zero hF₀ hG₀))
  have hwc : weight w c = weight w a₀ + weight w b₀ :=
    ((weightedHomogeneousComponent_isWeightedHomogeneous _ F).mul
      (weightedHomogeneousComponent_isWeightedHomogeneous _ G)) (MvPolynomial.mem_support_iff.mp hc)
  refine ⟨c, ?_, ?_⟩
  · rw [MvPolynomial.mem_support_iff, coeffEqWeightedHomogeneous w F G _ _ hminImpl hSupportExistsMinImage c hwc]
    exact MvPolynomial.mem_support_iff.mp hc
  · rw [hwc]
    exact add_le_add (hminImpl a ha) (hSupportExistsMinImage b hb)

private theorem finsuppIdentity_38 (w : σ → ℝ) (c : σ →₀ ℕ) : weight (-w) c = -weight w c := by
  simp [weight_apply, Finsupp.sum]

theorem weightBoundFinsuppIdentity : IsDomainMvPolynomialCondition := by
  intro σ A _ _ w F G a ha b hb
  refine ⟨weightBound w F G a ha b hb, ?_⟩
  obtain ⟨c, hc, hle⟩ := weightBound (-w) F G a ha b hb
  refine ⟨c, hc, ?_⟩
  simp only [finsuppIdentity_38] at hle
  linarith

end Arithmetic.WittCoordinateVanishing

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittCoordinateVanishing
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ}

variable (p K) in
private def mvPolynomialElimInr_9 (q : Ideal (idealMvPowerSeries K (depInProof r n))) :
    idealMvPowerSeries K (depInProof r n) →+* MvPolynomial (elimInr (depInProof r n)) (idealMvPowerSeries K (depInProof r n) ⧸ q) :=
  (MvPolynomial.map (Ideal.Quotient.mk q)).comp (isRelPrimeBind p (depInProof r n) K).toRingHom

private theorem supportIff_8 (q : Ideal (idealMvPowerSeries K (depInProof r n))) (F : idealMvPowerSeries K (depInProof r n))
    (I : ProjectiveVarietiesCondition (depInProof r n)) :
    I ∈ (mvPolynomialElimInr_9 p K q F).support ↔ D p K I F ∉ q := by
  rw [MvPolynomial.mem_support_iff, Ne, ← Ideal.Quotient.eq_zero_iff_mem]
  exact Iff.rfl

variable (p K) in
private def SupportCondition_2 (q : Ideal (idealMvPowerSeries K (depInProof r n))) (F : idealMvPowerSeries K (depInProof r n)) : Prop :=
  ∃ I ∈ (mvPolynomialElimInr_9 p K q F).support, ∃ a ∈ F.support, asIdealEqP p 1 I ≤ asIdealEqP p 1 a / p

theorem outPrime_5 : ArithmeticCondition_96 := by
  intro ext p _ K _ r n q R θ hq hR hdegImpl hind
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set w : elimInr (depInProof r n) → ℝ := fun v => (1 : Fin r → ℝ) v.1.1 * natDegreeBound p v
  have hw : ∀ a : ProjectiveVarietiesCondition (depInProof r n), asIdealEqP p 1 a = weight w a := fun _ => rfl
  by_contra hcon
  push Not at hcon
  have key : ∀ x : idealMvPowerSeries K (depInProof r n), x ≠ 0 → x ∣ R → SupportCondition_2 p K q x := by
    intro x
    refine UniqueFactorizationMonoid.induction_on_prime x (fun h => absurd rfl h) ?_ ?_
    · intro x hx _ _
      obtain ⟨c, hc, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 hx
      have hValueNonneg_47 : C c ∉ q := fun h => hq.ne_top (Ideal.eq_top_of_isUnit_mem q h (hc.map C))
      refine ⟨0, (supportIff_8 q _ 0).2 ?_, 0, ?_, by simp [asIdealEqP]⟩
      · have hcop : isRelPrimeBind p (depInProof r n) K (C c) = C (C c) := by
          rw [← algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_apply, algebraMap_eq]
        change (isRelPrimeBind p (depInProof r n) K (C c)).coeff 0 ∉ q
        rwa [hcop, coeff_zero_C]
      · rw [MvPolynomial.mem_support_iff, coeff_zero_C]
        exact hc.ne_zero
    · intro a f ha hf ih hfaImpl hdivImpl
      obtain ⟨I₂, hI₂, a₂, ha₂, hle₂⟩ := ih ha ((dvd_mul_left a f).trans hdivImpl)
      obtain ⟨a₁, ha₁, hUnivGtGood⟩ := hcon f hf.irreducible ((dvd_mul_right f a).trans hdivImpl)
      unfold ArithmeticCondition_40 at hUnivGtGood
      push Not at hUnivGtGood
      obtain ⟨I₁, hle₁, hI₁⟩ := hUnivGtGood
      rw [← supportIff_8] at hI₁
      obtain ⟨c, hc, hcle⟩ := (ext _ _ w _ _ I₁ hI₁ I₂ hI₂).1
      obtain ⟨c', hc', hAlgebraMapEqBy_8⟩ := (ext _ _ w _ _ a₁ ha₁ a₂ ha₂).2
      refine ⟨c, by rwa [map_mul], c', hc', ?_⟩
      rw [hw, hw] at hle₁ hle₂ ⊢
      have h : (weight w a₁ + weight w a₂) / (p : ℝ) ≤ weight w c' / p := by gcongr
      rw [add_div] at h
      linarith
  obtain ⟨I, hI, a, ha, hle⟩ := key R hR dvd_rfl
  have hda : asIdealEqP p 1 a ≤ p * θ := ((mem_restrictSupport_iff K).1 hdegImpl) ha
  have hθ : asIdealEqP p 1 I ≤ θ := by
    calc asIdealEqP p 1 I ≤ asIdealEqP p 1 a / p := hle
      _ ≤ p * θ / p := by gcongr
      _ = θ := by field_simp
  exact (supportIff_8 q R I).1 hI (hind I hθ)

end Arithmetic.WittCoordinateVanishing

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittCoordinateVanishing
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

private theorem powEqF {p : ℕ} [Fact p.Prime] {σ K : Type} [Field K] [CharP K p]
    [PerfectRing K p]
    (F : MvPolynomial σ K) (h : ∀ a ∈ F.support, ∀ v, p ∣ a v) : ∃ G : MvPolynomial σ K,
        G ^ p = F := by
  classical
  refine ⟨∑ a ∈ F.support, monomial (a.mapRange (· / p) (Nat.zero_div p))
      ((frobeniusEquiv K p).symm (F.coeff a)),
    ?_⟩
  rw [sum_pow_char]
  conv_rhs => rw [F.as_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : p • a.mapRange (· / p) (Nat.zero_div p) = a := by
    ext v
    simp [Nat.mul_div_cancel' (h a ha v)]
  rw [monomial_pow, ha', ← frobenius_def, frobenius_apply_frobeniusEquiv_symm]

theorem pushNotInProof_2 : PrimeIsAlgClosedCondition_4 := by
  intro p _ K _ _ _ r n F hF
  by_contra h
  push Not at h
  have hD : ∀ v : elimInr (depInProof r n), D p K (single v 1) F = 0 := by
    rintro ⟨⟨l, j⟩, hj⟩
    have h0 : 0 < depInProof r n l := by dsimp only at hj; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero j (Fact.out : p.Prime).ne_zero)
    have hz : D p K (single (⟨(l, 0), h0⟩ : elimInr (depInProof r n)) 1) F = 0 := h _ rfl
    rw [← FinsuppWeightTheory.finsuppIdentity_34 l h0 j hj, hk, pow_succ, Module.End.mul_apply]
    erw [hz, map_zero]
  have hdvd : ∀ a ∈ F.support, ∀ v, p ∣ a v := fun a ha v =>
    FinsuppWeightTheory.pDivisibility (pderivEqZero_5 (p := p) (fun u _ => hD u) v rfl) ha
  obtain ⟨G, rfl⟩ := powEqF F hdvd
  exact not_irreducible_pow (Fact.out : p.Prime).one_lt.ne' hF

end Arithmetic.WittCoordinateVanishing

end

end
