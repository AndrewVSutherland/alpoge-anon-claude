module
public import P.AbcPolynomialMethod.DerivativeIdealElimination.Comp
public import P.AbcPolynomialMethod.Specialization.InductionLinearSupportSum

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.FinsuppWeightTheory
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep naturalInProof_37 : ι → ℕ} {K : Type} [Field K]

def mvPolynomialIdentity_12 (h : ∀ l, naturalInProof_37 l ≤ dep l) (v : elimInr naturalInProof_37) : elimInr dep := ⟨v.1, lt_of_lt_of_le v.2 (h _)⟩

theorem injectiveInProof_68 (h : ∀ l, naturalInProof_37 l ≤ dep l) : Function.Injective (mvPolynomialIdentity_12 h) :=
  fun _ _ huv => Subtype.ext (Subtype.mk.inj huv)

variable (p) in
def depInProof_51 (h : ∀ l, naturalInProof_37 l ≤ dep l) : ProjectiveVarietiesCondition naturalInProof_37 →+ ProjectiveVarietiesCondition dep :=
  up (mvPolynomialIdentity_12 h) fun v => p ^ (dep v.1.1 - naturalInProof_37 v.1.1)

theorem injectiveDep_3 (h : ∀ l, naturalInProof_37 l ≤ dep l) : Function.Injective (depInProof_51 p h) :=
  injectiveInProof_8 (injectiveInProof_68 h) fun _ => (pow_pos (Fact.out : p.Prime).pos _).ne'

theorem depIdentity_77 (h : ∀ l, naturalInProof_37 l ≤ dep l) (a : ProjectiveVarietiesCondition naturalInProof_37) : asIdealEqP p 1 (depInProof_51 p h a) = asIdealEqP p 1 a := by
  refine finsuppIdentity_9 (fun ⟨⟨l, j⟩, hj⟩ => ?_) a
  have e : (p : ℝ) ^ dep l = (p : ℝ) ^ (dep l - naturalInProof_37 l) * (p : ℝ) ^ naturalInProof_37 l := by
    rw [← pow_add, Nat.sub_add_cancel (h l)]
  simp only [mvPolynomialIdentity_12, natDegreeBound, Pi.one_apply, one_mul, Nat.cast_pow]
  rw [e, mul_div_assoc', mul_div_mul_left _ _ (pow_ne_zero _ (by exact_mod_cast
    (Fact.out : p.Prime).ne_zero))]

def numberFieldEqOne (h0 : ∀ l, 1 ≤ dep l) (l : ι) : elimInr dep := ⟨(l, 0), h0 l⟩

theorem depFinsupp (h0 : ∀ l, 1 ≤ dep l) (a : ι →₀ ℕ) :
    asIdealEqP p 1 (up (numberFieldEqOne h0) (fun l => p ^ (dep l - 1)) a) =
      (Finsupp.weight (1 : ι → ℕ) a : ℕ) := by
  rw [asIdealEqP, finsuppIdentity_9 (w := fun _ : ι => (1 : ℝ)) fun l => ?_]
  · rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
    simp
  · simp only [numberFieldEqOne, natDegreeBound, Pi.one_apply, one_mul, Nat.cast_pow, zero_add, pow_one]
    rw [mul_div_assoc', ← pow_succ, Nat.sub_add_cancel (h0 l),
      div_self (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))]

omit [Fact p.Prime] in
theorem updateLeS [Fintype ι] [DecidableEq ι] (h0 : ∀ l, 1 ≤ dep l) {l : ι} (hl : 2 ≤ dep l)
    {S : ℕ} (hS : ∑ k, (dep k - 1) ≤ S + 1) :
    (∀ k, Function.update dep l (dep l - 1) k ≤ dep k) ∧
      (∀ k, 1 ≤ Function.update dep l (dep l - 1) k) ∧
      ∑ k, (Function.update dep l (dep l - 1) k - 1) ≤ S := by
  have hle : Function.update dep l (dep l - 1) ≤ dep :=
    update_le_iff.2 ⟨Nat.sub_le _ _, fun _ _ => le_rfl⟩
  refine ⟨hle, (le_update_iff (x := fun _ => 1)).2 ⟨by omega, fun j _ => h0 j⟩, ?_⟩
  have hlt : ∑ k, (Function.update dep l (dep l - 1) k - 1) < ∑ k, (dep k - 1) := by
    refine Finset.sum_lt_sum (fun k _ => Nat.sub_le_sub_right (hle k) 1) ⟨l, Finset.mem_univ _, ?_⟩
    rw [Function.update_self]; omega
  omega

theorem addIdentity_135 {S : Type} [CommRing S] (i : ι → ℕ) (x y : Pt p ι S) :
    Pt.valuationBound_3 i (x + y) = Pt.valuationBound_3 i x + Pt.valuationBound_3 i y := by
  funext l
  change (⇑(WittVector.frobenius (p := p) (R := S)))^[i l] (x l + y l) = _
  rw [iterate_map_add]; rfl

omit [Fact p.Prime] in
theorem aevalIdentityEqZero {A : Type} [CommRing A] (v : elimInr dep) :
    (aevalIdentity p dep A v.1.1).coeff v.1.2 = X v := by
  obtain ⟨⟨l, j⟩, hj⟩ := v
  simp [aevalIdentity, hj]

variable {h : ∀ l, naturalInProof_37 l ≤ dep l} {φ : idealMvPowerSeries K naturalInProof_37 →ₐ[K] idealMvPowerSeries K dep}

theorem aevalIdentity_11 (hφ : ∀ v, φ (X v) = X (mvPolynomialIdentity_12 h v) ^ p ^ (dep v.1.1 - naturalInProof_37 v.1.1))
    {S : Type} [CommRing S] [Algebra K S] [CharP S p] (z : Pt p ι S) (Q : idealMvPowerSeries K naturalInProof_37) :
    ev K dep z (φ Q) = ev K naturalInProof_37 (Pt.valuationBound_3 (fun l => dep l - naturalInProof_37 l) z) Q := by
  suffices H : (ev K dep z).comp φ = ev K naturalInProof_37 (Pt.valuationBound_3 (fun l => dep l - naturalInProof_37 l) z) from
    DFunLike.congr_fun H Q
  refine algHom_ext fun v => ?_
  simp only [AlgHom.comp_apply, hφ, map_pow, depEqCoeff, Pt.valuationBound_3, WittVector.iterate_frobenius_coeff]
  rfl

theorem depIdentity_71 (R : idealMvPowerSeries K dep) :
    ev K dep (Pt.map (C : idealMvPowerSeries K dep →+* idealMvPowerSeries (idealMvPowerSeries K dep) dep) (aevalIdentity p dep K)) R = C R :=
  calc _ = IsScalarTower.toAlgHom K (idealMvPowerSeries K dep) (idealMvPowerSeries (idealMvPowerSeries K dep) dep) (ev K dep (aevalIdentity p dep K) R) :=
        (subfieldIdentity _ _ R).symm
    _ = C R := by rw [depEqQ]; rfl

theorem depEqMonomial_2 [CharP K p] (hφ : ∀ v, φ (X v) = X (mvPolynomialIdentity_12 h v) ^ p ^ (dep v.1.1 - naturalInProof_37 v.1.1))
    (Q : idealMvPowerSeries K naturalInProof_37) {s : Finset (ProjectiveVarietiesCondition naturalInProof_37)} (hs : (isRelPrimeBind p naturalInProof_37 K Q).support ⊆ s) :
    isRelPrimeBind p dep K (φ Q) = ∑ I ∈ s, monomial (depInProof_51 p h I) (φ (D p K I Q)) := by
  have hu : ∀ v : elimInr naturalInProof_37, ev K naturalInProof_37 (Pt.valuationBound_3 (fun l => dep l - naturalInProof_37 l) (aevalIdentity p dep (idealMvPowerSeries K dep)))
      (X v) = X (mvPolynomialIdentity_12 h v) ^ p ^ (dep v.1.1 - naturalInProof_37 v.1.1) := fun v => by
    rw [depEqCoeff, Pt.valuationBound_3, WittVector.iterate_frobenius_coeff,
      ← aevalIdentityEqZero (p := p) (A := idealMvPowerSeries K dep) (mvPolynomialIdentity_12 h v)]
    rfl
  rw [isRelPrimeBind, aevalIdentity_11 hφ, addIdentity_135, aevalIdentity_10 _ _ Q hs]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [monomialIdentity_6 hu, ← aevalIdentity_11 hφ, depIdentity_71, C_mul_monomial, mul_one]; rfl

theorem algebraMapIdentity_80 [CharP K p] (hφ : ∀ v, φ (X v) = X (mvPolynomialIdentity_12 h v) ^ p ^ (dep v.1.1 - naturalInProof_37 v.1.1))
    (I : ProjectiveVarietiesCondition naturalInProof_37) (Q : idealMvPowerSeries K naturalInProof_37) : φ (D p K I Q) = D p K (depInProof_51 p h I) (φ Q) := by
  classical
  rw [pderivIdentity_2 (depInProof_51 p h I), depEqMonomial_2 hφ Q (Finset.subset_insert I _), coeff_sum]
  simp only [coeff_monomial, (injectiveDep_3 h).eq_iff, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_insert_self, if_true]

theorem comapIdealMem [CharP K p] (hφ : ∀ v, φ (X v) = X (mvPolynomialIdentity_12 h v) ^ p ^ (dep v.1.1 - naturalInProof_37 v.1.1))
    {c : ℝ} {Q R : idealMvPowerSeries K naturalInProof_37} (hR : R ∈ idealDep p c Q) : φ R ∈ idealDep p c (φ Q) := by
  have key : idealDep p c Q ≤ (idealDep p c (φ Q)).comap φ := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨I, hI, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, algebraMapIdentity_80 hφ]
    exact supportedMembership_3 ((depIdentity_77 h I).trans_le hI) _
  exact key hR

theorem existsBaseChangeToAffine [Finite ι] (hφ : ∀ v, φ (X v) = X (mvPolynomialIdentity_12 h v) ^ p ^ (dep v.1.1 - naturalInProof_37 v.1.1))
    {R : idealMvPowerSeries K dep} {γ : ℝ} (hγ : R ∈ submoduleDep_2 p dep K 1 γ)
    (h0 : ∀ b ∈ R.support, ∀ w : elimInr dep, naturalInProof_37 w.1.1 ≤ w.1.2 → b w = 0)
    (hd : ∀ b ∈ R.support, ∀ w : elimInr dep, p ^ (dep w.1.1 - naturalInProof_37 w.1.1) ∣ b w) :
    ∃ Q ∈ submoduleDep_2 p naturalInProof_37 K 1 γ, φ Q = R := by
  have hpre : ∀ b ∈ R.support,
      ∃ a, up (mvPolynomialIdentity_12 h) (fun v : elimInr naturalInProof_37 => p ^ (dep v.1.1 - naturalInProof_37 v.1.1)) a = b := fun b hb =>
    neZeroLeLog (injectiveInProof_68 h) (fun w hw => h0 b hb w (not_lt.1 fun hlt => hw ⟨⟨w.1, hlt⟩, rfl⟩))
      fun v => hd b hb (mvPolynomialIdentity_12 h v)
  obtain ⟨Q, hQ, hs⟩ := supportIdentity_3 hφ hpre
  exact ⟨Q, depIffSupport_2.2 fun a ha => (depIdentity_77 h a).symm.trans (depIffSupport_2.1 hγ _ (hs a ha)), hQ⟩

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.FinsuppWeightTheory
