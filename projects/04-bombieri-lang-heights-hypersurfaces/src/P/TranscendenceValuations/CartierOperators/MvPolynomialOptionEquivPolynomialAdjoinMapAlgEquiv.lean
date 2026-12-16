import P.TranscendenceValuations.FunctionFieldHeights.MaxSynthPendingDepthEq
import P.TranscendenceValuations.ProjectiveEndomorphisms.Frame2
import P.TranscendenceValuations.UltraproductPlaces.Trans
import P.TranscendenceValuations.FunctionFieldHeights.RelfinrankIdentity
import P.TranscendenceValuations.CurveOrbitPoints.MvPolynomial
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuationHeightToolkit
open MvPolynomial FunctionFieldHeights IntermediateField
noncomputable section

def PrimeValuationSubringCondition_3 (q : ValuationSubring AlgebraicClosureCarrier → Prop) : Prop := ∃ m : ℕ, 0 < m ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ m →
  ∀ V : ValuationSubring AlgebraicClosureCarrier, V.valuation (p : AlgebraicClosureCarrier) < 1 → q V
def CoeffValuationSubringCondition {σ : Type} (V : ValuationSubring AlgebraicClosureCarrier) (P : MvPolynomial σ AlgebraicClosureCarrier) : Prop := ∀ m, P.coeff m ∈ V
theorem valuationEqOne_189 (V : ValuationSubring AlgebraicClosureCarrier) (p n : ℕ) (hp : p.Prime)
    (hvImpl : V.valuation (p : AlgebraicClosureCarrier) < 1) (hn : ¬ p ∣ n) : V.valuation (n : AlgebraicClosureCarrier) = 1 := by
  have hc : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hp).2 hn
  have h1 : ((p : ℤ) * Nat.gcdA p n + n * Nat.gcdB p n) = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hc]; simp
  have hle : ∀ z : ℤ, V.valuation (z : AlgebraicClosureCarrier) ≤ 1 := fun z =>
    (V.valuation_le_one_iff _).2 (intCast_mem V z)
  have hn1 : V.valuation (n : AlgebraicClosureCarrier) ≤ 1 := by exact_mod_cast hle n
  by_contra hNeInProof
  have hlt : V.valuation (n : AlgebraicClosureCarrier) < 1 := lt_of_le_of_ne hn1 hNeInProof
  have h2 : (1 : AlgebraicClosureCarrier) = p * (Nat.gcdA p n : AlgebraicClosureCarrier) + n * (Nat.gcdB p n : AlgebraicClosureCarrier) := by
    exact_mod_cast h1.symm
  have key : V.valuation ((p : AlgebraicClosureCarrier) * (Nat.gcdA p n : AlgebraicClosureCarrier) + n * (Nat.gcdB p n : AlgebraicClosureCarrier)) < 1 := by
    apply lt_of_le_of_lt (Valuation.map_add _ _ _)
    apply max_lt
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) hvImpl
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) hlt
  rw [← h2, map_one] at key
  exact lt_irrefl _ key

theorem lEqP (V : ValuationSubring AlgebraicClosureCarrier) (p l : ℕ) (hp : p.Prime) (hl : l.Prime)
    (hvImpl : V.valuation (p : AlgebraicClosureCarrier) < 1) (hvl : V.valuation (l : AlgebraicClosureCarrier) < 1) : l = p := by
  by_contra h
  have hnd : ¬ p ∣ l := fun hd => h ((Nat.prime_dvd_prime_iff_eq hp hl).1 hd).symm
  have := valuationEqOne_189 V p l hp hvImpl hnd
  rw [this] at hvl
  exact lt_irrefl _ hvl

theorem cMemV (c : AlgebraicClosureCarrier) : ∃ d : ℕ, 0 < d ∧ ∀ (V : ValuationSubring AlgebraicClosureCarrier) (p : ℕ),
    p.Prime → ¬ p ∣ d → V.valuation (p : AlgebraicClosureCarrier) < 1 → c ∈ V := by
  obtain ⟨y, hy0, hy⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ AlgebraicClosureCarrier).mpr
    (Algebra.IsAlgebraic.isAlgebraic c)).exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy0, fun V p hp hpd hvImpl => ?_⟩
  have hint : IsIntegral V (y • c) := hy.tower_top
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hmem : (y : AlgebraicClosureCarrier) * c ∈ V := by
    rw [← zsmul_eq_mul, ← hz]; exact z.2
  have hy1 : V.valuation (y : AlgebraicClosureCarrier) = 1 := by
    have hu := valuationEqOne_189 V p y.natAbs hp hvImpl hpd
    rcases Int.natAbs_eq y with h | h
    · rw [h, Int.cast_natCast]; exact hu
    · rw [h, Int.cast_neg, Int.cast_natCast, Valuation.map_neg]; exact hu
  have := (V.valuation_le_one_iff _).2 hmem
  rw [map_mul, hy1, one_mul] at this
  exact (V.valuation_le_one_iff _).1 this
theorem PrimeValuationSubringCondition_3.depGt {q q'} (h : PrimeValuationSubringCondition_3 q) (h' : PrimeValuationSubringCondition_3 q') : PrimeValuationSubringCondition_3 fun V => q V ∧ q' V := by
  obtain ⟨m, hm0, hm⟩ := h
  obtain ⟨m', hCastNeZeroDistinct, hm'⟩ := h'
  refine ⟨m * m', Nat.mul_pos hm0 hCastNeZeroDistinct, fun p hp hd V hvImpl => ⟨?_, ?_⟩⟩
  · exact hm p hp (fun h => hd (dvd_mul_of_dvd_left h _)) V hvImpl
  · exact hm' p hp (fun h => hd (dvd_mul_of_dvd_right h _)) V hvImpl
theorem PrimeValuationSubringCondition_3.all {ι : Type} [Finite ι] {q : ι → _} (h : ∀ i, PrimeValuationSubringCondition_3 (q i)) : PrimeValuationSubringCondition_3 fun V => ∀ i, q i V := by
  cases nonempty_fintype ι
  choose m hm0 hm using h
  refine ⟨∏ i, m i, Finset.prod_pos (fun i _ => hm0 i), fun p hp hd V hvImpl i => ?_⟩
  exact hm i p hp (fun h => hd (h.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))) V hvImpl
theorem PrimeValuationSubringCondition_3.idealInProof_6 {σ : Type} (P : MvPolynomial σ AlgebraicClosureCarrier) : PrimeValuationSubringCondition_3 fun V => CoeffValuationSubringCondition V P := by
  choose d hd0Impl hd using cMemV
  refine ⟨∏ m ∈ P.support, d (P.coeff m), Finset.prod_pos (fun m _ => hd0Impl _), fun p hp hpd V hvImpl m => ?_⟩
  by_cases hm : m ∈ P.support
  · exact hd _ V p hp (fun h => hpd (h.trans (Finset.dvd_prod_of_mem _ hm))) hvImpl
  · rw [MvPolynomial.notMem_support_iff.1 hm]; exact V.zero_mem
theorem PrimeValuationSubringCondition_3.factorialBound (N : ℕ) : PrimeValuationSubringCondition_3 fun V => ∀ p : ℕ, p.Prime → (p : ratFuncAlgebraicClosure V) = 0 → N < p := by
  refine ⟨N.factorial, Nat.factorial_pos N, fun p hp hd V hvImpl l hl hAlgebraMapNeZero => ?_⟩
  have h1 : IsLocalRing.residue V (l : V) = 0 := by rw [map_natCast]; exact hAlgebraMapNeZero
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at h1
  have h2 : V.valuation (l : AlgebraicClosureCarrier) < 1 := by simpa using h1
  rw [lEqP V p l hp hl hvImpl h2]
  exact not_le.1 (fun h => hd ((hp.dvd_factorial).2 h))
theorem vNeTop (V : ValuationSubring AlgebraicClosureCarrier) (x : AlgebraicClosureCarrier) (hx : x ≠ 0) (h : V.valuation x < 1) :
    V ≠ ⊤ := by
  rintro rfl
  have h1 : (⊤ : ValuationSubring AlgebraicClosureCarrier).valuation x⁻¹ ≤ 1 :=
    (ValuationSubring.valuation_le_one_iff _ _).2 trivial
  have h2 : (⊤ : ValuationSubring AlgebraicClosureCarrier).valuation (x * x⁻¹) = 1 := by
    rw [mul_inv_cancel₀ hx, map_one]
  rw [map_mul] at h2
  have : (⊤ : ValuationSubring AlgebraicClosureCarrier).valuation x * (⊤ : ValuationSubring AlgebraicClosureCarrier).valuation x⁻¹ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h1) h
  rw [h2] at this
  exact lt_irrefl _ this

theorem existsValuationSubringFilter {q} (h : ¬ PrimeValuationSubringCondition_3 q) : ∃ V : ℕ → ValuationSubring AlgebraicClosureCarrier, (∀ i, V i ≠ ⊤ ∧ ¬ q (V i)) ∧
    ∀ q', PrimeValuationSubringCondition_3 q' → ∀ᶠ i in Filter.atTop, q' (V i) := by
  have key : ∀ i : ℕ, ∃ p : ℕ, p.Prime ∧ i < p ∧ ∃ V : ValuationSubring AlgebraicClosureCarrier,
      V.valuation (p : AlgebraicClosureCarrier) < 1 ∧ ¬ q V := by
    intro i
    have hi : ¬ ∀ p : ℕ, p.Prime → ¬ p ∣ i.factorial →
        ∀ V : ValuationSubring AlgebraicClosureCarrier, V.valuation (p : AlgebraicClosureCarrier) < 1 → q V :=
      fun H => h ⟨i.factorial, Nat.factorial_pos i, H⟩
    push Not at hi
    obtain ⟨p, hp, hpd, V, hV, hq⟩ := hi
    refine ⟨p, hp, ?_, V, hV, hq⟩
    by_contra hle
    push Not at hle
    exact hpd (Nat.dvd_factorial hp.pos hle)
  choose p hp hip V hV hq using key
  refine ⟨V, fun i => ⟨vNeTop (V i) (p i)
    (Nat.cast_ne_zero.2 (hp i).ne_zero) (hV i), hq i⟩, ?_⟩
  rintro q' ⟨m, hm, H⟩
  rw [Filter.eventually_atTop]
  refine ⟨m, fun i hi => H (p i) (hp i) ?_ (V i) (hV i)⟩
  intro hd
  have := Nat.le_of_dvd hm hd
  have := hip i
  omega

section
variable {σ : Type} [Fintype σ]
theorem coeffIdentity_301 {σ : Type} (V : ValuationSubring AlgebraicClosureCarrier) (P : MvPolynomial σ AlgebraicClosureCarrier) (m : σ →₀ ℕ) :
    (mvPolynomialInProof_256 V P).coeff m = isLocalRingResidue V (P.coeff m) := by
  classical
  unfold mvPolynomialInProof_256
  rw [coeff_sum, Finset.sum_eq_single m]
  · simp only [coeff_monomial, ↓reduceIte]
  · intro b _ hb
    simp only [coeff_monomial, hb, ↓reduceIte]
  · intro h
    simp only [coeff_monomial, ↓reduceIte]
    rw [notMem_support_iff.mp h]
    unfold isLocalRingResidue
    split_ifs with h0
    · exact map_zero (IsLocalRing.residue V)
    · rfl

theorem toSubringEqP {σ : Type} (V : ValuationSubring AlgebraicClosureCarrier) (P : MvPolynomial σ AlgebraicClosureCarrier)
    (h : ∀ m, P.coeff m ∈ V) : ∃ P' : MvPolynomial σ V, map V.toSubring.subtype P' = P := by
  have : P ∈ Set.range (map (σ := σ) V.toSubring.subtype) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.mp hc
    exact ⟨⟨_, h n⟩, rfl⟩
  exact this

theorem toSubringEqIsLocalRing {σ : Type} (V : ValuationSubring AlgebraicClosureCarrier) (P' : MvPolynomial σ V) :
    mvPolynomialInProof_256 V (map V.toSubring.subtype P') = map (IsLocalRing.residue V) P' := by
  ext m
  rw [coeffIdentity_301, coeff_map, coeff_map]
  unfold isLocalRingResidue
  split_ifs with h
  · rfl
  · exact absurd (P'.coeff m).2 h

theorem idealIdentity_83 {σ : Type} (V : ValuationSubring AlgebraicClosureCarrier) (J : Ideal (MvPolynomial σ AlgebraicClosureCarrier)) :
    idealMvPolynomial_37 V J = Ideal.map (map (IsLocalRing.residue V)) (Ideal.comap (map (σ := σ) V.toSubring.subtype) J) := by
  apply le_antisymm
  · rw [idealMvPolynomial_37, Ideal.span_le]
    rintro _ ⟨P, ⟨hJImpl, hV⟩, rfl⟩
    obtain ⟨P', rfl⟩ := toSubringEqP V P hV
    rw [toSubringEqIsLocalRing]
    exact Ideal.mem_map_of_mem _ hJImpl
  · rw [Ideal.map_le_iff_le_comap]
    intro P' hP'
    rw [Ideal.mem_comap, ← toSubringEqIsLocalRing]
    apply Ideal.subset_span
    refine ⟨_, ⟨hP', fun m => ?_⟩, rfl⟩
    rw [coeff_map]
    exact (P'.coeff m).2

theorem iffIdealIdentityIdeal {V} {J : Ideal (MvPolynomial σ AlgebraicClosureCarrier)} {Q} : Q ∈ idealMvPolynomial_37 V J ↔ ∃ P ∈ J, CoeffValuationSubringCondition V P ∧ mvPolynomialInProof_256 V P = Q := by
  rw [idealIdentity_83, Ideal.mem_map_iff_of_surjective _ (map_surjective _ IsLocalRing.residue_surjective)]
  constructor
  · rintro ⟨P', hP', rfl⟩
    refine ⟨_, hP', fun m => ?_, toSubringEqIsLocalRing V P'⟩
    rw [coeff_map]
    exact (P'.coeff m).2
  · rintro ⟨P, hJImpl, hV, rfl⟩
    obtain ⟨P', rfl⟩ := toSubringEqP V P hV
    exact ⟨P', hJImpl, (toSubringEqIsLocalRing V P').symm⟩
theorem algebraMapEqQ_3 {τ : Type} (V : ValuationSubring AlgebraicClosureCarrier) (Q : MvPolynomial τ AlgebraicClosureCarrier)
    (h : ∀ m, Q.coeff m ∈ V) : ∃ polynomialNode : MvPolynomial τ V, map (algebraMap V AlgebraicClosureCarrier) polynomialNode = Q := by
  classical
  refine ⟨∑ m ∈ Q.support, monomial m ⟨Q.coeff m, h m⟩, ?_⟩
  rw [map_sum]
  simp only [map_monomial]
  exact Q.support_sum_monomial_coeff

theorem degreeIdentity_16 {τ R S : Type} [CommRing R] [CommRing S] (m : MonomialOrder τ) (f : R →+* S)
    (hf : Function.Injective f) (p : MvPolynomial τ R) : m.degree (map f p) = m.degree p := by
  classical
  simp only [MonomialOrder.degree, support_map_of_injective p hf]

theorem dLeDegree_2 {τ : Type} [Finite τ] (m : MonomialOrder τ) (I : Ideal (MvPolynomial τ AlgebraicClosureCarrier)) :
    ∃ (D : Finset (τ →₀ ℕ)) (G : (τ →₀ ℕ) → MvPolynomial τ AlgebraicClosureCarrier),
      (∀ d ∈ D, G d ∈ I ∧ m.degree (G d) = d ∧ m.leadingCoeff (G d) = 1) ∧
      ∀ P ∈ I, P ≠ 0 → ∃ d ∈ D, d ≤ m.degree P := by
  classical
  let M : Set (τ →₀ ℕ) := {d | ∃ P ∈ I, P ≠ 0 ∧ m.degree P = d}
  let evalDistinct : Set (MvPolynomial τ AlgebraicClosureCarrier) := (fun s => monomial s (1 : AlgebraicClosureCarrier)) '' M
  have hfg : (Submodule.span (MvPolynomial τ AlgebraicClosureCarrier) evalDistinct).FG := IsNoetherian.noetherian _
  obtain ⟨s', hs', hspanImpl⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 hfg
  let ch : MvPolynomial τ AlgebraicClosureCarrier → (τ →₀ ℕ) := fun x => if h : x ∈ evalDistinct then h.choose else 0
  have hch : ∀ x ∈ evalDistinct, ch x ∈ M ∧ monomial (ch x) (1 : AlgebraicClosureCarrier) = x := by
    intro x hx
    simp only [ch, hx, ↓reduceDIte]
    exact hx.choose_spec
  let pick : (τ →₀ ℕ) → MvPolynomial τ AlgebraicClosureCarrier := fun d => if h : d ∈ M then h.choose else 0
  have hMonomialIdentity : ∀ d ∈ M, pick d ∈ I ∧ pick d ≠ 0 ∧ m.degree (pick d) = d := by
    intro d hd
    simp only [pick, hd, ↓reduceDIte]
    exact hd.choose_spec
  refine ⟨s'.image ch, fun d => (m.leadingCoeff (pick d))⁻¹ • pick d, ?_, ?_⟩
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨h1, h2, h3⟩ := hMonomialIdentity _ (hch x (hs' hx)).1
    have hl : m.leadingCoeff (pick (ch x)) ≠ 0 := m.leadingCoeff_ne_zero_iff.2 h2
    have hreg : IsRegular (m.leadingCoeff (pick (ch x)))⁻¹ := IsRegular.of_ne_zero (inv_ne_zero hl)
    have hdegImpl := m.degree_smul_of_isRegular hreg (f := pick (ch x))
    refine ⟨Submodule.smul_of_tower_mem _ _ h1, hdegImpl.trans h3, ?_⟩
    rw [MonomialOrder.leadingCoeff, hdegImpl, coeff_smul, ← MonomialOrder.leadingCoeff, smul_eq_mul,
      inv_mul_cancel₀ hl]
  · intro P hP hP0
    have hM : m.degree P ∈ M := ⟨P, hP, hP0, rfl⟩
    have hmem : monomial (m.degree P) (1 : AlgebraicClosureCarrier) ∈ Submodule.span (MvPolynomial τ AlgebraicClosureCarrier) evalDistinct :=
      Submodule.subset_span ⟨_, hM, rfl⟩
    rw [hspanImpl] at hmem
    have hle : Submodule.span (MvPolynomial τ AlgebraicClosureCarrier) (s' : Set (MvPolynomial τ AlgebraicClosureCarrier)) ≤
        Ideal.span ((fun s => monomial s (1 : AlgebraicClosureCarrier)) '' ((s'.image ch : Finset (τ →₀ ℕ)) : Set (τ →₀ ℕ))) := by
      refine Submodule.span_le.2 fun x hx => Ideal.subset_span ?_
      refine ⟨ch x, ?_, (hch x (hs' hx)).2⟩
      simp only [Finset.coe_image]
      exact Set.mem_image_of_mem _ hx
    have h2 := mem_ideal_span_monomial_image.1 (hle hmem) (m.degree P) (by
      simp)
    obtain ⟨d, hd, hdle⟩ := h2
    exact ⟨d, by simpa using hd, hdle⟩

theorem mvPolynomialEqSum_18 {ι : Type} [Fintype ι] (g : ι → MvPolynomial σ AlgebraicClosureCarrier) : PrimeValuationSubringCondition_3 fun V => ∀ P ∈ Ideal.span (Set.range g), CoeffValuationSubringCondition V P →
    ∃ c : ι → MvPolynomial σ AlgebraicClosureCarrier, (∀ i, CoeffValuationSubringCondition V (c i)) ∧ P = ∑ i, c i * g i := by
  classical
  let _ : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  have : WellFoundedGT σ := Finite.to_wellFoundedGT
  let m : MonomialOrder σ := MonomialOrder.lex
  obtain ⟨D, G, hG, hminImpl⟩ := dLeDegree_2 m (Ideal.span (Set.range g))
  have ha : ∀ d : D, ∃ a : ι → MvPolynomial σ AlgebraicClosureCarrier, ∑ i, a i * g i = G d := fun d =>
    Ideal.mem_span_range_iff_exists_fun.1 (hG d d.2).1
  choose a ha using ha
  obtain ⟨N, hN, hq⟩ := PrimeValuationSubringCondition_3.all (ι := D) (q := fun d V => CoeffValuationSubringCondition V (G d) ∧ ∀ i, CoeffValuationSubringCondition V (a d i))
    (fun d => PrimeValuationSubringCondition_3.depGt (PrimeValuationSubringCondition_3.idealInProof_6 _) (PrimeValuationSubringCondition_3.all fun i => PrimeValuationSubringCondition_3.idealInProof_6 _))
  refine ⟨N, hN, fun p hp coprimeCard V hV => ?_⟩
  have hV' := hq p hp coprimeCard V hV
  intro P hP hIntermediateFieldIdentity
  have hf : Function.Injective (algebraMap V AlgebraicClosureCarrier) := FaithfulSMul.algebraMap_injective _ _
  choose SubringSubtypeCondition hEqInProof_36 using fun d : D => algebraMapEqQ_3 V (G d) (hV' d).1
  choose avImpl hav using fun (d : D) (i : ι) => algebraMapEqQ_3 V (a d i) ((hV' d).2 i)
  obtain ⟨elimInProof_6, hPv⟩ := algebraMapEqQ_3 V P hIntermediateFieldIdentity
  have hDegreeIdentity_6 : ∀ d : D, m.degree (SubringSubtypeCondition d) = d := fun d => by
    rw [← degreeIdentity_16 m _ hf, hEqInProof_36 d]; exact (hG d d.2).2.1
  have hunit : ∀ d : D, IsUnit (m.leadingCoeff (SubringSubtypeCondition d)) := by
    intro d
    have h1 : m.leadingCoeff (SubringSubtypeCondition d) = 1 := by
      apply hf
      rw [map_one, ← (hG d d.2).2.2, MonomialOrder.leadingCoeff, MonomialOrder.leadingCoeff, ← coeff_map,
        hEqInProof_36 d, hDegreeIdentity_6 d, (hG d d.2).2.1]
    rw [h1]; exact isUnit_one
  obtain ⟨q, r, hqr, -, hr⟩ := m.div hunit elimInProof_6
  have hsum : map (algebraMap V AlgebraicClosureCarrier) (Finsupp.linearCombination (MvPolynomial σ V) SubringSubtypeCondition q) =
      ∑ d : D, map (algebraMap V AlgebraicClosureCarrier) (q d) * G d := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [smul_eq_mul, map_mul, hEqInProof_36 d]
  have hPeq : P = ∑ d : D, map (algebraMap V AlgebraicClosureCarrier) (q d) * G d + map (algebraMap V AlgebraicClosureCarrier) r := by
    rw [← hPv, hqr, map_add, hsum]
  have hr0 : map (algebraMap V AlgebraicClosureCarrier) r = 0 := by
    by_contra hNeInProof
    have hI : map (algebraMap V AlgebraicClosureCarrier) r ∈ Ideal.span (Set.range g) := by
      have : map (algebraMap V AlgebraicClosureCarrier) r = P - ∑ d : D, map (algebraMap V AlgebraicClosureCarrier) (q d) * G d := by
        rw [hPeq]; ring
      rw [this]
      refine Ideal.sub_mem _ hP (Ideal.sum_mem _ fun d _ => Ideal.mul_mem_left _ _ (hG d d.2).1)
    obtain ⟨d, hd, hle⟩ := hminImpl _ hI hNeInProof
    have hFinrankNeNe : r ≠ 0 := fun h => hNeInProof (by rw [h, map_zero])
    rw [degreeIdentity_16 m _ hf] at hle
    exact hr _ (m.degree_mem_support hFinrankNeNe) ⟨d, hd⟩ (by rw [hDegreeIdentity_6]; exact hle)
  refine ⟨fun i => map (algebraMap V AlgebraicClosureCarrier) (∑ d : D, q d * avImpl d i), fun i n => ?_, ?_⟩
  · rw [coeff_map]; exact Subtype.prop _
  · rw [hPeq, hr0, add_zero]
    simp only [map_sum, map_mul, hav, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← ha d, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
theorem isLocalRingIdentity_18 (V : ValuationSubring AlgebraicClosureCarrier) (a : AlgebraicClosureCarrier) (h : a ∈ V) :
    isLocalRingResidue V a = IsLocalRing.residue V ⟨a, h⟩ := by
  unfold isLocalRingResidue
  split_ifs
  rfl

theorem valueEqZero_886 (V : ValuationSubring AlgebraicClosureCarrier) : isLocalRingResidue V 0 = 0 := by
  rw [isLocalRingIdentity_18 V 0 V.zero_mem]; exact map_zero (IsLocalRing.residue V)

theorem oneIdentity_266 (V : ValuationSubring AlgebraicClosureCarrier) : isLocalRingResidue V 1 = 1 := by
  rw [isLocalRingIdentity_18 V 1 V.one_mem]; exact map_one (IsLocalRing.residue V)

theorem mulIdentity_1105 (V : ValuationSubring AlgebraicClosureCarrier) (x c y : AlgebraicClosureCarrier) (hx : x ∈ V) (hc : c ∈ V) (hy : y ∈ V)
    (h : isLocalRingResidue V c = 0) : isLocalRingResidue V (x - c * y) = isLocalRingResidue V x := by
  have hm : x - c * y ∈ V := sub_mem hx (mul_mem hc hy)
  rw [isLocalRingIdentity_18 V _ hm, isLocalRingIdentity_18 V _ hx]
  rw [isLocalRingIdentity_18 V _ hc] at h
  have e : (⟨x - c * y, hm⟩ : V) = ⟨x, hx⟩ - ⟨c, hc⟩ * ⟨y, hy⟩ := rfl
  rw [e, map_sub, map_mul, h, zero_mul, sub_zero]

theorem coeffIdentity_309 (V : ValuationSubring AlgebraicClosureCarrier) (P : MvPolynomial σ AlgebraicClosureCarrier) (μ : σ →₀ ℕ) :
    (mvPolynomialInProof_256 V P).coeff μ = isLocalRingResidue V (P.coeff μ) := by
  classical
  unfold mvPolynomialInProof_256
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, valueEqZero_886]

theorem coeffEqOne_16 (V : ValuationSubring AlgebraicClosureCarrier) (r : MvPolynomial σ AlgebraicClosureCarrier) (hr : r ≠ 0) :
    ∃ (c : AlgebraicClosureCarrier) (μ : σ →₀ ℕ), CoeffValuationSubringCondition V (c • r) ∧ (c • r).coeff μ = 1 := by
  obtain ⟨μ, hμ, hmax⟩ := Finset.exists_max_image r.support (fun ν => V.valuation (r.coeff ν))
    (support_nonempty.2 hr)
  have h0 : r.coeff μ ≠ 0 := mem_support_iff.1 hμ
  refine ⟨(r.coeff μ)⁻¹, μ, fun ν => ?_, ?_⟩
  · rw [coeff_smul, smul_eq_mul]
    by_cases hν : ν ∈ r.support
    · rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀]
      have hvImpl : V.valuation (r.coeff μ) ≠ 0 := by simpa using h0
      have := hmax ν hν
      rw [inv_mul_le_iff₀ (zero_lt_iff.2 hvImpl), mul_one]; exact this
    · rw [notMem_support_iff.1 hν, mul_zero]; exact V.zero_mem
  · rw [coeff_smul, smul_eq_mul, inv_mul_cancel₀ h0]

theorem leadingCoeffIdentity_5 (V : ValuationSubring AlgebraicClosureCarrier) (finsuppAntidiagIffDegree : MonomialOrder σ) (J : Ideal (MvPolynomial σ AlgebraicClosureCarrier))
    (ι : Type) (g : ι → MvPolynomial σ AlgebraicClosureCarrier) (hgJ : ∀ i, g i ∈ J) (hg1 : ∀ i, finsuppAntidiagIffDegree.leadingCoeff (g i) = 1)
    (hgb : ∀ f ∈ J, f ≠ 0 → ∃ i, finsuppAntidiagIffDegree.degree (g i) ≤ finsuppAntidiagIffDegree.degree f) (hgV : ∀ i, CoeffValuationSubringCondition V (g i))
    (P : MvPolynomial σ AlgebraicClosureCarrier) (hPJ : P ∈ J) (hIntermediateFieldIdentity : CoeffValuationSubringCondition V P) (hP : mvPolynomialInProof_256 V P ≠ 0) :
    ∃ P' ∈ J, CoeffValuationSubringCondition V P' ∧ mvPolynomialInProof_256 V P' = mvPolynomialInProof_256 V P ∧ isLocalRingResidue V (finsuppAntidiagIffDegree.leadingCoeff P') ≠ 0 := by
  classical
  suffices H : ∀ s : finsuppAntidiagIffDegree.syn, ∀ P0 : MvPolynomial σ AlgebraicClosureCarrier, finsuppAntidiagIffDegree.toSyn (finsuppAntidiagIffDegree.degree P0) = s → P0 ∈ J → CoeffValuationSubringCondition V P0 →
      mvPolynomialInProof_256 V P0 = mvPolynomialInProof_256 V P → ∃ P' ∈ J, CoeffValuationSubringCondition V P' ∧ mvPolynomialInProof_256 V P' = mvPolynomialInProof_256 V P ∧ isLocalRingResidue V (finsuppAntidiagIffDegree.leadingCoeff P') ≠ 0 from
    H _ P rfl hPJ hIntermediateFieldIdentity rfl
  intro s
  induction s using WellFoundedLT.induction with
  | _ s ih =>
  intro P0 hs mvPolynomialOptionEquivPolynomialAdjoinInProof_2 mvPolynomialOptionEquivPolynomialAdjoinInProof_4 mvPolynomialOptionEquivPolynomialAdjoinInProof_3
  by_cases hlc : isLocalRingResidue V (finsuppAntidiagIffDegree.leadingCoeff P0) = 0
  · have hAevalDistinct_10 : P0 ≠ 0 := by
      rintro rfl
      apply hP
      rw [← mvPolynomialOptionEquivPolynomialAdjoinInProof_3]
      simp [mvPolynomialInProof_256]
    obtain ⟨i, hi⟩ := hgb P0 mvPolynomialOptionEquivPolynomialAdjoinInProof_2 hAevalDistinct_10
    obtain ⟨c, hc⟩ : ∃ c, c = finsuppAntidiagIffDegree.leadingCoeff P0 := ⟨_, rfl⟩
    rw [← hc] at hlc
    obtain ⟨d, hd⟩ : ∃ d, d = finsuppAntidiagIffDegree.degree P0 - finsuppAntidiagIffDegree.degree (g i) := ⟨_, rfl⟩
    obtain ⟨colIdentityMemValuationSubring, hP1⟩ : ∃ colIdentityMemValuationSubring, colIdentityMemValuationSubring = P0 - monomial d c * g i := ⟨_, rfl⟩
    have hcVImpl : c ∈ V := hc ▸ mvPolynomialOptionEquivPolynomialAdjoinInProof_4 _
    have hcoImpl : ∀ μ, colIdentityMemValuationSubring.coeff μ = P0.coeff μ - c * (if d ≤ μ then (g i).coeff (μ - d) else 0) := by
      intro μ
      rw [hP1, coeff_sub, coeff_monomial_mul']
      split_ifs <;> simp
    have hByIdentity_622 : CoeffValuationSubringCondition V colIdentityMemValuationSubring := by
      intro μ
      rw [hcoImpl]
      refine sub_mem (mvPolynomialOptionEquivPolynomialAdjoinInProof_4 μ) (mul_mem hcVImpl ?_)
      split_ifs
      · exact hgV i _
      · exact V.zero_mem
    have hMvPolynomialIdentity_110 : mvPolynomialInProof_256 V colIdentityMemValuationSubring = mvPolynomialInProof_256 V P := by
      rw [← mvPolynomialOptionEquivPolynomialAdjoinInProof_3]
      ext μ
      rw [coeffIdentity_309, coeffIdentity_309, hcoImpl]
      refine mulIdentity_1105 V _ _ _ (mvPolynomialOptionEquivPolynomialAdjoinInProof_4 μ) hcVImpl ?_ hlc
      split_ifs
      · exact hgV i _
      · exact V.zero_mem
    have hSubMemIdentity_3 : colIdentityMemValuationSubring ∈ J := hP1 ▸ J.sub_mem mvPolynomialOptionEquivPolynomialAdjoinInProof_2 (J.mul_mem_left _ (hgJ i))
    have hPowEqOneLePow_13 : colIdentityMemValuationSubring ≠ 0 := by
      intro h0
      apply hP
      rw [← hMvPolynomialIdentity_110, h0]
      simp [mvPolynomialInProof_256]
    have htop : colIdentityMemValuationSubring.coeff (finsuppAntidiagIffDegree.degree P0) = 0 := by
      rw [hcoImpl, hd, if_pos (tsub_le_self), tsub_tsub_cancel_of_le hi]
      have : (g i).coeff (finsuppAntidiagIffDegree.degree (g i)) = 1 := hg1 i
      rw [this, mul_one, hc, MonomialOrder.leadingCoeff, sub_self]
    have hle : finsuppAntidiagIffDegree.toSyn (finsuppAntidiagIffDegree.degree colIdentityMemValuationSubring) ≤ finsuppAntidiagIffDegree.toSyn (finsuppAntidiagIffDegree.degree P0) := by
      rw [hP1]
      apply le_trans MonomialOrder.degree_sub_le
      simp only [sup_le_iff, le_refl, true_and]
      apply le_trans MonomialOrder.degree_mul_le
      have h1 : finsuppAntidiagIffDegree.toSyn (finsuppAntidiagIffDegree.degree (monomial d c)) ≤ finsuppAntidiagIffDegree.toSyn d := MonomialOrder.degree_monomial_le c
      calc finsuppAntidiagIffDegree.toSyn (finsuppAntidiagIffDegree.degree (monomial d c) + finsuppAntidiagIffDegree.degree (g i))
          = finsuppAntidiagIffDegree.toSyn (finsuppAntidiagIffDegree.degree (monomial d c)) + finsuppAntidiagIffDegree.toSyn (finsuppAntidiagIffDegree.degree (g i)) := map_add _ _ _
        _ ≤ finsuppAntidiagIffDegree.toSyn d + finsuppAntidiagIffDegree.toSyn (finsuppAntidiagIffDegree.degree (g i)) := add_le_add h1 le_rfl
        _ = finsuppAntidiagIffDegree.toSyn (finsuppAntidiagIffDegree.degree P0) := by rw [← map_add, hd, tsub_add_cancel_of_le hi]
    have hlt : finsuppAntidiagIffDegree.toSyn (finsuppAntidiagIffDegree.degree colIdentityMemValuationSubring) < s := by
      rw [← hs]
      refine lt_of_le_of_ne hle fun e => ?_
      have e' : finsuppAntidiagIffDegree.degree colIdentityMemValuationSubring = finsuppAntidiagIffDegree.degree P0 := finsuppAntidiagIffDegree.toSyn.injective e
      exact (finsuppAntidiagIffDegree.coeff_degree_ne_zero_iff.2 hPowEqOneLePow_13) (e' ▸ htop)
    exact ih _ hlt colIdentityMemValuationSubring rfl hSubMemIdentity_3 hByIdentity_622 hMvPolynomialIdentity_110
  · exact ⟨P0, mvPolynomialOptionEquivPolynomialAdjoinInProof_2, mvPolynomialOptionEquivPolynomialAdjoinInProof_4, mvPolynomialOptionEquivPolynomialAdjoinInProof_3, hlc⟩

theorem degreeBoundInProof_14 (finsuppAntidiagIffDegree : MonomialOrder σ) (J : Ideal (MvPolynomial σ AlgebraicClosureCarrier)) :
    ∃ (ι : Type) (_ : Finite ι) (g : ι → MvPolynomial σ AlgebraicClosureCarrier), (∀ i, g i ∈ J) ∧
      (∀ i, finsuppAntidiagIffDegree.leadingCoeff (g i) = 1) ∧ ∀ f ∈ J, f ≠ 0 → ∃ i, finsuppAntidiagIffDegree.degree (g i) ≤ finsuppAntidiagIffDegree.degree f := by
  classical
  let S : Set (σ →₀ ℕ) := {μ | ∃ f ∈ J, f ≠ 0 ∧ finsuppAntidiagIffDegree.degree f = μ}
  let M : Set (σ →₀ ℕ) := {μ | Minimal (· ∈ S) μ}
  have hM : M.Finite := WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain _)
  have hch : ∀ μ : M, ∃ f ∈ J, f ≠ 0 ∧ finsuppAntidiagIffDegree.degree f = μ.1 := fun μ => μ.2.prop
  choose f loopInProof rEqZero hfd using hch
  have hreg : ∀ μ : M, IsRegular (finsuppAntidiagIffDegree.leadingCoeff (f μ))⁻¹ := fun μ =>
    IsRegular.of_ne_zero (inv_ne_zero (finsuppAntidiagIffDegree.leadingCoeff_ne_zero_iff.2 (rEqZero μ)))
  refine ⟨M, hM.to_subtype, fun μ => (finsuppAntidiagIffDegree.leadingCoeff (f μ))⁻¹ • f μ, fun μ => ?_, fun μ => ?_, ?_⟩
  · exact Submodule.smul_of_tower_mem J _ (loopInProof μ)
  · rw [MonomialOrder.leadingCoeff, MonomialOrder.degree_smul_of_isRegular (hreg μ), coeff_smul, smul_eq_mul]
    exact inv_mul_cancel₀ (finsuppAntidiagIffDegree.leadingCoeff_ne_zero_iff.2 (rEqZero μ))
  · intro F matrixInProof_959 hF0
    have hS : finsuppAntidiagIffDegree.degree F ∈ S := ⟨F, matrixInProof_959, hF0, rfl⟩
    obtain ⟨b, hb, hSubEqMultiset⟩ := (Set.isPWO_of_wellQuasiOrderedLE S).exists_le_minimal hS
    refine ⟨⟨b, hSubEqMultiset⟩, ?_⟩
    simp only
    rw [MonomialOrder.degree_smul_of_isRegular (hreg _), hfd]
    exact hb

theorem subMembership_49 (V : ValuationSubring AlgebraicClosureCarrier) (finsuppAntidiagIffDegree : MonomialOrder σ) (J : Ideal (MvPolynomial σ AlgebraicClosureCarrier))
    (ι : Type) (g : ι → MvPolynomial σ AlgebraicClosureCarrier) (hgJ : ∀ i, g i ∈ J) (hg1 : ∀ i, finsuppAntidiagIffDegree.leadingCoeff (g i) = 1)
    (hgb : ∀ f ∈ J, f ≠ 0 → ∃ i, finsuppAntidiagIffDegree.degree (g i) ≤ finsuppAntidiagIffDegree.degree f) (hgV : ∀ i, CoeffValuationSubringCondition V (g i))
    (a : MvPolynomial σ AlgebraicClosureCarrier) (ha : a ∉ J) :
    ∃ (c : AlgebraicClosureCarrier) (P : MvPolynomial σ AlgebraicClosureCarrier), CoeffValuationSubringCondition V P ∧ c • a - P ∈ J ∧ mvPolynomialInProof_256 V P ∉ idealMvPolynomial_37 V J := by
  classical
  obtain ⟨q, r, hdivImpl, -, hr⟩ := MonomialOrder.div (m := finsuppAntidiagIffDegree) (b := g)
    (fun i => by rw [hg1 i]; exact isUnit_one) a
  have hlinImpl : Finsupp.linearCombination (MvPolynomial σ AlgebraicClosureCarrier) g q ∈ J := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact J.sum_mem fun i _ => J.smul_mem _ (hgJ i)
  have completionEqZero : a - r ∈ J := by
    have : a - r = Finsupp.linearCombination (MvPolynomial σ AlgebraicClosureCarrier) g q := by
      rw [hdivImpl]; ring
    rw [this]; exact hlinImpl
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply ha
    simpa using completionEqZero
  obtain ⟨c, μ, hcVImpl, hc1⟩ := coeffEqOne_16 V r hr0
  refine ⟨c, c • r, hcVImpl, ?_, ?_⟩
  · rw [← smul_sub]
    exact Submodule.smul_of_tower_mem J c completionEqZero
  · intro hmem
    have hNeInProof : mvPolynomialInProof_256 V (c • r) ≠ 0 := by
      intro h
      have := congrArg (fun Q : MvPolynomial σ (ratFuncAlgebraicClosure V) => Q.coeff μ) h
      rw [coeffIdentity_309, hc1, oneIdentity_266] at this
      exact one_ne_zero (this.trans (by simp))
    obtain ⟨P0, mvPolynomialOptionEquivPolynomialAdjoinInProof_2, mvPolynomialOptionEquivPolynomialAdjoinInProof_4, hMvPolynomialOptionEquivPolynomialAdjoin⟩ := iffIdealIdentityIdeal.1 hmem
    obtain ⟨P', hCardEraseLtOfMem, hMvPolynomialOptionEquivPolynomialAdjoin_4, hFoldrCoeffIdentity, hlc⟩ :=
      leadingCoeffIdentity_5 V finsuppAntidiagIffDegree J ι g hgJ hg1 hgb hgV P0 mvPolynomialOptionEquivPolynomialAdjoinInProof_2 mvPolynomialOptionEquivPolynomialAdjoinInProof_4 (by rw [hMvPolynomialOptionEquivPolynomialAdjoin]; exact hNeInProof)
    have hPolynomialDistinct : P' ≠ 0 := by
      rintro rfl
      apply hlc
      rw [MonomialOrder.leadingCoeff_zero, valueEqZero_886]
    obtain ⟨i, hi⟩ := hgb P' hCardEraseLtOfMem hPolynomialDistinct
    have h1 : (mvPolynomialInProof_256 V (c • r)).coeff (finsuppAntidiagIffDegree.degree P') ≠ 0 := by
      rw [← hMvPolynomialOptionEquivPolynomialAdjoin, ← hFoldrCoeffIdentity, coeffIdentity_309]
      exact hlc
    rw [coeffIdentity_309] at h1
    have h2 : (c • r).coeff (finsuppAntidiagIffDegree.degree P') ≠ 0 := by
      intro h
      rw [h, valueEqZero_886] at h1
      exact h1 rfl
    rw [coeff_smul, smul_eq_mul] at h2
    exact hr _ (mem_support_iff.2 (right_ne_zero_of_mul h2)) i hi

theorem mvPolynomialGt_40 (J : Ideal (MvPolynomial σ AlgebraicClosureCarrier)) : PrimeValuationSubringCondition_3 fun V => ∀ a ∉ J, ∃ (c : AlgebraicClosureCarrier) (P : MvPolynomial σ AlgebraicClosureCarrier), CoeffValuationSubringCondition V P ∧ c • a - P ∈ J ∧
    mvPolynomialInProof_256 V P ∉ idealMvPolynomial_37 V J := by
  classical
  let _ : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  obtain ⟨ι, hι, g, hgJ, hg1, hgb⟩ := degreeBoundInProof_14 (MonomialOrder.lex (σ := σ)) J
  obtain ⟨m, hm, setInProof_2⟩ := PrimeValuationSubringCondition_3.all (q := fun i V => CoeffValuationSubringCondition V (g i)) fun i => PrimeValuationSubringCondition_3.idealInProof_6 (g i)
  exact ⟨m, hm, fun p hp hpmImpl V hV a ha =>
    subMembership_49 V _ J ι g hgJ hg1 hgb (setInProof_2 p hp hpmImpl V hV) a ha⟩
theorem coeffIdentity_348 (V : ValuationSubring AlgebraicClosureCarrier) (P : MvPolynomial σ AlgebraicClosureCarrier) (m : σ →₀ ℕ) :
    (mvPolynomialInProof_256 V P).coeff m = isLocalRingResidue V (P.coeff m) := by
  classical
  unfold mvPolynomialInProof_256
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp hm]
    simp only [isLocalRingResidue, V.zero_mem, ↓reduceDIte]
    exact (map_zero (IsLocalRing.residue V)).symm
theorem valuationLtOne_169 (V : ValuationSubring AlgebraicClosureCarrier) {x y : AlgebraicClosureCarrier} (hx : x ∈ V) (hy : y ∈ V)
    (h : isLocalRingResidue V x = isLocalRingResidue V y) : V.valuation (x - y) < 1 := by
  simp only [isLocalRingResidue, hx, hy, ↓reduceDIte] at h
  have h' := sub_eq_zero.mpr h
  rw [← map_sub, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at h'
  simpa using h'
theorem mvPolynomialMemV_4 (V : ValuationSubring AlgebraicClosureCarrier) (c : MvPolynomial σ AlgebraicClosureCarrier) (hc : CoeffValuationSubringCondition V c) (z : σ → AlgebraicClosureCarrier)
    (hz : ∀ i, z i ∈ V) : MvPolynomial.eval z c ∈ V := by
  rw [MvPolynomial.eval_eq]
  exact sum_mem fun d _ => mul_mem (hc d) (prod_mem fun i _ => pow_mem (hz i) _)
theorem mvPolynomialEqZero_115 (J : Ideal (MvPolynomial σ AlgebraicClosureCarrier)) (a : MvPolynomial σ AlgebraicClosureCarrier) (ha : a ∉ J) :
    ∃ z : σ → AlgebraicClosureCarrier, ∀ u, u * a ∈ J → MvPolynomial.eval z u = 0 := by
  have hL : J.colon {a} ≠ ⊤ := by
    intro htop
    apply ha
    have h1 : (1 : MvPolynomial σ AlgebraicClosureCarrier) ∈ J.colon {a} := htop ▸ Submodule.mem_top
    simpa using Submodule.mem_colon_singleton.mp h1
  obtain ⟨M, hM, hlocMon⟩ := Ideal.exists_le_maximal _ hL
  obtain ⟨z, hz⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.mp hM
  refine ⟨z, fun u hu => ?_⟩
  have hu' : u ∈ M := hlocMon (Submodule.mem_colon_singleton.mpr (by simpa [smul_eq_mul] using hu))
  rw [hz, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hu'
  simpa [MvPolynomial.coe_aeval_eq_eval] using hu'
theorem isNoetherianNoetherianNotMem {J : Ideal (MvPolynomial σ AlgebraicClosureCarrier)} {a} (h : a ∉ J) : PrimeValuationSubringCondition_3 fun V => CoeffValuationSubringCondition V a ∧ mvPolynomialInProof_256 V a ∉ idealMvPolynomial_37 V J := by
  classical
  obtain ⟨z, hz⟩ := mvPolynomialEqZero_115 J a h
  obtain ⟨s, hs⟩ : J.FG := IsNoetherian.noetherian J
  let g : Option s → MvPolynomial σ AlgebraicClosureCarrier := fun o => Option.elim o a (fun x => x.1)
  have hMulIdentity_10 : J ≤ Ideal.span (Set.range g) := by
    rw [← hs]
    exact Ideal.span_mono fun x hx => ⟨some ⟨x, hx⟩, rfl⟩
  obtain ⟨m, hm, H⟩ := PrimeValuationSubringCondition_3.depGt (PrimeValuationSubringCondition_3.idealInProof_6 a)
    (PrimeValuationSubringCondition_3.depGt (mvPolynomialEqSum_18 g) (coeffMemV_2 fun i : σ => (MvPolynomial.C (z i) : MvPolynomial σ AlgebraicClosureCarrier)))
  refine ⟨m, hm, fun p hp hpmImpl V hV => ?_⟩
  obtain ⟨ha, hf, hzV⟩ := H p hp hpmImpl V hV
  have hMvPolynomialOptionEquivPolynomial_3 : ∀ i, z i ∈ V := fun i => by simpa using hzV i 0
  refine ⟨ha, fun hmem => ?_⟩
  obtain ⟨Q, realInProof_73, hQ, hQa⟩ := iffIdealIdentityIdeal.mp hmem
  have hValuationEqBy_40 : ∀ m', V.valuation ((a - Q).coeff m') < 1 := by
    intro m'
    have h1 := congrArg (fun R => R.coeff m') hQa
    simp only [coeffIdentity_348] at h1
    have h2 := valuationLtOne_169 V (ha m') (hQ m') h1.symm
    simpa [MvPolynomial.coeff_sub] using h2
  have hb0Impl : a - Q ≠ 0 := by
    intro h0
    apply h
    rw [sub_eq_zero.mp h0]
    exact realInProof_73
  obtain ⟨m0, hm0, hmax⟩ := (a - Q).support.exists_max_image (fun m' => V.valuation ((a - Q).coeff m'))
    (MvPolynomial.support_nonempty.mpr hb0Impl)
  have hValueNeZero : (a - Q).coeff m0 ≠ 0 := MvPolynomial.mem_support_iff.mp hm0
  have he : CoeffValuationSubringCondition V (MvPolynomial.C ((a - Q).coeff m0)⁻¹ * (a - Q)) := by
    intro m'
    rw [MvPolynomial.coeff_C_mul]
    by_cases hm' : m' ∈ (a - Q).support
    · rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀]
      have hvImpl : 0 < V.valuation ((a - Q).coeff m0) := (Valuation.pos_iff _).mpr hValueNeZero
      rw [inv_mul_le_one₀ hvImpl]
      exact hmax m' hm'
    · rw [MvPolynomial.notMem_support_iff.mp hm', mul_zero]
      exact V.zero_mem
  have hMvPolynomialIdentity_147 : MvPolynomial.C ((a - Q).coeff m0)⁻¹ * (a - Q) ∈ Ideal.span (Set.range g) :=
    Ideal.mul_mem_left _ _ (sub_mem (Ideal.subset_span ⟨none, rfl⟩) (hMulIdentity_10 realInProof_73))
  obtain ⟨c, hc, hce⟩ := hf _ hMvPolynomialIdentity_147 he
  have hu : (1 - MvPolynomial.C ((a - Q).coeff m0) * c none) * a ∈ J := by
    have hbe : a - Q = MvPolynomial.C ((a - Q).coeff m0) * (MvPolynomial.C ((a - Q).coeff m0)⁻¹ * (a - Q)) := by
      rw [← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hValueNeZero, MvPolynomial.C_1, one_mul]
    rw [hce, Fintype.sum_option] at hbe
    have hSubEqMvPolynomial : a - Q = MvPolynomial.C ((a - Q).coeff m0) * (c none * a + ∑ x : s, c (some x) * x.1) := hbe
    have hidImpl : (1 - MvPolynomial.C ((a - Q).coeff m0) * c none) * a
        = Q + MvPolynomial.C ((a - Q).coeff m0) * ∑ x : s, c (some x) * x.1 := by
      linear_combination hSubEqMvPolynomial
    rw [hidImpl]
    refine J.add_mem realInProof_73 (J.mul_mem_left _ (J.sum_mem fun x _ => J.mul_mem_left _ ?_))
    rw [← hs]
    exact Ideal.subset_span x.2
  have h0 := hz _ hu
  simp only [map_sub, map_one, map_mul, MvPolynomial.eval_C] at h0
  have hcz := mvPolynomialMemV_4 V (c none) (hc none) z hMvPolynomialOptionEquivPolynomial_3
  have hlt : V.valuation ((a - Q).coeff m0 * MvPolynomial.eval z (c none)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((ValuationSubring.valuation_le_one_iff V _).mpr hcz)) (hValuationEqBy_40 m0)
  rw [← sub_eq_zero.mp h0] at hlt
  simp at hlt
theorem subtypeEqIsLocalRing_6 (V : ValuationSubring AlgebraicClosureCarrier) (Q : MvPolynomial σ V) :
    mvPolynomialInProof_256 V (map V.subtype Q) = map (IsLocalRing.residue V) Q := by
  classical
  ext m
  rw [coeff_map]
  unfold mvPolynomialInProof_256
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rw [coeff_map]
    simp [isLocalRingResidue, (Q.coeff m).2]
  · rw [MvPolynomial.notMem_support_iff, coeff_map] at h
    have h0 : Q.coeff m = 0 := by
      apply Subtype.ext
      simpa using h
    rw [h0, map_zero]

theorem subtypeEqP_3 (V : ValuationSubring AlgebraicClosureCarrier) (P : MvPolynomial σ AlgebraicClosureCarrier) (hP : CoeffValuationSubringCondition V P) :
    ∃ Q : MvPolynomial σ V, map V.subtype Q = P := by
  refine ⟨∑ m ∈ P.support, monomial m ⟨P.coeff m, hP m⟩, ?_⟩
  rw [map_sum]
  simp only [map_monomial]
  exact (MvPolynomial.as_sum P).symm

theorem idealIdentity_64 (J : Ideal (MvPolynomial σ AlgebraicClosureCarrier)) (f) :
    PrimeValuationSubringCondition_3 fun V => idealMvPolynomial_37 V (J ⊔ Ideal.span {f}) = idealMvPolynomial_37 V J ⊔ Ideal.span {mvPolynomialInProof_256 V f} := by
  classical
  obtain ⟨s, hs⟩ : J.FG := IsNoetherian.noetherian J
  let g : Option s → MvPolynomial σ AlgebraicClosureCarrier := fun o => Option.elim o f (fun i => (i : MvPolynomial σ AlgebraicClosureCarrier))
  have hsJImpl : ∀ i : s, (i : MvPolynomial σ AlgebraicClosureCarrier) ∈ J := fun i => by
    rw [← hs]
    exact Ideal.subset_span i.2
  have hspanImpl : Ideal.span (Set.range g) = J ⊔ Ideal.span {f} := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨o, rfl⟩
      cases o with
      | none => exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self f)
      | some i => exact Ideal.mem_sup_left (hsJImpl i)
    · apply sup_le
      · rw [← hs]
        apply Ideal.span_le.mpr
        intro x hx
        exact Ideal.subset_span ⟨some ⟨x, hx⟩, rfl⟩
      · rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.subset_span ⟨none, rfl⟩
  obtain ⟨m, hm, hallImpl⟩ := (mvPolynomialEqSum_18 g).depGt (PrimeValuationSubringCondition_3.idealInProof_6 f)
  refine ⟨m, hm, fun p hp hpmImpl V hV => ?_⟩
  obtain ⟨hfl, hf⟩ := hallImpl p hp hpmImpl V hV
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨P, ⟨hPJ, hIntermediateFieldIdentity⟩, rfl⟩
    rw [← hspanImpl] at hPJ
    obtain ⟨c, hcVImpl, hPc⟩ := hfl P hPJ hIntermediateFieldIdentity
    obtain ⟨P', hP'⟩ := subtypeEqP_3 V P hIntermediateFieldIdentity
    obtain ⟨c', hc'⟩ := subtypeEqP_3 V (c none) (hcVImpl none)
    obtain ⟨f', hf'⟩ := subtypeEqP_3 V f hf
    have hA : P - c none * f ∈ J := by
      have : P - c none * f = ∑ i : s, c (some i) * (i : MvPolynomial σ AlgebraicClosureCarrier) := by
        rw [hPc, Fintype.sum_option]
        simp [g]
      rw [this]
      exact J.sum_mem fun i _ => J.mul_mem_left _ (hsJImpl i)
    have hstrictImpl : map V.subtype (P' - c' * f') = P - c none * f := by
      rw [map_sub, map_mul, hP', hc', hf']
    have ratFunc_84 : CoeffValuationSubringCondition V (P - c none * f) := fun n => by
      rw [← hstrictImpl, coeff_map]
      exact ((P' - c' * f').coeff n).2
    have hR : mvPolynomialInProof_256 V P = mvPolynomialInProof_256 V (P - c none * f) + map (IsLocalRing.residue V) c' * mvPolynomialInProof_256 V f := by
      rw [← hstrictImpl, ← hf', subtypeEqIsLocalRing_6, subtypeEqIsLocalRing_6, ← hP', subtypeEqIsLocalRing_6, map_sub, map_mul]
      ring
    rw [hR]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span ⟨_, ⟨hA, ratFunc_84⟩, rfl⟩))
      (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
  · apply sup_le
    · apply Ideal.span_mono
      rintro _ ⟨P, ⟨h1, h2⟩, rfl⟩
      exact ⟨P, ⟨Ideal.mem_sup_left h1, h2⟩, rfl⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span ⟨f, ⟨Ideal.mem_sup_right (Ideal.mem_span_singleton_self f), hf⟩, rfl⟩
theorem coeffIdentity_349 {τ : Type} (V : ValuationSubring AlgebraicClosureCarrier) (P : MvPolynomial τ AlgebraicClosureCarrier) (m : τ →₀ ℕ) :
    (mvPolynomialInProof_256 V P).coeff m = isLocalRingResidue V (P.coeff m) := by
  classical
  unfold mvPolynomialInProof_256
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [notMem_support_iff.mp hm]
    unfold isLocalRingResidue
    rw [dif_pos V.zero_mem]
    show IsLocalRing.residue V 0 = 0
    exact map_zero _

theorem mvPolynomialIdentity_650 {τ : Type} (V : ValuationSubring AlgebraicClosureCarrier) (x : MvPolynomial τ V) :
    mvPolynomialInProof_256 V (MvPolynomial.map (algebraMap V AlgebraicClosureCarrier) x) = MvPolynomial.map (IsLocalRing.residue V) x := by
  ext m
  rw [coeffIdentity_349, coeff_map, coeff_map]
  unfold isLocalRingResidue
  rw [dif_pos (show (algebraMap V AlgebraicClosureCarrier) (x.coeff m) ∈ V from (x.coeff m).2)]
  rfl

theorem mvPolynomialEqP_18 {τ : Type} (V : ValuationSubring AlgebraicClosureCarrier) (P : MvPolynomial τ AlgebraicClosureCarrier) (h : CoeffValuationSubringCondition V P) :
    ∃ x : MvPolynomial τ V, MvPolynomial.map (algebraMap V AlgebraicClosureCarrier) x = P := by
  classical
  refine ⟨∑ m ∈ P.support, monomial m ⟨P.coeff m, h m⟩, ?_⟩
  rw [map_sum]
  simp only [map_monomial]
  exact (as_sum P).symm

theorem mvPolynomialAlgebraMap_16 {τ : Type} (V : ValuationSubring AlgebraicClosureCarrier) (x : MvPolynomial τ V) :
    CoeffValuationSubringCondition V (MvPolynomial.map (algebraMap V AlgebraicClosureCarrier) x) := fun m => by
  rw [coeff_map]
  exact (x.coeff m).2

theorem mvPolynomialEqMul_31 {τ : Type} (V : ValuationSubring AlgebraicClosureCarrier) (x : MvPolynomial τ V)
    (hx : MvPolynomial.map (IsLocalRing.residue V) x = 0) :
    ∃ w ∈ IsLocalRing.maximalIdeal V, ∃ b : MvPolynomial τ V, x = C w * b := by
  have hc : ∀ m, x.coeff m ∈ IsLocalRing.maximalIdeal V := fun m => by
    have := congrArg (fun y : MvPolynomial τ (ratFuncAlgebraicClosure V) => y.coeff m) hx
    have h1 : IsLocalRing.residue V (x.coeff m) = 0 := by
      rw [coeff_map] at this
      exact this
    exact (IsLocalRing.residue_eq_zero_iff _).mp h1
  let I : Ideal V := Ideal.span ((fun m => x.coeff m) '' (x.support : Set (τ →₀ ℕ)))
  have hI : I.IsPrincipal := IsBezout.isPrincipal_of_FG I (Submodule.fg_span (Set.Finite.image _ x.support.finite_toSet))
  let w := Submodule.IsPrincipal.generator I
  have hIEqIdeal : I = Ideal.span {w} := (Ideal.span_singleton_generator I).symm
  have hle : I ≤ IsLocalRing.maximalIdeal V := by
    refine Ideal.span_le.mpr ?_
    intro y hy
    obtain ⟨m, -, rfl⟩ := hy
    exact hc m
  refine ⟨w, hle (Submodule.IsPrincipal.generator_mem I), ?_⟩
  have hdvd : C w ∣ x := by
    rw [C_dvd_iff_dvd_coeff]
    intro m
    by_cases hm : x.coeff m = 0
    · rw [hm]; exact dvd_zero w
    · have hmem : x.coeff m ∈ I := Ideal.subset_span (Set.mem_image_of_mem _ (mem_support_iff.mpr hm))
      rw [hIEqIdeal] at hmem
      exact Ideal.mem_span_singleton.mp hmem
  obtain ⟨b, hb⟩ := hdvd
  exact ⟨b, hb⟩

theorem aMembership_58 {J : Ideal (MvPolynomial σ AlgebraicClosureCarrier)} {g} (h : ∀ a, g * a ∈ J → a ∈ J) :
    PrimeValuationSubringCondition_3 fun V => ∀ a, mvPolynomialInProof_256 V g * a ∈ idealMvPolynomial_37 V J → a ∈ idealMvPolynomial_37 V J := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian J : J.FG)
  have hsJImpl : ∀ x ∈ s, x ∈ J := fun x hx => hs ▸ Submodule.subset_span hx
  let G : Option s → MvPolynomial σ AlgebraicClosureCarrier := fun o => Option.elim o g Subtype.val
  have hIdealEqBy_2 : J ≤ Ideal.span (Set.range G) := by
    rw [← hs]
    refine Submodule.span_le.mpr ?_
    intro x hx
    exact Ideal.subset_span ⟨some ⟨x, hx⟩, rfl⟩
  have hgleImpl : Ideal.span {g} ≤ Ideal.span (Set.range G) :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span ⟨none, rfl⟩))
  obtain ⟨m, hm, hP⟩ := PrimeValuationSubringCondition_3.depGt (mvPolynomialEqSum_18 G) (PrimeValuationSubringCondition_3.idealInProof_6 g)
  refine ⟨m, hm, fun p hp hpmImpl V hV => ?_⟩
  obtain ⟨hflatImpl, hg⟩ := hP p hp hpmImpl V hV
  intro Q hQ
  obtain ⟨g', hg'⟩ := mvPolynomialEqP_18 V g hg
  obtain ⟨q', rfl⟩ := MvPolynomial.map_surjective _ (IsLocalRing.residue_surjective (R := V)) Q
  have hprodImpl : mvPolynomialInProof_256 V g * MvPolynomial.map (IsLocalRing.residue V) q' =
      mvPolynomialInProof_256 V (g * MvPolynomial.map (algebraMap V AlgebraicClosureCarrier) q') := by
    rw [← hg', ← map_mul, mvPolynomialIdentity_650, mvPolynomialIdentity_650, map_mul]
  rw [hprodImpl, iffIdealIdentityIdeal] at hQ
  obtain ⟨P, hPJ, hIntermediateFieldIdentity, hPeq⟩ := hQ
  obtain ⟨p', hp'⟩ := mvPolynomialEqP_18 V P hIntermediateFieldIdentity
  have hd : MvPolynomial.map (IsLocalRing.residue V) (g' * q' - p') = 0 := by
    rw [← hg', ← hp', ← map_mul, mvPolynomialIdentity_650, mvPolynomialIdentity_650] at hPeq
    rw [map_sub, hPeq, sub_self]
  obtain ⟨w, hw, b', hb'⟩ := mvPolynomialEqMul_31 V _ hd
  have key : g * MvPolynomial.map (algebraMap V AlgebraicClosureCarrier) q' - P =
      C (algebraMap V AlgebraicClosureCarrier w) * MvPolynomial.map (algebraMap V AlgebraicClosureCarrier) b' := by
    rw [← hg', ← hp', ← map_mul, ← map_sub, hb', map_mul, map_C]
  have hres : IsLocalRing.residue V w = 0 := (IsLocalRing.residue_eq_zero_iff w).mpr hw
  by_cases h0 : algebraMap V AlgebraicClosureCarrier w = 0
  · rw [h0, C_0, zero_mul, sub_eq_zero] at key
    have ha : MvPolynomial.map (algebraMap V AlgebraicClosureCarrier) q' ∈ J := h _ (by rw [key]; exact hPJ)
    exact iffIdealIdentityIdeal.mpr ⟨_, ha, mvPolynomialAlgebraMap_16 V q', mvPolynomialIdentity_650 V q'⟩
  · have hu : IsUnit (C (algebraMap V AlgebraicClosureCarrier w) : MvPolynomial σ AlgebraicClosureCarrier) := (Ne.isUnit h0).map C
    have hb1 : C (algebraMap V AlgebraicClosureCarrier w) * MvPolynomial.map (algebraMap V AlgebraicClosureCarrier) b' ∈ J ⊔ Ideal.span {g} := by
      rw [← key]
      exact sub_mem (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self g)))
        (Ideal.mem_sup_left hPJ)
    have hb2 : MvPolynomial.map (algebraMap V AlgebraicClosureCarrier) b' ∈ Ideal.span (Set.range G) :=
      sup_le hIdealEqBy_2 hgleImpl ((Ideal.unit_mul_mem_iff_mem _ hu).mp hb1)
    obtain ⟨c, hcVImpl, hc⟩ := hflatImpl _ hb2 (mvPolynomialAlgebraMap_16 V b')
    rw [Fintype.sum_option] at hc
    obtain ⟨c0, hc0⟩ := mvPolynomialEqP_18 V (c none) (hcVImpl none)
    have hrestImpl : ∑ i : s, c (some i) * G (some i) ∈ J :=
      Ideal.sum_mem _ (fun i _ => J.mul_mem_left _ (hsJImpl i.1 i.2))
    have hG0Impl : G none = g := rfl
    rw [hG0Impl] at hc
    have hmem : MvPolynomial.map (algebraMap V AlgebraicClosureCarrier) q' - C (algebraMap V AlgebraicClosureCarrier w) * c none ∈ J := by
      refine h _ ?_
      have e : g * (MvPolynomial.map (algebraMap V AlgebraicClosureCarrier) q' - C (algebraMap V AlgebraicClosureCarrier w) * c none) =
          P + C (algebraMap V AlgebraicClosureCarrier w) * ∑ i : s, c (some i) * G (some i) := by
        linear_combination key + C (algebraMap V AlgebraicClosureCarrier w) * hc
      rw [e]
      exact add_mem hPJ (J.mul_mem_left _ hrestImpl)
    have e2 : MvPolynomial.map (algebraMap V AlgebraicClosureCarrier) q' - C (algebraMap V AlgebraicClosureCarrier w) * c none =
        MvPolynomial.map (algebraMap V AlgebraicClosureCarrier) (q' - C w * c0) := by
      rw [map_sub, map_mul, map_C, hc0]
    refine iffIdealIdentityIdeal.mpr ⟨_, hmem, ?_, ?_⟩
    · rw [e2]; exact mvPolynomialAlgebraMap_16 V _
    · rw [e2, mvPolynomialIdentity_650, map_sub, map_mul, map_C, hres, C_0, zero_mul, sub_zero]
theorem isLocalRingIdentity_6 (V : ValuationSubring AlgebraicClosureCarrier) (a : V) : isLocalRingResidue V (a : AlgebraicClosureCarrier) = IsLocalRing.residue V a := by
  simp [isLocalRingResidue, a.2]

theorem subtypeEqIsLocalRing {ι : Type} (V : ValuationSubring AlgebraicClosureCarrier) (P : MvPolynomial ι AlgebraicClosureCarrier)
    (hP : ∀ m, P.coeff m ∈ V) :
    ∃ Q : MvPolynomial ι V, map V.subtype Q = P ∧ map (IsLocalRing.residue V) Q = mvPolynomialInProof_256 V P := by
  refine ⟨∑ m ∈ P.support, monomial m ⟨P.coeff m, hP m⟩, ?_, ?_⟩
  · rw [map_sum]
    simp only [map_monomial]
    exact (MvPolynomial.as_sum P).symm
  · rw [map_sum]
    simp only [map_monomial]
    unfold mvPolynomialInProof_256
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← isLocalRingIdentity_6 V ⟨P.coeff m, hP m⟩]

theorem monomialIdentity_54 {τ R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (S T : Finset (τ →₀ ℕ))
    (f : MvPolynomial τ R) :
    map (map φ) ((∑ m : S, monomial (m : τ →₀ ℕ) (X (Sum.inl m) : MvPolynomial (S ⊕ T) R)) *
      (∑ m : T, monomial (m : τ →₀ ℕ) (X (Sum.inr m) : MvPolynomial (S ⊕ T) R)) - map C f) =
    (∑ m : S, monomial (m : τ →₀ ℕ) (X (Sum.inl m) : MvPolynomial (S ⊕ T) R')) *
      (∑ m : T, monomial (m : τ →₀ ℕ) (X (Sum.inr m) : MvPolynomial (S ⊕ T) R')) - map C (map φ f) := by
  simp only [map_sub, map_mul, map_sum, map_monomial, map_X, MvPolynomial.map_map, map_comp_C]

theorem evalEqMonomial_2 {τ R : Type} [CommRing R] (S T : Finset (τ →₀ ℕ)) (f : MvPolynomial τ R)
    (z : S ⊕ T → R) :
    map (eval z) ((∑ m : S, monomial (m : τ →₀ ℕ) (X (Sum.inl m) : MvPolynomial (S ⊕ T) R)) *
      (∑ m : T, monomial (m : τ →₀ ℕ) (X (Sum.inr m) : MvPolynomial (S ⊕ T) R)) - map C f) =
    (∑ m : S, monomial (m : τ →₀ ℕ) (z (Sum.inl m))) * (∑ m : T, monomial (m : τ →₀ ℕ) (z (Sum.inr m))) - f := by
  have h : (eval z).comp C = RingHom.id R := RingHom.ext fun r => eval_C r
  simp only [map_sub, map_mul, map_sum, map_monomial, eval_X, MvPolynomial.map_map, h, MvPolynomial.map_id]

theorem notIsUnit_5 {τ K : Type} [Field K] {g h f : MvPolynomial τ K} (hgh : g * h = f) (hf : f ≠ 0)
    {a d : ℕ} (hd : f.totalDegree = d) (ha : 1 ≤ a) (sumBound : a < d) (hg : g.totalDegree ≤ a)
    (hh : h.totalDegree ≤ d - a) : ¬ IsUnit g ∧ ¬ IsUnit h := by
  have hg0 : g ≠ 0 := by rintro rfl; exact hf (by rw [← hgh, zero_mul])
  have listHeightLog : h ≠ 0 := by rintro rfl; exact hf (by rw [← hgh, mul_zero])
  have hs := totalDegree_mul_of_isDomain hg0 listHeightLog
  rw [hgh, hd] at hs
  refine ⟨fun hu => ?_, fun hu => ?_⟩
  · have := (isUnit_iff_totalDegree_of_isReduced.1 hu).2
    omega
  · have := (isUnit_iff_totalDegree_of_isReduced.1 hu).2
    omega

theorem oneLeTotalDegree_4 {τ K : Type} [Field K] {g : MvPolynomial τ K} (h0 : g ≠ 0) (hu : ¬ IsUnit g) :
    1 ≤ g.totalDegree := by
  by_contra hlt
  have hz : g.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at hz
  apply hu
  rw [hz]
  exact (isUnit_iff_ne_zero.2 fun hc => h0 (by rw [hz, hc, C_0])).map C

theorem monomialEqG {τ R : Type} [CommSemiring R] (S : Finset (τ →₀ ℕ)) (g : MvPolynomial τ R)
    (hS : g.support ⊆ S) : ∑ m : S, monomial (m : τ →₀ ℕ) (g.coeff m) = g := by
  rw [Finset.sum_coe_sort S (fun m => monomial m (g.coeff m))]
  conv_rhs => rw [g.as_sum]
  symm
  refine Finset.sum_subset hS fun m _ hm => ?_
  rw [notMem_support_iff.1 hm, monomial_zero]

theorem monomialLeA {τ R : Type} [CommSemiring R] (a : ℕ) (S : Finset (τ →₀ ℕ))
    (hS : ∀ m ∈ S, m.degree ≤ a) (c : S → R) :
    (∑ m : S, monomial (m : τ →₀ ℕ) (c m)).totalDegree ≤ a := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => (totalDegree_monomial_le _ _).trans ?_)
  exact hS m.1 m.2

theorem degreeLeTotalDegree_4 {τ R : Type} [CommSemiring R] (g : MvPolynomial τ R) (m : τ →₀ ℕ)
    (hm : m ∈ g.support) : m.degree ≤ g.totalDegree :=
  le_totalDegree hm

theorem mvPolynomialMemJ {τ : Type} [Finite τ] (J : Ideal (MvPolynomial τ AlgebraicClosureCarrier))
    (h : ∀ x : τ → AlgebraicClosureCarrier, ∃ p ∈ J, eval x p ≠ 0) : (1 : MvPolynomial τ AlgebraicClosureCarrier) ∈ J := by
  have h1 : (1 : MvPolynomial τ AlgebraicClosureCarrier) ∈ vanishingIdeal AlgebraicClosureCarrier (zeroLocus AlgebraicClosureCarrier J) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    obtain ⟨p, hp, hNeInProof⟩ := h x
    exact absurd (by simpa using hx p hp) hNeInProof
  rw [vanishingIdeal_zeroLocus_eq_radical] at h1
  obtain ⟨n, hn⟩ := h1
  simpa using hn

theorem mulDistinct_17 (χ : MvPolynomial σ AlgebraicClosureCarrier) (hχ : Irreducible χ) (a : ℕ) :
    PrimeValuationSubringCondition_3 fun V => 1 ≤ a → a < χ.totalDegree → ∀ g h : MvPolynomial σ (ratFuncAlgebraicClosure V), g.totalDegree ≤ a →
      h.totalDegree ≤ χ.totalDegree - a → g * h ≠ mvPolynomialInProof_256 V χ := by
  by_cases hA : 1 ≤ a ∧ a < χ.totalDegree
  swap
  · exact ⟨1, one_pos, fun _ _ _ _ _ h1 h2 => absurd ⟨h1, h2⟩ hA⟩
  obtain ⟨ha1Impl, ha2Impl⟩ := hA
  set S : Finset (σ →₀ ℕ) := (Finsupp.finite_of_degree_le (σ := σ) a).toFinset with hS
  set T : Finset (σ →₀ ℕ) := (Finsupp.finite_of_degree_le (σ := σ) (χ.totalDegree - a)).toFinset with hT
  have hSd : ∀ m ∈ S, m.degree ≤ a := fun m hm => by simpa [hS] using hm
  have argumentInProof : ∀ m ∈ T, m.degree ≤ χ.totalDegree - a := fun m hm => by simpa [hT] using hm
  set E : MvPolynomial σ (MvPolynomial (S ⊕ T) AlgebraicClosureCarrier) :=
    (∑ m : S, monomial (m : σ →₀ ℕ) (X (Sum.inl m) : MvPolynomial (S ⊕ T) AlgebraicClosureCarrier)) *
      (∑ m : T, monomial (m : σ →₀ ℕ) (X (Sum.inr m) : MvPolynomial (S ⊕ T) AlgebraicClosureCarrier)) - map C χ with hE
  have h1 : (1 : MvPolynomial (S ⊕ T) AlgebraicClosureCarrier) ∈ Ideal.span (Set.range fun m : E.support => E.coeff m) := by
    apply mvPolynomialMemJ
    intro x
    by_contra hNeInProof
    simp only [not_exists, not_and, not_not] at hNeInProof
    have h0 : map (eval x) E = 0 := by
      ext m
      rw [coeff_map, show (0 : MvPolynomial σ AlgebraicClosureCarrier).coeff m = 0 by simp]
      by_cases hm : m ∈ E.support
      · exact hNeInProof (E.coeff m) (Ideal.subset_span ⟨⟨m, hm⟩, rfl⟩)
      · rw [notMem_support_iff.1 hm, map_zero]
    rw [hE, evalEqMonomial_2] at h0
    have hgh := sub_eq_zero.1 h0
    have hnuImpl := notIsUnit_5 hgh hχ.ne_zero rfl ha1Impl ha2Impl (monomialLeA a S hSd _)
      (monomialLeA _ T argumentInProof _)
    rcases hχ.isUnit_or_isUnit hgh.symm with hu | hu
    · exact hnuImpl.1 hu
    · exact hnuImpl.2 hu
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 h1
  obtain ⟨M, hM, hMp⟩ := PrimeValuationSubringCondition_3.depGt (PrimeValuationSubringCondition_3.idealInProof_6 χ) (PrimeValuationSubringCondition_3.all (fun i : E.support => PrimeValuationSubringCondition_3.idealInProof_6 (c i)))
  refine ⟨M, hM, fun p hp hPDvdM V hV _ _ g h hg hh hgh => ?_⟩
  obtain ⟨hSubmoduleIdentity_66, hcVImpl⟩ := hMp p hp hPDvdM V hV
  obtain ⟨hMvPolynomialOptionEquivPolynomialAdjoin_3, hOneIdentity_22, hContDiffAtIdentity_7⟩ := subtypeEqIsLocalRing V χ hSubmoduleIdentity_66
  choose cVImpl hc1 hc2Impl using fun i => subtypeEqIsLocalRing V (c i) (hcVImpl i)
  set MvPolynomialCardCondition_5 : MvPolynomial σ (MvPolynomial (S ⊕ T) V) :=
    (∑ m : S, monomial (m : σ →₀ ℕ) (X (Sum.inl m) : MvPolynomial (S ⊕ T) V)) *
      (∑ m : T, monomial (m : σ →₀ ℕ) (X (Sum.inr m) : MvPolynomial (S ⊕ T) V)) - map C hMvPolynomialOptionEquivPolynomialAdjoin_3 with hEV
  have hEE : map (map V.subtype) MvPolynomialCardCondition_5 = E := by
    rw [hEV, monomialIdentity_54, hOneIdentity_22]
  have hidImpl : ∑ i, cVImpl i * MvPolynomialCardCondition_5.coeff i = 1 := by
    apply MvPolynomial.map_injective (f := V.subtype) Subtype.val_injective
    rw [map_sum, map_one, ← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hc1, ← coeff_map, hEE]
  set z : S ⊕ T → ratFuncAlgebraicClosure V := Sum.elim (fun m => g.coeff m) (fun m => h.coeff m) with hz
  have hzeroImpl : ∀ i, eval z (map (IsLocalRing.residue V) (MvPolynomialCardCondition_5.coeff i)) = 0 := by
    intro i
    rw [← coeff_map, ← coeff_map, hEV, monomialIdentity_54, hContDiffAtIdentity_7, evalEqMonomial_2]
    have hg' : ∑ m : S, monomial (m : σ →₀ ℕ) (z (Sum.inl m)) = g :=
      monomialEqG S g fun m hm => by
        simpa [hS] using (degreeLeTotalDegree_4 g m hm).trans hg
    have hh' : ∑ m : T, monomial (m : σ →₀ ℕ) (z (Sum.inr m)) = h :=
      monomialEqG T h fun m hm => by
        simpa [hT] using (degreeLeTotalDegree_4 h m hm).trans hh
    rw [hg', hh', hgh, sub_self]
    simp
  have hfin := congrArg (fun P => eval z (map (IsLocalRing.residue V) P)) hidImpl
  simp only [map_sum, map_mul, map_one, hzeroImpl, mul_zero, Finset.sum_const_zero] at hfin
  exact zero_ne_one hfin

theorem irreducibleGt {χ : MvPolynomial σ AlgebraicClosureCarrier} (h : Irreducible χ) : PrimeValuationSubringCondition_3 fun V => Irreducible (mvPolynomialInProof_256 V χ) := by
  have hValueEqZero_20 : χ ≠ 0 := h.ne_zero
  have hd1Impl : 1 ≤ χ.totalDegree := oneLeTotalDegree_4 hValueEqZero_20 h.not_isUnit
  obtain ⟨m0, hm0, hSupportDegree⟩ : ∃ m0 ∈ χ.support, m0.degree = χ.totalDegree := by
    by_contra hno
    simp only [not_exists, not_and] at hno
    have hlt : ∀ m ∈ χ.support, m.degree ≤ χ.totalDegree - 1 := fun m hm => by
      have h1 := degreeLeTotalDegree_4 χ m hm
      have h2 := hno m hm
      omega
    have h3 : χ.totalDegree ≤ χ.totalDegree - 1 := by
      unfold totalDegree
      exact Finset.sup_le fun m hm => hlt m hm
    omega
  obtain ⟨M, hM, hMp⟩ := PrimeValuationSubringCondition_3.depGt (PrimeValuationSubringCondition_3.depGt (PrimeValuationSubringCondition_3.idealInProof_6 χ) (PrimeValuationSubringCondition_3.idealInProof_6 (C (χ.coeff m0)⁻¹ : MvPolynomial σ AlgebraicClosureCarrier)))
    (PrimeValuationSubringCondition_3.all (fun a : Fin χ.totalDegree => mulDistinct_17 χ h a))
  refine ⟨M, hM, fun p hp hPDvdM V hV => ?_⟩
  obtain ⟨⟨hSubmoduleIdentity_66, hinv⟩, hstepImpl⟩ := hMp p hp hPDvdM V hV
  obtain ⟨hMvPolynomialOptionEquivPolynomialAdjoin_3, hOneIdentity_22, hContDiffAtIdentity_7⟩ := subtypeEqIsLocalRing V χ hSubmoduleIdentity_66
  have hvalImpl : ((hMvPolynomialOptionEquivPolynomialAdjoin_3.coeff m0 : V) : AlgebraicClosureCarrier) = χ.coeff m0 := by rw [← hOneIdentity_22, coeff_map]; rfl
  have hnz : χ.coeff m0 ≠ 0 := mem_support_iff.1 hm0
  have hi : (χ.coeff m0)⁻¹ ∈ V := by simpa using hinv 0
  have hu : IsUnit (hMvPolynomialOptionEquivPolynomialAdjoin_3.coeff m0) :=
    IsUnit.of_mul_eq_one (⟨(χ.coeff m0)⁻¹, hi⟩ : V) (Subtype.ext (by simp [hvalImpl, hnz]))
  have hc0 : (mvPolynomialInProof_256 V χ).coeff m0 ≠ 0 := by
    rw [← hContDiffAtIdentity_7, coeff_map]
    exact (hu.map (IsLocalRing.residue V)).ne_zero
  have hNeInProof : mvPolynomialInProof_256 V χ ≠ 0 := fun h0 => hc0 (by rw [h0]; simp)
  have hgeImpl : χ.totalDegree ≤ (mvPolynomialInProof_256 V χ).totalDegree := hSupportDegree ▸ le_totalDegree (mem_support_iff.2 hc0)
  have hle : (mvPolynomialInProof_256 V χ).totalDegree ≤ χ.totalDegree := by
    unfold mvPolynomialInProof_256
    exact (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun m hm => (totalDegree_monomial_le _ _).trans (le_totalDegree hm))
  refine ⟨fun hu' => ?_, fun g k hgk => ?_⟩
  · have := (isUnit_iff_totalDegree_of_isReduced.1 hu').2
    omega
  · by_contra hcon
    rw [not_or] at hcon
    have hg0 : g ≠ 0 := by rintro rfl; exact hNeInProof (by rw [hgk, zero_mul])
    have hk0Impl : k ≠ 0 := by rintro rfl; exact hNeInProof (by rw [hgk, mul_zero])
    have hg1 := oneLeTotalDegree_4 hg0 hcon.1
    have hk1Impl := oneLeTotalDegree_4 hk0Impl hcon.2
    have hs := totalDegree_mul_of_isDomain hg0 hk0Impl
    rw [← hgk] at hs
    exact hstepImpl ⟨g.totalDegree, by omega⟩ hg1 (show g.totalDegree < χ.totalDegree by omega) g k le_rfl
      (show k.totalDegree ≤ χ.totalDegree - g.totalDegree by omega) hgk.symm

variable {k : Type} [Field k] {n : ℕ}
structure EtaleCoordinates (I : Ideal (MvPolynomial σ k)) (u : Fin n → MvPolynomial σ k) (θ Δ : MvPolynomial σ k) (N : ℕ) : Prop where
  out : ∃ χ : MvPolynomial (Option (Fin n)) k, Irreducible χ ∧ (optionEquivLeft k _ χ).Monic ∧ χ.degreeOf none = N ∧
    (∀ P, aeval (fun o => Option.elim o θ u) P ∈ I ↔ χ ∣ P) ∧ Δ - aeval (fun o => Option.elim o θ u) (pderiv none χ) ∈ I
  ne : Δ ∉ I
  int : ∀ i, ∃ ψ : MvPolynomial (Option (Fin n)) k, (optionEquivLeft k _ ψ).Monic ∧ aeval (fun o => Option.elim o (X i) u) ψ ∈ I
  mvPolynomialEqEval : ∀ i, ∃ Q : MvPolynomial (Option (Fin n)) k, Δ * X i - aeval (fun o => Option.elim o θ u) Q ∈ I
variable {I : Ideal (MvPolynomial σ k)} {u : Fin n → MvPolynomial σ k} {θ Δ : MvPolynomial σ k} {N : ℕ}
theorem aMemI (hr : ∀ a, Δ * a ∈ I → a ∈ I) (d : ℕ) (a : MvPolynomial σ k)
    (ha : Δ ^ d * a ∈ I) : a ∈ I := by
  induction d generalizing a with
  | zero => simpa using ha
  | succ d ih => exact hr a (ih (Δ * a) (by rwa [pow_succ, mul_assoc] at ha))
theorem mvPolynomialEqIdeal_5 (h : EtaleCoordinates I u θ Δ N) (f : MvPolynomial σ k) :
    ∃ d : ℕ, ∃ Q : MvPolynomial (Option (Fin n)) k,
      Ideal.Quotient.mk I (Δ ^ d * f) = Ideal.Quotient.mk I (aeval (fun o => Option.elim o θ u) Q) := by
  obtain ⟨χ, -, -, -, -, hD⟩ := h.out
  have hD' : Ideal.Quotient.mk I Δ =
      Ideal.Quotient.mk I (aeval (fun o => Option.elim o θ u) (pderiv none χ)) :=
    Ideal.Quotient.eq.mpr hD
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0, C c, by simp⟩
  | add p q hp hq =>
    obtain ⟨dp, P, hP⟩ := hp
    obtain ⟨dq, Q, hQ⟩ := hq
    refine ⟨dp + dq, pderiv none χ ^ dq * P + pderiv none χ ^ dp * Q, ?_⟩
    simp only [map_mul, map_pow, map_add] at hP hQ ⊢
    rw [← hD', ← hP, ← hQ]
    ring
  | mul_X p i hp =>
    obtain ⟨d, P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := h.mvPolynomialEqEval i
    have hQ' := Ideal.Quotient.eq.mpr hQ
    refine ⟨d + 1, P * Q, ?_⟩
    simp only [map_mul, map_pow] at hP hQ' ⊢
    rw [← hP, ← hQ']
    ring
theorem EtaleCoordinates.isPrimeIffEval (h : EtaleCoordinates I u θ Δ N) (hr : ∀ a, Δ * a ∈ I → a ∈ I) : I.IsPrime := by
  obtain ⟨χ, hirr, -, -, hdivImpl, -⟩ := h.out
  have hp : Prime χ := irreducible_iff_prime.mp hirr
  refine Ideal.isPrime_iff.mpr ⟨fun htop => h.ne (by rw [htop]; exact Submodule.mem_top), ?_⟩
  intro x y hxy
  obtain ⟨d, P, hP⟩ := mvPolynomialEqIdeal_5 h x
  obtain ⟨e, Q, hQ⟩ := mvPolynomialEqIdeal_5 h y
  have hPQ : aeval (fun o => Option.elim o θ u) (P * Q) ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_mul, ← hP, ← hQ,
      ← map_mul (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
    have hxy' : Δ ^ d * x * (Δ ^ e * y) = Δ ^ d * Δ ^ e * (x * y) := by ring
    rw [hxy']
    exact I.mul_mem_left _ hxy
  rcases hp.dvd_or_dvd ((hdivImpl _).mp hPQ) with h1 | h1
  · left
    refine aMemI hr d x ?_
    rw [← Ideal.Quotient.eq_zero_iff_mem, hP, Ideal.Quotient.eq_zero_iff_mem]
    exact (hdivImpl _).mpr h1
  · right
    refine aMemI hr e y ?_
    rw [← Ideal.Quotient.eq_zero_iff_mem, hQ, Ideal.Quotient.eq_zero_iff_mem]
    exact (hdivImpl _).mpr h1
theorem polynomialMemAdjoin_4 {A K L : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] [FiniteDimensional K L] (t : L) (ht : Algebra.adjoin K {t} = ⊤)
    (isIntegralInProof_181 : IsIntegral A t) (hsep : Polynomial.aeval t (Polynomial.derivative (minpoly A t)) ≠ 0) (c : L)
    (hc : IsIntegral A c) : Polynomial.aeval t (Polynomial.derivative (minpoly A t)) * c ∈ Algebra.adjoin A {t} := by
  have hK : minpoly K t = (minpoly A t).map (algebraMap A K) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' K isIntegralInProof_181
  have hd : Polynomial.aeval t (Polynomial.derivative (minpoly K t)) = Polynomial.aeval t (Polynomial.derivative (minpoly A t)) := by
    rw [hK, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap]
  have hAevalGt_2 : IsIntegral K t := isIntegralInProof_181.tower_top
  have hsepK : IsSeparable K t := by
    rw [IsSeparable, Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hAevalGt_2)]
    intro h0
    apply hsep
    rw [← hd, h0, map_zero]
  have htop : IntermediateField.adjoin K {t} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Algebra.adjoin K {t} := by rw [ht]; exact Algebra.mem_top
    exact IntermediateField.algebra_adjoin_le_adjoin K {t} hx
  have h1 : Algebra.IsSeparable K (IntermediateField.adjoin K {t}) :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K L).2 hsepK
  have : Algebra.IsSeparable K L :=
    Algebra.IsSeparable.of_algHom K (IntermediateField.adjoin K {t})
      (((IntermediateField.equivOfEq htop).symm.toAlgHom).comp
        (IntermediateField.topEquiv (F := K) (E := L)).symm.toAlgHom)
  have hmem : c ∈ (Algebra.traceForm K L).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin A {t})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro a ha
    have hai : IsIntegral A a := adjoin_le_integralClosure isIntegralInProof_181 ha
    rw [Algebra.traceForm_apply]
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1
      (Algebra.isIntegral_trace (L := K) (hc.mul hai))
    exact Submodule.mem_one.2 ⟨r, hr⟩
  rw [traceForm_dualSubmodule_adjoin A K ht isIntegralInProof_181, Submodule.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨b, hb, hbc⟩ := hmem
  have hNeInProof : Polynomial.aeval t (Polynomial.derivative (minpoly K t)) ≠ 0 := hd ▸ hsep
  rw [← hd, ← hbc, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hNeInProof, one_mul]
  exact hb

theorem mvPolynomialEqPolynomial_17 {ι R : Type} [CommRing R] (P : MvPolynomial (Option ι) R) :
    MvPolynomial.optionEquivLeft R ι (MvPolynomial.pderiv none P) =
      Polynomial.derivative (MvPolynomial.optionEquivLeft R ι P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.optionEquivLeft_C]
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.derivative_add]
  | mul_X p i hp =>
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, map_mul,
      Polynomial.derivative_mul, hp]
    cases i with
    | none =>
      simp [MvPolynomial.optionEquivLeft_X_none, MvPolynomial.pderiv_X_self]
      ring
    | some j =>
      simp [MvPolynomial.optionEquivLeft_X_some, MvPolynomial.pderiv_X_of_ne]
      ring

theorem polynomialEqMvPolynomial_11 {ι k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (x : ι → Ω)
    (hx : AlgebraicIndependent k x) (s : Ω) (P : MvPolynomial (Option ι) k) :
    Polynomial.aeval s (hx.mvPolynomialOptionEquivPolynomialAdjoin P) =
      MvPolynomial.aeval (fun o => Option.elim o s x) P := by
  have : ((Polynomial.aeval s : Polynomial (Algebra.adjoin k (Set.range x)) →ₐ[_] Ω).restrictScalars k).comp
      hx.mvPolynomialOptionEquivPolynomialAdjoin.toAlgHom =
      MvPolynomial.aeval (fun o => Option.elim o s x) := by
    apply MvPolynomial.algHom_ext
    intro o
    cases o with
    | none => simp [AlgebraicIndependent.mvPolynomialOptionEquivPolynomialAdjoin_X_none]
    | some i =>
      simp [AlgebraicIndependent.mvPolynomialOptionEquivPolynomialAdjoin_X_some,
        hx.algebraMap_aevalEquiv]
  exact DFunLike.congr_fun this P

theorem polynomialMemAdjoin_5 {A K Ω : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field K] [Field Ω] [Algebra A K] [IsFractionRing A K] [Algebra K Ω] [Algebra A Ω]
    [IsScalarTower A K Ω] (t : Ω) (isIntegralInProof_181 : IsIntegral A t)
    (hsep : Polynomial.aeval t (Polynomial.derivative (minpoly A t)) ≠ 0) (c : Ω)
    (hcKImpl : c ∈ IntermediateField.adjoin K {t}) (hc : IsIntegral A c) :
    Polynomial.aeval t (Polynomial.derivative (minpoly A t)) * c ∈ Algebra.adjoin A {t} := by
  have hAevalGt_2 : IsIntegral K t := isIntegralInProof_181.tower_top
  have : FiniteDimensional K (IntermediateField.adjoin K {t}) :=
    IntermediateField.adjoin.finiteDimensional hAevalGt_2
  have : IsScalarTower A (IntermediateField.adjoin K {t}) Ω :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let f : IntermediateField.adjoin K {t} →ₐ[A] Ω :=
    IsScalarTower.toAlgHom A (IntermediateField.adjoin K {t}) Ω
  have hf : Function.Injective f := fun a b h => (algebraMap (IntermediateField.adjoin K {t}) Ω).injective h
  let tg : IntermediateField.adjoin K {t} := IntermediateField.AdjoinSimple.gen K t
  have hftg : f tg = t := rfl
  have hminImpl : minpoly A tg = minpoly A t :=
    (minpoly.algebraMap_eq (algebraMap (IntermediateField.adjoin K {t}) Ω).injective tg).symm
  have hIsIntegralEqIsIntegralAlgHomIff_3 : IsIntegral A tg := (isIntegral_algHom_iff f hf).1 isIntegralInProof_181
  have htop : Algebra.adjoin K {tg} = ⊤ := by
    have := (IntermediateField.adjoin.powerBasis hAevalGt_2).adjoin_gen_eq_top
    rwa [IntermediateField.adjoin.powerBasis_gen] at this
  have hc' : IsIntegral A (⟨c, hcKImpl⟩ : IntermediateField.adjoin K {t}) :=
    (isIntegral_algHom_iff f hf).1 hc
  have hsepImpl : Polynomial.aeval tg (Polynomial.derivative (minpoly A tg)) ≠ 0 := by
    rw [hminImpl]
    intro h0
    apply hsep
    have h1 := congrArg f h0
    rw [← Polynomial.aeval_algHom_apply, hftg, map_zero] at h1
    exact h1
  have key := polynomialMemAdjoin_4 tg htop hIsIntegralEqIsIntegralAlgHomIff_3 hsepImpl ⟨c, hcKImpl⟩ hc'
  have key2Impl : f (Polynomial.aeval tg (Polynomial.derivative (minpoly A tg)) * ⟨c, hcKImpl⟩) ∈
      (Algebra.adjoin A {tg}).map f := Subalgebra.mem_map.2 ⟨_, key, rfl⟩
  rw [AlgHom.map_adjoin_singleton, map_mul, ← Polynomial.aeval_algHom_apply, hftg, hminImpl] at key2Impl
  exact key2Impl

theorem aevalIdentity_595 {ι τ Ω : Type} [Field Ω] [Algebra k Ω] (y : τ → Ω)
    (θ : MvPolynomial τ k) (u : ι → MvPolynomial τ k) (P : MvPolynomial (Option ι) k) :
    aeval y (aeval (fun o => Option.elim o θ u) P) =
      aeval (fun o => Option.elim o (aeval y θ) (fun a => aeval y (u a))) P := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have hf : (fun o : Option ι => aeval y (Option.elim o θ u)) =
      fun o => Option.elim o (aeval y θ) (fun a => aeval y (u a)) := by
    funext o
    cases o <;> rfl
  rw [hf]

theorem optionEquivLeftEqPolynomial_7 {ι : Type} (P : MvPolynomial ι k) :
    optionEquivLeft k ι (rename some P) = Polynomial.C P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, MvPolynomial.optionEquivLeft_X_some]

open IntermediateField.algebraAdjoinAdjoin in
theorem intermediateFieldIdentity_78 (h : EtaleCoordinates I u θ Δ N) {Ω : Type} [Field Ω] [Algebra k Ω]
    {y : σ → Ω} (hy : colLeSpan k y = I) (t : Ω) (ht : aeval y θ = t) (ub : Fin n → Ω)
    (hubImpl : ∀ a, aeval y (u a) = ub a) :
    (IntermediateField.adjoin k (Set.range ub)).relfinrank
        (IntermediateField.adjoin k (Set.range y)) = N ∧
      ∀ c ∈ IntermediateField.adjoin k (Set.range y),
        IsIntegral (Algebra.adjoin k (Set.range y)) c →
        aeval y Δ * c ∈ Algebra.adjoin k (Set.range y) := by
  obtain ⟨χ, hirr, hmonImpl, hdegImpl, hdivImpl, hΔ⟩ := h.out
  have hI : ∀ P, P ∈ I ↔ aeval y P = 0 := fun P => by rw [← hy]; exact RingHom.mem_ker
  have hfunImpl : (fun o : Option (Fin n) => Option.elim o (aeval y θ) (fun a => aeval y (u a))) =
      fun o => Option.elim o t ub := by
    funext o
    cases o with
    | none => exact ht
    | some a => exact hubImpl a
  have hcomp : ∀ P, aeval y (aeval (fun o => Option.elim o θ u) P) =
      aeval (fun o => Option.elim o t ub) P := fun P => by
    rw [aevalIdentity_595, hfunImpl]
  have hzeroImpl : ∀ P, χ ∣ P → aeval (fun o => Option.elim o t ub) P = 0 := fun P hP => by
    rw [← hcomp]; exact (hI _).1 ((hdivImpl P).2 hP)
  have hAevalIdentity_24 : aeval y Δ = aeval (fun o => Option.elim o t ub) (pderiv none χ) := by
    have := (hI _).1 hΔ
    rw [map_sub, sub_eq_zero, hcomp] at this
    exact this
  have hInlDistinct : aeval y Δ ≠ 0 := fun h0 => h.ne ((hI Δ).2 h0)
  have hnatImpl : (optionEquivLeft k (Fin n) χ).natDegree = N := by
    rw [natDegree_optionEquivLeft, hdegImpl]
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · exfalso
      have h1 : optionEquivLeft k (Fin n) χ = 1 :=
        Polynomial.eq_one_of_monic_natDegree_zero hmonImpl (hnatImpl.trans h0)
      have h2 : χ = 1 := (optionEquivLeft k (Fin n)).injective (by rw [h1, map_one])
      exact hirr.not_isUnit (h2 ▸ isUnit_one)
    · exact h0
  have hx : AlgebraicIndependent k ub := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro P hP
    by_contra hP0
    have hQ : aeval (fun o => Option.elim o t ub) (rename some P) = 0 := by
      rw [aeval_rename]; exact hP
    have hdvd : χ ∣ rename some P := (hdivImpl _).1 ((hI _).2 (by rw [hcomp]; exact hQ))
    have h3 := map_dvd (optionEquivLeft k (Fin n)) hdvd
    rw [optionEquivLeftEqPolynomial_7] at h3
    have h4 := Polynomial.natDegree_le_of_dvd h3 (Polynomial.C_ne_zero.2 hP0)
    rw [Polynomial.natDegree_C, hnatImpl] at h4
    omega
  have : IsIntegrallyClosed (Algebra.adjoin k (Set.range ub)) :=
    IsIntegrallyClosed.of_equiv hx.aevalEquiv.toRingEquiv
  have heqv : ∀ P, hx.mvPolynomialOptionEquivPolynomialAdjoin P =
      (optionEquivLeft k (Fin n) P).map
        (hx.aevalEquiv : MvPolynomial (Fin n) k →+* Algebra.adjoin k (Set.range ub)) :=
    fun P => rfl
  have logHeightLeFinrank : ∀ (s : Ω) P, Polynomial.aeval s (hx.mvPolynomialOptionEquivPolynomialAdjoin P) =
      aeval (fun o => Option.elim o s ub) P := polynomialEqMvPolynomial_11 ub hx
  have hMvPolynomialOptionEquivPolynomial_2 : (hx.mvPolynomialOptionEquivPolynomialAdjoin χ).Monic := by
    rw [heqv]; exact hmonImpl.map _
  have hIrreducibleEqMulEquiv_2 : Irreducible (hx.mvPolynomialOptionEquivPolynomialAdjoin χ) :=
    (MulEquiv.irreducible_iff hx.mvPolynomialOptionEquivPolynomialAdjoin.toMulEquiv).2 hirr
  have hUMembership_2 : Polynomial.aeval t (hx.mvPolynomialOptionEquivPolynomialAdjoin χ) = 0 := by
    rw [logHeightLeFinrank]; exact hzeroImpl χ dvd_rfl
  have isIntegralInProof_181 : IsIntegral (Algebra.adjoin k (Set.range ub)) t :=
    ⟨_, hMvPolynomialOptionEquivPolynomial_2, by rw [← Polynomial.aeval_def]; exact hUMembership_2⟩
  have hIsUnitIdentity_10 : (hx.mvPolynomialOptionEquivPolynomialAdjoin χ).natDegree = N := by
    rw [heqv, Polynomial.natDegree_map_eq_of_injective hx.aevalEquiv.injective, hnatImpl]
  have hMinpolyIdentity_23 : minpoly (IntermediateField.adjoin k (Set.range ub)) t =
      (hx.mvPolynomialOptionEquivPolynomialAdjoin χ).map
        (algebraMap (Algebra.adjoin k (Set.range ub)) (IntermediateField.adjoin k (Set.range ub))) := by
    refine (minpoly.eq_of_irreducible_of_monic ?_ ?_ (hMvPolynomialOptionEquivPolynomial_2.map _)).symm
    · exact (hMvPolynomialOptionEquivPolynomial_2.irreducible_iff_irreducible_map_fraction_map).1 hIrreducibleEqMulEquiv_2
    · rw [Polynomial.aeval_map_algebraMap]; exact hUMembership_2
  have hMinpolyIdentity_16 : minpoly (Algebra.adjoin k (Set.range ub)) t =
      hx.mvPolynomialOptionEquivPolynomialAdjoin χ := by
    have := minpoly.isIntegrallyClosed_eq_field_fractions'
      (IntermediateField.adjoin k (Set.range ub)) isIntegralInProof_181
    rw [hMinpolyIdentity_23] at this
    exact (Polynomial.map_injective _ (IsFractionRing.injective (Algebra.adjoin k (Set.range ub))
      (IntermediateField.adjoin k (Set.range ub))) this).symm
  have hderImpl : Polynomial.aeval t (Polynomial.derivative
      (minpoly (Algebra.adjoin k (Set.range ub)) t)) = aeval y Δ := by
    rw [hMinpolyIdentity_16, heqv, Polynomial.derivative_map, ← mvPolynomialEqPolynomial_17, ← heqv, logHeightLeFinrank, hAevalIdentity_24]
  have hmemB : ∀ P, aeval y P ∈ Algebra.adjoin k (Set.range y) := fun P => by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩
  have hmemL : ∀ P, aeval y P ∈ IntermediateField.adjoin k (Set.range y) := fun P =>
    IntermediateField.algebra_adjoin_le_adjoin k _ (hmemB P)
  have hSubmoduleLeM : IntermediateField.adjoin k (Set.range ub) ≤ IntermediateField.adjoin k (Set.range y) :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; rw [← hubImpl]; exact hmemL (u a))
  have hAevalMembership_2 : ∀ P : MvPolynomial (Option (Fin n)) k, aeval (fun o => Option.elim o t ub) P ∈
      IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ub)) {t} := by
    intro P
    have hle : Algebra.adjoin k (Set.range (fun o : Option (Fin n) => Option.elim o t ub)) ≤
        ((IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ub)) {t}).restrictScalars
          k).toSubalgebra := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨o, rfl⟩
      cases o with
      | none => exact IntermediateField.mem_adjoin_simple_self _ t
      | some a =>
        exact IntermediateField.algebraMap_mem _
          (⟨ub a, IntermediateField.subset_adjoin k _ ⟨a, rfl⟩⟩ : IntermediateField.adjoin k (Set.range ub))
    exact hle (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
  have hIntermediateFieldBound : IntermediateField.adjoin k (Set.range y) ≤
      (IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ub)) {t}).restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    obtain ⟨Q, hQ⟩ := h.mvPolynomialEqEval i
    have hQ' := (hI _).1 hQ
    rw [map_sub, map_mul, aeval_X, sub_eq_zero, hcomp] at hQ'
    have hyi : y i = aeval (fun o => Option.elim o t ub) Q / aeval y Δ := by
      rw [← hQ', mul_div_cancel_left₀ _ hInlDistinct]
    show y i ∈ IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ub)) {t}
    rw [hyi]
    exact div_mem (hAevalMembership_2 Q) (by rw [hAevalIdentity_24]; exact hAevalMembership_2 _)
  have hEqImpl : IntermediateField.extendScalars hSubmoduleLeM =
      IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ub)) {t} := by
    apply le_antisymm
    · intro x hx'
      exact hIntermediateFieldBound ((IntermediateField.mem_extendScalars hSubmoduleLeM).1 hx')
    · rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_extendScalars, ← ht]
      exact hmemL θ
  constructor
  · rw [IntermediateField.relfinrank_eq_finrank_of_le hSubmoduleLeM, hEqImpl,
      IntermediateField.adjoin.finrank isIntegralInProof_181.tower_top, hMinpolyIdentity_23, hMvPolynomialOptionEquivPolynomial_2.natDegree_map, hIsUnitIdentity_10]
  · intro c hc hint
    have hIntermediateFieldIdentity_22 : c ∈ IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ub)) {t} :=
      hIntermediateFieldBound hc
    have hyi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range ub)) (y i) := by
      intro i
      obtain ⟨ψ, measurableInProof_45, hψ⟩ := h.int i
      refine ⟨hx.mvPolynomialOptionEquivPolynomialAdjoin ψ, ?_, ?_⟩
      · rw [heqv]; exact measurableInProof_45.map _
      · rw [← Polynomial.aeval_def, logHeightLeFinrank]
        have h5 := (hI _).1 hψ
        rw [aevalIdentity_595, aeval_X] at h5
        have hElimIdentity_6 : (fun o : Option (Fin n) => Option.elim o (y i) (fun a => aeval y (u a))) =
            fun o => Option.elim o (y i) ub := by
          funext o
          cases o with
          | none => rfl
          | some a => exact hubImpl a
        rw [hElimIdentity_6] at h5
        exact h5
    have hBint : ∀ b ∈ Algebra.adjoin k (Set.range y),
        IsIntegral (Algebra.adjoin k (Set.range ub)) b := by
      intro b hb
      have hle : Algebra.adjoin k (Set.range y) ≤
          (integralClosure (Algebra.adjoin k (Set.range ub)) Ω).restrictScalars k := by
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact hyi i
      exact hle hb
    have hAB : Algebra.adjoin k (Set.range ub) ≤ Algebra.adjoin k (Set.range y) :=
      Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; rw [← hubImpl]; exact hmemB (u a))
    let _ : Algebra (Algebra.adjoin k (Set.range ub)) (Algebra.adjoin k (Set.range y)) :=
      (Subalgebra.inclusion hAB).toAlgebra
    have : IsScalarTower (Algebra.adjoin k (Set.range ub)) (Algebra.adjoin k (Set.range y)) Ω :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : Algebra.IsIntegral (Algebra.adjoin k (Set.range ub)) (Algebra.adjoin k (Set.range y)) :=
      ⟨fun b => (isIntegral_algHom_iff (IsScalarTower.toAlgHom (Algebra.adjoin k (Set.range ub))
        (Algebra.adjoin k (Set.range y)) Ω) (fun a b h => Subtype.val_injective h)).1
          (hBint b b.2)⟩
    have hCNotMemAdjoin : IsIntegral (Algebra.adjoin k (Set.range ub)) c := isIntegral_trans c hint
    have key := polynomialMemAdjoin_5 (K := IntermediateField.adjoin k (Set.range ub)) t isIntegralInProof_181
      (by rw [hderImpl]; exact hInlDistinct) c hIntermediateFieldIdentity_22 hCNotMemAdjoin
    rw [hderImpl] at key
    have hle2 : (Algebra.adjoin (Algebra.adjoin k (Set.range ub)) {t}).restrictScalars k ≤
        Algebra.adjoin k (Set.range y) := by
      rw [← Algebra.adjoin_union_eq_adjoin_adjoin, Algebra.adjoin_le_iff]
      rintro _ (⟨a, rfl⟩ | rfl)
      · rw [← hubImpl]; exact hmemB (u a)
      · rw [← ht]; exact hmemB θ
    exact hle2 key

theorem EtaleCoordinates.condImpl (h : EtaleCoordinates I u θ Δ N) {Ω : Type} [Field Ω] [Algebra k Ω] {y : σ → Ω} (hy : colLeSpan k y = I) :
    (adjoin k (Set.range fun a => aeval y (u a))).relfinrank (adjoin k (Set.range y)) = N ∧
    ∀ c ∈ adjoin k (Set.range y), IsIntegral (Algebra.adjoin k (Set.range y)) c →
      aeval y Δ * c ∈ Algebra.adjoin k (Set.range y) :=
  intermediateFieldIdentity_78 h hy _ rfl _ (fun _ => rfl)
theorem aevalMemO_24 {ι Ω : Type} [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω)
    (hk : ∀ c : k, algebraMap k Ω c ∈ O) (x : ι → Ω) (hx : ∀ i, x i ∈ O) (P : MvPolynomial ι k) :
    aeval x P ∈ O := by
  induction P using MvPolynomial.induction_on
  next a => simpa using hk a
  next p q hp hq => simpa using add_mem hp hq
  next p i hp => simpa using mul_mem hp (hx i)

theorem valuationLtOne_190 {ι Ω : Type} [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω)
    (hk : ∀ c : k, algebraMap k Ω c ∈ O) (x x' : ι → Ω) (hx : ∀ i, x i ∈ O) (hx' : ∀ i, x' i ∈ O)
    (hd : ∀ i, O.valuation (x' i - x i) < 1) (P : MvPolynomial ι k) :
    O.valuation (aeval x' P - aeval x P) < 1 := by
  induction P using MvPolynomial.induction_on
  next a => simp
  next p q hp hq =>
    have e : aeval x' (p + q) - aeval x (p + q) = (aeval x' p - aeval x p) + (aeval x' q - aeval x q) := by
      simp only [map_add]; ring
    rw [e]
    exact Valuation.map_add_lt _ hp hq
  next p i hp =>
    have e : aeval x' (p * X i) - aeval x (p * X i) =
        (aeval x' p - aeval x p) * x' i + aeval x p * (x' i - x i) := by
      simp only [map_mul, aeval_X]; ring
    rw [e]
    have h1 : O.valuation ((aeval x' p - aeval x p) * x' i) < 1 := by
      rw [Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr (hx' i))) hp
    have h2 : O.valuation (aeval x p * (x' i - x i)) < 1 := by
      rw [Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr (aevalMemO_24 O hk x hx p))) (hd i)
    exact Valuation.map_add_lt _ h1 h2

theorem aevalEqPow_14 {ι Ω : Type} [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω)
    (hk : ∀ c : k, algebraMap k Ω c ∈ O) (U : ι → Ω) (hU : ∀ i, U i ∈ O) (s s' : Ω) (hs : s ∈ O)
    (hs' : s' ∈ O) (P : MvPolynomial (Option ι) k) : ∃ e ∈ O,
    aeval (fun o => Option.elim o s' U) P - aeval (fun o => Option.elim o s U) P -
      (s' - s) * aeval (fun o => Option.elim o s U) (pderiv none P) = (s' - s) ^ 2 * e := by
  have hW : ∀ o : Option ι, Option.elim o s U ∈ O := fun o => by cases o <;> simp [hs, hU]
  induction P using MvPolynomial.induction_on
  next a =>
    exact ⟨0, zero_mem O, by simp⟩
  next p q hp hq =>
    obtain ⟨e1, he1, h1⟩ := hp
    obtain ⟨e2, he2Impl, h2⟩ := hq
    refine ⟨e1 + e2, add_mem he1 he2Impl, ?_⟩
    simp only [map_add]
    linear_combination h1 + h2
  next p j hp =>
    obtain ⟨e, he, h⟩ := hp
    cases j with
    | none =>
      refine ⟨aeval (fun o => Option.elim o s U) (pderiv none p) + e * s',
        add_mem (aevalMemO_24 O hk _ hW _) (mul_mem he hs'), ?_⟩
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, pderiv_X_self, map_add, aeval_X, map_one,
        Option.elim_none]
      linear_combination s' * h
    | some i =>
      refine ⟨e * U i, mul_mem he (hU i), ?_⟩
      have h0 : pderiv (none : Option ι) (X (some i) : MvPolynomial (Option ι) k) = 0 :=
        pderiv_X_of_ne (Option.some_ne_none i)
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, aeval_X, h0, map_zero, Option.elim_some, Option.elim_none]
      linear_combination U i * h
theorem EtaleCoordinates.isOpenMemTarget (h : EtaleCoordinates I u θ Δ N) {Ω : Type} [Field Ω] [Algebra k Ω] {y y' : σ → Ω} (hy : I ≤ colLeSpan k y)
    (hy' : I ≤ colLeSpan k y') (hu : ∀ a, aeval y' (u a) = aeval y (u a)) {O : ValuationSubring Ω} {D} (hc : OverValuationCondition O y D) (hD : Δ ∉ D)
    (hn : ∀ i, O.valuation (y' i - y i) < 1) : y' = y := by
  obtain ⟨hk, hyO, hD'⟩ := hc
  obtain ⟨χ, -, -, -, hχ, hΔ⟩ := h.out
  have hByIdentity_24 : ∀ i, y' i ∈ O := fun i => by
    have := add_mem (hyO i) ((O.valuation_le_one_iff _).mp (hn i).le)
    simpa using this
  have comp : ∀ (x : σ → Ω) (P : MvPolynomial (Option (Fin n)) k),
      aeval x (aeval (fun o => Option.elim o θ u) P) =
        aeval (fun o => Option.elim o (aeval x θ) (fun a => aeval x (u a))) P := by
    intro x P
    rw [show (fun o : Option (Fin n) => Option.elim o (aeval x θ) (fun a => aeval x (u a))) =
      fun o => aeval x (Option.elim o θ u) from by funext o; cases o <;> rfl]
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have ker : ∀ x : σ → Ω, I ≤ colLeSpan k x → ∀ P ∈ I, aeval x P = 0 := fun x hx P hP => RingHom.mem_ker.mp (hx hP)
  have h0 : aeval (fun o => Option.elim o (aeval y θ) (fun a => aeval y (u a))) χ = 0 := by
    rw [← comp]; exact ker y hy _ ((hχ χ).mpr dvd_rfl)
  have h0Impl : aeval (fun o => Option.elim o (aeval y' θ) (fun a => aeval y (u a))) χ = 0 := by
    have := comp y' χ
    simp only [hu] at this
    rw [← this]; exact ker y' hy' _ ((hχ χ).mpr dvd_rfl)
  have hd : aeval y Δ = aeval (fun o => Option.elim o (aeval y θ) (fun a => aeval y (u a))) (pderiv none χ) := by
    rw [← comp]; have := ker y hy _ hΔ; rwa [map_sub, sub_eq_zero] at this
  have hd' : aeval y' Δ = aeval (fun o => Option.elim o (aeval y' θ) (fun a => aeval y (u a))) (pderiv none χ) := by
    have e := comp y' (pderiv none χ)
    simp only [hu] at e
    rw [← e]; have := ker y' hy' _ hΔ; rwa [map_sub, sub_eq_zero] at this
  have hv1 : O.valuation (aeval y Δ) = 1 :=
    le_antisymm ((O.valuation_le_one_iff _).mpr (aevalMemO_24 O hk y hyO Δ))
      (not_lt.mp fun hlt => hD ((hD' Δ).mpr hlt))
  have hδ : O.valuation (aeval y' θ - aeval y θ) < 1 := valuationLtOne_190 O hk y y' hyO hByIdentity_24 hn θ
  obtain ⟨e, hOMembership_5, he⟩ := aevalEqPow_14 O hk (fun a => aeval y (u a))
    (fun a => aevalMemO_24 O hk y hyO (u a)) (aeval y θ) (aeval y' θ)
    (aevalMemO_24 O hk y hyO θ) (aevalMemO_24 O hk y' hByIdentity_24 θ) χ
  rw [h0, h0Impl, ← hd] at he
  have httImpl : aeval y' θ = aeval y θ := by
    by_contra hNeInProof
    have hne' : aeval y' θ - aeval y θ ≠ 0 := sub_ne_zero.mpr hNeInProof
    have hb : aeval y Δ = -((aeval y' θ - aeval y θ) * e) := by
      apply mul_left_cancel₀ hne'
      linear_combination -he
    rw [hb, Valuation.map_neg, Valuation.map_mul] at hv1
    have : O.valuation (aeval y' θ - aeval y θ) * O.valuation e < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr hOMembership_5)) hδ
    rw [hv1] at this
    exact lt_irrefl _ this
  have hAevalIdentity_43 : aeval y' Δ = aeval y Δ := by rw [hd', hd, httImpl]
  have hValueNonneg_26 : aeval y Δ ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hv1
    exact zero_ne_one hv1
  funext i
  obtain ⟨Q, hQ⟩ := h.mvPolynomialEqEval i
  have e1 : aeval y Δ * y i = aeval (fun o => Option.elim o (aeval y θ) (fun a => aeval y (u a))) Q := by
    rw [← comp]; have := ker y hy _ hQ; rwa [map_sub, map_mul, aeval_X, sub_eq_zero] at this
  have e2 : aeval y' Δ * y' i = aeval (fun o => Option.elim o (aeval y' θ) (fun a => aeval y (u a))) Q := by
    have e := comp y' Q
    simp only [hu] at e
    rw [← e]; have := ker y' hy' _ hQ; rwa [map_sub, map_mul, aeval_X, sub_eq_zero] at this
  rw [hAevalIdentity_43, httImpl, ← e1] at e2
  exact mul_left_cancel₀ hValueNonneg_26 e2
theorem optionEquivLeftEqPolynomial_5 {R S τ : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (P : MvPolynomial (Option τ) R) :
    optionEquivLeft S τ (map f P) = Polynomial.map (map f) (optionEquivLeft R τ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp]

theorem optionEquivLeftEqPolynomial_9 {R τ : Type} [CommRing R] (P : MvPolynomial (Option τ) R) :
    optionEquivLeft R τ (pderiv none P) = Polynomial.derivative (optionEquivLeft R τ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    rw [Derivation.leibniz, map_add, map_mul, Polynomial.derivative_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hp]
    cases o <;> simp [pderiv_X] <;> ring

theorem valueEqZero_928 (V : ValuationSubring AlgebraicClosureCarrier) : isLocalRingResidue V 0 = 0 := by
  unfold isLocalRingResidue; rw [dif_pos V.zero_mem]; exact map_zero _

theorem coeffIdentity_228 (V : ValuationSubring AlgebraicClosureCarrier) {ι : Type} (P : MvPolynomial ι AlgebraicClosureCarrier) (m : ι →₀ ℕ) :
    (mvPolynomialInProof_256 V P).coeff m = isLocalRingResidue V (P.coeff m) := by
  classical
  unfold mvPolynomialInProof_256
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [notMem_support_iff.mp hm, valueEqZero_928]

theorem algebraMapEqIsLocalRing (V : ValuationSubring AlgebraicClosureCarrier) {ι : Type} (P : MvPolynomial ι V) :
    mvPolynomialInProof_256 V (map (algebraMap V AlgebraicClosureCarrier) P) = map (IsLocalRing.residue V) P := by
  ext m
  rw [coeffIdentity_228, coeff_map, coeff_map]
  unfold isLocalRingResidue
  have hm : (algebraMap V AlgebraicClosureCarrier) (P.coeff m) ∈ V := (P.coeff m).2
  rw [dif_pos hm]
  rfl

theorem algebraMapEqP_3 (V : ValuationSubring AlgebraicClosureCarrier) {ι : Type} {P : MvPolynomial ι AlgebraicClosureCarrier} (h : CoeffValuationSubringCondition V P) :
    ∃ P' : MvPolynomial ι V, map (algebraMap V AlgebraicClosureCarrier) P' = P := by
  have : P ∈ Set.range (map (algebraMap V AlgebraicClosureCarrier) : MvPolynomial ι V →+* _) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp hc
    exact ⟨⟨_, h m⟩, rfl⟩
  exact this

theorem injectiveAlgebraMap_19 (V : ValuationSubring AlgebraicClosureCarrier) (ι : Type) :
    Function.Injective (map (algebraMap V AlgebraicClosureCarrier) : MvPolynomial ι V →+* MvPolynomial ι AlgebraicClosureCarrier) :=
  map_injective _ Subtype.val_injective

theorem idealIdentity_84 (V : ValuationSubring AlgebraicClosureCarrier) {ι : Type} (J : Ideal (MvPolynomial ι AlgebraicClosureCarrier)) :
    idealMvPolynomial_37 V J = Ideal.map (map (IsLocalRing.residue V)) (Ideal.comap (map (algebraMap V AlgebraicClosureCarrier)) J) := by
  unfold idealMvPolynomial_37
  rw [Ideal.map]
  congr 1
  ext x
  constructor
  · rintro ⟨P, ⟨hI, hV⟩, rfl⟩
    obtain ⟨P', rfl⟩ := algebraMapEqP_3 V hV
    exact ⟨P', hI, (algebraMapEqIsLocalRing V P').symm⟩
  · rintro ⟨P', hP', rfl⟩
    exact ⟨map (algebraMap V AlgebraicClosureCarrier) P', ⟨hP', fun m => by rw [coeff_map]; exact (P'.coeff m).2⟩,
      algebraMapEqIsLocalRing V P'⟩

theorem mvPolynomialIff_42 (V : ValuationSubring AlgebraicClosureCarrier) {ι : Type} (J : Ideal (MvPolynomial ι AlgebraicClosureCarrier))
    (x : MvPolynomial ι (ratFuncAlgebraicClosure V)) :
    x ∈ idealMvPolynomial_37 V J ↔ ∃ j : MvPolynomial ι V, map (algebraMap V AlgebraicClosureCarrier) j ∈ J ∧ map (IsLocalRing.residue V) j = x := by
  rw [idealIdentity_84, Ideal.mem_map_iff_of_surjective _ (map_surjective _ IsLocalRing.residue_surjective)]
  rfl

theorem cDvdP_2 {R S τ : Type} [CommRing R] [CommRing S] (f : R →+* S) (hf : Function.Injective f)
    {c P : MvPolynomial (Option τ) R} (hc : (optionEquivLeft R τ c).Monic) (h : map f c ∣ map f P) : c ∣ P := by
  rw [← map_dvd_iff (optionEquivLeft R τ), ← Polynomial.modByMonic_eq_zero_iff_dvd hc]
  apply Polynomial.map_injective (map f) (map_injective f hf)
  rw [Polynomial.map_modByMonic _ hc, Polynomial.map_zero, ← optionEquivLeftEqPolynomial_5, ← optionEquivLeftEqPolynomial_5,
    Polynomial.modByMonic_eq_zero_iff_dvd, map_dvd_iff]
  · exact h
  · rw [optionEquivLeftEqPolynomial_5]; exact hc.map _

theorem isLocalRingMembership_2 (V : ValuationSubring AlgebraicClosureCarrier) {ι : Type} (J : Ideal (MvPolynomial ι AlgebraicClosureCarrier))
    (j : MvPolynomial ι V) (h : map (algebraMap V AlgebraicClosureCarrier) j ∈ J) : map (IsLocalRing.residue V) j ∈ idealMvPolynomial_37 V J :=
  (mvPolynomialIff_42 V J _).mpr ⟨j, h, rfl⟩

theorem aevalIdentity_634 {R S τ : Type} [CommRing R] [CommRing S] {n : ℕ} (f : R →+* S)
    (t : MvPolynomial τ R) (w : Fin n → MvPolynomial τ R) (P : MvPolynomial (Option (Fin n)) R) :
    aeval (fun o => Option.elim o (map f t) fun a => map f (w a)) (map f P) =
      map f (aeval (fun o => Option.elim o t w) P) := by
  have hfunImpl : (fun o : Option (Fin n) => Option.elim o (map f t) fun a => map f (w a)) =
      fun o => map f (Option.elim o t w) := by
    funext o; cases o <;> rfl
  rw [hfunImpl, aeval_eq_bind₁, aeval_eq_bind₁, map_bind₁]

theorem optionEquivLeftMonic {R S τ : Type} [CommRing R] [CommRing S] (f : R →+* S) (hf : Function.Injective f)
    {P : MvPolynomial (Option τ) R} (h : (optionEquivLeft S τ (map f P)).Monic) : (optionEquivLeft R τ P).Monic := by
  rw [optionEquivLeftEqPolynomial_5] at h
  exact Polynomial.monic_of_injective (map_injective f hf) h

theorem aevalMemJ_2 {R τ ι : Type} [CommRing R] (J : Ideal (MvPolynomial τ R)) (e : ι → MvPolynomial τ R)
    (D : MvPolynomial τ R) (d : MvPolynomial ι R) (hD : D - aeval e d ∈ J) (k : ℕ) : D ^ k - aeval e (d ^ k) ∈ J := by
  rw [map_pow]
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow D (aeval e d) k
  rw [hc]
  exact J.mul_mem_right _ hD

theorem qMemAeval {R τ ι : Type} [CommRing R] (J : Ideal (MvPolynomial τ R)) (C0 : Ideal (MvPolynomial ι R))
    (e : ι → MvPolynomial τ R) (D : MvPolynomial τ R) (d : MvPolynomial ι R) (hD : D - aeval e d ∈ J)
    (b1Impl b2Impl : MvPolynomial τ R) (h1 : ∃ (M : ℕ) (q : MvPolynomial ι R), q ∈ C0 ∧ D ^ M * b1Impl - aeval e q ∈ J)
    (h2 : ∃ (M : ℕ) (q : MvPolynomial ι R), q ∈ C0 ∧ D ^ M * b2Impl - aeval e q ∈ J) :
    ∃ (M : ℕ) (q : MvPolynomial ι R), q ∈ C0 ∧ D ^ M * (b1Impl + b2Impl) - aeval e q ∈ J := by
  obtain ⟨M1Impl, q1Impl, hq1Impl, h1⟩ := h1
  obtain ⟨M2, q2Impl, hq2Impl, h2⟩ := h2
  have p1 := aevalMemJ_2 J e D d hD M1Impl
  have p2 := aevalMemJ_2 J e D d hD M2
  refine ⟨M1Impl + M2, d ^ M2 * q1Impl + d ^ M1Impl * q2Impl, C0.add_mem (C0.mul_mem_left _ hq1Impl) (C0.mul_mem_left _ hq2Impl), ?_⟩
  have hx : D ^ (M1Impl + M2) * (b1Impl + b2Impl) - aeval e (d ^ M2 * q1Impl + d ^ M1Impl * q2Impl) =
      D ^ M2 * (D ^ M1Impl * b1Impl - aeval e q1Impl) + (D ^ M2 - aeval e (d ^ M2)) * aeval e q1Impl +
        (D ^ M1Impl * (D ^ M2 * b2Impl - aeval e q2Impl) + (D ^ M1Impl - aeval e (d ^ M1Impl)) * aeval e q2Impl) := by
    simp only [map_add, map_mul, map_pow]; ring
  rw [hx]
  exact J.add_mem (J.add_mem (J.mul_mem_left _ h1) (J.mul_mem_right _ p2))
    (J.add_mem (J.mul_mem_left _ h2) (J.mul_mem_right _ p1))

theorem qMemIdeal_4 {R τ ι : Type} [CommRing R] (J : Ideal (MvPolynomial τ R))
    (e : ι → MvPolynomial τ R) (D : MvPolynomial τ R) (d : MvPolynomial ι R) (hD : D - aeval e d ∈ J)
    (Q : τ → MvPolynomial ι R) (hQ : ∀ i, D * X i - aeval e (Q i) ∈ J) (b : MvPolynomial τ R) :
    ∃ (M : ℕ) (q : MvPolynomial ι R), q ∈ (⊤ : Ideal (MvPolynomial ι R)) ∧ D ^ M * b - aeval e q ∈ J := by
  induction b using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, trivial, by simp [algebraMap_eq]⟩
  | add p q hp hq => exact qMemAeval J ⊤ e D d hD p q hp hq
  | mul_X p i hp =>
    obtain ⟨M, q, -, h⟩ := hp
    refine ⟨M + 1, q * Q i, trivial, ?_⟩
    have hx : D ^ (M + 1) * (p * X i) - aeval e (q * Q i) =
        (D ^ M * p) * (D * X i - aeval e (Q i)) + aeval e (Q i) * (D ^ M * p - aeval e q) := by
      rw [map_mul]; ring
    rw [hx]
    exact J.add_mem (J.mul_mem_left _ (hQ i)) (J.mul_mem_left _ h)

theorem qMemIdeal_2 {R τ ι : Type} [CommRing R] (J : Ideal (MvPolynomial τ R))
    (e : ι → MvPolynomial τ R) (D : MvPolynomial τ R) (d : MvPolynomial ι R) (hD : D - aeval e d ∈ J)
    (Q : τ → MvPolynomial ι R) (hQ : ∀ i, D * X i - aeval e (Q i) ∈ J) (a : Ideal R) (b : MvPolynomial τ R)
    (hb : b ∈ Ideal.map (C : R →+* MvPolynomial τ R) a) :
    ∃ (M : ℕ) (q : MvPolynomial ι R), q ∈ Ideal.map (C : R →+* MvPolynomial ι R) a ∧ D ^ M * b - aeval e q ∈ J := by
  have hc := mem_map_C_iff.mp hb
  rw [as_sum b]
  refine Finset.sum_induction _ (fun b => ∃ (M : ℕ) (q : MvPolynomial ι R),
      q ∈ Ideal.map (C : R →+* MvPolynomial ι R) a ∧ D ^ M * b - aeval e q ∈ J)
    (fun x y hx hy => qMemAeval J _ e D d hD x y hx hy) ⟨0, 0, Ideal.zero_mem _, by simp⟩ ?_
  intro m _
  obtain ⟨M, r, -, h⟩ := qMemIdeal_4 J e D d hD Q hQ (monomial m 1)
  refine ⟨M, C (b.coeff m) * r, Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hc m)), ?_⟩
  have hx : D ^ M * monomial m (b.coeff m) - aeval e (C (b.coeff m) * r) =
      C (b.coeff m) * (D ^ M * monomial m 1 - aeval e r) := by
    rw [map_mul, aeval_C, algebraMap_eq, ← mul_one (b.coeff m), ← C_mul_monomial, mul_one]; ring
  rw [hx]
  exact J.mul_mem_left _ h

theorem pderivDivisibility_7 {K τ : Type} [Field K] (c : MvPolynomial (Option τ) K) (hc : (optionEquivLeft K τ c).Monic)
    (hu : ¬ IsUnit c) (hN : ∀ p : ℕ, p.Prime → (p : K) = 0 → c.degreeOf none < p) : ¬ c ∣ pderiv none c := by
  intro hd
  rw [← map_dvd_iff (optionEquivLeft K τ), optionEquivLeftEqPolynomial_9] at hd
  set F := optionEquivLeft K τ c with hF
  have hdegImpl : F.natDegree = c.degreeOf none := natDegree_optionEquivLeft _ _
  rcases Nat.eq_zero_or_pos F.natDegree with h0 | hpos
  · apply hu
    have h1 : F = 1 := hc.natDegree_eq_zero.mp h0
    have : c = 1 := (optionEquivLeft K τ).injective (by rw [← hF, h1, map_one])
    rw [this]; exact isUnit_one
  obtain ⟨k, hk⟩ : ∃ k, F.natDegree = k + 1 := ⟨F.natDegree - 1, by omega⟩
  have hK : ((k + 1 : ℕ) : K) ≠ 0 := by
    intro h0
    rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | hp
    · have h1 := (CharP.cast_eq_zero_iff K (ringChar K) (k + 1)).mp h0
      have h2 := hN _ hp (ringChar.Nat.cast_ringChar)
      have h3 := Nat.le_of_dvd (by omega) h1
      omega
    · have h1 := (CharP.cast_eq_zero_iff K (ringChar K) (k + 1)).mp h0
      rw [hp] at h1
      have := Nat.eq_zero_of_zero_dvd h1
      omega
  have hderImpl : Polynomial.derivative F ≠ 0 := by
    intro h0
    have := congrArg (fun g => Polynomial.coeff g k) h0
    simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at this
    rw [← hk, hc.coeff_natDegree, one_mul] at this
    apply hK
    have h2 : ((k : MvPolynomial τ K) + 1) = C (((k + 1 : ℕ) : K)) := by simp
    rw [h2] at this
    exact (C_eq_zero).mp this
  have h1 := Polynomial.natDegree_le_of_dvd hd hderImpl
  have h2 := Polynomial.natDegree_derivative_lt (p := F) (by omega)
  omega

theorem EtaleCoordinates.polynomialIdentity {I : Ideal (MvPolynomial σ AlgebraicClosureCarrier)} {u : Fin n → _} {θ Δ} (h : EtaleCoordinates I u θ Δ N) :
    PrimeValuationSubringCondition_3 fun V => EtaleCoordinates (idealMvPolynomial_37 V I) (fun a => mvPolynomialInProof_256 V (u a)) (mvPolynomialInProof_256 V θ) (mvPolynomialInProof_256 V Δ) N := by
  obtain ⟨χ, hirr, hmonImpl, hdegImpl, hiff, hΔ⟩ := h.out
  choose ψ measurableInProof_45 hψ using h.int
  choose Q hQ using h.mvPolynomialEqEval
  have key := PrimeValuationSubringCondition_3.depGt (PrimeValuationSubringCondition_3.idealInProof_6 χ) (PrimeValuationSubringCondition_3.depGt (PrimeValuationSubringCondition_3.idealInProof_6 θ) (PrimeValuationSubringCondition_3.depGt (PrimeValuationSubringCondition_3.idealInProof_6 Δ)
    (PrimeValuationSubringCondition_3.depGt (PrimeValuationSubringCondition_3.all (q := fun a V => CoeffValuationSubringCondition V (u a)) fun a => PrimeValuationSubringCondition_3.idealInProof_6 (u a))
    (PrimeValuationSubringCondition_3.depGt (PrimeValuationSubringCondition_3.all (q := fun i V => CoeffValuationSubringCondition V (ψ i)) fun i => PrimeValuationSubringCondition_3.idealInProof_6 (ψ i))
    (PrimeValuationSubringCondition_3.depGt (PrimeValuationSubringCondition_3.all (q := fun i V => CoeffValuationSubringCondition V (Q i)) fun i => PrimeValuationSubringCondition_3.idealInProof_6 (Q i))
    (PrimeValuationSubringCondition_3.depGt (irreducibleGt hirr) (PrimeValuationSubringCondition_3.depGt (isNoetherianNoetherianNotMem h.ne) (PrimeValuationSubringCondition_3.factorialBound N))))))))
  obtain ⟨m, hm, hk⟩ := key
  refine ⟨m, hm, fun p hp hpmImpl V hV => ?_⟩
  obtain ⟨hSubmoduleIdentity_66, hAlgebraMapMemV, hWeierstrassCurveDistinct, huV, hSubmoduleIdentity_16, hQV, hirr', ⟨-, hNeInProof⟩, hbig⟩ := hk p hp hpmImpl V hV
  obtain ⟨χ', rfl⟩ := algebraMapEqP_3 V hSubmoduleIdentity_66
  obtain ⟨θ', rfl⟩ := algebraMapEqP_3 V hAlgebraMapMemV
  obtain ⟨Δ', rfl⟩ := algebraMapEqP_3 V hWeierstrassCurveDistinct
  choose u' hu' using fun a => algebraMapEqP_3 V (huV a)
  choose ψ' hψ' using fun i => algebraMapEqP_3 V (hSubmoduleIdentity_16 i)
  choose Q' hQ' using fun i => algebraMapEqP_3 V (hQV i)
  obtain rfl : u = fun a => map (algebraMap V AlgebraicClosureCarrier) (u' a) := funext fun a => (hu' a).symm
  obtain rfl : ψ = fun i => map (algebraMap V AlgebraicClosureCarrier) (ψ' i) := funext fun i => (hψ' i).symm
  obtain rfl : Q = fun i => map (algebraMap V AlgebraicClosureCarrier) (Q' i) := funext fun i => (hQ' i).symm
  simp only [algebraMapEqIsLocalRing] at hirr' hNeInProof ⊢
  have hinj := injectiveAlgebraMap_19 V
  have hmon' := optionEquivLeftMonic _ Subtype.val_injective hmonImpl
  have hOptionEquivLeftEqBy : (optionEquivLeft (ratFuncAlgebraicClosure V) (Fin n) (map (IsLocalRing.residue V) χ')).Monic := by
    rw [optionEquivLeftEqPolynomial_5]; exact hmon'.map _
  have coeffInProof_54 : degreeOf none (map (IsLocalRing.residue V) χ') = N := by
    rw [← natDegree_optionEquivLeft, optionEquivLeftEqPolynomial_5, hmon'.natDegree_map, natDegree_optionEquivLeft]
    rw [← natDegree_optionEquivLeft, optionEquivLeftEqPolynomial_5, hmon'.natDegree_map, natDegree_optionEquivLeft] at hdegImpl
    exact hdegImpl
  set J' := Ideal.comap (map (algebraMap V AlgebraicClosureCarrier) : MvPolynomial σ V →+* _) I with hJ'
  set e' : Option (Fin n) → MvPolynomial σ V := fun o => Option.elim o θ' u' with heImpl
  have hD : Δ' - aeval e' (pderiv none χ') ∈ J' := by
    rw [Ideal.mem_comap, map_sub, ← aevalIdentity_634, ← pderiv_map]; exact hΔ
  have realInProof_73 : ∀ i, Δ' * X i - aeval e' (Q' i) ∈ J' := by
    intro i
    rw [Ideal.mem_comap, map_sub, map_mul, map_X, ← aevalIdentity_634]; exact hQ i
  refine ⟨⟨map (IsLocalRing.residue V) χ', hirr', hOptionEquivLeftEqBy, coeffInProof_54, ?_, ?_⟩, hNeInProof, ?_, ?_⟩
  · intro PbImpl
    constructor
    · intro hmem
      obtain ⟨P', rfl⟩ := map_surjective _ IsLocalRing.residue_surjective PbImpl
      rw [aevalIdentity_634, mvPolynomialIff_42] at hmem
      obtain ⟨j, hCardLeCardIdentity, hj⟩ := hmem
      have hE : aeval e' P' - j ∈ Ideal.map (C : V →+* MvPolynomial σ V) (RingHom.ker (IsLocalRing.residue V)) := by
        rw [← ker_map, RingHom.mem_ker, map_sub, hj, sub_self]
      obtain ⟨M, q, hq, hMq⟩ := qMemIdeal_2 J' e' Δ' (pderiv none χ') hD Q' realInProof_73 _ _ hE
      have hpowImpl := aevalMemJ_2 J' e' Δ' (pderiv none χ') hD M
      have hjJImpl : j ∈ J' := hCardLeCardIdentity
      have hinImpl : aeval e' (pderiv none χ' ^ M * P' - q) ∈ J' := by
        have hx : aeval e' (pderiv none χ' ^ M * P' - q) =
            -((Δ' ^ M - aeval e' (pderiv none χ' ^ M)) * aeval e' P') + (Δ' ^ M * (aeval e' P' - j) - aeval e' q)
              + Δ' ^ M * j := by
          rw [map_sub, map_mul]; ring
        rw [hx]
        exact J'.add_mem (J'.add_mem (J'.neg_mem (J'.mul_mem_right _ hpowImpl)) hMq) (J'.mul_mem_left _ hjJImpl)
      have hRangeNotMem : map (algebraMap V AlgebraicClosureCarrier) χ' ∣ map (algebraMap V AlgebraicClosureCarrier) (pderiv none χ' ^ M * P' - q) := by
        rw [← hiff, aevalIdentity_634]; exact hinImpl
      have hMapDvdIdentity := map_dvd (map (IsLocalRing.residue V))
        (cDvdP_2 _ Subtype.val_injective hmon' hRangeNotMem)
      have hq0Impl : map (IsLocalRing.residue V) q = 0 := by
        rw [← RingHom.mem_ker, ker_map]; exact hq
      rw [map_sub, hq0Impl, sub_zero, map_mul, map_pow, ← pderiv_map] at hMapDvdIdentity
      have hpr := hirr'.prime
      rcases hpr.dvd_or_dvd hMapDvdIdentity with h1 | h1
      · exfalso
        refine pderivDivisibility_7 _ hOptionEquivLeftEqBy hirr'.not_isUnit ?_ (hpr.dvd_of_dvd_pow h1)
        rw [coeffInProof_54]; exact hbig
      · exact h1
    · rintro ⟨G, rfl⟩
      rw [map_mul]
      apply Ideal.mul_mem_right
      rw [aevalIdentity_634]
      apply isLocalRingMembership_2
      rw [← aevalIdentity_634]
      exact (hiff _).mpr dvd_rfl
  · rw [pderiv_map, aevalIdentity_634, ← map_sub]
    apply isLocalRingMembership_2
    rw [map_sub, ← aevalIdentity_634, ← pderiv_map]; exact hΔ
  · intro i
    refine ⟨map (IsLocalRing.residue V) (ψ' i), ?_, ?_⟩
    · rw [optionEquivLeftEqPolynomial_5]; exact (optionEquivLeftMonic _ Subtype.val_injective (measurableInProof_45 i)).map _
    · rw [← map_X (IsLocalRing.residue V) i, aevalIdentity_634]
      apply isLocalRingMembership_2
      rw [← aevalIdentity_634, map_X]; exact hψ i
  · intro i
    refine ⟨map (IsLocalRing.residue V) (Q' i), ?_⟩
    rw [aevalIdentity_634, ← map_X (IsLocalRing.residue V) i, ← map_mul, ← map_sub]
    apply isLocalRingMembership_2
    rw [map_sub, map_mul, map_X, ← aevalIdentity_634]; exact hQ i

theorem isIntegrallyClosedInProof_12 {B K : Type} [CommRing B] [IsDomain B] [Field K] [Algebra B K] [IsFractionRing B K] {f g : B} (h0 : f ≠ 0)
    (hf : ∀ c : K, IsIntegral B c → f • c ∈ (algebraMap B K).range ∧ g • c ∈ (algebraMap B K).range)
    (h : ∀ a, f ∣ g * a → f ∣ a) : IsIntegrallyClosed B := by
  rw [isIntegrallyClosed_iff K]
  intro c hc
  obtain ⟨⟨b1Impl, hb1⟩, ⟨b2Impl, hb2⟩⟩ := hf c hc
  rw [Algebra.smul_def] at hb1 hb2
  have hinj := IsFractionRing.injective B K
  have key : g * b1Impl = f * b2Impl := by
    apply hinj
    rw [map_mul, map_mul, hb1, hb2]
    ring
  obtain ⟨a, ha⟩ := h b1Impl ⟨b2Impl, key⟩
  refine ⟨a, ?_⟩
  have rEqZero : algebraMap B K f ≠ 0 := by
    intro h1
    exact h0 (hinj (by rw [h1, map_zero]))
  apply mul_left_cancel₀ rEqZero
  rw [← map_mul, ← ha, hb1]
end

section
variable {k : Type} [Field k] [IsAlgClosed k] {Ω : Type} [Field Ω] [Algebra k Ω]
theorem algebraicIndependentGtAeval_3 (S : TwoLeIdealMvPolynomialTrdegData k) (y : S.ι → Ω) (hy : S.GeneralPositionImpl y) (u : Fin S.n → S.R)
    (hi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => aeval y (u a))) (y i)) :
    AlgebraicIndependent k (fun a => aeval y (u a)) := by
  classical
  set A' := Algebra.adjoin k (Set.range fun a => aeval y (u a)) with hA'
  let D' : Subalgebra A' Ω := Algebra.adjoin A' (Set.range y)
  have hIsIntegralIdentity_42 : Algebra.IsIntegral A' D' := Algebra.IsIntegral.adjoin (by rintro _ ⟨i, rfl⟩; exact hi i)
  let subfieldInProof_31 : Fin S.n → D' := fun j => ⟨y (.inl j), Algebra.subset_adjoin ⟨_, rfl⟩⟩
  have hyind : AlgebraicIndependent k (fun j => y (.inl j)) := by
    rw [algebraicIndependent_iff]
    intro p hp
    apply S.indep
    rw [← hy]
    show aeval y (rename Sum.inl p) = 0
    rw [aeval_rename]; exact hp
  have hAlgebraicIndependentEqBy_6 : AlgebraicIndependent k subfieldInProof_31 := by
    apply AlgebraicIndependent.of_comp ((D'.val).restrictScalars k)
    exact hyind
  have h1 : Cardinal.mk (Fin S.n) ≤ Algebra.trdeg k D' := hAlgebraicIndependentEqBy_6.cardinalMk_le_trdeg
  have hfsImpl : FaithfulSMul A' D' := (faithfulSMul_iff_algebraMap_injective A' D').mpr
    (fun a b h => by
      have h' := congrArg (fun z : D' => (z : Ω)) h
      exact Subtype.ext h')
  have h2 : Algebra.trdeg k A' + Algebra.trdeg A' D' = Algebra.trdeg k D' := trdeg_add_eq k A' (A := D')
  have h3 : Algebra.trdeg A' D' = 0 := by
    have : Algebra.IsAlgebraic A' D' := inferInstance
    exact _root_.trdeg_eq_zero
  rw [h3, add_zero] at h2
  let powMemMem : Fin S.n → A' := fun a => ⟨aeval y (u a), Algebra.subset_adjoin ⟨a, rfl⟩⟩
  have htop : Algebra.adjoin k (Set.range powMemMem) = ⊤ := by
    rw [← Algebra.adjoin_adjoin_coe_preimage (R := k) (s := Set.range fun a => aeval y (u a))]
    congr 1
    ext x
    simp only [Set.mem_range, Set.mem_preimage, powMemMem]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩
    · rintro ⟨a, ha⟩; exact ⟨a, Subtype.ext ha⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range powMemMem)) A' := ⟨fun a => by
    have ha : a ∈ Algebra.adjoin k (Set.range powMemMem) := htop ▸ Algebra.mem_top
    exact isAlgebraic_algebraMap (⟨a, ha⟩ : Algebra.adjoin k (Set.range powMemMem))⟩
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k powMemMem (h2 ▸ h1)
  exact hb.1.map' (f := A'.val) Subtype.val_injective

theorem polynomialMemAdjoin_6 (A K L : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] (x : L) (hx : Algebra.adjoin K {x} = ⊤) (hAx : IsIntegral A x) (c : L)
    (hc : IsIntegral A c) :
    Polynomial.aeval x (Polynomial.derivative (minpoly A x)) * c ∈ Algebra.adjoin A {x} := by
  have hD := traceForm_dualSubmodule_adjoin A K hx hAx
  have hminImpl : minpoly K x = (minpoly A x).map (algebraMap A K) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' K hAx
  have hderImpl : Polynomial.aeval x (Polynomial.derivative (minpoly K x)) =
      Polynomial.aeval x (Polynomial.derivative (minpoly A x)) := by
    rw [hminImpl, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap]
  have hNeInProof : Polynomial.aeval x (Polynomial.derivative (minpoly K x)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable K x).aeval_derivative_ne_zero (minpoly.aeval K x)
  have hComputableGt : c ∈ (Algebra.traceForm K L).dualSubmodule (Subalgebra.toSubmodule (Algebra.adjoin A {x})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro b hb
    have hbiImpl : IsIntegral A b := by
      have h1 := Algebra.IsIntegral.adjoin (R := A) (S := ({x} : Set L)) (by simpa using hAx)
      exact (h1.isIntegral (⟨b, hb⟩ : Algebra.adjoin A {x})).map (Algebra.adjoin A {x}).val
    have hint : IsIntegral A (Algebra.trace K L (c * b)) := Algebra.isIntegral_trace (hc.mul hbiImpl)
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    rw [Algebra.traceForm_apply, ← ha]
    exact ⟨a, by simp [Algebra.algebraMap_eq_smul_one]⟩
  rw [hD] at hComputableGt
  obtain ⟨b, hb, hbc⟩ := Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.mp hComputableGt
  rw [← hderImpl, ← hbc, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hNeInProof, one_mul]
  exact hb
theorem polynomialMemAdjoin_3 [CharZero k] (s : Set Ω) (hA : IsIntegrallyClosed (Algebra.adjoin k s)) (t c : Ω)
    (ht : IsIntegral (Algebra.adjoin k s) t) (hc : IsIntegral (Algebra.adjoin k s) c)
    (hmem : c ∈ IntermediateField.adjoin (IntermediateField.adjoin k s) {t}) :
    Polynomial.aeval t (Polynomial.derivative (minpoly (Algebra.adjoin k s) t)) * c ∈
      Algebra.adjoin (Algebra.adjoin k s) {t} := by
  have hIntermediateFieldIdentity_23 := IntermediateField.algebra_adjoin_le_adjoin k s
  have hdivImpl : ∀ z ∈ IntermediateField.adjoin k s, ∃ r ∈ Algebra.adjoin k s, ∃ q ∈ Algebra.adjoin k s, z = r / q :=
    fun z hz => IntermediateField.mem_adjoin_iff_div.1 hz
  generalize Algebra.adjoin k s = A at *
  generalize IntermediateField.adjoin k s = K at *
  have := hA
  let φ : A →+* K :=
    { toFun := fun a => ⟨a.1, hIntermediateFieldIdentity_23 a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let _ : Algebra A K := φ.toAlgebra
  have : IsScalarTower A K Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective A K).2
    (fun a b h => Subtype.ext (congrArg Subtype.val h :))
  have : IsFractionRing A K := IsFractionRing.of_field A K (fun z => by
    obtain ⟨r, hr, q, hq, hz⟩ := hdivImpl z.1 z.2
    refine ⟨⟨r, hr⟩, ⟨q, hq⟩, Subtype.ext ?_⟩
    simp only [IntermediateField.coe_div]
    exact hz)
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have htKImpl : IsIntegral K t := ht.tower_top
  let L := IntermediateField.adjoin K {t}
  have : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional htKImpl
  let _ : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower A L Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsSeparable K L := inferInstance
  let f : L →ₐ[A] Ω := IsScalarTower.toAlgHom A L Ω
  have hf : Function.Injective f := Subtype.val_injective
  let x : L := IntermediateField.AdjoinSimple.gen K t
  have hfx : f x = t := rfl
  have hx : Algebra.adjoin K {x} = ⊤ := (IntermediateField.adjoin.powerBasis htKImpl).adjoin_gen_eq_top
  have hAx : IsIntegral A x := (isIntegral_algHom_iff f hf).1 ht
  let c' : L := ⟨c, hmem⟩
  have hfc : f c' = c := rfl
  have hc' : IsIntegral A c' := (isIntegral_algHom_iff f hf).1 hc
  have key := polynomialMemAdjoin_6 A K L x hx hAx c' hc'
  rw [Algebra.adjoin_singleton_eq_range_aeval] at key
  obtain ⟨q, hq⟩ := key
  change Polynomial.aeval x q = _ at hq
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  refine ⟨q, ?_⟩
  change Polynomial.aeval t q = _
  have h2 := congrArg f hq
  rw [map_mul, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, ← minpoly.algHom_eq f hf x,
    hfx, hfc] at h2
  exact h2

theorem polynomialEqMvPolynomial_15 (m : ℕ) (B : Type) [CommRing B] [Algebra k B] (f : MvPolynomial (Fin m) k ≃ₐ[k] B)
    (p : Polynomial (MvPolynomial (Fin m) k)) :
    Polynomial.mapAlgEquiv f p = p.map (f : MvPolynomial (Fin m) k →+* B) := by
  simp [Polynomial.mapAlgEquiv]
theorem optionEquivLeftEqPolynomial_6 (m : ℕ) (B : Type) [CommRing B] [Algebra k B] (f : MvPolynomial (Fin m) k ≃ₐ[k] B)
    (P : MvPolynomial (Option (Fin m)) k) :
    ((optionEquivLeft k (Fin m)).trans (Polynomial.mapAlgEquiv f)) (pderiv none P) =
      Polynomial.derivative (((optionEquivLeft k (Fin m)).trans (Polynomial.mapAlgEquiv f)) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp only [map_add, Polynomial.derivative_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p o hp =>
    rw [Derivation.leibniz, map_add, map_mul, Polynomial.derivative_mul, ← hp]
    rcases o with _ | i
    · simp [optionEquivLeft_X_none, pderiv_X, mul_comm, add_comm]
    · simp [optionEquivLeft_X_some, pderiv_X, mul_comm]
theorem optionEquivLeftPolynomial_2 (m : ℕ) (B : Type) [CommRing B] [Algebra k B] (f : MvPolynomial (Fin m) k ≃ₐ[k] B)
    (p : Polynomial B) (hp : p.Monic) :
    (optionEquivLeft k (Fin m) (((optionEquivLeft k (Fin m)).trans (Polynomial.mapAlgEquiv f)).symm p)).Monic := by
  rw [AlgEquiv.symm_trans_apply, AlgEquiv.apply_symm_apply]
  have : (Polynomial.mapAlgEquiv f).symm p = p.map (f.symm : B →+* MvPolynomial (Fin m) k) := by
    simp [Polynomial.mapAlgEquiv]
  rw [this]
  exact hp.map _
theorem aevalEqPolynomial_29 (S : TwoLeIdealMvPolynomialTrdegData k) (y : S.ι → Ω) (u : Fin S.n → S.R)
    (hind : AlgebraicIndependent k (fun a => aeval y (u a))) (θ : S.R) (P : MvPolynomial (Option (Fin S.n)) k) :
    aeval y (aeval (fun o => Option.elim o θ u) P) =
      Polynomial.aeval (aeval y θ) (((optionEquivLeft k (Fin S.n)).trans (Polynomial.mapAlgEquiv hind.aevalEquiv)) P) := by
  have h : (aeval y).comp (aeval (fun o => Option.elim o θ u)) =
      ((Polynomial.aeval (aeval y θ)).restrictScalars k).comp
        ((optionEquivLeft k (Fin S.n)).trans (Polynomial.mapAlgEquiv hind.aevalEquiv)).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro o
    rcases o with _ | a
    · simp [optionEquivLeft_X_none]
    · have e1 : ((optionEquivLeft k (Fin S.n)).trans (Polynomial.mapAlgEquiv hind.aevalEquiv)) (X (some a)) =
          Polynomial.C (hind.aevalEquiv (X a)) := by
        rw [AlgEquiv.trans_apply, optionEquivLeft_X_some, polynomialEqMvPolynomial_15, Polynomial.map_C]
        rfl
      have e2 := hind.algebraMap_aevalEquiv (X a)
      rw [aeval_X] at e2
      simp only [AlgHom.comp_apply, aeval_X, Option.elim_some, AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom]
      rw [e1, Polynomial.aeval_C, e2]
  exact congrArg (fun g => g P) h
theorem existsEtaleCoordinates [CharZero k] (S : TwoLeIdealMvPolynomialTrdegData k) {y : S.ι → Ω} (hy : S.GeneralPositionImpl y) (u : Fin S.n → S.R) (θ : S.R)
    (hi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => aeval y (u a))) (y i))
    (hθ : adjoin k (Set.range fun a => aeval y (u a)) ⊔ k⟮aeval y θ⟯ = S.detIdentity_2 y) : ∃ Δ N, EtaleCoordinates S.I u θ Δ N := by
  classical
  have hind := algebraicIndependentGtAeval_3 S y hy u hi
  set A' := Algebra.adjoin k (Set.range fun a => aeval y (u a)) with hA'
  have hic : IsIntegrallyClosed A' := IsIntegrallyClosed.of_equiv hind.aevalEquiv.toRingEquiv
  set e := (optionEquivLeft k (Fin S.n)).trans (Polynomial.mapAlgEquiv hind.aevalEquiv) with he
  set t := aeval y θ with adicAbvAddLeMax_2
  have hI : ∀ P : S.R, P ∈ S.I ↔ aeval y P = 0 := by
    intro P; rw [← hy]; exact RingHom.mem_ker
  have hint : ∀ P : S.R, IsIntegral A' (aeval y P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, IsScalarTower.algebraMap_apply k A' Ω]
      exact isIntegral_algebraMap
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp => rw [map_mul, aeval_X]; exact hp.mul (hi i)
  have ht : IsIntegral A' t := hint θ
  set m := minpoly A' t with hm
  have hme : e (e.symm m) = m := e.apply_symm_apply m
  refine ⟨aeval (fun o => Option.elim o θ u) (pderiv none (e.symm m)), (e.symm m).degreeOf none,
    ⟨⟨e.symm m, ?_, optionEquivLeftPolynomial_2 S.n A' hind.aevalEquiv m (minpoly.monic ht), rfl, ?_, by simp⟩, ?_, ?_, ?_⟩⟩
  · rw [← MulEquiv.irreducible_iff e, hme]
    exact minpoly.irreducible ht
  · intro P
    rw [hI, aevalEqPolynomial_29 S y u hind θ P, minpoly.isIntegrallyClosed_dvd_iff ht]
    have hRangeNotMem := map_dvd_iff e (a := e.symm m) (b := P)
    rw [hme] at hRangeNotMem
    exact hRangeNotMem
  · have hΔ : aeval y (aeval (fun o => Option.elim o θ u) (pderiv none (e.symm m))) =
        Polynomial.aeval t (Polynomial.derivative m) := by
      rw [aevalEqPolynomial_29 S y u hind θ, optionEquivLeftEqPolynomial_6 S.n A' hind.aevalEquiv, ← he, hme]
    rw [hI, hΔ]
    intro h0
    have hdvd : m ∣ Polynomial.derivative m := minpoly.isIntegrallyClosed_dvd ht h0
    have hpos : 0 < m.natDegree := minpoly.natDegree_pos ht
    have hz : Polynomial.derivative m = 0 :=
      Polynomial.eq_zero_of_dvd_of_natDegree_lt hdvd (Polynomial.natDegree_derivative_lt hpos.ne')
    have : CharZero A' := charZero_of_injective_algebraMap (algebraMap k A').injective
    have := Polynomial.derivative_eq_zero.mp hz
    omega
  · intro i
    refine ⟨e.symm (minpoly A' (y i)), optionEquivLeftPolynomial_2 S.n A' hind.aevalEquiv _ (minpoly.monic (hi i)), ?_⟩
    rw [hI, aevalEqPolynomial_29 S y u hind (X i), ← he, e.apply_symm_apply, aeval_X]
    exact minpoly.aeval _ _
  · intro i
    have hmem : y i ∈ IntermediateField.adjoin (IntermediateField.adjoin k (Set.range fun a => aeval y (u a))) {t} := by
      have h1 : y i ∈ S.detIdentity_2 y := IntermediateField.subset_adjoin k _ ⟨i, rfl⟩
      rw [← hθ] at h1
      have h2 : IntermediateField.adjoin k (Set.range fun a => aeval y (u a)) ⊔ k⟮t⟯ ≤
          (IntermediateField.adjoin (IntermediateField.adjoin k (Set.range fun a => aeval y (u a))) {t}).restrictScalars k := by
        refine sup_le ?_ ?_
        · intro x hx
          exact (IntermediateField.adjoin (IntermediateField.adjoin k (Set.range fun a => aeval y (u a))) {t}).algebraMap_mem
            (⟨x, hx⟩ : IntermediateField.adjoin k (Set.range fun a => aeval y (u a)))
        · rw [IntermediateField.adjoin_simple_le_iff]
          exact IntermediateField.mem_adjoin_simple_self _ t
      exact h2 h1
    have hd := polynomialMemAdjoin_3 (Set.range fun a => aeval y (u a)) hic t (y i) ht (hi i) hmem
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hd
    obtain ⟨q, hq⟩ := hd
    refine ⟨e.symm q, ?_⟩
    rw [hI, map_sub, map_mul, aeval_X, aevalEqPolynomial_29 S y u hind θ, aevalEqPolynomial_29 S y u hind θ,
      optionEquivLeftEqPolynomial_6 S.n A' hind.aevalEquiv, ← he, hme, e.apply_symm_apply]
    rw [sub_eq_zero]
    exact hq.symm
theorem aevalEqFinsupp {τ R : Type} [CommRing R] (w : τ → ℕ) (c : R) (P : MvPolynomial τ R)
    (m : τ →₀ ℕ) : (aeval (fun i => C (c ^ w i) * X i) P).coeff m = c ^ Finsupp.weight w m * P.coeff m := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial n a =>
    have hprodImpl : (n.prod fun i e => (C (c ^ w i) * X i : MvPolynomial τ R) ^ e) =
        C (c ^ Finsupp.weight w n) * monomial n 1 := by
      simp only [mul_pow, Finsupp.prod_mul, ← map_pow]
      rw [monomial_eq, C_1, one_mul, ← map_finsuppProd]
      congr 2
      rw [Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_mul, smul_eq_mul, mul_comm]
    rw [aeval_monomial, hprodImpl, coeff_monomial, algebraMap_eq, ← mul_assoc, ← map_mul, coeff_C_mul,
      coeff_monomial]
    split_ifs with h
    · subst h; ring
    · simp
  | add p q hp hq => rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, hp, hq, mul_add]

theorem aevalEqPow_10 {τ R : Type} [CommRing R] (w : τ → ℕ) (c : R) (P : MvPolynomial τ R) (e : ℕ)
    (h : IsWeightedHomogeneous w P e) : aeval (fun i => C (c ^ w i) * X i) P = C (c ^ e) * P := by
  ext m
  rw [aevalEqFinsupp, coeff_C_mul]
  by_cases hm : P.coeff m = 0
  · simp [hm]
  · rw [h hm]

theorem isWeightedHomogeneous_22 {τ R : Type} [Field R] [CharZero R] (w : τ → ℕ) (P : MvPolynomial τ R) (e : ℕ)
    (h : aeval (fun i => C ((2 : R) ^ w i) * X i) P = C (2 ^ e) * P) : IsWeightedHomogeneous w P e := by
  intro m hm
  have h1 := congrArg (fun Q : MvPolynomial τ R => Q.coeff m) h
  rw [aevalEqFinsupp, coeff_C_mul] at h1
  have h2 : (2 : R) ^ Finsupp.weight w m = 2 ^ e := mul_right_cancel₀ hm h1
  have h3 : ((2 ^ Finsupp.weight w m : ℕ) : R) = ((2 ^ e : ℕ) : R) := by push_cast; exact h2
  exact Nat.pow_right_injective le_rfl (Nat.cast_injective h3)

theorem aevalIdentity_749 (S : TwoLeIdealMvPolynomialTrdegData k) {L : Type} [Field L] [Algebra k L] (l : ℕ) (P : S.R)
    (y : S.ι → L) : aeval y ((bind₁ S.F)^[l] P) = aeval (S.eNNRealIdentity^[l] y) P := by
  induction l generalizing P y with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply, ih, aeval_bind₁, Function.iterate_succ_apply']
    rfl

theorem bindIsHomogeneous_5 (S : EvenAevalIdentityValuationData k) (l : ℕ) (P : S.R) (e : ℕ) (hP : P.IsHomogeneous e) :
    ((bind₁ S.F)^[l] P).IsHomogeneous (S.d ^ l * e) := by
  induction l generalizing P e with
  | zero => simpa using hP
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    have h1 : (bind₁ S.F P).IsHomogeneous (S.d * e) := hP.aeval S.F S.isHomogeneousInProof
    have := ih _ _ h1
    rwa [pow_succ, mul_assoc]

theorem xMemO_12 {L : Type} [Field L] [Algebra k L] (A : Subalgebra k L) (x : L) :
    IsIntegral A x ↔ ∀ O : ValuationSubring L, (∀ a ∈ A, a ∈ O) → x ∈ O := by
  have h := iInf_valuationSubring_superset (K := L) (s := (A : Set L))
  have hc : Subring.closure (A : Set L) = A.toSubring := Subring.closure_eq A.toSubring
  rw [hc] at h
  have h2 : x ∈ (integralClosure A.toSubring L).toSubring ↔ _ := Iff.of_eq (congrArg (x ∈ ·) h.symm)
  rw [Subring.mem_iInf] at h2
  constructor
  · intro hx O hO
    exact h2.mp hx ⟨O, fun a ha => hO a ha⟩
  · intro H
    exact h2.mpr fun V => H V.1 fun a ha => V.2 ha

theorem inlMemO_2 (S : TwoLeIdealMvPolynomialTrdegData k) {L : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hO : Over k O) (z : S.ι → L) (hz : S.subringInProof_3 z) (h : ∀ a, S.eNNRealIdentity z (.inl a) ∈ O) : ∀ a, z (.inl a) ∈ O := by
  have hp := S.pole L z O hO hz
  have h1 : valueGroupInProof O (fun i => aeval z (S.F (.inl i))) ≤ 1 :=
    Finset.sup_le fun i _ => (O.valuation_le_one_iff _).mpr (h i)
  rw [max_eq_left h1] at hp
  have h2 : max 1 (valueGroupInProof O fun i => z (.inl i)) ≤ 1 := by
    have hle : max 1 (valueGroupInProof O fun i => z (.inl i)) ≤ max 1 (valueGroupInProof O fun i => z (.inl i)) ^ S.d :=
      le_self_pow (le_max_left _ _) (by have := S.two_le; omega)
    rw [← hp] at hle
    exact hle
  intro a
  rw [← O.valuation_le_one_iff]
  exact le_trans (Finset.le_sup (f := fun i => O.valuation (z (.inl i))) (Finset.mem_univ a))
    (le_trans (le_max_right _ _) h2)

theorem inlMemO (S : TwoLeIdealMvPolynomialTrdegData k) {L : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hO : Over k O) (l : ℕ) : ∀ y : S.ι → L, S.subringInProof_3 y → (∀ a, (S.eNNRealIdentity^[l] y) (.inl a) ∈ O) → ∀ a, y (.inl a) ∈ O := by
  induction l with
  | zero => intro y _ h; exact h
  | succ l ih =>
    intro y hy h
    apply inlMemO_2 S O hO y hy
    apply ih (S.eNNRealIdentity y) hy.eNNRealIdentity
    intro a
    rw [← Function.iterate_succ_apply]
    exact h a

theorem inrMemO_2 (S : TwoLeIdealMvPolynomialTrdegData k) {L : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hO : Over k O) (y : S.ι → L) (hy : S.subringInProof_3 y) (h : ∀ a, y (.inl a) ∈ O) (j : Fin S.M) : y (.inr j) ∈ O := by
  let A := Algebra.adjoin k (Set.range fun a => y (.inl a))
  have hint : IsIntegral A (y (.inr j)) := by
    obtain ⟨χ, hm, hχ⟩ := S.integral j
    let φ : MvPolynomial (Fin S.n) k →ₐ[k] A := aeval fun a => ⟨y (.inl a), Algebra.subset_adjoin ⟨a, rfl⟩⟩
    refine ⟨χ.map φ.toRingHom, hm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have key : (algebraMap A L).comp φ.toRingHom = (aeval (R := k) y).toRingHom.comp (rename Sum.inl).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [φ]
      · intro a; simp [φ]
    have hx : y (.inr j) = (aeval (R := k) y).toRingHom (X (.inr j)) := by simp
    rw [key, hx, ← Polynomial.hom_eval₂]
    exact RingHom.mem_ker.mp (hy hχ)
  let B : Subalgebra k L := { O.toSubring with algebraMap_mem' := hO }
  have hAB : A ≤ B := Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact h a)
  exact (xMemO_12 A _).mp hint O fun a ha => hAB ha

theorem oMembership_38 (S : TwoLeIdealMvPolynomialTrdegData k) {L : Type} [Field L] [Algebra k L] (l : ℕ) (y : S.ι → L) (hy : S.subringInProof_3 y)
    (O : ValuationSubring L) (hO : Over k O) (h : ∀ a, aeval y ((bind₁ S.F)^[l] (X (.inl a))) ∈ O) :
    ∀ i, y i ∈ O := by
  have h' : ∀ a, (S.eNNRealIdentity^[l] y) (.inl a) ∈ O := fun a => by
    have := h a
    rwa [aevalIdentity_749, aeval_X] at this
  have hl := inlMemO S O hO l y hy h'
  rintro (a | j)
  · exact hl a
  · exact inrMemO_2 S O hO y hy hl j

theorem algebraMapEqAdjoin_2 {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [Algebra.IsSeparable F E] (C : Set F) (hC : C.Infinite) {ι : Type} (y : ι → E) (s : Finset ι) :
    ∃ c : ι → F, (∀ i, c i ∈ C) ∧ F⟮∑ i ∈ s, algebraMap F E (c i) * y i⟯ = adjoin F (y '' s) := by
  classical
  have : Finite (IntermediateField F E) :=
    Field.finite_intermediateField_of_exists_primitive_element F E (Field.exists_primitive_element F E)
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨c0, hc0⟩ := hC.nonempty
    exact ⟨fun _ => c0, fun _ => hc0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨c, hcCImpl, hc⟩ := ih
    set γ := ∑ i ∈ s, algebraMap F E (c i) * y i with gcdInProof_6
    let f : C → IntermediateField F E := fun x => F⟮γ + algebraMap F E (x : F) * y a⟯
    have : Infinite C := hC.to_subtype
    obtain ⟨x, x', hNeInProof, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
    have hAevalEqRange : γ + algebraMap F E (x : F) * y a ∈ f x := mem_adjoin_simple_self F _
    have hAlgebraMapEqBy_52 : γ + algebraMap F E (x' : F) * y a ∈ f x := by
      rw [heq]; exact mem_adjoin_simple_self F _
    have hya : y a ∈ f x := by
      have hsub := sub_mem hAevalEqRange hAlgebraMapEqBy_52
      have e1 : (γ + algebraMap F E (x : F) * y a) - (γ + algebraMap F E (x' : F) * y a) =
          algebraMap F E ((x : F) - x') * y a := by rw [map_sub]; ring
      rw [e1] at hsub
      have hne' : ((x : F) - x') ≠ 0 := sub_ne_zero.mpr fun h => hNeInProof (Subtype.ext h)
      have := mul_mem ((f x).algebraMap_mem ((x : F) - x')⁻¹) hsub
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne', map_one, one_mul] at this
    have hγ : γ ∈ f x := by
      have := sub_mem hAevalEqRange (mul_mem ((f x).algebraMap_mem (x : F)) hya)
      simpa using this
    refine ⟨Function.update c a x, fun i => ?_, ?_⟩
    · by_cases h : i = a
      · subst h; simp [x.2]
      · simp [h, hcCImpl i]
    · rw [Finset.sum_insert ha, Function.update_self]
      have hs : ∑ i ∈ s, algebraMap F E (Function.update c a (x : F) i) * y i = γ :=
        Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]
      rw [hs, add_comm]
      change f x = _
      apply le_antisymm
      · rw [adjoin_simple_le_iff]
        apply add_mem
        · have : γ ∈ adjoin F (y '' s) := hc ▸ mem_adjoin_simple_self F γ
          exact adjoin.mono F _ _ (Set.image_mono (by simp)) this
        · exact mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin F _ ⟨a, by simp, rfl⟩)
      · rw [adjoin_le_iff]
        rintro _ ⟨i, hi, rfl⟩
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hi) with rfl | hi
        · exact hya
        · have h1 : y i ∈ adjoin F (y '' s) := subset_adjoin F _ ⟨i, hi, rfl⟩
          rw [← hc] at h1
          exact (adjoin_simple_le_iff.mpr hγ) h1

theorem isWeightedHomogeneousLtN {R : Type} [Field R] [CharZero R] {n : ℕ} (w : Option (Fin n) → ℕ)
    (hw : w none = 1) (χ : MvPolynomial (Option (Fin n)) R) (N : ℕ) (hirr : Irreducible χ)
    (hmonImpl : (optionEquivLeft R (Fin n) χ).Monic) (hdegImpl : χ.degreeOf none = N)
    (hdvd : χ ∣ aeval (fun o => C ((2 : R) ^ w o) * X o) χ) : IsWeightedHomogeneous w χ N ∧ 0 < N := by
  classical
  set p := optionEquivLeft R (Fin n) χ with hp
  have coprimeCard : p.natDegree = N := by rw [hp, natDegree_optionEquivLeft, hdegImpl]
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exfalso
      rw [h] at coprimeCard
      have hp1 := hmonImpl.natDegree_eq_zero.mp coprimeCard
      have h1 : χ = 1 := (optionEquivLeft R (Fin n)).injective (by rw [← hp, hp1, map_one])
      exact hirr.not_isUnit (h1 ▸ isUnit_one)
    · exact h
  set P := aeval (fun o => C ((2 : R) ^ w o) * X o) χ - C ((2 : R) ^ N) * χ with hP
  have hNatDegreeLeN : χ ∣ P := dvd_sub hdvd (dvd_mul_left _ _)
  have hcoefImpl : ∀ m : Option (Fin n) →₀ ℕ, N ≤ m none → P.coeff m = 0 := by
    intro m hm
    have e1 : P.coeff m = (2 : R) ^ Finsupp.weight w m * χ.coeff m - 2 ^ N * χ.coeff m := by
      rw [hP, MvPolynomial.coeff_sub, aevalEqFinsupp, coeff_C_mul]
    by_cases hc : χ.coeff m = 0
    · rw [e1, hc]; ring
    have hmem : m ∈ χ.support := mem_support_iff.mpr hc
    have hle := monomial_le_degreeOf none hmem
    have hmN : m none = N := le_antisymm (hdegImpl ▸ hle) hm
    have e2 : m = (Finsupp.some m).optionElim (m none) := by
      ext o; cases o <;> simp
    have hc' : (p.coeff (m none)).coeff (Finsupp.some m) ≠ 0 := by
      rw [hp, optionEquivLeft_coeff_coeff, ← e2]; exact hc
    rw [hmN, ← coprimeCard, hmonImpl.coeff_natDegree, coeff_one] at hc'
    have hs : 0 = Finsupp.some m := by
      by_contra h; simp [h] at hc'
    have hwt : Finsupp.weight w m = N := by
      rw [Finsupp.weight_eq_sum, Fintype.sum_option, hmN, hw]
      have : ∀ a : Fin n, m (some a) = 0 := fun a => by
        have := DFunLike.congr_fun hs a
        rw [Finsupp.some_apply] at this
        exact this.symm
      simp [this]
    rw [e1, hwt]; ring
  have hP0 : P = 0 := by
    by_contra hNeInProof
    obtain ⟨g, hg⟩ := hNatDegreeLeN
    have hg0 : g ≠ 0 := by rintro rfl; rw [mul_zero] at hg; exact hNeInProof hg
    have subringIdentity_58 : optionEquivLeft R (Fin n) g ≠ 0 :=
      (map_ne_zero_iff _ (optionEquivLeft R (Fin n)).injective).mpr hg0
    have h1 : (optionEquivLeft R (Fin n) P).natDegree = N + (optionEquivLeft R (Fin n) g).natDegree := by
      rw [hg, map_mul, ← hp, hmonImpl.natDegree_mul' subringIdentity_58, coprimeCard]
    have h2 : P.degreeOf none < N := (degreeOf_lt_iff hNpos).mpr fun m hm => by
      by_contra h
      exact (mem_support_iff.mp hm) (hcoefImpl m (not_lt.mp h))
    rw [natDegree_optionEquivLeft] at h1
    omega
  exact ⟨isWeightedHomogeneous_22 w χ N (sub_eq_zero.mp hP0), hNpos⟩

theorem exists_etaleChart [CharZero k] (S : EvenAevalIdentityValuationData k) (l : ℕ) : ∃ θ Δ N e,
    EtaleCoordinates S.I (fun a => (bind₁ S.F)^[l] (X (.inl a))) θ Δ N ∧ Δ.IsHomogeneous e := by
  classical
  obtain ⟨L, _, _, y, hy, htop⟩ := TwoLeIdealMvPolynomialTrdegData.appIdentity_2 S.toTwoLeIdealMvPolynomialTrdegData
  set u : Fin S.n → S.R := fun a => (bind₁ S.F)^[l] (X (.inl a)) with hu
  have hdiscInProof_2 : S.subringInProof_3 y := le_of_eq hy.symm
  have hO : ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → (∀ a, aeval y (u a) ∈ O) →
      ∀ i, y i ∈ O := fun O h1 h2 => oMembership_38 S.toTwoLeIdealMvPolynomialTrdegData l y hdiscInProof_2 O h1 h2
  have hi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => aeval y (u a))) (y i) := fun i =>
    (xMemO_12 _ _).mpr fun O hA =>
      hO O (fun c => hA _ (Subalgebra.algebraMap_mem _ c)) (fun a => hA _ (Algebra.subset_adjoin ⟨a, rfl⟩)) i
  set K : IntermediateField k L := IntermediateField.adjoin k (Set.range fun a => aeval y (u a)) with hK
  have hILeK : ∀ i, IsIntegral K (y i) := fun i =>
    (xMemO_12 K.toSubalgebra (y i)).mpr fun O hA =>
      hO O (fun c => hA _ (K.algebraMap_mem c)) (fun a => hA _ (IntermediateField.subset_adjoin k _ ⟨a, rfl⟩)) i
  have hIntermediateFieldEqTop_6 : IntermediateField.adjoin K (Set.range y) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin k (Set.range y) := by
      have h0 : S.detIdentity_2 y = ⊤ := htop
      rw [TwoLeIdealMvPolynomialTrdegData.detIdentity_2] at h0
      rw [h0]
      trivial
    have hle : IntermediateField.adjoin k (Set.range y) ≤
        (IntermediateField.adjoin K (Set.range y)).restrictScalars k :=
      IntermediateField.adjoin_le_iff.mpr fun z hz => IntermediateField.subset_adjoin K _ hz
    exact hle hx
  have : FiniteDimensional K L := by
    have h0 := IntermediateField.finiteDimensional_adjoin (K := K) (S := Set.range y)
      (fun x ⟨i, hi'⟩ => hi' ▸ hILeK i)
    rw [hIntermediateFieldEqTop_6] at h0
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : Algebra.IsSeparable K L := inferInstance
  have : Infinite k := Infinite.of_injective Nat.cast Nat.cast_injective
  obtain ⟨c, hcCImpl, hc⟩ := algebraMapEqAdjoin_2 (F := K) (E := L) (Set.range (algebraMap k K))
    (Set.infinite_range_of_injective (algebraMap k K).injective) y Finset.univ
  choose c0 hc0 using hcCImpl
  set θ : S.R := ∑ i, C (c0 i) * X i with eNNRealOfReal_14
  have hAevalEqAlgebraMap_6 : aeval y θ = ∑ i, algebraMap K L (c i) * y i := by
    rw [eNNRealOfReal_14, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, aeval_C, aeval_X, ← hc0 i]
    rfl
  have hθ : IntermediateField.adjoin k (Set.range fun a => aeval y (u a)) ⊔ k⟮aeval y θ⟯ = S.detIdentity_2 y := by
    have h1 : K⟮aeval y θ⟯ = ⊤ := by rw [hAevalEqAlgebraMap_6, hc, Finset.coe_univ, Set.image_univ, hIntermediateFieldEqTop_6]
    have h2 := congrArg (IntermediateField.restrictScalars k) h1
    rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_top,
      IntermediateField.adjoin_union, IntermediateField.adjoin_self] at h2
    rw [h2]
    exact htop.symm
  obtain ⟨Δ, N, hch⟩ := existsEtaleCoordinates S.toTwoLeIdealMvPolynomialTrdegData hy u θ hi hθ
  obtain ⟨χ, hirr, hmonImpl, hdegImpl, hdivImpl, hΔ⟩ := hch.out
  set ev : Option (Fin S.n) → S.R := fun o => Option.elim o θ u with logHeightLeFinrank
  set Δ' := aeval ev (pderiv none χ) with hValueNeZero_15
  have hch' : EtaleCoordinates S.I u θ Δ' N := by
    refine ⟨⟨χ, hirr, hmonImpl, hdegImpl, hdivImpl, by rw [sub_self]; exact S.I.zero_mem⟩, ?_, hch.int, ?_⟩
    · intro h
      apply hch.ne
      have h0 := S.I.add_mem hΔ h
      rwa [sub_add_cancel] at h0
    · intro i
      obtain ⟨Q, hQ⟩ := hch.mvPolynomialEqEval i
      refine ⟨Q, ?_⟩
      have h0 := S.I.sub_mem hQ (S.I.mul_mem_right (X i) hΔ)
      convert h0 using 1
      ring
  set D := S.d ^ l with hD
  have logHeightInProof_14 : θ.IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _
  have hUpperRightHomIdentity : ∀ a, (u a).IsHomogeneous D := fun a => by
    simpa using bindIsHomogeneous_5 S l (X (.inl a)) 1 (isHomogeneous_X _ _)
  let sc : S.ι → S.R := fun i => C ((2 : k) ^ (1 : S.ι → ℕ) i) * X i
  let w : Option (Fin S.n) → ℕ := fun o => Option.elim o 1 (fun _ => D)
  let sg : Option (Fin S.n) → MvPolynomial (Option (Fin S.n)) k := fun o => C ((2 : k) ^ w o) * X o
  have hcomm : ∀ Q : MvPolynomial (Option (Fin S.n)) k,
      aeval (R := k) sc (aeval (R := k) ev Q) = aeval (R := k) ev (aeval (R := k) sg Q) := by
    intro Q
    have h0 : (aeval (R := k) sc).comp (aeval (R := k) ev) = (aeval (R := k) ev).comp (aeval (R := k) sg) := by
      apply MvPolynomial.algHom_ext
      intro o
      simp only [AlgHom.comp_apply, aeval_X, sg, map_mul, aeval_C, algebraMap_eq]
      cases o with
      | none => exact aevalEqPow_10 1 2 θ 1 logHeightInProof_14
      | some a => exact aevalEqPow_10 1 2 (u a) D (hUpperRightHomIdentity a)
    exact DFunLike.congr_fun h0 Q
  have hsIImpl : ∀ P ∈ S.I, aeval sc P ∈ S.I := by
    intro P hP
    rw [← sum_homogeneousComponent P, map_sum]
    refine sum_mem fun j _ => ?_
    rw [aevalEqPow_10 1 2 _ j (homogeneousComponent_isHomogeneous j P)]
    exact Ideal.mul_mem_left _ _ (S.hom P hP j)
  have hdvd : χ ∣ aeval sg χ := by
    apply (hdivImpl _).mp
    have h0 := hsIImpl _ ((hdivImpl χ).mpr dvd_rfl)
    rw [hcomm] at h0
    exact h0
  obtain ⟨hWeightCorootEqZero, hNpos⟩ := isWeightedHomogeneousLtN w rfl χ N hirr hmonImpl hdegImpl hdvd
  have hDenLeH : IsWeightedHomogeneous w (pderiv none χ) (N - 1) := by
    intro m hm
    rw [coeff_pderiv] at hm
    have h1 : χ.coeff (m + Finsupp.single none 1) ≠ 0 := left_ne_zero_of_mul hm
    have h2 := hWeightCorootEqZero h1
    have hw1 : w none = 1 := rfl
    rw [map_add, Finsupp.weight_single, hw1, smul_eq_mul, mul_one] at h2
    omega
  have hsdImpl : aeval sg (pderiv none χ) = C ((2 : k) ^ (N - 1)) * pderiv none χ :=
    aevalEqPow_10 w 2 _ _ hDenLeH
  refine ⟨θ, Δ', N, N - 1, hch', ?_⟩
  apply isWeightedHomogeneous_22 1 Δ' (N - 1)
  show aeval (R := k) sc (aeval (R := k) ev (pderiv none χ)) = _
  rw [hcomm, hsdImpl, map_mul, aeval_C, algebraMap_eq]
theorem pIdentity_12 [CharZero k] (S : TwoLeIdealMvPolynomialTrdegData k) {D} (h : S.IsPrimeTrdegCondition D) : ∃ (u : Fin S.n → S.R) (θ Δ : S.R) (N : ℕ),
    EtaleCoordinates S.I u θ Δ N ∧ Δ ∉ D := by
  classical
  obtain ⟨Ω, _, _, _, y, hy⟩ := ValuationHeightToolkit.D.valuationIdentity_4 S.prime
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  obtain ⟨O, hc⟩ := ValuationHeightToolkit.D.isMaximalIffAlgebraMap y h.1 (hy.le.trans h.2.1)
  obtain ⟨u, θ, hi, hu⟩ := yIdentity_43 S h hy hc
  have hm : ∀ P : S.R, aeval y P ∈ S.detIdentity_2 y := fun P =>
    aevalMemA (S.detIdentity_2 y).toSubring (fun i => subset_adjoin k _ ⟨i, rfl⟩) fun _ => (S.detIdentity_2 y).algebraMap_mem _
  obtain ⟨Δ, N, hΔ⟩ := existsEtaleCoordinates S hy u θ hi (le_antisymm
    (sup_le (adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; exact hm _)) (adjoin_simple_le_iff.2 (hm _))) (adjoin_le_iff.2 (by
      rintro _ ⟨i, rfl⟩
      generalize hE : adjoin k (Set.range fun a => aeval y (u a)) ⊔ k⟮aeval y θ⟯ = E
      have h1 : ∀ a, aeval y (u a) ∈ E := fun a => (le_sup_left.trans hE.le) (subset_adjoin k _ ⟨a, rfl⟩)
      have h2 : aeval y θ ∈ E := (le_sup_right.trans hE.le) (mem_adjoin_simple_self k _)
      have h3 : IsAlgebraic E (y i) := IsAlgebraic.tower_top_of_subalgebra_le (B := E.toSubalgebra)
        (Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact h1 a)) (hi i).isAlgebraic
      obtain ⟨c, e⟩ := C.aevalEqU (y i) h3 fun τ => by
        have h4 : ∀ P : S.R, aeval y P ∈ E → aeval (τ ∘ y) P = aeval y P := fun P hP =>
          (aLeCard.aevalIdentity_27 (τ.restrictScalars k : Ω →ₐ[k] Ω) y P).trans (τ.commutes ⟨_, hP⟩)
        exact congrFun (hu (τ ∘ y) (hy.symm.trans (congrLeftCompAevalApplyEq (τ.restrictScalars k : Ω →ₐ[k] Ω) y).symm).le
          (fun a => h4 _ (h1 a)) (by simp [h4 _ h2])) i
      exact e ▸ c.2)))
  refine ⟨u, θ, Δ, N, hΔ, fun hD => ?_⟩
  obtain ⟨χ, -, h1, -, h2, h3⟩ := hΔ.out
  have h4 : ∀ P, aeval y (aeval (fun o => Option.elim o θ u) P) =
      aeval (fun o => Option.elim o (aeval y θ) fun a => aeval y (u a)) P := fun P =>
    (comp_aeval_apply _ _ P).trans (by congr 2; ext (_ | a) <;> rfl)
  have h5 := h1.map (aeval fun a => aeval y (u a) : _ →ₐ[k] Ω).toRingHom
  have h6Impl : aeval y Δ = _ := (sub_eq_zero.1 ((map_sub _ _ _).symm.trans (hy.ge h3))).trans ((h4 _).trans
    ((aevalEqOptionEquivLeft_9 _ _ χ).2.trans ((IsAlgClosed.splits _).eval_root_derivative h5 ((Polynomial.mem_roots h5.ne_zero).2
      ((aevalEqOptionEquivLeft_9 _ _ χ).1.symm.trans ((h4 χ).symm.trans (hy.ge ((h2 χ).2 dvd_rfl))))))))
  have h7 := (hc.2.2 Δ).1 hD
  rw [h6Impl, map_multiset_prod] at h7
  refine h7.not_ge (Multiset.one_le_prod_of_one_le fun b hb => ?_)
  obtain ⟨_, hb', rfl⟩ := Multiset.mem_map.1 hb
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hb'
  refine not_lt.1 fun hlt => hΔ.ne (hy.le (h6Impl.trans (Multiset.prod_eq_zero ?_)))
  suffices aeval y θ - r = 0 from this ▸ hb'
  have h8Impl := (aevalEqOptionEquivLeft_9 _ r χ).1.trans (Polynomial.isRoot_of_mem_roots (Multiset.mem_of_mem_erase hr))
  obtain ⟨ξ, hξ⟩ := aevalIdentity_273 (k := k) (y := fun o => Option.elim o (aeval y θ) fun a => aeval y (u a))
    (z := fun o => Option.elim o r fun a => aeval y (u a)) fun P hP => by
      obtain ⟨Q, rfl⟩ := (h2 P).1 (hy.le ((h4 P).trans hP))
      exact (map_mul _ _ _).trans (mul_eq_zero_of_left h8Impl _)
  obtain ⟨O₁, hO, φ, h9Impl, -⟩ := valuationIff_8 _ ξ
  have h10Impl : ∀ (a : Ω) (P : MvPolynomial (Option (Fin S.n)) k), aeval (fun o => Option.elim o (aeval y θ) fun a => aeval y (u a)) P = a → ∃ h : a ∈ O₁,
      φ ⟨a, h⟩ = aeval (fun o => Option.elim o r fun a => aeval y (u a)) P := by
    rintro _ P rfl
    exact ⟨hO ⟨P, rfl⟩, (h9Impl ⟨_, P, rfl⟩).trans (hξ P)⟩
  have h11Impl : ∀ i, y i ∈ O₁ := fun i => rMemV O₁ _
    (aLeCard.aevalMemAdjoin (fun c => (h10Impl _ _ (aeval_C _ c)).1) fun a => (h10Impl _ _ (aeval_X _ (some a))).1) (aevalMvPolynomial_6 _ (hi i))
  have h12 : ∀ (P : S.R) (Q : MvPolynomial (Option (Fin S.n)) k), aeval (fun o => Option.elim o (aeval y θ) fun a => aeval y (u a)) Q = aeval y P →
      aeval (fun i => φ ⟨y i, h11Impl i⟩) P = aeval (fun o => Option.elim o r fun a => aeval y (u a)) Q := fun P Q e => by
    obtain ⟨c, e'⟩ := aevalMembership_11 (O₁.subtype.prod φ).range (y := y) (fun i => ⟨⟨y i, h11Impl i⟩, rfl⟩) (P := P) fun α =>
      ⟨⟨_, (h10Impl _ _ (aeval_C _ (P.coeff α))).1⟩, Prod.ext rfl ((h10Impl _ _ (aeval_C _ (P.coeff α))).2.trans (aeval_C _ _))⟩
    exact (congrArg Prod.snd e').symm.trans ((congrArg φ (Subtype.ext (congrArg Prod.fst e'))).trans (h10Impl _ _ e).2)
  have h13 : aeval (fun i => φ ⟨y i, h11Impl i⟩) θ = r := (h12 θ _ (aeval_X _ none)).trans (aeval_X _ none)
  rw [← h13, hu _ (fun P hP => (h12 P 0 ((map_zero _).trans (hy.ge hP).symm)).trans (map_zero _))
    (fun a => (h12 _ _ (aeval_X _ (some a))).trans (aeval_X _ _)) (by rwa [h13]), sub_self]
theorem isIntegralInProof_174 {R₁ R₂ L : Type} [CommRing R₁] [CommRing R₂] [CommRing L] [Algebra R₁ L]
    [Algebra R₂ L] (φ : R₁ →+* R₂) (hφ : ∀ r, algebraMap R₂ L (φ r) = algebraMap R₁ L r) {x : L}
    (hx : IsIntegral R₁ x) : IsIntegral R₂ x := by
  obtain ⟨p, hm, hp⟩ := hx
  refine ⟨p.map φ, hm.map φ, ?_⟩
  rw [Polynomial.eval₂_map]
  have : (algebraMap R₂ L).comp φ = algebraMap R₁ L := RingHom.ext hφ
  rw [this]; exact hp

theorem isIntegralGtInl_3 (S : TwoLeIdealMvPolynomialTrdegData k) (L : Type) [CommRing L] [Algebra k L] (z : S.ι → L)
    (hz : ∀ P ∈ S.I, aeval z P = 0) (P : S.R) :
    IsIntegral (Algebra.adjoin k (Set.range fun i => z (Sum.inl i))) (aeval z P) := by
  set C := Algebra.adjoin k (Set.range fun i => z (Sum.inl i)) with hC
  have hgen : ∀ i, IsIntegral C (z i) := by
    intro i
    rcases i with i | j
    · exact isIntegral_algebraMap (R := C) (A := L) (x := ⟨z (Sum.inl i), Algebra.subset_adjoin ⟨i, rfl⟩⟩)
    · obtain ⟨χ, hm, hχ⟩ := S.integral j
      let φ : MvPolynomial (Fin S.n) k →+* C :=
        (aeval fun i => (⟨z (Sum.inl i), Algebra.subset_adjoin ⟨i, rfl⟩⟩ : C)).toRingHom
      refine ⟨χ.map φ, hm.map φ, ?_⟩
      rw [Polynomial.eval₂_map]
      have hc : (algebraMap C L).comp φ = (aeval (R := k) z).toRingHom.comp
          (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [φ]
        · intro i; simp [φ]
      have hx : z (Sum.inr j) = (aeval (R := k) z).toRingHom (X (Sum.inr j)) := by simp
      rw [hc, hx, ← Polynomial.hom_eval₂]
      exact hz _ hχ
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C, IsScalarTower.algebraMap_apply k C L]; exact isIntegral_algebraMap
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact hp.mul (hgen i)


theorem aevalMembership_25 {K : Type} [Field K] [Algebra k K] (v : PlaceImpl k K) {σ : Type} (s : σ → K)
    (hs : ∀ i, s i ∈ valuationSubringInProof_12 v) (P : MvPolynomial σ k) : aeval s P ∈ valuationSubringInProof_12 v := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using algebraMapMembership v a
  | add p q hp hq => simpa using (valuationSubringInProof_12 v).add_mem _ _ hp hq
  | mul_X p i hp => simpa using (valuationSubringInProof_12 v).mul_mem _ _ hp (hs i)

theorem polynomialIdentityEqIsLocalRing_11 {K : Type} [Field K] [Algebra k K] (v : PlaceImpl k K) (x : K) (hx : x ∈ valuationSubringInProof_12 v) :
    polynomialIdentity v x = IsLocalRing.residue (valuationSubringInProof_12 v) ⟨x, hx⟩ := by
  simp [polynomialIdentity, hx]

theorem aevalEqPolynomialIdentity_2 {K : Type} [Field K] [Algebra k K] (v : PlaceImpl k K) {σ : Type} (s : σ → K)
    (hs : ∀ i, s i ∈ valuationSubringInProof_12 v) (P : MvPolynomial σ k) :
    aeval (fun i => polynomialIdentity v (s i)) P = polynomialIdentity v (aeval s P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, polynomialIdentityEqIsLocalRing_11 v _ (algebraMapMembership v a)]
    rfl
  | add p q hp hq =>
    have hmp := aevalMembership_25 v s hs p
    have hmqImpl := aevalMembership_25 v s hs q
    rw [map_add, map_add, hp, hq, polynomialIdentityEqIsLocalRing_11 v _ hmp, polynomialIdentityEqIsLocalRing_11 v _ hmqImpl,
      polynomialIdentityEqIsLocalRing_11 v _ ((valuationSubringInProof_12 v).add_mem _ _ hmp hmqImpl), ← map_add]
    rfl
  | mul_X p i hp =>
    have hmp := aevalMembership_25 v s hs p
    rw [map_mul, map_mul, hp, aeval_X, aeval_X, polynomialIdentityEqIsLocalRing_11 v _ hmp,
      polynomialIdentityEqIsLocalRing_11 v _ (hs i),
      polynomialIdentityEqIsLocalRing_11 v _ ((valuationSubringInProof_12 v).mul_mem _ _ hmp (hs i)), ← map_mul]
    rfl


theorem valuationIff_54 {K : Type} [Field K] [Algebra k K] (v : PlaceImpl k K) (x : K) :
    (valuationSubringInProof_12 v).valuation x < 1 ↔ v.val x < 1 :=
  ((Valuation.isEquiv_valuation_valuationSubring v.val).lt_one_iff_lt_one).symm

theorem oneIdentity_237 {K : Type} [Field K] [Algebra k K] (v : PlaceImpl k K) (x : valuationSubringInProof_12 v)
    (h : IsLocalRing.residue (valuationSubringInProof_12 v) x ≠ 0) : v.val (x : K) = 1 := by
  have hx : v.val (x : K) ≤ 1 := x.2
  refine le_antisymm hx (not_lt.1 fun hlt => h ?_)
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, rfl⟩
  have h1 : ((u : valuationSubringInProof_12 v) : K) * ((u⁻¹ : (valuationSubringInProof_12 v)ˣ) : valuationSubringInProof_12 v) = 1 := by
    rw [← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]; rfl
  have h2 : v.val (((u⁻¹ : (valuationSubringInProof_12 v)ˣ) : valuationSubringInProof_12 v) : K) ≤ 1 := ((u⁻¹ : (valuationSubringInProof_12 v)ˣ) : valuationSubringInProof_12 v).2
  have h3 := congrArg v.val h1
  rw [map_mul, map_one] at h3
  have : v.val ((u : valuationSubringInProof_12 v) : K) * v.val (((u⁻¹ : (valuationSubringInProof_12 v)ˣ) : valuationSubringInProof_12 v) : K) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h2) hlt
  rw [h3] at this
  exact lt_irrefl _ this

theorem algebraicIndependentGtElim_7 {K : Type} [Field K] [Algebra k K] (v : PlaceImpl k K) {ι : Type} (x : ι → valuationSubringInProof_12 v)
    (hx : AlgebraicIndependent k fun i => IsLocalRing.residue (valuationSubringInProof_12 v) (x i)) :
    AlgebraicIndependent k fun o : Option ι => o.elim v.valuationIdentity_2 fun i => (x i : K) := by
  let φ : MvPolynomial ι k →+* valuationSubringInProof_12 v := eval₂Hom ((algebraMap k K).codRestrict (valuationSubringInProof_12 v) (algebraMapMembership v)) x
  have hA : ∀ Q : MvPolynomial ι k, ((φ Q : valuationSubringInProof_12 v) : K) = aeval (fun i => (x i : K)) Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add p q hp hq => rw [map_add, map_add, ← hp, ← hq]; rfl
    | mul_X p i hp =>
      rw [map_mul, map_mul, ← hp, aeval_X]
      exact congrArg₂ (· * ·) rfl (by simp [φ])
  have hB : ∀ Q : MvPolynomial ι k, IsLocalRing.residue (valuationSubringInProof_12 v) (φ Q) =
      aeval (fun i => IsLocalRing.residue (valuationSubringInProof_12 v) (x i)) Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp only [φ, coe_eval₂Hom, eval₂_C, aeval_C]; rfl
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, φ, eval₂Hom_X', aeval_X]
  have hC : ∀ y ∈ Algebra.adjoin k (Set.range fun i => (x i : K)), v.val y ≤ 1 ∧ (y ≠ 0 → v.val y = 1) := by
    intro y hy
    rw [Algebra.adjoin_range_eq_range_aeval] at hy
    obtain ⟨Q, rfl⟩ := hy
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← hA Q]
    refine ⟨(φ Q).2, fun hNeInProof => oneIdentity_237 v _ fun h0 => hNeInProof ?_⟩
    rw [hB] at h0
    rw [algebraicIndependent_iff.1 hx Q h0, map_zero]; rfl
  refine AlgebraicIndependent.option_iff.2 ⟨algebraicIndependent_iff.2 fun Q hQ => ?_, ?_⟩
  · apply algebraicIndependent_iff.1 hx Q
    rw [← hB, ← hA] at *
    have : φ Q = 0 := Subtype.ext hQ
    rw [this, map_zero]
  rw [transcendental_iff]
  have hu : v.val v.valuationIdentity_2 < 1 := by
    rw [v.valuationIdentityEqExp, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have hD : ∀ p : Polynomial (Algebra.adjoin k (Set.range fun i => (x i : K))),
      v.val (Polynomial.aeval v.valuationIdentity_2 p) ≤ 1 := by
    intro p
    rw [Polynomial.aeval_eq_sum_range]
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul, map_pow]
    exact mul_le_one' (hC _ (p.coeff i).2).1 (pow_le_one' hu.le _)
  have key : ∀ n, ∀ p : Polynomial (Algebra.adjoin k (Set.range fun i => (x i : K))),
      p.natDegree = n → Polynomial.aeval v.valuationIdentity_2 p = 0 → p = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro p hn hp
    by_contra hNeInProof
    have e := Polynomial.divX_mul_X_add p
    have hp' : Polynomial.aeval v.valuationIdentity_2 p =
        Polynomial.aeval v.valuationIdentity_2 p.divX * v.valuationIdentity_2 + ((p.coeff 0 : Algebra.adjoin k (Set.range fun i => (x i : K))) : K) := by
      conv_lhs => rw [← e]
      simp
    by_cases hc : p.coeff 0 = 0
    · have h0 : Polynomial.aeval v.valuationIdentity_2 p.divX = 0 := by
        rw [hp', hc] at hp
        simpa [v.valuationIdentityNeZero_2] using hp
      have hdegImpl : p.natDegree ≠ 0 := fun h =>
        hNeInProof (by rw [Polynomial.eq_C_of_natDegree_eq_zero h, hc, map_zero])
      have h2 := ih (p.natDegree - 1) (by omega) p.divX
        Polynomial.natDegree_divX_eq_natDegree_tsub_one h0
      apply hNeInProof
      rw [← e, h2, hc]
      simp
    · have hne0 : ((p.coeff 0 : Algebra.adjoin k (Set.range fun i => (x i : K))) : K) ≠ 0 :=
        fun h => hc (by exact_mod_cast h)
      have h1 := (hC _ (p.coeff 0).2).2 hne0
      have hlt : v.val (Polynomial.aeval v.valuationIdentity_2 p.divX * v.valuationIdentity_2) <
          v.val ((p.coeff 0 : Algebra.adjoin k (Set.range fun i => (x i : K))) : K) := by
        rw [h1, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hD _)) hu
      have h3 := congrArg v.val hp
      rw [hp', add_comm, v.val.map_add_eq_of_lt_left hlt, h1, map_zero] at h3
      exact one_ne_zero h3
  exact fun p hp => key _ p rfl hp

theorem trdegBound_25 {K : Type} [Field K] [Algebra k K] (v : PlaceImpl k K) : Algebra.trdeg k (MeasureSubgroupEquivCondition v) + 1 ≤ Algebra.trdeg k K := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k (MeasureSubgroupEquivCondition v)
  have hsurj : ∀ r : MeasureSubgroupEquivCondition v, ∃ y : valuationSubringInProof_12 v, IsLocalRing.residue (valuationSubringInProof_12 v) y = r :=
    IsLocalRing.residue_surjective
  choose x hx using hsurj
  have hi : AlgebraicIndependent k fun i : s => IsLocalRing.residue (valuationSubringInProof_12 v) (x i) := by
    have e : (fun i : s => IsLocalRing.residue (valuationSubringInProof_12 v) (x i)) = ((↑) : s → MeasureSubgroupEquivCondition v) := funext fun i => hx i
    rw [e]; exact hs.1
  have h := (algebraicIndependentGtElim_7 v (fun i : s => x i) hi).cardinalMk_le_trdeg
  rw [Cardinal.mk_option, hs.cardinalMk_eq_trdeg] at h
  exact h
theorem polynomialIdentityIff_12 {K : Type} [Field K] [Algebra k K] (v : PlaceImpl k K) (x : K) (hx : x ∈ valuationSubringInProof_12 v) :
    polynomialIdentity v x = 0 ↔ v.val x < 1 := by
  rw [polynomialIdentityEqIsLocalRing_11 v x hx, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  exact valuationIff_54 v x

open IntermediateField.algebraAdjoinAdjoin in
theorem trdegIdentity_47 {ι R : Type} [Field R] [Algebra k R] (f : ι → R) :
    Algebra.trdeg k (adjoin k (Set.range f)) =
      Algebra.trdeg k (MvPolynomial ι k ⧸ RingHom.ker (aeval f : MvPolynomial ι k →ₐ[k] R)) := by
  have h1 := trdeg_add_eq (A := adjoin k (Set.range f)) k (Algebra.adjoin k (Set.range f))
  rw [trdeg_eq_zero (R := Algebra.adjoin k (Set.range f)) (A := adjoin k (Set.range f)), add_zero] at h1
  rw [← h1, ((Ideal.quotientKerEquivRange (aeval f : MvPolynomial ι k →ₐ[k] R)).trans
    (Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval k f).symm)).trdeg_eq]

theorem trdegIdentity_12 (S : TwoLeIdealMvPolynomialTrdegData k) [S.I.IsPrime] : Algebra.trdeg k (S.R ⧸ S.I) = S.n := by
  set z : S.ι → S.R ⧸ S.I := fun i => Ideal.Quotient.mk S.I (X i) with hz
  have logHeightLeFinrank : ∀ P : S.R, aeval z P = Ideal.Quotient.mk S.I P := by
    intro P
    have : (aeval z : S.R →ₐ[k] S.R ⧸ S.I) = Ideal.Quotient.mkₐ k S.I := by
      apply MvPolynomial.algHom_ext; intro i; simp [z]
    rw [this]; rfl
  have hind : AlgebraicIndependent k fun i : Fin S.n => z (Sum.inl i) := by
    rw [algebraicIndependent_iff]
    intro P hP
    apply S.indep
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← logHeightLeFinrank, aeval_rename]
    exact hP
  have hint : Algebra.IsIntegral (Algebra.adjoin k (Set.range fun i => z (Sum.inl i))) (S.R ⧸ S.I) := by
    constructor
    intro x
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← logHeightLeFinrank]
    exact isIntegralGtInl_3 S _ z (fun P hP => by rw [logHeightLeFinrank]; exact Ideal.Quotient.eq_zero_iff_mem.2 hP) P
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun i => z (Sum.inl i))) (S.R ⧸ S.I) :=
    Algebra.IsIntegral.isAlgebraic
  apply le_antisymm
  · calc Algebra.trdeg k (S.R ⧸ S.I) ≤ Cardinal.mk (Set.range fun i : Fin S.n => z (Sum.inl i)) :=
        Algebra.IsAlgebraic.trdeg_le_cardinalMk k _
      _ ≤ Cardinal.mk (Fin S.n) := Cardinal.mk_range_le
      _ = S.n := Cardinal.mk_fin _
  · have := hind.cardinalMk_le_trdeg
    simpa using this

theorem trdegIdentity_33 (S : TwoLeIdealMvPolynomialTrdegData k) [S.I.IsPrime] :
    Algebra.trdeg k (FractionRing (S.R ⧸ S.I)) = S.n := by
  have : Algebra.IsAlgebraic (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  have : FaithfulSMul k (S.R ⧸ S.I) :=
    (faithfulSMul_iff_algebraMap_injective k _).mpr (algebraMap k _).injective
  have : FaithfulSMul (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsFractionRing.injective _ _)
  have h := trdeg_add_eq (A := FractionRing (S.R ⧸ S.I)) k (S.R ⧸ S.I)
  rw [trdeg_eq_zero (R := S.R ⧸ S.I) (A := FractionRing (S.R ⧸ S.I)), add_zero, trdegIdentity_12] at h
  exact h.symm

theorem integerToFun {K : Type} [Field K] [Algebra k K] (v : PlaceImpl k K) (B : Subalgebra k K)
    (hB : ∀ b ∈ B, v.WithTopCondition b 0) (x : K) (hx : IsIntegral B x) : v.WithTopCondition x 0 := by
  have hle : ∀ b ∈ B, b ∈ v.val.integer := fun b hb => v.valuationIff_10.1 (hB b hb)
  let φ : B →+* v.val.integer :=
    { toFun := fun b => ⟨b, hle b b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hx' : IsIntegral v.val.integer x := isIntegralInProof_174 φ (fun _ => rfl) hx
  exact v.valuationIff_10.2 ((Valuation.integer.integers v.val).mem_of_integral hx')

theorem aevalEqAlgebraMap_56 (S : TwoLeIdealMvPolynomialTrdegData k) [S.I.IsPrime] (P : S.R) :
    aeval (fun i => algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I (X i))) P =
      algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I P) := by
  have : (aeval (fun i => algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I (X i))) :
      S.R →ₐ[k] FractionRing (S.R ⧸ S.I)) =
      (IsScalarTower.toAlgHom k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))).comp (Ideal.Quotient.mkₐ k S.I) := by
    apply MvPolynomial.algHom_ext; intro i; simp
  rw [this]; rfl

theorem finiteDimensionalGtAlgebraMap (S : TwoLeIdealMvPolynomialTrdegData k) [S.I.IsPrime] :
    FiniteDimensional (adjoin k (Set.range fun i : Fin S.n =>
      algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I (X (Sum.inl i)))))
      (FractionRing (S.R ⧸ S.I)) := by
  set K := FractionRing (S.R ⧸ S.I)
  set y : S.ι → K := fun i => algebraMap (S.R ⧸ S.I) K (Ideal.Quotient.mk S.I (X i)) with hy
  have logHeightLeFinrank : ∀ P : S.R, aeval y P = algebraMap (S.R ⧸ S.I) K (Ideal.Quotient.mk S.I P) :=
    aevalEqAlgebraMap_56 S
  set E := adjoin k (Set.range fun i : Fin S.n => y (Sum.inl i)) with hE
  have hint : ∀ i, IsIntegral E (y i) := by
    intro i
    have h0 := isIntegralGtInl_3 S K y
      (fun P hP => by rw [logHeightLeFinrank, Ideal.Quotient.eq_zero_iff_mem.2 hP, map_zero]) (X i)
    rw [aeval_X] at h0
    have hle : ∀ b ∈ Algebra.adjoin k (Set.range fun i : Fin S.n => y (Sum.inl i)), b ∈ E := fun b hb =>
      algebra_adjoin_le_adjoin k _ hb
    let φ : Algebra.adjoin k (Set.range fun i : Fin S.n => y (Sum.inl i)) →+* E :=
      { toFun := fun b => ⟨b, hle b b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    exact isIntegralInProof_174 φ (fun _ => rfl) h0
  have hmem : ∀ P : S.R, aeval y P ∈ adjoin E (Set.range y) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C, IsScalarTower.algebraMap_apply k E K]
      exact IntermediateField.algebraMap_mem _ _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  have htop : adjoin E (Set.range y) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := S.R ⧸ S.I) x
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← logHeightLeFinrank, ← logHeightLeFinrank]
    exact div_mem (hmem P) (hmem Q)
  have hfd : FiniteDimensional E (adjoin E (Set.range y)) :=
    IntermediateField.finiteDimensional_adjoin (fun x hx => by obtain ⟨i, rfl⟩ := hx; exact hint i)
  rw [htop] at hfd
  exact (IntermediateField.topEquiv (F := E) (E := K)).toLinearEquiv.finiteDimensional

theorem aevalInProof_38 (S : TwoLeIdealMvPolynomialTrdegData k) {f g : S.R} (h : ∀ D, S.IsPrimeTrdegCondition D → f ∈ D → g ∉ D) (a r : S.R)
    (K : Type) [Field K] [Algebra k K] (y : S.ι → K) (hI : ∀ P ∈ S.I, aeval y P = 0)
    (htrImpl : Algebra.trdeg k K = S.n) (hr : g * a - r * f ∈ S.I) (rEqZero : aeval y f ≠ 0) (v : PlaceImpl k K)
    (hvImpl : RangePolynomialIdentityCondition (fun i => y (Sum.inl i)) v) : v.WithTopCondition (aeval y a / aeval y f) 0 := by
  have hyv : ∀ i, v.WithTopCondition (y i) 0 := by
    intro i
    have h0 := isIntegralGtInl_3 S K y hI (X i)
    rw [aeval_X] at h0
    refine integerToFun v _ (fun b hb => ?_) _ h0
    rw [Algebra.adjoin_range_eq_range_aeval] at hb
    obtain ⟨Q, rfl⟩ := hb
    exact PlaceImpl.WithTopCondition.aeval (fun j => hvImpl.1 j) Q
  have hyP : ∀ P : S.R, v.WithTopCondition (aeval y P) 0 := fun P => PlaceImpl.WithTopCondition.aeval hyv P
  have hmem : ∀ i, y i ∈ valuationSubringInProof_12 v := fun i =>
    (Valuation.mem_valuationSubring_iff _ _).2 (v.valuationIff_10.1 (hyv i))
  have hP : ∀ P, aeval y P ∈ valuationSubringInProof_12 v := aevalMembership_25 v y hmem
  set z : S.ι → MeasureSubgroupEquivCondition v := fun i => polynomialIdentity v (y i) with hz
  set D := RingHom.ker (aeval z : S.R →ₐ[k] MeasureSubgroupEquivCondition v) with denInProof_12
  have hD : ∀ P, P ∈ D ↔ v.val (aeval y P) < 1 := by
    intro P
    rw [RingHom.mem_ker]
    have := aevalEqPolynomialIdentity_2 v y hmem P
    rw [← polynomialIdentityIff_12 v _ (hP P), ← this]
  have hDiv : S.IsPrimeTrdegCondition D := by
    refine ⟨RingHom.ker_isPrime _, fun P qParamInProof_5 => (hD P).2 ?_, ?_⟩
    · rw [hI P qParamInProof_5, map_zero]; exact zero_lt_one
    have hupImpl : Algebra.trdeg k (S.R ⧸ D) ≤ Algebra.trdeg k (MeasureSubgroupEquivCondition v) :=
      trdeg_le_of_injective (Ideal.kerLiftAlg (aeval z : S.R →ₐ[k] MeasureSubgroupEquivCondition v)) (Ideal.kerLiftAlg_injective _)
    have hres := trdegBound_25 v
    have hT := hvImpl.2
    have hQ : D.comap (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R) =
        RingHom.ker (aeval (fun i => polynomialIdentity v (y (Sum.inl i))) : MvPolynomial (Fin S.n) k →ₐ[k] MeasureSubgroupEquivCondition v) := by
      ext P
      rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]
      rfl
    have hlowImpl : algebraicIndependentEqZero k (Set.range fun i => polynomialIdentity v (y (Sum.inl i))) ≤ Algebra.trdeg k (S.R ⧸ D) := by
      unfold algebraicIndependentEqZero
      rw [trdegIdentity_47, ← hQ]
      exact trdeg_le_of_injective (Ideal.quotientMapₐ D (rename Sum.inl) le_rfl)
        (Ideal.quotientMap_injective' (H := le_rfl) le_rfl)
    rw [← htrImpl]
    apply le_antisymm
    · exact (add_le_add hupImpl le_rfl).trans hres
    · rw [← hT]; exact add_le_add hlowImpl le_rfl
  have hrel : aeval y g * aeval y a = aeval y r * aeval y f := by
    have := hI _ hr
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at this
    exact this
  rw [v.valuationIff_10]
  by_cases hlt : v.val (aeval y f) < 1
  · have hfDImpl : f ∈ D := (hD f).2 hlt
    have hg : ¬ v.val (aeval y g) < 1 := fun hh => h D hDiv hfDImpl ((hD g).2 hh)
    have hg1 : v.val (aeval y g) = 1 := le_antisymm (v.valuationIff_10.1 (hyP g)) (not_lt.1 hg)
    have hg0 : aeval y g ≠ 0 := by
      intro h0; rw [h0, map_zero] at hg1; exact zero_ne_one hg1
    have he : aeval y a / aeval y f = aeval y r / aeval y g := by
      rw [div_eq_div_iff rEqZero hg0]; linear_combination hrel
    rw [he, map_div₀, hg1, div_one]
    exact v.valuationIff_10.1 (hyP r)
  · have hf1 : v.val (aeval y f) = 1 := le_antisymm (v.valuationIff_10.1 (hyP f)) (not_lt.1 hlt)
    rw [map_div₀, hf1, div_one]
    exact v.valuationIff_10.1 (hyP a)
theorem aMemIdeal_4 (S : TwoLeIdealMvPolynomialTrdegData k) {f g : S.R} (hf : f ∉ S.I) (h : ∀ D, S.IsPrimeTrdegCondition D → f ∈ D → g ∉ D) (a : S.R)
    (ha : g * a ∈ S.I ⊔ Ideal.span {f}) : a ∈ S.I ⊔ Ideal.span {f} := by
  have : S.I.IsPrime := S.prime
  obtain ⟨i₀, hi₀, z₀, hz₀, hsum⟩ := Submodule.mem_sup.1 ha
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hz₀
  have hr : g * a - r * f ∈ S.I := by rw [← hsum]; simpa using hi₀
  have logHeightLeFinrank := aevalEqAlgebraMap_56 S
  have hzeroImpl : ∀ P, aeval (fun i => algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))
      (Ideal.Quotient.mk S.I (X i))) P = 0 ↔ P ∈ S.I := by
    intro P
    rw [logHeightLeFinrank, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]
  have hfd := finiteDimensionalGtAlgebraMap S
  have rEqZero := fun h0 => hf ((hzeroImpl f).1 h0)
  have hc := isIntegralAdjoin_10 (k := k) (fun i : Fin S.n => algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))
      (Ideal.Quotient.mk S.I (X (Sum.inl i)))) (fun v hvImpl => aevalInProof_38 S h a r _ _
      (fun P hP => (hzeroImpl P).2 hP) (trdegIdentity_33 S) hr rEqZero v hvImpl)
  let e := AlgEquiv.ofInjective (IsScalarTower.toAlgHom k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)))
    (IsFractionRing.injective _ _)
  have hle : ∀ b ∈ Algebra.adjoin k (Set.range fun i : Fin S.n => algebraMap (S.R ⧸ S.I)
      (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I (X (Sum.inl i)))),
      b ∈ (IsScalarTower.toAlgHom k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))).range := by
    intro b hb
    refine Algebra.adjoin_le ?_ hb
    rintro _ ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  let φ : Algebra.adjoin k (Set.range fun i : Fin S.n => algebraMap (S.R ⧸ S.I)
      (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I (X (Sum.inl i)))) →+* S.R ⧸ S.I :=
    e.symm.toRingHom.comp
      { toFun := fun b => ⟨b, hle b b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
  have key : ∀ w : (IsScalarTower.toAlgHom k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))).range,
      algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (e.symm w) = (w : FractionRing (S.R ⧸ S.I)) := by
    intro w
    have h2 : ((e (e.symm w)) : FractionRing (S.R ⧸ S.I)) =
        algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (e.symm w) := AlgEquiv.ofInjective_apply _ _ _
    rw [AlgEquiv.apply_symm_apply] at h2
    exact h2.symm
  have hφ : ∀ b, algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (φ b) = (b : FractionRing (S.R ⧸ S.I)) :=
    fun b => key ⟨b, hle b b.2⟩
  have hCNotMemAdjoin := isIntegralInProof_174 φ hφ hc
  have hn : IsIntegrallyClosed (S.R ⧸ S.I) := S.normal
  obtain ⟨q, hq⟩ := (IsIntegrallyClosed.isIntegral_iff (K := FractionRing (S.R ⧸ S.I))).1 hCNotMemAdjoin
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [← logHeightLeFinrank, eq_div_iff rEqZero] at hq
  have hQ : a - Q * f ∈ S.I := by
    rw [← hzeroImpl, map_sub, map_mul, hq, sub_self]
  exact Submodule.mem_sup.2 ⟨a - Q * f, hQ, Q * f, Ideal.mem_span_singleton'.2 ⟨Q, rfl⟩, by ring⟩

theorem aevalIdentity_790 {K : Type} [Field K] [Algebra k K] {n : ℕ} (D : Derivation k K K) (s : Fin n → K)
    (P : MvPolynomial (Fin n) k) : D (aeval s P) = ∑ b, aeval s (pderiv b P) * D (s b) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.aeval_C]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, Derivation.leibniz, pderiv_X, Pi.single_apply,
      map_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    simp only [apply_ite (aeval s), map_one, map_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    congr 1
    apply Finset.sum_congr rfl; intros; ring

theorem pderivLeTotalDegree_16 {n : ℕ} (β : MvPolynomial (Fin n) k) (a : Fin n) (h : pderiv a β ≠ 0) :
    (pderiv a β).totalDegree + 1 ≤ β.totalDegree := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, m ∈ (pderiv a β).support := by
    by_contra hc; push Not at hc; exact h (by ext m; simpa using hc m)
  have key : ∀ m ∈ (pderiv a β).support, (m.sum fun _ e => e) + 1 ≤ β.totalDegree := by
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    have h1 : m + Finsupp.single a 1 ∈ β.support := by
      rw [mem_support_iff]; intro h0; exact hm (by simp [h0])
    have := le_totalDegree h1
    rwa [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at this
  have : (pderiv a β).totalDegree ≤ β.totalDegree - 1 :=
    Finset.sup_le fun m hm => by have := key m hm; omega
  have := key m hm
  omega

theorem pderivEqZero_36 {n : ℕ} {β : MvPolynomial (Fin n) k} (hβ : Irreducible β) (a : Fin n)
    (h : β ∣ pderiv a β) : pderiv a β = 0 := by
  by_contra h0
  obtain ⟨r, hr⟩ := h
  have hr0 : r ≠ 0 := by rintro rfl; exact h0 (by simp [hr])
  have h1 := pderivLeTotalDegree_16 β a h0
  rw [hr, totalDegree_mul_of_isDomain hβ.ne_zero hr0] at h1
  omega

theorem valueEqZero_865 {n : ℕ} {β : MvPolynomial (Fin n) k} (h : ∀ a, pderiv a β = 0)
    (m : Fin n →₀ ℕ) (hm : m ∈ β.support) (i : Fin n) : ((m i : ℕ) : k) = 0 := by
  classical
  by_cases hi : m i = 0
  · simp [hi]
  have hm' : m = (m - Finsupp.single i 1) + Finsupp.single i 1 := by
    ext j
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [Finsupp.single_apply, Ne.symm hj]
  have h2 := coeff_pderiv (i := i) β (m - Finsupp.single i 1)
  rw [h i, ← hm'] at h2
  have h2' : β.coeff m * (((m - Finsupp.single i 1 : Fin n →₀ ℕ) i : ℕ) + 1 : k) = 0 := by rw [← h2]; simp
  rw [mem_support_iff] at hm
  have h3 : ((m - Finsupp.single i 1 : Fin n →₀ ℕ) i : k) + 1 = 0 := by
    rcases mul_eq_zero.1 h2' with h4 | h4
    · exact absurd h4 hm
    · exact h4
  have h5 : (m - Finsupp.single i 1 : Fin n →₀ ℕ) i + 1 = m i := by simp; omega
  rw [← h5]; push_cast; exact h3

theorem pderivDivisibility_8 {n : ℕ} {β : MvPolynomial (Fin n) k} (hβ : Irreducible β) : ∃ a, ¬ β ∣ pderiv a β := by
  classical
  by_contra hc
  push Not at hc
  have hz : ∀ a, pderiv a β = 0 := fun a => pderivEqZero_36 hβ a (hc a)
  have hexpImpl := valueEqZero_865 hz
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | hp
  · set p := ringChar k with hSpanIdentity
    have : Fact p.Prime := ⟨hp⟩
    have : CharP (MvPolynomial (Fin n) k) p :=
      charP_of_injective_algebraMap (MvPolynomial.C_injective (Fin n) k) p
    have hdvd : ∀ m ∈ β.support, ∀ i, p ∣ m i := fun m hm i =>
      (CharP.cast_eq_zero_iff k p _).1 (hexpImpl m hm i)
    let r : k → k := fun c => Classical.choose (IsAlgClosed.exists_pow_nat_eq c hp.pos)
    have hr : ∀ c, r c ^ p = c := fun c => Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq c hp.pos)
    let g : MvPolynomial (Fin n) k :=
      ∑ m ∈ β.support, monomial (Finsupp.mapRange (fun e => e / p) (by simp) m) (r (β.coeff m))
    have hg : g ^ p = β := by
      simp only [g]
      rw [sum_pow_char]
      conv_rhs => rw [← β.support_sum_monomial_coeff]
      apply Finset.sum_congr rfl
      intro m hm
      have hpmImpl : p • Finsupp.mapRange (fun e => e / p) (by simp) m = m := by
        ext i; simp [Nat.mul_div_cancel' (hdvd m hm i)]
      rw [monomial_pow, hr, hpmImpl]
    have hp2 : 2 ≤ p := hp.two_le
    have hsplit : β = g * g ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega), hg]
    rcases hβ.isUnit_or_isUnit hsplit with hu | hu
    · exact hβ.not_isUnit (hg ▸ hu.pow p)
    · have hu' : IsUnit g := (isUnit_pow_iff (by omega)).1 hu
      exact hβ.not_isUnit (hg ▸ hu'.pow p)
  · have : CharP k 0 := hp ▸ ringChar.charP k
    have hm0 : ∀ m ∈ β.support, m = 0 := by
      intro m hm; ext i
      exact Nat.eq_zero_of_zero_dvd ((CharP.cast_eq_zero_iff k 0 _).1 (hexpImpl m hm i))
    have hC : β = C (β.coeff 0) := by
      ext m
      rw [coeff_C]
      split_ifs with h0
      · rw [h0]
      · by_contra hNeInProof
        exact h0 (hm0 m (mem_support_iff.2 hNeInProof)).symm
    have hc0 : β.coeff 0 ≠ 0 := by
      intro h0; rw [h0, C_0] at hC; exact hβ.ne_zero hC
    exact hβ.not_isUnit (hC ▸ (isUnit_iff_ne_zero.2 hc0).map C)


theorem xMemAdjoin_9 {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    {x : K} (hx : x ∈ adjoin k (Set.range s)) (hi : IsIntegral (Algebra.adjoin k (Set.range s)) x) :
    x ∈ Algebra.adjoin k (Set.range s) := by
  classical
  have hle : Algebra.adjoin k (Set.range s) ≤ (adjoin k (Set.range s)).toSubalgebra :=
    algebra_adjoin_le_adjoin k (Set.range s)
  let _ : Algebra (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) :=
    (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have _ : IsScalarTower (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) K :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : FaithfulSMul (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (Subalgebra.inclusion_injective hle)
  have _ : IsFractionRing (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) := by
    refine IsFractionRing.of_field _ _ (fun z => ?_)
    obtain ⟨r, q, hrq⟩ := (mem_adjoin_range_iff k s z).1 z.2
    refine ⟨hs.aevalEquiv r, hs.aevalEquiv q, ?_⟩
    apply Subtype.ext
    rw [hrq, IntermediateField.coe_div]
    simp only [RingHom.algebraMap_toAlgebra]
    change _ = ((hs.aevalEquiv r : K)) / ((hs.aevalEquiv q : K))
    rw [← hs.algebraMap_aevalEquiv r, ← hs.algebraMap_aevalEquiv q]
    rfl
  have _ : UniqueFactorizationMonoid (Algebra.adjoin k (Set.range s)) :=
    (hs.aevalEquiv.toMulEquiv).uniqueFactorizationMonoid inferInstance
  have hi' : IsIntegral (Algebra.adjoin k (Set.range s)) (⟨x, hx⟩ : adjoin k (Set.range s)) := by
    rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) K)
      (algebraMap (adjoin k (Set.range s)) K).injective]
    exact hi
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi'
  have h2 : (y : K) = x := congrArg Subtype.val hy
  rw [← h2]
  exact y.2

theorem mvPolynomialAeval_57 {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K} {v : PlaceImpl k K}
    (hs0 : ∀ i, v.WithTopCondition (s i) 0) (a : Algebra.adjoin k (Set.range s)) : v.WithTopCondition (a : K) 0 := by
  obtain ⟨r, hr⟩ : (a : K) ∈ (MvPolynomial.aeval (R := k) s).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact a.2
  rw [← hr]
  exact PlaceImpl.WithTopCondition.aeval hs0 r

theorem adjoinRange_18 {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K} {v : PlaceImpl k K}
    (hs0 : ∀ i, v.WithTopCondition (s i) 0) {z : K} (hz : IsIntegral (Algebra.adjoin k (Set.range s)) z) : v.WithTopCondition z 0 := by
  have hA : ∀ a : Algebra.adjoin k (Set.range s), v.val (a : K) ≤ 1 := fun a =>
    v.valuationIff_10.1 (mvPolynomialAeval_57 hs0 a)
  let _ : Algebra (Algebra.adjoin k (Set.range s)) v.val.integer :=
    (RingHom.codRestrict (algebraMap (Algebra.adjoin k (Set.range s)) K) v.val.integer (fun a => hA a)).toAlgebra
  have _ : IsScalarTower (Algebra.adjoin k (Set.range s)) v.val.integer K :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h1 : IsIntegral v.val.integer z := hz.tower_top
  have h2 := Valuation.Integers.mem_of_integral (Valuation.integer.integers v.val) h1
  exact v.valuationIff_10.2 h2

theorem mvPolynomialAeval_65 {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K} {v : PlaceImpl k K}
    (hs0 : ∀ i, v.WithTopCondition (s i) 0) (D : Derivation k K K) (hD : ∀ j, v.WithTopCondition (D (s j)) 0) (a : Algebra.adjoin k (Set.range s)) :
    v.WithTopCondition (D (a : K)) 0 := by
  obtain ⟨r, hr⟩ : (a : K) ∈ (MvPolynomial.aeval (R := k) s).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact a.2
  have hr' : aeval s r = (a : K) := hr
  rw [← hr', aevalIdentity_790]
  apply PlaceImpl.WithTopCondition.mprInProof
  intro b _
  simpa using (PlaceImpl.WithTopCondition.aeval hs0 (pderiv b r)).mul (hD b)

theorem existsAdjoinRange_4 {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K] [Algebra.IsSeparable (adjoin k (Set.range s)) K] {v : PlaceImpl k K}
    (hvImpl : RangePolynomialIdentityCondition s v) (D : Derivation k K K) (hD : ∀ j, v.WithTopCondition (D (s j)) 0) :
    ∃ c : ℕ, ∀ g, v.WithTopCondition g 0 → v.WithTopCondition (D g) (-c) := by
  classical
  have hle : Algebra.adjoin k (Set.range s) ≤ (adjoin k (Set.range s)).toSubalgebra :=
    algebra_adjoin_le_adjoin k (Set.range s)
  let _ : Algebra (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) :=
    (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have _ : IsScalarTower (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) K :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : FaithfulSMul (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (Subalgebra.inclusion_injective hle)
  have _ : IsFractionRing (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) := by
    refine IsFractionRing.of_field _ _ (fun z => ?_)
    obtain ⟨r, q, hrq⟩ := (mem_adjoin_range_iff k s z).1 z.2
    refine ⟨hs.aevalEquiv r, hs.aevalEquiv q, ?_⟩
    apply Subtype.ext
    rw [hrq, IntermediateField.coe_div]
    simp only [RingHom.algebraMap_toAlgebra]
    change _ = ((hs.aevalEquiv r : K)) / ((hs.aevalEquiv q : K))
    rw [← hs.algebraMap_aevalEquiv r, ← hs.algebraMap_aevalEquiv q]
    rfl
  have _ : UniqueFactorizationMonoid (Algebra.adjoin k (Set.range s)) :=
    (hs.aevalEquiv.toMulEquiv).uniqueFactorizationMonoid inferInstance
  have _ : IsNoetherianRing (Algebra.adjoin k (Set.range s)) :=
    isNoetherianRing_of_ringEquiv _ hs.aevalEquiv.toRingEquiv
  have hfin : Module.Finite (Algebra.adjoin k (Set.range s)) (integralClosure (Algebra.adjoin k (Set.range s)) K) :=
    IsIntegralClosure.finite (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) K
      (integralClosure (Algebra.adjoin k (Set.range s)) K)
  obtain ⟨S, hS⟩ := hfin.fg_top
  let c : ℕ := ∑ z ∈ S, (-(v.valuationIdentity (D (z : K)))).toNat
  have hz : ∀ z ∈ S, v.WithTopCondition (D (z : K)) (-c) := by
    intro z hCoeffMemS
    rw [PlaceImpl.valuationIdentityIff_4]
    by_cases h0 : D (z : K) = 0
    · exact Or.inl h0
    · right
      have h1 : (-(v.valuationIdentity (D (z : K)))).toNat ≤ c :=
        Finset.single_le_sum (f := fun z : integralClosure (Algebra.adjoin k (Set.range s)) K =>
          (-(v.valuationIdentity (D (z : K)))).toNat) (fun _ _ => Nat.zero_le _) hCoeffMemS
      have h2 : -(v.valuationIdentity (D (z : K))) ≤ ((-(v.valuationIdentity (D (z : K)))).toNat : ℤ) := Int.self_le_toNat _
      omega
  have hint : ∀ b, IsIntegral (Algebra.adjoin k (Set.range s)) b → v.WithTopCondition (D b) (-c) := by
    intro b hb
    have hmem : (⟨b, hb⟩ : integralClosure (Algebra.adjoin k (Set.range s)) K) ∈
        Submodule.span (Algebra.adjoin k (Set.range s)) (S : Set _) := by
      rw [hS]; exact Submodule.mem_top
    obtain ⟨f, -, hf⟩ := (Submodule.mem_span_finset).1 hmem
    have hb' : b = ∑ z ∈ S, ((f z : Algebra.adjoin k (Set.range s)) : K) * (z : K) := by
      have := congrArg Subtype.val hf
      calc b = ((⟨b, hb⟩ : integralClosure (Algebra.adjoin k (Set.range s)) K) : K) := rfl
        _ = _ := by rw [← this]; simp [Algebra.smul_def]
    rw [hb', map_sum]
    apply PlaceImpl.WithTopCondition.mprInProof
    intro z hCoeffMemS
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    apply PlaceImpl.WithTopCondition.add
    · simpa using (mvPolynomialAeval_57 hvImpl.1 (f z)).mul (hz z hCoeffMemS)
    · have h3 := (adjoinRange_18 hvImpl.1 z.2).mul (mvPolynomialAeval_65 hvImpl.1 D hD (f z))
      exact h3.mono (by simp)
  refine ⟨c, fun g hg => ?_⟩
  obtain ⟨s', hgInProof_2, hMvPolynomialOptionEquivPolynomialAdjoin_6, hMvPolynomialOptionEquivPolynomialAdjoin_2⟩ := isIntegralIdentity s hvImpl hg
  have hFinitePlaceIdentity_2 : s' ≠ 0 := by
    intro h0; rw [h0, map_zero] at hgInProof_2; exact zero_ne_one hgInProof_2
  have key : s' * D g = D (s' * g) - g * D s' := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  have hgeImpl : v.WithTopCondition (s' * D g) (0 + -(c : ℤ)) := by
    rw [key, zero_add]
    apply PlaceImpl.WithTopCondition.intermediateFieldGt (hint _ hMvPolynomialOptionEquivPolynomialAdjoin_2)
    have := hg.mul (hint _ hMvPolynomialOptionEquivPolynomialAdjoin_6)
    simpa using this
  refine PlaceImpl.WithTopCondition.aInProof hgeImpl ?_
  rw [zero_add, PlaceImpl.algebraMapIff_3, hgInProof_2]
  exact lt_irrefl 1

theorem valuationIdentityIdentity_92 {K : Type} [Field K] [Algebra k K] {F : IntermediateField k K} {e : ℕ}
    {v : PlaceImpl k K} {v₀ : PlaceImpl k F} (h : AlgebraMapIntermediateFieldCondition F.val v v₀ e) (x : F) : v.valuationIdentity (x : K) = e * v₀.valuationIdentity x := h.2 x

theorem subtypeInProof_3 {K : Type} [Field K] [Algebra k K] {F : IntermediateField k K} {e : ℕ}
    {v : PlaceImpl k K} {v₀ : PlaceImpl k F} (h : AlgebraMapIntermediateFieldCondition F.val v v₀ e) {x : F} (hx : v.WithTopCondition (x : K) 0) : v₀.WithTopCondition x 0 := by
  by_cases h0 : x = 0
  · simp [h0]
  have hx0 : (x : K) ≠ 0 := fun h' => h0 (Subtype.ext h')
  rw [v.valuationIff_3 hx0, valuationIdentityIdentity_92 h] at hx
  rw [v₀.valuationIff_3 h0]
  have he : (0 : ℤ) < e := by exact_mod_cast h.1
  nlinarith

theorem aevalMemAdjoin_8 {K : Type} [Field K] [Algebra k K] {n : ℕ} (s : Fin n → K)
    (Q : MvPolynomial (Fin n) k) : aeval s Q ∈ adjoin k (Set.range s) := by
  have : aeval s Q ∈ Algebra.adjoin k (Set.range s) := by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨Q, rfl⟩
  exact IntermediateField.algebra_adjoin_le_adjoin k _ this

theorem aevalEqX {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K}
    (hs : AlgebraicIndependent k s) {x : adjoin k (Set.range s)}
    (hx : IsIntegral (Algebra.adjoin k (Set.range
      (fun i => (⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (Set.range s))))) x) :
    ∃ P : MvPolynomial (Fin n) k, aeval s P = x := by
  set t : Fin n → adjoin k (Set.range s) := fun i => ⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ with ht
  have hmapImpl : (Algebra.adjoin k (Set.range t)).map (adjoin k (Set.range s)).val = Algebra.adjoin k (Set.range s) := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]; rfl
  have hmem : ∀ a : Algebra.adjoin k (Set.range t),
      ((adjoin k (Set.range s)).val.toRingHom.comp (algebraMap (Algebra.adjoin k (Set.range t)) (adjoin k (Set.range s)))) a ∈ Algebra.adjoin k (Set.range s) := by
    intro a; rw [← hmapImpl]; exact Subalgebra.mem_map.2 ⟨a, a.2, rfl⟩
  have hi := IsIntegral.map_of_comp_eq (((adjoin k (Set.range s)).val.toRingHom.comp (algebraMap _ (adjoin k (Set.range s)))).codRestrict _ hmem)
    (adjoin k (Set.range s)).val.toRingHom (RingHom.ext fun a => rfl) hx
  have hx' := xMemAdjoin_9 hs (x := (x : K)) x.2 hi
  rw [Algebra.adjoin_range_eq_range_aeval] at hx'
  obtain ⟨P, hP⟩ := hx'
  exact ⟨P, hP⟩

theorem adjoinEqTop_29 {K : Type} [Field K] [Algebra k K] {n : ℕ} (s : Fin n → K) :
    adjoin k (Set.range (fun i => (⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (Set.range s)))) = ⊤ := by
  set t : Fin n → adjoin k (Set.range s) := fun i => ⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ with ht
  have hmapImpl : (adjoin k (Set.range t)).map (adjoin k (Set.range s)).val = adjoin k (Set.range s) := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]; rfl
  rw [eq_top_iff]
  intro x _
  have hx : (x : K) ∈ (adjoin k (Set.range t)).map (adjoin k (Set.range s)).val := by rw [hmapImpl]; exact x.2
  obtain ⟨y, hy, hyx⟩ := (IntermediateField.mem_map _).1 hx
  have : y = x := Subtype.ext hyx
  rw [← this]; exact hy

theorem finiteDimensionalGtSubsetAdjoin {K : Type} [Field K] [Algebra k K] {n : ℕ} (s : Fin n → K) :
    FiniteDimensional (adjoin k (Set.range (fun i => (⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (Set.range s)))))
      (adjoin k (Set.range s)) := by
  rw [adjoinEqTop_29 (k := k) s]
  have : Module.Free (⊤ : IntermediateField k (adjoin k (Set.range s))) (adjoin k (Set.range s)) :=
    Module.Free.of_divisionRing _ _
  exact Module.finite_of_finrank_pos (by rw [IntermediateField.finrank_top]; norm_num)

theorem subsetAdjoinGt {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K}
    [FiniteDimensional (adjoin k (Set.range s)) K] {v : PlaceImpl k K} (hvImpl : RangePolynomialIdentityCondition s v)
    {v₀ : PlaceImpl k (adjoin k (Set.range s))} (h : AlgebraMapIntermediateFieldCondition (adjoin k (Set.range s)).val v v₀ e) :
    RangePolynomialIdentityCondition (fun i => (⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (Set.range s))) v₀ := by
  set t : Fin n → adjoin k (Set.range s) := fun i => ⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ with ht
  refine ⟨fun i => subtypeInProof_3 h (hvImpl.1 i), ?_⟩
  obtain ⟨ψ, hψ⟩ := polynomialIdentityIdentity_15 _ h
  have htrImpl : algebraicIndependentEqZero k (Set.range fun i => polynomialIdentity v₀ (t i)) = algebraicIndependentEqZero k (Set.range fun i => polynomialIdentity v (s i)) := by
    unfold algebraicIndependentEqZero
    have hr : (Set.range fun i => polynomialIdentity v (s i)) = ψ '' Set.range (fun i => polynomialIdentity v₀ (t i)) := by
      rw [← Set.range_comp]; congr 1; funext i; simp only [Function.comp_apply, hψ]; rfl
    rw [hr, ← IntermediateField.adjoin_map]
    exact (IntermediateField.equivMap _ ψ).trdeg_eq
  rw [htrImpl, hvImpl.2, ← trdeg_add_eq k (adjoin k (Set.range s)) (A := K), trdeg_eq_zero (R := adjoin k (Set.range s)) (A := K), add_zero]

theorem aevalIdentity_502 {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K] {v : PlaceImpl k K} (hvImpl : RangePolynomialIdentityCondition s v) {v₀ : PlaceImpl k (adjoin k (Set.range s))}
    (h : AlgebraMapIntermediateFieldCondition (adjoin k (Set.range s)).val v v₀ e) {g : K} (hg : g ∈ adjoin k (Set.range s)) (hg0 : v.WithTopCondition g 0) :
    ∃ P Q : MvPolynomial (Fin n) k, v.val (aeval s Q) = 1 ∧ g = aeval s P / aeval s Q := by
  set t : Fin n → adjoin k (Set.range s) := fun i => ⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ with ht
  have hvt : RangePolynomialIdentityCondition t v₀ := subsetAdjoinGt hvImpl h
  have : FiniteDimensional (adjoin k (Set.range t)) (adjoin k (Set.range s)) := finiteDimensionalGtSubsetAdjoin (k := k) s
  have hDivNeZeroDistinct : v₀.WithTopCondition ⟨g, hg⟩ 0 := subtypeInProof_3 h hg0
  obtain ⟨s', hgInProof_2, hMvPolynomialOptionEquivPolynomialAdjoin_6, hMvPolynomialOptionEquivPolynomialAdjoin_2⟩ := isIntegralIdentity t hvt hDivNeZeroDistinct
  obtain ⟨Q, hQ⟩ := aevalEqX hs hMvPolynomialOptionEquivPolynomialAdjoin_6
  obtain ⟨P, hP⟩ := aevalEqX hs hMvPolynomialOptionEquivPolynomialAdjoin_2
  have hFinitePlaceIdentity_2 : s' ≠ 0 := by
    intro h0; rw [h0, map_zero] at hgInProof_2; exact zero_ne_one hgInProof_2
  have hSubtypeDistinct_10 : (s' : K) ≠ 0 := fun h' => hFinitePlaceIdentity_2 (Subtype.ext h')
  refine ⟨P, Q, ?_, ?_⟩
  · rw [hQ, v.aevalEqC hSubtypeDistinct_10, valuationIdentityIdentity_92 h]
    simp [PlaceImpl.valuationIdentity, hgInProof_2]
  · rw [hP, hQ]
    push_cast
    field_simp

theorem aevalNeZero_58 {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K}
    (hs : AlgebraicIndependent k s) {Q : MvPolynomial (Fin n) k} (hQ : Q ≠ 0) : aeval s Q ≠ 0 :=
  fun h0 => hQ (hs.eq_zero_of_aeval_eq_zero Q h0)

theorem valuationIdentityEqMul_3 {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K}
    (hs : AlgebraicIndependent k s) {v : PlaceImpl k K} (hvImpl : ∀ i, v.WithTopCondition (s i) 0) {v₀ : PlaceImpl k (adjoin k (Set.range s))}
    (h : AlgebraMapIntermediateFieldCondition (adjoin k (Set.range s)).val v v₀ e) {Q : MvPolynomial (Fin n) k} (hQ : Q ≠ 0) :
    ∃ m : ℕ, v.valuationIdentity (aeval s Q) = e * m := by
  have hNeInProof := aevalNeZero_58 hs hQ
  have hmem := aevalMemAdjoin_8 (k := k) s Q
  have h1 : v.valuationIdentity (aeval s Q) = e * v₀.valuationIdentity ⟨aeval s Q, hmem⟩ := valuationIdentityIdentity_92 h ⟨aeval s Q, hmem⟩
  have h2 : 0 ≤ v.valuationIdentity (aeval s Q) := (v.valuationIff_3 hNeInProof).1 (PlaceImpl.WithTopCondition.aeval hvImpl Q)
  have he : (0 : ℤ) < e := by exact_mod_cast h.1
  have h3 : 0 ≤ v₀.valuationIdentity ⟨aeval s Q, hmem⟩ := by nlinarith
  refine ⟨(v₀.valuationIdentity ⟨aeval s Q, hmem⟩).toNat, ?_⟩
  rw [h1, Int.toNat_of_nonneg h3]

theorem primeLtValuationIdentity {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K}
    (hs : AlgebraicIndependent k s) {v : PlaceImpl k K} (hvImpl : ∀ i, v.WithTopCondition (s i) 0) (P : MvPolynomial (Fin n) k) :
    P ≠ 0 → 0 < v.valuationIdentity (aeval s P) → ∃ β, Prime β ∧ β ∣ P ∧ 0 < v.valuationIdentity (aeval s β) := by
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact absurd rfl h
  | h₂ x hx =>
    intro _ hpos
    obtain ⟨u, rfl⟩ := hx
    have h1 : aeval s (u : MvPolynomial (Fin n) k) ≠ 0 := aevalNeZero_58 hs u.ne_zero
    have h2 : aeval s ((u⁻¹ : (MvPolynomial (Fin n) k)ˣ) : MvPolynomial (Fin n) k) ≠ 0 :=
      aevalNeZero_58 hs (u⁻¹).ne_zero
    have hu : aeval s (u : MvPolynomial (Fin n) k) * aeval s ((u⁻¹ : (MvPolynomial (Fin n) k)ˣ) : MvPolynomial (Fin n) k) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have h3 := congrArg v.valuationIdentity hu
    rw [v.orderIdentity_2 h1 h2, PlaceImpl.valuationIdentityIffExp] at h3
    have h4 := (v.valuationIff_3 h2).1 (PlaceImpl.WithTopCondition.aeval hvImpl _)
    omega
  | h₃ a p ha hp ih =>
    intro hpa hpos
    have hp0 := aevalNeZero_58 hs hp.ne_zero
    have ha0 := aevalNeZero_58 hs ha
    rw [map_mul, v.orderIdentity_2 hp0 ha0] at hpos
    by_cases hpp : 0 < v.valuationIdentity (aeval s p)
    · exact ⟨p, hp, dvd_mul_right p a, hpp⟩
    · have : 0 < v.valuationIdentity (aeval s a) := by omega
      obtain ⟨β, hβ, hABound_5, integerInProof_18⟩ := ih ha this
      exact ⟨β, hβ, dvd_mul_of_dvd_right hABound_5 p, integerInProof_18⟩

theorem aevalNeValuationIdentity_3 {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K] {v : PlaceImpl k K} (hvImpl : RangePolynomialIdentityCondition s v) {v₀ : PlaceImpl k (adjoin k (Set.range s))}
    (h : AlgebraMapIntermediateFieldCondition (adjoin k (Set.range s)).val v v₀ e) :
    ∃ (β : MvPolynomial (Fin n) k) (a : Fin n), aeval s β ≠ 0 ∧ v.valuationIdentity (aeval s β) = e ∧ v.val (aeval s (pderiv a β)) = 1 := by
  have he : (0 : ℤ) < e := by exact_mod_cast h.1
  have hu0 := v₀.valuationIdentityNeZero_2
  have hValuationIdentityNeSubtype : ((v₀.valuationIdentity_2 : adjoin k (Set.range s)) : K) ≠ 0 := fun h' => hu0 (Subtype.ext h')
  have hKMembership_3 : v.valuationIdentity ((v₀.valuationIdentity_2 : adjoin k (Set.range s)) : K) = e := by
    rw [valuationIdentityIdentity_92 h, PlaceImpl.valuationIdentityEqOne, mul_one]
  obtain ⟨P₀, Q₀, inrInProof_38, hPQ⟩ := aevalIdentity_502 hs hvImpl h (v₀.valuationIdentity_2).2
    ((v.valuationIff_3 hValuationIdentityNeSubtype).2 (by rw [hKMembership_3]; exact he.le))
  have hAevalNeMapZero : aeval s Q₀ ≠ 0 := by intro h0; rw [h0, map_zero] at inrInProof_38; exact zero_ne_one inrInProof_38
  have hValuationIdentityEqPlace_2 : v.valuationIdentity (aeval s Q₀) = 0 := by simp [PlaceImpl.valuationIdentity, inrInProof_38]
  have hAevalEqValuationIdentity : aeval s P₀ = ((v₀.valuationIdentity_2 : adjoin k (Set.range s)) : K) * aeval s Q₀ := by
    rw [hPQ]; field_simp
  have hValueNeZero_45 : aeval s P₀ ≠ 0 := by rw [hAevalEqValuationIdentity]; exact mul_ne_zero hValuationIdentityNeSubtype hAevalNeMapZero
  have hValuationIdentityEqAddZero : v.valuationIdentity (aeval s P₀) = e := by rw [hAevalEqValuationIdentity, v.orderIdentity_2 hValuationIdentityNeSubtype hAevalNeMapZero, hKMembership_3, hValuationIdentityEqPlace_2, add_zero]
  have hMvPolynomialOptionEquivPolynomial : P₀ ≠ 0 := by rintro rfl; simp at hValueNeZero_45
  obtain ⟨β, hβ, hSubalgebraEqUnfold, hExpPosIdentity⟩ := primeLtValuationIdentity hs hvImpl.1 P₀ hMvPolynomialOptionEquivPolynomial (by rw [hValuationIdentityEqAddZero]; exact he)
  have filterInProof_54 : aeval s β ≠ 0 := aevalNeZero_58 hs hβ.ne_zero
  obtain ⟨r, hr⟩ := hSubalgebraEqUnfold
  have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact hMvPolynomialOptionEquivPolynomial hr
  have hValueNonneg_54 := aevalNeZero_58 hs hr0
  have hValuationIdentity_6 : v.valuationIdentity (aeval s β) ≤ e := by
    have h1 : v.valuationIdentity (aeval s P₀) = v.valuationIdentity (aeval s β) + v.valuationIdentity (aeval s r) := by
      rw [hr, map_mul, v.orderIdentity_2 filterInProof_54 hValueNonneg_54]
    have h2 := (v.valuationIff_3 hValueNonneg_54).1 (PlaceImpl.WithTopCondition.aeval hvImpl.1 r)
    omega
  obtain ⟨m, hm⟩ := valuationIdentityEqMul_3 hs hvImpl.1 h hβ.ne_zero
  have hValuationIdentityIdentity_34 : v.valuationIdentity (aeval s β) = e := by
    rw [hm] at hExpPosIdentity hValuationIdentity_6 ⊢
    have hm1 : m = 1 := by
      rcases Nat.lt_or_ge m 2 with h2 | h2
      · interval_cases m
        · simp at hExpPosIdentity
        · rfl
      · have : (e : ℤ) * 2 ≤ e * m := by exact_mod_cast Nat.mul_le_mul_left e h2
        nlinarith
    subst hm1; simp
  have hdvd : ∀ Q, v.WithTopCondition (aeval s Q) 1 → β ∣ Q := by
    intro Q hQ
    by_cases hAevalGtElim : Q = 0
    · simp [hAevalGtElim]
    have hQne := aevalNeZero_58 hs hAevalGtElim
    obtain ⟨mvPolynomialInProof_5, hmqImpl⟩ := valuationIdentityEqMul_3 hs hvImpl.1 h hAevalGtElim
    have h1 : 1 ≤ v.valuationIdentity (aeval s Q) := (v.valuationIff_3 hQne).1 hQ
    have hQe : (e : ℤ) ≤ v.valuationIdentity (aeval s Q) := by
      rw [hmqImpl] at h1 ⊢
      have : 1 ≤ mvPolynomialInProof_5 := by
        rcases Nat.eq_zero_or_pos mvPolynomialInProof_5 with h0 | h0
        · subst h0; simp at h1
        · exact h0
      have : (e : ℤ) * 1 ≤ e * mvPolynomialInProof_5 := by exact_mod_cast Nat.mul_le_mul_left e this
      linarith
    have hymemImpl : aeval s Q / aeval s β ∈ adjoin k (Set.range s) :=
      div_mem (aevalMemAdjoin_8 (k := k) s Q) (aevalMemAdjoin_8 (k := k) s β)
    have hAevalEqBy_14 : v.WithTopCondition (aeval s Q / aeval s β) 0 := by
      rw [v.valuationIff_3 (div_ne_zero hQne filterInProof_54), v.valuationIdentityIdentity_2 hQne filterInProof_54]; omega
    obtain ⟨P', Q', hAevalIdentityHymem, hy⟩ := aevalIdentity_502 hs hvImpl h hymemImpl hAevalEqBy_14
    have hPolynomialIdentity_5 : aeval s Q' ≠ 0 := by intro h0; rw [h0, map_zero] at hAevalIdentityHymem; exact zero_ne_one hAevalIdentityHymem
    have heq : aeval s (Q * Q') = aeval s (β * P') := by
      rw [map_mul, map_mul]
      field_simp at hy
      linear_combination hy
    have heq' : Q * Q' = β * P' := (algebraicIndependent_iff_injective_aeval.1 hs) heq
    rcases hβ.dvd_or_dvd ⟨P', heq'⟩ with h' | h'
    · exact h'
    · exfalso
      obtain ⟨r', hr'⟩ := h'
      have hValueNonneg_55 : r' ≠ 0 := by
        rintro rfl; rw [mul_zero] at hr'; rw [hr', map_zero] at hPolynomialIdentity_5; exact hPolynomialIdentity_5 rfl
      have hMvPolynomialOptionEquivPolynomial_4 := aevalNeZero_58 hs hValueNonneg_55
      have h3 : v.valuationIdentity (aeval s Q') = v.valuationIdentity (aeval s β) + v.valuationIdentity (aeval s r') := by
        rw [hr', map_mul, v.orderIdentity_2 filterInProof_54 hMvPolynomialOptionEquivPolynomial_4]
      have hValuationIdentityEqPlace_3 : v.valuationIdentity (aeval s Q') = 0 := by simp [PlaceImpl.valuationIdentity, hAevalIdentityHymem]
      have h4 := (v.valuationIff_3 hMvPolynomialOptionEquivPolynomial_4).1 (PlaceImpl.WithTopCondition.aeval hvImpl.1 r')
      omega
  obtain ⟨a, ha⟩ := pderivDivisibility_8 hβ.irreducible
  refine ⟨β, a, filterInProof_54, hValuationIdentityIdentity_34, ?_⟩
  have h0 := PlaceImpl.WithTopCondition.aeval hvImpl.1 (pderiv a β)
  have h1 : ¬ v.WithTopCondition (aeval s (pderiv a β)) 1 := fun h' => ha (hdvd _ h')
  rw [PlaceImpl.valuationIff_10] at h0
  rw [PlaceImpl.algebraMapIff_3] at h1
  exact le_antisymm h0 (not_lt.1 h1)

theorem isSeparableInProof_5 {E L : Type} [Field E] [Field L] [Algebra E L] [FiniteDimensional E L]
    (hp : ∀ p : ℕ, p.Prime → (p : E) = 0 → Module.finrank E L < p) : Algebra.IsSeparable E L := by
  refine ⟨fun x => ?_⟩
  have hint : IsIntegral E x := IsIntegral.of_finite E x
  have hirr := minpoly.irreducible hint
  have hdegImpl : (minpoly E x).natDegree ≤ Module.finrank E L := minpoly.natDegree_le x
  have hpos : 0 < (minpoly E x).natDegree := minpoly.natDegree_pos hint
  obtain ⟨q, hq⟩ := CharP.exists E
  have := hq
  rcases CharP.char_is_prime_or_zero E q with hqp | hq0Impl
  · rcases Polynomial.separable_or q hirr with h | ⟨_, g, _, hg⟩
    · exact h
    · exfalso
      have h1 := hp q hqp (CharP.cast_eq_zero E q)
      have h2 : (minpoly E x).natDegree = g.natDegree * q := by rw [← hg, Polynomial.natDegree_expand]
      have hg0 : g.natDegree ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at h2
        omega
      have h3 : q ≤ g.natDegree * q := Nat.le_mul_of_pos_left q (Nat.pos_of_ne_zero hg0)
      omega
  · subst hq0Impl
    have := CharP.charP_to_charZero E
    exact hirr.separable

theorem derivationIdentity_102 {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K] [Algebra.IsSeparable (adjoin k (Set.range s)) K] :
    ∃ D : Fin n → Derivation k K K, ∀ a b, D a (s b) = if a = b then 1 else 0 := by
  classical
  let F := adjoin k (Set.range s)
  let t : Fin n → F := fun i => ⟨s i, subset_adjoin k _ (Set.mem_range_self i)⟩
  letI : Algebra (MvPolynomial (Fin n) k) F := (aeval t).toRingHom.toAlgebra
  letI : Algebra (MvPolynomial (Fin n) k) K := (aeval s).toRingHom.toAlgebra
  have hvalImpl : ∀ P : MvPolynomial (Fin n) k, ((aeval t P : F) : K) = aeval s P := by
    intro P
    have := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := k) t F.val) P
    simpa [t] using this
  have : IsScalarTower (MvPolynomial (Fin n) k) F K := IsScalarTower.of_algebraMap_eq (fun P => (hvalImpl P).symm)
  have : IsScalarTower k (MvPolynomial (Fin n) k) K := IsScalarTower.of_algebraMap_eq (fun c => ((aeval s).commutes c).symm)
  have hinj : Function.Injective (aeval s : MvPolynomial (Fin n) k →ₐ[k] K) :=
    (algebraicIndependent_iff_injective_aeval).mp hs
  have : FaithfulSMul (MvPolynomial (Fin n) k) F := by
    refine (faithfulSMul_iff_algebraMap_injective _ _).mpr fun P Q h => hinj ?_
    have h' := congrArg (fun z : F => (z : K)) h
    change ((aeval t P : F) : K) = ((aeval t Q : F) : K) at h'
    rwa [hvalImpl, hvalImpl] at h'
  have : IsFractionRing (MvPolynomial (Fin n) k) F := IsFractionRing.of_field (MvPolynomial (Fin n) k) F (fun z => by
    obtain ⟨r, q, h⟩ := (mem_adjoin_range_iff k s (z : K)).mp z.2
    refine ⟨r, q, Subtype.ext ?_⟩
    change (z : K) = ((aeval t r / aeval t q : F) : K)
    rw [IntermediateField.coe_div, hvalImpl, hvalImpl]
    exact h)
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) k) F :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := F) (nonZeroDivisors _)
  have : Algebra.FormallyEtale F K := Algebra.FormallyEtale.of_isSeparable F K
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) k) K := Algebra.FormallyEtale.comp _ F K
  have hbc := KaehlerDifferential.isBaseChange_of_formallyEtale k (MvPolynomial (Fin n) k) K
  refine ⟨fun a => KaehlerDifferential.linearMapEquivDerivation k K (hbc.lift
    ((KaehlerDifferential.linearMapEquivDerivation k (MvPolynomial (Fin n) k)).symm
      (MvPolynomial.mkDerivation k (fun i => if a = i then (1 : K) else 0)))), fun a b => ?_⟩
  have hsbImpl : s b = algebraMap (MvPolynomial (Fin n) k) K (X b) := by
    change s b = aeval s (X b)
    simp
  rw [hsbImpl]
  change hbc.lift _ (KaehlerDifferential.D k K (algebraMap (MvPolynomial (Fin n) k) K (X b))) = _
  rw [← KaehlerDifferential.map_D k k (MvPolynomial (Fin n) k) K, IsBaseChange.lift_eq]
  change Derivation.liftKaehlerDifferential _ (KaehlerDifferential.D k _ (X b)) = _
  rw [Derivation.liftKaehlerDifferential_comp_D, MvPolynomial.mkDerivation_X]

theorem polynomialIdentityLtFinrank {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K}
    [FiniteDimensional (adjoin k (Set.range s)) K]
    (hp : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank (adjoin k (Set.range s)) K < p) {v : PlaceImpl k K}
    {v₀ : PlaceImpl k (adjoin k (Set.range s))} (h : AlgebraMapIntermediateFieldCondition (adjoin k (Set.range s)).val v v₀ e) :
    ∃ ψ : MeasureSubgroupEquivCondition v₀ →ₐ[k] MeasureSubgroupEquivCondition v, (∀ a, ψ (polynomialIdentity v₀ a) = polynomialIdentity v ((adjoin k (Set.range s)).val a)) ∧ 0 < finrankLeMinpoly ψ ∧
      e * finrankLeMinpoly ψ ≤ Module.finrank (adjoin k (Set.range s)) K := by
  have hsep : Algebra.IsSeparable (adjoin k (Set.range s)) K := isSeparableInProof_5 fun p hpr hp0 => hp p hpr (by
    have : algebraMap k (adjoin k (Set.range s)) (p : k) = 0 := by rw [map_natCast]; exact hp0
    exact (map_eq_zero_iff _ (algebraMap k (adjoin k (Set.range s))).injective).1 this)
  have key : ∀ E : IntermediateField k K, E = adjoin k (Set.range s) →
      Algebra.IsSeparable E K ∧ Module.finrank E K = Module.finrank (adjoin k (Set.range s)) K := by
    rintro E rfl; exact ⟨hsep, rfl⟩
  obtain ⟨hsepImpl, hrk⟩ := key (adjoin k (Set.range s)).val.fieldRange (fieldRange_val _)
  have hpos : 0 < finrankLeMinpoly (adjoin k (Set.range s)).val := by
    unfold finrankLeMinpoly; rw [hrk]; exact Module.finrank_pos
  obtain ⟨S, eeImpl, rangeIdentity_3, hS1, hS2, frameInProof_2, mvPolynomialInProof_11⟩ := sumIdentity_102 (adjoin k (Set.range s)).val hpos v₀
  obtain ⟨hvSImpl, hee⟩ := (hS1 v e).1 h
  obtain ⟨ψ, hψ⟩ := polynomialIdentityIdentity_15 (adjoin k (Set.range s)).val h
  refine ⟨ψ, hψ, ?_, ?_⟩
  · rw [hS2 v hvSImpl ψ hψ]; exact frameInProof_2 v hvSImpl
  · rw [hS2 v hvSImpl ψ hψ, hee]
    have : eeImpl v * rangeIdentity_3 v ≤ ∑ w ∈ S, eeImpl w * rangeIdentity_3 w :=
      Finset.single_le_sum (f := fun w => eeImpl w * rangeIdentity_3 w) (fun _ _ => Nat.zero_le _) hvSImpl
    rw [mvPolynomialInProof_11] at this
    unfold finrankLeMinpoly at this; rw [hrk] at this; exact this

theorem valueNeZero_503 {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K}
    [FiniteDimensional (adjoin k (Set.range s)) K]
    (hp : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank (adjoin k (Set.range s)) K < p) {v : PlaceImpl k K}
    {v₀ : PlaceImpl k (adjoin k (Set.range s))} (h : AlgebraMapIntermediateFieldCondition (adjoin k (Set.range s)).val v v₀ e) : (e : k) ≠ 0 := by
  obtain ⟨ψ, -, hpos, hle⟩ := polynomialIdentityLtFinrank hp h
  have he : 0 < e := h.1
  have hle' : e ≤ Module.finrank (adjoin k (Set.range s)) K := le_trans (Nat.le_mul_of_pos_right e hpos) hle
  intro h0
  obtain ⟨p, hchar⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hpr | hp0
  · have hdvd : p ∣ e := (CharP.cast_eq_zero_iff k p e).1 h0
    have hlt := hp p hpr (CharP.cast_eq_zero k p)
    have := Nat.le_of_dvd he hdvd
    omega
  · subst hp0
    have : CharZero k := CharP.charP_to_charZero k
    exact (Nat.cast_ne_zero.2 he.ne') h0

theorem polynomialIdentityEqIsLocalRing_4 {K : Type} [Field K] [Algebra k K] (v : PlaceImpl k K) (y : valuationSubringInProof_12 v) :
    polynomialIdentity v (y : K) = IsLocalRing.residue (valuationSubringInProof_12 v) y := by
  simp [polynomialIdentity, y.2]

theorem iffValuationMemValuationSubringIff {K : Type} [Field K] [Algebra k K] (v : PlaceImpl k K) {g : K} :
    v.WithTopCondition g 0 ↔ g ∈ valuationSubringInProof_12 v := by
  rw [v.valuationIff_10, Valuation.mem_valuationSubring_iff]

theorem isUnitIff_22 {K : Type} [Field K] [Algebra k K] (v : PlaceImpl k K) (y : valuationSubringInProof_12 v) :
    IsUnit y ↔ v.val (y : K) = 1 := by
  have hy1 : v.val (y : K) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 y.2
  constructor
  · intro hu
    obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 hu
    have hw' : (y : K) * (w : K) = 1 := by
      have := congrArg (fun z : valuationSubringInProof_12 v => (z : K)) hw
      simpa using this
    have hw1 : v.val (w : K) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 w.2
    by_contra hNeInProof
    have hlt : v.val (y : K) < 1 := lt_of_le_of_ne hy1 hNeInProof
    have h2 : v.val (y : K) * v.val (w : K) ≤ v.val (y : K) * 1 := by gcongr
    rw [← map_mul, hw', map_one, mul_one] at h2
    exact absurd (lt_of_le_of_lt h2 hlt) (lt_irrefl _)
  · intro h1
    have hy0 : (y : K) ≠ 0 := by
      intro h0; rw [h0, map_zero] at h1; exact zero_ne_one h1
    have hmem : (y : K)⁻¹ ∈ valuationSubringInProof_12 v := by
      rw [Valuation.mem_valuationSubring_iff, map_inv₀, h1, inv_one]
    refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    simp [mul_inv_cancel₀ hy0]

theorem isLocalRingResidue_4 {K : Type} [Field K] [Algebra k K] (v : PlaceImpl k K) (y : valuationSubringInProof_12 v) :
    (IsLocalRing.residue (valuationSubringInProof_12 v) y = 0 → v.WithTopCondition (y : K) 1) ∧ (IsLocalRing.residue (valuationSubringInProof_12 v) y ≠ 0 → ¬ v.WithTopCondition (y : K) 1) := by
  have hy1 : v.val (y : K) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 y.2
  rw [v.algebraMapIff_3]
  constructor
  · intro h0
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      isUnitIff_22] at h0
    exact lt_of_le_of_ne hy1 h0
  · intro h0
    rw [Ne, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not,
      isUnitIff_22] at h0
    rw [h0]; exact lt_irrefl _

theorem subringClassEqEval {K : Type} [Field K] [Algebra k K] (v : PlaceImpl k K) (q : Polynomial (valuationSubringInProof_12 v))
    (x₀ : valuationSubringInProof_12 v) : (q.map (SubringClass.subtype (valuationSubringInProof_12 v))).eval (x₀ : K) = ((q.eval x₀ : valuationSubringInProof_12 v) : K) ∧
      IsLocalRing.residue (valuationSubringInProof_12 v) (q.eval x₀) =
        (q.map (IsLocalRing.residue (valuationSubringInProof_12 v))).eval (IsLocalRing.residue (valuationSubringInProof_12 v) x₀) := by
  constructor
  · have := Polynomial.eval₂_hom (p := q) (SubringClass.subtype (valuationSubringInProof_12 v)) x₀
    rw [Polynomial.eval_map]; exact this
  · rw [Polynomial.eval_map, Polynomial.eval₂_hom]

theorem eqOrNeValuationIdentity {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K} {v : PlaceImpl k K}
    {v₀ : PlaceImpl k (adjoin k (Set.range s))} (h : AlgebraMapIntermediateFieldCondition (adjoin k (Set.range s)).val v v₀ e) (a : adjoin k (Set.range s))
    (ha : v₀.WithTopCondition a 0) : v.WithTopCondition (a : K) 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  · have hK : (a : K) ≠ 0 := by simpa using ha0
    rw [v.valuationIff_3 hK]; rw [v₀.valuationIff_3 ha0] at ha
    have h2 : v.valuationIdentity (a : K) = e * v₀.valuationIdentity a := h.2 a
    rw [h2]; exact mul_nonneg (Nat.cast_nonneg e) ha

theorem mvPolynomialEqCoeff_39 {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K]
    (hp : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank (adjoin k (Set.range s)) K < p) {v : PlaceImpl k K} (hvImpl : RangePolynomialIdentityCondition s v)
    {v₀ : PlaceImpl k (adjoin k (Set.range s))} (h : AlgebraMapIntermediateFieldCondition (adjoin k (Set.range s)).val v v₀ e) (x : K) (hx : v.WithTopCondition x 0) :
    ∃ f : Polynomial K, (∀ i, ∃ P Q : MvPolynomial (Fin n) k, v.val (aeval s Q) = 1 ∧ f.coeff i = aeval s P / aeval s Q) ∧
      v.WithTopCondition (f.eval x) 1 ∧ ¬ v.WithTopCondition (f.derivative.eval x) 1 := by
  obtain ⟨ψ, hψ, hpos, hle⟩ := polynomialIdentityLtFinrank hp h
  have : FiniteDimensional ψ.fieldRange (MeasureSubgroupEquivCondition v) := Module.finite_of_finrank_pos hpos
  have : Algebra.IsSeparable ψ.fieldRange (MeasureSubgroupEquivCondition v) := isSeparableInProof_5 fun p hpr hp0 => by
    have hk : (p : k) = 0 := (map_eq_zero_iff (algebraMap k ψ.fieldRange) (algebraMap k ψ.fieldRange).injective).1
      (by rw [map_natCast]; exact hp0)
    have h1 := hp p hpr hk
    have h2 : finrankLeMinpoly ψ ≤ e * finrankLeMinpoly ψ := Nat.le_mul_of_pos_left _ h.1
    exact lt_of_le_of_lt (le_trans h2 hle) h1
  have hx' : x ∈ valuationSubringInProof_12 v := (iffValuationMemValuationSubringIff v).1 hx
  let x₀ : valuationSubringInProof_12 v := ⟨x, hx'⟩
  have hMinpolyIdentity_27 : (minpoly ψ.fieldRange (IsLocalRing.residue (valuationSubringInProof_12 v) x₀)).Separable :=
    Algebra.IsSeparable.isSeparable _ _
  have hρ : ∀ z : valuationSubringInProof_12 v₀, ((z : adjoin k (Set.range s)) : K) ∈ valuationSubringInProof_12 v := fun z =>
    (iffValuationMemValuationSubringIff v).1 (eqOrNeValuationIdentity h _ ((iffValuationMemValuationSubringIff v₀).2 z.2))
  let g : valuationSubringInProof_12 v₀ →+* K := (algebraMap (adjoin k (Set.range s)) K).comp (SubringClass.subtype (valuationSubringInProof_12 v₀))
  let ρ : valuationSubringInProof_12 v₀ →+* valuationSubringInProof_12 v := g.codRestrict (valuationSubringInProof_12 v) hρ
  let τ : valuationSubringInProof_12 v₀ →+* MeasureSubgroupEquivCondition v := ψ.toRingHom.comp (IsLocalRing.residue (valuationSubringInProof_12 v₀))
  have hτ : (IsLocalRing.residue (valuationSubringInProof_12 v)).comp ρ = τ := by
    ext z
    simp only [RingHom.comp_apply]
    rw [← polynomialIdentityEqIsLocalRing_4]
    have h3 := polynomialIdentityEqIsLocalRing_4 v₀ z
    change polynomialIdentity v ((z : adjoin k (Set.range s)) : K) = ψ (IsLocalRing.residue (valuationSubringInProof_12 v₀) z)
    rw [← h3]; exact (hψ _).symm
  have hlift : (minpoly ψ.fieldRange (IsLocalRing.residue (valuationSubringInProof_12 v) x₀)).map (algebraMap ψ.fieldRange (MeasureSubgroupEquivCondition v)) ∈
      Polynomial.lifts τ := by
    rw [Polynomial.lifts_iff_coeff_lifts]; intro i
    rw [Polynomial.coeff_map]
    obtain ⟨y, hy⟩ := AlgHom.mem_fieldRange.1 ((minpoly ψ.fieldRange (IsLocalRing.residue (valuationSubringInProof_12 v) x₀)).coeff i).2
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨z, hy⟩
  obtain ⟨f₀, hf₀⟩ := (Polynomial.mem_lifts _).1 hlift
  refine ⟨(f₀.map ρ).map (SubringClass.subtype (valuationSubringInProof_12 v)), ?_, ?_, ?_⟩
  · intro i
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    obtain ⟨P, Q, hQ, hPQ⟩ := aevalIdentity_502 hs hvImpl h
      (g := (((f₀.coeff i : valuationSubringInProof_12 v₀) : adjoin k (Set.range s)) : K)) (SetLike.coe_mem _)
      ((iffValuationMemValuationSubringIff v).2 (hρ _))
    exact ⟨P, Q, hQ, hPQ⟩
  · obtain ⟨h1, h2⟩ := subringClassEqEval v (f₀.map ρ) x₀
    have h1Impl : ((f₀.map ρ).map (SubringClass.subtype (valuationSubringInProof_12 v))).eval x = _ := h1
    rw [h1Impl]
    apply (isLocalRingResidue_4 v _).1
    rw [h2, Polynomial.map_map, hτ, hf₀, Polynomial.eval_map_algebraMap]
    exact minpoly.aeval _ _
  · rw [Polynomial.derivative_map]
    obtain ⟨h1, h2⟩ := subringClassEqEval v (f₀.map ρ).derivative x₀
    have h1Impl : ((f₀.map ρ).derivative.map (SubringClass.subtype (valuationSubringInProof_12 v))).eval x = _ := h1
    rw [h1Impl]
    apply (isLocalRingResidue_4 v _).2
    rw [h2, ← Polynomial.derivative_map, Polynomial.map_map, hτ, hf₀, Polynomial.derivative_map,
      Polynomial.eval_map_algebraMap]
    exact hMinpolyIdentity_27.aeval_derivative_ne_zero (minpoly.aeval _ _)

theorem evalEqDerivative_9 {K : Type} [Field K] [Algebra k K] (D : Derivation k K K) (f : Polynomial K) (x : K) :
    D (f.eval x) = f.derivative.eval x * D x + f.sum (fun i a => D a * x ^ i) := by
  rw [Polynomial.eval_eq_sum, Polynomial.derivative_eval]
  simp only [Polynomial.sum_def, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

theorem valuationIdentityDistinct_14 {K : Type} [Field K] [Algebra k K] (v : PlaceImpl k K) {b : K} {e : ℕ} (h0 : b ≠ 0)
    (hordImpl : v.valuationIdentity b = e) : b / v.valuationIdentity_2 ^ e ≠ 0 ∧ v.valuationIdentity (b / v.valuationIdentity_2 ^ e) = 0 ∧ v.WithTopCondition (b / v.valuationIdentity_2 ^ e) 0 ∧
      v.val (b / v.valuationIdentity_2 ^ e) = 1 ∧ b = v.valuationIdentity_2 ^ e * (b / v.valuationIdentity_2 ^ e) := by
  have hu := v.valuationIdentityNeZero_2
  have hw : b / v.valuationIdentity_2 ^ e ≠ 0 := div_ne_zero h0 (pow_ne_zero _ hu)
  have ho : v.valuationIdentity (b / v.valuationIdentity_2 ^ e) = 0 := by
    rw [v.valuationIdentityIdentity_2 h0 (pow_ne_zero _ hu), v.orderIdentity_3, PlaceImpl.valuationIdentityEqOne, hordImpl]; ring
  refine ⟨hw, ho, (v.valuationIff_3 hw).2 ho.ge, ?_, ?_⟩
  · rw [v.aevalEqC hw, ho]; rfl
  · field_simp

theorem powIdentity_666 {K : Type} [Field K] [Algebra k K] (D : Derivation k K K) (π w : K) (e : ℕ) :
    D (π ^ e * w) = π ^ e * D w + (e : K) * w * π ^ (e - 1) * D π := by
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

theorem powIdentityValuationIdentity {K : Type} [Field K] [Algebra k K] (v : PlaceImpl k K) (D : Derivation k K K)
    (hD : ∀ g, v.WithTopCondition g 0 → v.WithTopCondition (D g) 0) {b : K} {e : ℕ} (he : 0 < e) (h0 : b ≠ 0) (hordImpl : v.valuationIdentity b = e) :
    v.WithTopCondition (D b) ((e : ℤ) - 1) := by
  obtain ⟨hw, -, hw0, -, hb⟩ := valuationIdentityDistinct_14 v h0 hordImpl
  rw [hb, powIdentity_666]
  have hValueNeZero : v.WithTopCondition v.valuationIdentity_2 0 := (v.valuationIff_3 v.valuationIdentityNeZero_2).2 (by simp)
  have primrecSuccPolynomial : v.WithTopCondition v.valuationIdentity_2 1 := (v.valuationIff_3 v.valuationIdentityNeZero_2).2 (by simp)
  refine PlaceImpl.WithTopCondition.add ?_ ?_
  · have := (primrecSuccPolynomial.pow e).mul (hD _ hw0)
    exact this.mono (by push_cast; omega)
  · have h1 : v.WithTopCondition ((e : K) * (b / v.valuationIdentity_2 ^ e)) 0 := by
      have := (v.algebraMapInProof_4 (e : k)).mul hw0
      simpa using this
    have h2 := (h1.mul (primrecSuccPolynomial.pow (e - 1))).mul (hD _ hValueNeZero)
    exact h2.mono (by push_cast [Nat.cast_sub (show 1 ≤ e by omega)]; omega)

theorem valuationIdentity_158 {K : Type} [Field K] [Algebra k K] (v : PlaceImpl k K) (D : Derivation k K K) {b : K} {e : ℕ}
    (he : 0 < e) (mvPolynomialOptionEquivPolynomial : (e : k) ≠ 0) (h0 : b ≠ 0) (hordImpl : v.valuationIdentity b = e) (hDb : v.WithTopCondition (D b) ((e : ℤ) - 1)) :
    ∀ c : ℕ, 1 ≤ c → (∀ g, v.WithTopCondition g 0 → v.WithTopCondition (D g) (-c)) → v.WithTopCondition (D v.valuationIdentity_2) (1 - c) := by
  intro c hc hb
  obtain ⟨hw, hwo, hw0, -, hbe⟩ := valuationIdentityDistinct_14 v h0 hordImpl
  set w := b / v.valuationIdentity_2 ^ e
  have primrecSuccPolynomial : v.WithTopCondition v.valuationIdentity_2 1 := (v.valuationIff_3 v.valuationIdentityNeZero_2).2 (by simp)
  have key : (e : K) * w * v.valuationIdentity_2 ^ (e - 1) * D v.valuationIdentity_2 = D b - v.valuationIdentity_2 ^ e * D w := by
    conv_rhs => rw [hbe, powIdentity_666]
    ring
  have hgeImpl : v.WithTopCondition ((e : K) * w * v.valuationIdentity_2 ^ (e - 1) * D v.valuationIdentity_2) (((e : ℤ) - 1) + (1 - c)) := by
    rw [key]
    refine PlaceImpl.WithTopCondition.intermediateFieldGt (hDb.mono (by omega)) ?_
    have := (primrecSuccPolynomial.pow e).mul (hb w hw0)
    exact this.mono (by push_cast; omega)
  have hELeK : (e : K) = algebraMap k K (e : k) := by simp
  have hU0Impl : (e : K) * w * v.valuationIdentity_2 ^ (e - 1) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ hw) (pow_ne_zero _ v.valuationIdentityNeZero_2)
    rw [hELeK]; exact (map_ne_zero _).2 mvPolynomialOptionEquivPolynomial
  have hUo : v.valuationIdentity ((e : K) * w * v.valuationIdentity_2 ^ (e - 1)) = (e : ℤ) - 1 := by
    have hc0 : (e : K) ≠ 0 := by rw [hELeK]; exact (map_ne_zero _).2 mvPolynomialOptionEquivPolynomial
    rw [v.orderIdentity_2 (mul_ne_zero hc0 hw) (pow_ne_zero _ v.valuationIdentityNeZero_2), v.orderIdentity_2 hc0 hw, hwo, v.orderIdentity_3,
      PlaceImpl.valuationIdentityEqOne, hELeK, PlaceImpl.algebraMapEqZero]
    push_cast [Nat.cast_sub (show 1 ≤ e by omega)]; ring
  refine PlaceImpl.WithTopCondition.aInProof hgeImpl ?_
  rw [v.valuationIff_3 hU0Impl, hUo]; omega

theorem placeAbsurdMap {K : Type} [Field K] [Algebra k K] (v : PlaceImpl k K) (D : Derivation k K K) (π : K)
    (primrecSuccPolynomial : v.valuationIdentity π = 1)
    (hS : ∀ x, v.WithTopCondition x 0 → ∃ f : Polynomial K, (∀ i, v.WithTopCondition (f.coeff i) 0 ∧ v.WithTopCondition (D (f.coeff i)) 0) ∧ v.WithTopCondition (f.eval x) 1 ∧
      ¬ v.WithTopCondition (f.derivative.eval x) 1)
    (hπ : ∀ c : ℕ, 1 ≤ c → (∀ g, v.WithTopCondition g 0 → v.WithTopCondition (D g) (-c)) → v.WithTopCondition (D π) (1 - c))
    (hfin : ∃ c : ℕ, ∀ g, v.WithTopCondition g 0 → v.WithTopCondition (D g) (-c)) : ∀ g, v.WithTopCondition g 0 → v.WithTopCondition (D g) 0 := by
  have hValueNeZero : π ≠ 0 := by
    intro h; rw [h, PlaceImpl.valuationEqWithZero] at primrecSuccPolynomial; exact absurd primrecSuccPolynomial (by decide)
  have step : ∀ c : ℕ, (∀ g, v.WithTopCondition g 0 → v.WithTopCondition (D g) (-((c + 1 : ℕ) : ℤ))) → ∀ g, v.WithTopCondition g 0 → v.WithTopCondition (D g) (-c) := by
    intro c hb x hx
    obtain ⟨f, hf, hfx, hf'⟩ := hS x hx
    have integerInProof_25 := hπ (c + 1) (by omega) hb
    set y := f.eval x / π
    have hy : v.WithTopCondition y 0 := by
      by_cases h : f.eval x = 0
      · simp [y, h]
      rw [v.valuationIff_3 h] at hfx
      rw [v.valuationIff_3 (div_ne_zero h hValueNeZero), v.valuationIdentityIdentity_2 h hValueNeZero, primrecSuccPolynomial]; omega
    have hfy : f.eval x = π * y := by simp only [y]; field_simp
    have hsum : v.WithTopCondition (f.sum (fun i a => D a * x ^ i)) 0 := by
      rw [Polynomial.sum_def]
      refine PlaceImpl.WithTopCondition.mprInProof fun i _ => ?_
      simpa using (hf i).2.mul (hx.pow i)
    have hValuationIffIdentity : v.WithTopCondition π 1 := (v.valuationIff_3 hValueNeZero).2 primrecSuccPolynomial.ge
    have hEvalEqBy_4 : v.WithTopCondition (D (f.eval x)) (-c) := by
      rw [hfy, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine PlaceImpl.WithTopCondition.add ?_ ?_
      · exact (hValuationIffIdentity.mul (hb y hy)).mono (by push_cast; omega)
      · exact (hy.mul integerInProof_25).mono (by push_cast; omega)
    have hmainImpl : v.WithTopCondition (f.derivative.eval x * D x) (0 + -c) := by
      have e1 : f.derivative.eval x * D x = D (f.eval x) - f.sum (fun i a => D a * x ^ i) := by
        rw [evalEqDerivative_9]; ring
      rw [e1, zero_add]
      exact hEvalEqBy_4.intermediateFieldGt (hsum.mono (by omega))
    exact PlaceImpl.WithTopCondition.aInProof hmainImpl (by simpa using hf')
  obtain ⟨c, hc⟩ := hfin
  induction c with
  | zero => simpa using hc
  | succ c ih => exact ih (step c hc)

theorem updateColEqDet {K : Type} [Field K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (g : Fin n → K)
    (a : Fin n) : (M.updateCol a (M.mulVec g)).det = M.det * g a := by
  have h := congrFun (Matrix.cramer_eq_adjugate_mulVec M (M.mulVec g)) a
  rw [Matrix.cramer_apply, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h
  rw [h]; simp

theorem matrixIdentity_1282 {K : Type} [Field K] {n : ℕ} (a : Fin n) (x : Fin n → K) :
    ((1 : Matrix (Fin n) (Fin n) K).updateCol a x).det = x a := by
  have h := congrFun (Matrix.cramer_eq_adjugate_mulVec (1 : Matrix (Fin n) (Fin n) K) x) a
  rw [Matrix.cramer_apply, Matrix.adjugate_one, Matrix.one_mulVec] at h
  exact h

theorem detInProof_23 {K : Type} [Field K] [Algebra k K] (v : PlaceImpl k K) {n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) (a : Fin n) (m : ℤ) (h1 : ∀ i j, j ≠ a → v.WithTopCondition (N i j) 0) (h2 : ∀ i, v.WithTopCondition (N i a) m) :
    v.WithTopCondition N.det m := by
  rw [Matrix.det_apply]
  refine PlaceImpl.WithTopCondition.mprInProof fun σ _ => ?_
  have hp : v.WithTopCondition (∏ i, N (σ i) i) (∑ i, if i = a then m else 0) :=
    PlaceImpl.WithTopCondition.inlMemInr fun i _ => by
      by_cases h : i = a
      · subst h; simpa using h2 (σ i)
      · simpa [h] using h1 (σ i) i h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simpa [h] using hp
  · simpa [h, Units.smul_def] using hp.existsCharZeroIsAlgClosed

theorem aevalInProof_56 {K : Type} [Field K] [Algebra k K] (v : PlaceImpl k K) (D : Derivation k K K) {n : ℕ}
    (s : Fin n → K) (hs0 : ∀ j, v.WithTopCondition (s j) 0) (hD : ∀ j, v.WithTopCondition (D (s j)) 0) (P Q : MvPolynomial (Fin n) k)
    (hQ : v.val (aeval s Q) = 1) : v.WithTopCondition (aeval s P / aeval s Q) 0 ∧ v.WithTopCondition (D (aeval s P / aeval s Q)) 0 := by
  have hAevalGtElim : aeval s Q ≠ 0 := by intro h; rw [h, map_zero] at hQ; exact zero_ne_one hQ
  have hinv : v.WithTopCondition (aeval s Q)⁻¹ 0 := by
    rw [PlaceImpl.valuationIff_10, map_inv₀, hQ, inv_one]
  have polynomialInProof_117 : ∀ R : MvPolynomial (Fin n) k, v.WithTopCondition (D (aeval s R)) 0 := by
    intro R
    rw [aevalIdentity_790]
    exact PlaceImpl.WithTopCondition.mprInProof fun j _ => by simpa using (PlaceImpl.WithTopCondition.aeval hs0 (pderiv j R)).mul (hD j)
  have hP := PlaceImpl.WithTopCondition.aeval hs0 P
  have hQ' := PlaceImpl.WithTopCondition.aeval hs0 Q
  refine ⟨by simpa [div_eq_mul_inv] using hP.mul hinv, ?_⟩
  rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  refine PlaceImpl.WithTopCondition.add ?_ ?_
  · have := hP.mul ((hinv.pow 2).mul (polynomialInProof_117 Q))
    simpa using this.existsCharZeroIsAlgClosed
  · simpa using hinv.mul (polynomialInProof_117 P)

theorem subNeValuationIdentity {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K]
    (hp : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank (adjoin k (Set.range s)) K < p) {v : PlaceImpl k K} (hvImpl : RangePolynomialIdentityCondition s v)
    {v₀} (h : AlgebraMapIntermediateFieldCondition (adjoin k (Set.range s)).val v v₀ e) : (∀ D, DifferentiableOnIccCondition v D → v.WithTopCondition (arithmeticEqMvPolynomial D s) (e - 1)) ∧
      ∃ D, DifferentiableOnIccCondition v D ∧ arithmeticEqMvPolynomial D s ≠ 0 ∧ v.valuationIdentity (arithmeticEqMvPolynomial D s) = e - 1 := by
  obtain ⟨β, a, filterInProof_54, hTopEqInr, hga⟩ := aevalNeValuationIdentity_3 hs hvImpl h
  have he : 0 < e := h.1
  have hs0 : ∀ j, v.WithTopCondition (s j) 0 := hvImpl.1
  set g : Fin n → K := fun j => aeval s (pderiv j β) with hg
  have hg0 : ∀ j, v.WithTopCondition (g j) 0 := fun j => PlaceImpl.WithTopCondition.aeval hs0 _
  have hAddBound_25 : v.val (g a) = 1 := hga
  have hGaNonneg : g a ≠ 0 := by intro h0; rw [h0, map_zero] at hAddBound_25; exact zero_ne_one hAddBound_25
  have hValuationIdentityIdentity_29 : v.valuationIdentity (g a) = 0 := by
    have h1 := (v.valuationIff_3 hGaNonneg).1 (hg0 a)
    have h2 : ¬ v.WithTopCondition (g a) 1 := by rw [PlaceImpl.algebraMapIff_3, hAddBound_25]; exact lt_irrefl _
    rw [v.valuationIff_3 hGaNonneg] at h2; omega
  have primrecSuccPolynomial : v.WithTopCondition v.valuationIdentity_2 1 := (v.valuationIff_3 v.valuationIdentityNeZero_2).2 (by simp)
  constructor
  · intro D hD
    have hDb : ∀ i, v.WithTopCondition (D i (aeval s β)) ((e : ℤ) - 1) := fun i =>
      powIdentityValuationIdentity v (D i) (fun x hx => hD i x hx) he filterInProof_54 hTopEqInr
    set M : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => D i (s j) with hM
    have hMg : M.mulVec g = fun i => D i (aeval s β) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, M, g, Matrix.of_apply, aevalIdentity_790, mul_comm]
    have hgeImpl : v.WithTopCondition (M.updateCol a (M.mulVec g)).det ((e : ℤ) - 1) := by
      refine detInProof_23 v _ a _ (fun i j hj => ?_) (fun i => ?_)
      · rw [Matrix.updateCol_ne hj]; exact hD i _ (hs0 j)
      · rw [Matrix.updateCol_self, hMg]; exact hDb i
    rw [updateColEqDet] at hgeImpl
    show v.WithTopCondition M.det _
    refine PlaceImpl.WithTopCondition.aInProof (m := 0) (u := g a) ?_ ?_
    · rw [zero_add, mul_comm]; exact hgeImpl
    · rw [zero_add, v.valuationIff_3 hGaNonneg, hValuationIdentityIdentity_29]; omega
  · have : Algebra.IsSeparable (adjoin k (Set.range s)) K := isSeparableInProof_5 fun p hp' h0 =>
      hp p hp' ((algebraMap k (adjoin k (Set.range s))).injective (by rw [map_natCast, map_zero]; exact h0))
    obtain ⟨d, hd⟩ := derivationIdentity_102 hs
    have mvPolynomialOptionEquivPolynomial := valueNeZero_503 hp h
    have hPlaceIdentity_4 : v.WithTopCondition (g a)⁻¹ 0 := by rw [PlaceImpl.valuationIff_10, map_inv₀, hAddBound_25, inv_one]
    let x : Fin n → K := fun i => if i = a then v.valuationIdentity_2 ^ (e - 1) * (g a)⁻¹ else -(g i * (g a)⁻¹)
    let D : Fin n → Derivation k K K := fun i =>
      if i = a then (v.valuationIdentity_2 ^ (e - 1) * (g a)⁻¹) • d a else d i - (g i * (g a)⁻¹) • d a
    have hDs : ∀ i j, D i (s j) = (Matrix.updateCol (1 : Matrix (Fin n) (Fin n) K) a x) i j := by
      intro i j
      by_cases hj : j = a
      · subst hj
        rw [Matrix.updateCol_self]
        by_cases hi : i = j
        · subst hi; simp [D, x, hd]
        · simp [D, x, hd, hi]
      · rw [Matrix.updateCol_ne hj, Matrix.one_apply]
        by_cases hi : i = a
        · subst hi; simp [D, hd, Ne.symm hj]
        · simp [D, hd, hi, Ne.symm hj]
    have hByIdentity_801 : ∀ i j, v.WithTopCondition (D i (s j)) 0 := by
      intro i j
      rw [hDs]
      by_cases hj : j = a
      · subst hj
        rw [Matrix.updateCol_self]
        by_cases hi : i = j
        · simp only [x, hi, ite_true]
          exact ((primrecSuccPolynomial.pow (e - 1)).mono (by positivity)).mul hPlaceIdentity_4 |>.mono (by simp)
        · simp only [x, hi, ite_false]
          exact ((hg0 i).mul hPlaceIdentity_4).existsCharZeroIsAlgClosed.mono (by simp)
      · rw [Matrix.updateCol_ne hj, Matrix.one_apply]
        split_ifs
        · exact v.nonunitsIff
        · exact v.genInProof_2 0
    have hNormLePadicAlgCl : ∀ b, d b (aeval s β) = g b := by
      intro b
      rw [aevalIdentity_790]
      simp [hd, g]
    have hMulIdentity_35 : ∀ i, v.WithTopCondition (D i (aeval s β)) ((e : ℤ) - 1) := by
      intro i
      by_cases hi : i = a
      · subst hi
        have : D i (aeval s β) = v.valuationIdentity_2 ^ (e - 1) := by
          simp only [D, ite_true, Derivation.smul_apply, hNormLePadicAlgCl, smul_eq_mul]
          field_simp
        rw [this]
        exact (primrecSuccPolynomial.pow (e - 1)).mono (by push_cast [Nat.cast_sub (show 1 ≤ e by omega)]; omega)
      · have : D i (aeval s β) = 0 := by
          simp only [D, hi, ite_false, Derivation.sub_apply, Derivation.smul_apply, hNormLePadicAlgCl, smul_eq_mul]
          field_simp; ring
        rw [this]; exact v.genInProof_2 _
    have hjacImpl : arithmeticEqMvPolynomial D s = v.valuationIdentity_2 ^ (e - 1) * (g a)⁻¹ := by
      unfold arithmeticEqMvPolynomial
      have : (Matrix.of fun i j => D i (s j)) = Matrix.updateCol 1 a x := by
        ext i j; exact hDs i j
      rw [this, matrixIdentity_1282]; simp [x]
    refine ⟨D, fun i y hy => ?_, ?_, ?_⟩
    · refine placeAbsurdMap v (D i) v.valuationIdentity_2 v.valuationIdentityEqOne (fun z hz => ?_)
        (valuationIdentity_158 v (D i) he mvPolynomialOptionEquivPolynomial filterInProof_54 hTopEqInr (hMulIdentity_35 i)) (existsAdjoinRange_4 hs hvImpl (D i) (hByIdentity_801 i)) y hy
      obtain ⟨f, hcoefImpl, hfx, hf'⟩ := mvPolynomialEqCoeff_39 hs hp hvImpl h z hz
      refine ⟨f, fun l => ?_, hfx, hf'⟩
      obtain ⟨P, Q, hQ, hc⟩ := hcoefImpl l
      rw [hc]
      exact aevalInProof_56 v (D i) s hs0 (hByIdentity_801 i) P Q hQ
    · rw [hjacImpl]; exact mul_ne_zero (pow_ne_zero _ v.valuationIdentityNeZero_2) (inv_ne_zero hGaNonneg)
    · rw [hjacImpl, v.orderIdentity_2 (pow_ne_zero _ v.valuationIdentityNeZero_2) (inv_ne_zero hGaNonneg), v.orderIdentity_3, PlaceImpl.valuationIdentityEqOne, PlaceImpl.orderIdentity,
        hValuationIdentityIdentity_29]
      push_cast [Nat.cast_sub (show 1 ≤ e by omega)]; ring
def MatrixDetCondition_24 (S : TwoLeIdealMvPolynomialTrdegData k) (δ J : S.R) : Prop := δ ∉ S.I ∧ J ∉ S.I ∧ ∃ (N : Matrix (Fin S.n) (Fin S.n) S.R) (r : ℕ)
  (g : Fin r → S.R) (c : Fin S.n → Fin r → S.R), J = N.det ∧ (∀ s, g s ∈ S.I) ∧ ∀ b i,
    δ * pderiv i (S.F (.inl b)) - Sum.elim (fun a => N a b) (fun _ => 0) i - ∑ s, c b s * pderiv i (g s) ∈ S.I
theorem pderivEqZero_32 {k : Type} [Field k] {n M : ℕ} (c : MvPolynomial (Fin n) k) (j' : Fin M) :
    pderiv (Sum.inr j') ((rename Sum.inl : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n ⊕ Fin M) k) c) = 0 := by
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Derivation.leibniz, hp, rename_X, pderiv_X]
    simp [Pi.single_apply]

theorem pderivEqPolynomial_7 {k : Type} [Field k] {n M : ℕ} (χ : Polynomial (MvPolynomial (Fin n) k)) (j j' : Fin M) :
    pderiv (Sum.inr j') (χ.eval₂ (rename Sum.inl : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n ⊕ Fin M) k).toRingHom
      (X (Sum.inr j))) = if j = j' then (Polynomial.derivative χ).eval₂
        (rename Sum.inl : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n ⊕ Fin M) k).toRingHom (X (Sum.inr j)) else 0 := by
  induction χ using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.derivative_add, Polynomial.eval₂_add]
    split_ifs <;> simp
  | monomial m c =>
    rw [Polynomial.eval₂_monomial, Derivation.leibniz]
    have h0 := pderivEqZero_32 (M := M) c j'
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h0 ⊢
    rw [h0, smul_zero, add_zero, Derivation.leibniz_pow, pderiv_X, Polynomial.derivative_monomial,
      Polynomial.eval₂_monomial]
    split_ifs with h
    · subst h
      simp only [Pi.single_eq_same, smul_eq_mul, mul_one, RingHom.coe_coe, map_mul, map_natCast]
      ring
    · simp [Pi.single_apply, Ne.symm h]

theorem evalMemPolynomial {k : Type} [Field k] [CharZero k] (S : TwoLeIdealMvPolynomialTrdegData k) (j : Fin S.M) :
    ∃ χ : Polynomial (MvPolynomial (Fin S.n) k),
      χ.eval₂ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom (X (Sum.inr j)) ∈ S.I ∧
      (Polynomial.derivative χ).eval₂ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom
        (X (Sum.inr j)) ∉ S.I := by
  classical
  have hex : ∃ m : ℕ, ∃ χ : Polynomial (MvPolynomial (Fin S.n) k), χ ≠ 0 ∧ χ.natDegree = m ∧
      χ.eval₂ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom (X (Sum.inr j)) ∈ S.I := by
    obtain ⟨χ, hm, h⟩ := S.integral j
    exact ⟨_, χ, hm.ne_zero, rfl, h⟩
  obtain ⟨χ, hNeInProof, hdegImpl, hmem⟩ := Nat.find_spec hex
  refine ⟨χ, hmem, fun hd => ?_⟩
  by_cases h0 : χ.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval₂_C] at hmem
    have hc := S.indep _ hmem
    apply hNeInProof
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
  · have hFderivDistinct : Polynomial.derivative χ ≠ 0 := by
      intro h
      exact h0 (Polynomial.derivative_eq_zero.mp h)
    have hlt := Polynomial.natDegree_derivative_lt h0
    have hminImpl := Nat.find_min' hex ⟨_, hFderivDistinct, rfl, hd⟩
    omega

theorem aevalIdentity_675 {κ σ K : Type} [CommRing κ] [Fintype σ] [CommRing K] [Algebra κ K]
    (D : Derivation κ K K) (y : σ → K) (P : MvPolynomial σ κ) :
    D (aeval y P) = ∑ i, aeval y (pderiv i P) * D (y i) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, map_add, pderiv_X, Pi.single_apply]
    simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      map_one, map_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    congr 1
    · rw [Finset.sum_eq_single n]
      · simp [pderiv_X]
      · intro b _ hb
        simp [pderiv_X, Pi.single_apply, Ne.symm hb]
      · simp
    · exact Finset.sum_congr rfl fun i _ => by ring

theorem polynomialIdentity_175 {κ K : Type} [CommRing κ] [Field K] [Algebra κ K]
    (D : Derivation κ K K) (T : Subring K) (hT : ∀ a ∈ T, D a = 0) (x : K) (p : Polynomial T) :
    D (Polynomial.aeval x p) = Polynomial.aeval x (Polynomial.derivative p) * D x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, add_mul]
  | monomial n a =>
    have ha : D (algebraMap T K a) = 0 := hT _ a.2
    rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      Derivation.leibniz, Derivation.leibniz_pow, ha]
    simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, map_mul, map_natCast]
    ring

theorem valueEqZero_1336 {κ K : Type} [CommRing κ] [Field K] [CharZero K] [Algebra κ K]
    (D : Derivation κ K K) (T : Subring K) (hT : ∀ a ∈ T, D a = 0) {x : K} (hx : IsIntegral T x) : D x = 0 := by
  have : CharZero T := ⟨fun a b h => by
    have := congrArg (fun z : T => (z : K)) h
    simpa using this⟩
  have hex : ∃ m : ℕ, ∃ p : Polynomial T, p ≠ 0 ∧ p.natDegree = m ∧ Polynomial.aeval x p = 0 := by
    obtain ⟨p, hm, hp⟩ := hx
    exact ⟨_, p, hm.ne_zero, rfl, hp⟩
  classical
  obtain ⟨p, hp0, hpd, hpx⟩ := Nat.find_spec hex
  by_contra hD
  have h1 := polynomialIdentity_175 D T hT x p
  rw [hpx, map_zero] at h1
  have h2 : Polynomial.aeval x (Polynomial.derivative p) = 0 := by
    rcases mul_eq_zero.mp h1.symm with h | h
    · exact h
    · exact absurd h hD
  have hdegImpl : p.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hpx hp0
    simp only [Polynomial.aeval_C, Polynomial.algebraMap_apply] at hpx
    have : p.coeff 0 = 0 := by
      have : ((p.coeff 0 : T) : K) = 0 := hpx
      exact_mod_cast this
    exact hp0 (by rw [this, map_zero])
  have hd0Impl : Polynomial.derivative p ≠ 0 := by
    intro h
    exact hdegImpl (Polynomial.derivative_eq_zero.mp h)
  have hlt : (Polynomial.derivative p).natDegree < p.natDegree := Polynomial.natDegree_derivative_lt hdegImpl
  have := Nat.find_min' hex ⟨_, hd0Impl, rfl, h2⟩
  omega

theorem isIntegralGtAeval_3 {k : Type} [Field k] (S : TwoLeIdealMvPolynomialTrdegData k) {K : Type} [Field K] [Algebra k K] (y : S.ι → K)
    (hy : S.subringInProof_3 y) (a : Fin S.n) : IsIntegral (Subring.closure (Set.range (fun b => aeval y (S.F (.inl b))) ∪
      Set.range (algebraMap k K))) (y (.inl a)) := by
  by_contra hNeInProof
  have hmem : y (.inl a) ∉ (integralClosure (Subring.closure (Set.range (fun b => aeval y (S.F (.inl b))) ∪
      Set.range (algebraMap k K))) K).toSubring := fun h => hNeInProof h
  rw [← iInf_valuationSubring_superset, Subring.mem_iInf] at hmem
  push Not at hmem
  obtain ⟨⟨O, hs⟩, hO⟩ := hmem
  have hFieldIdentity : Over k O := fun c => hs (Or.inr ⟨c, rfl⟩)
  have hp := S.pole K y O hFieldIdentity hy
  have hL : valueGroupInProof O (fun i => aeval y (S.F (.inl i))) ≤ 1 :=
    Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (hs (Or.inl ⟨i, rfl⟩))
  have h1 : 1 < O.valuation (y (.inl a)) := by
    rw [← not_le, O.valuation_le_one_iff]; exact hO
  have h2 : O.valuation (y (.inl a)) ≤ valueGroupInProof O (fun i => y (.inl i)) :=
    Finset.le_sup (f := fun i => O.valuation (y (.inl i))) (Finset.mem_univ a)
  have h3 : 1 < max 1 (valueGroupInProof O (fun i => y (.inl i))) := lt_of_lt_of_le (lt_of_lt_of_le h1 h2) (le_max_right _ _)
  have h4 : 1 < max 1 (valueGroupInProof O (fun i => y (.inl i))) ^ S.d := one_lt_pow₀ h3 (by have := S.two_le; omega)
  rw [← hp, max_eq_left hL] at h4
  exact lt_irrefl _ h4

theorem algebraMapIdentity_389 {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}
    [Algebra (MvPolynomial (Fin n) k) K] [IsScalarTower k (MvPolynomial (Fin n) k) K]
    [Algebra.FormallyEtale (MvPolynomial (Fin n) k) K] (a : Fin n) :
    ∃ D : Derivation k K K, ∀ b, D (algebraMap (MvPolynomial (Fin n) k) K (X b)) = if b = a then 1 else 0 := by
  let d : Derivation k (MvPolynomial (Fin n) k) K := MvPolynomial.mkDerivation k (fun b => if b = a then (1 : K) else 0)
  let L : Ω[K⁄k] →ₗ[K] K := (d.liftKaehlerDifferential.liftBaseChange K).comp
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (MvPolynomial (Fin n) k) K).symm.toLinearMap
  refine ⟨L.compDer (KaehlerDifferential.D k K), fun b => ?_⟩
  show L (KaehlerDifferential.D k K (algebraMap (MvPolynomial (Fin n) k) K (X b))) = _
  simp only [L, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_tmul, one_smul,
    Derivation.liftKaehlerDifferential_comp_D, d, MvPolynomial.mkDerivation_X]

theorem formallyEtaleInProof_2 {P A K : Type} [CommRing P] [IsDomain P] [CommRing A] [IsDomain A] [Field K]
    [Algebra P A] [Algebra A K] [IsFractionRing A K] [Algebra P K] [IsScalarTower P A K] [Algebra.IsIntegral P A]
    [CharZero K] (hinj : Function.Injective (algebraMap P A)) : Algebra.FormallyEtale P K := by
  have hinjImpl : Function.Injective (algebraMap P K) := by
    rw [IsScalarTower.algebraMap_eq P A K]
    exact (IsFractionRing.injective A K).comp hinj
  haveI : FaithfulSMul P K := (faithfulSMul_iff_algebraMap_injective P K).mpr hinjImpl
  letI := FractionRing.liftAlgebra P K
  haveI := FractionRing.isScalarTower_liftAlgebra P K
  haveI : Algebra.IsAlgebraic (FractionRing P) K := isAlgebraic_of_isFractionRing P A (FractionRing P) K
  haveI : CharZero (FractionRing P) := (algebraMap (FractionRing P) K).charZero
  haveI : Algebra.IsSeparable (FractionRing P) K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : Algebra.FormallyEtale (FractionRing P) K := Algebra.FormallyEtale.of_isSeparable _ _
  haveI : Algebra.FormallyEtale P (FractionRing P) := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  exact Algebra.FormallyEtale.comp P (FractionRing P) K

theorem generalPositionIdentity {k : Type} [Field k] [CharZero k] (S : TwoLeIdealMvPolynomialTrdegData k)
    [Algebra (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I)]
    (hρ : ∀ p, algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) p = Ideal.Quotient.mk S.I (rename Sum.inl p)) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K)
    (y : S.ι → K), S.GeneralPositionImpl y ∧ ∀ a : Fin S.n, ∃ D : Derivation k K K, ∀ b, D (y (.inl b)) = if b = a then 1 else 0 := by
  have : S.I.IsPrime := S.prime
  letI : SMul (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) := Algebra.toSMul
  let y : S.ι → FractionRing (S.R ⧸ S.I) := fun i => algebraMap (S.R ⧸ S.I) _ (Ideal.Quotient.mk S.I (X i))
  have logHeightLeFinrank : ∀ Q : S.R, aeval y Q = algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I Q) := by
    intro Q
    have h1 : (aeval y : S.R →ₐ[k] FractionRing (S.R ⧸ S.I)) =
        (IsScalarTower.toAlgHom k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))).comp (Ideal.Quotient.mkₐ k S.I) := by
      ext i; simp [y]
    rw [h1]; rfl
  have hmem : ∀ Q : S.R, aeval y Q = 0 ↔ Q ∈ S.I := by
    intro Q
    rw [logHeightLeFinrank, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨FractionRing (S.R ⧸ S.I), inferInstance, inferInstance, y, ?_, ?_⟩
  · ext Q
    simp only [TwoLeIdealMvPolynomialTrdegData.GeneralPositionImpl, colLeSpan, RingHom.mem_ker]
    exact hmem Q
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I)) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    rw [hρ, Ideal.Quotient.eq_zero_iff_mem] at hp
    exact S.indep p hp
  haveI : IsScalarTower k (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) := IsScalarTower.of_algebraMap_eq (fun c => by
    rw [hρ, MvPolynomial.algebraMap_eq, rename_C]; rfl)
  letI : Algebra (MvPolynomial (Fin S.n) k) (FractionRing (S.R ⧸ S.I)) :=
    ((algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))).comp
      (algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I))).toAlgebra
  letI : SMul (MvPolynomial (Fin S.n) k) (FractionRing (S.R ⧸ S.I)) := Algebra.toSMul
  haveI : IsScalarTower (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower k (MvPolynomial (Fin S.n) k) (FractionRing (S.R ⧸ S.I)) :=
    IsScalarTower.of_algebraMap_eq (fun c => by
      change _ = algebraMap (S.R ⧸ S.I) _ (algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) (algebraMap k _ c))
      rw [← IsScalarTower.algebraMap_apply k (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I),
        ← IsScalarTower.algebraMap_apply k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))])
  haveI : Algebra.IsIntegral (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) := by
    constructor
    intro q
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective q
    induction Q using MvPolynomial.induction_on with
    | C c =>
      have : Ideal.Quotient.mk S.I (C c) = algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) (C c) := by
        rw [hρ, rename_C]
      rw [this]; exact isIntegral_algebraMap
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]
      refine hp.mul ?_
      rcases i with b | j
      · have : Ideal.Quotient.mk S.I (X (Sum.inl b)) = algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) (X b) := by
          rw [hρ, rename_X]
        rw [this]; exact isIntegral_algebraMap
      · obtain ⟨χ, hm, hχ⟩ := S.integral j
        refine ⟨χ, hm, ?_⟩
        rw [← Ideal.Quotient.eq_zero_iff_mem] at hχ
        rw [← hχ, Polynomial.hom_eval₂]
        congr 1
        ext p <;> simp only [RingHom.comp_apply, hρ] <;> rfl
  haveI : CharZero (FractionRing (S.R ⧸ S.I)) :=
    charZero_of_injective_algebraMap (algebraMap k (FractionRing (S.R ⧸ S.I))).injective
  haveI : Algebra.FormallyEtale (MvPolynomial (Fin S.n) k) (FractionRing (S.R ⧸ S.I)) :=
    formallyEtaleInProof_2 hinj
  intro a
  obtain ⟨D, hD⟩ := algebraMapIdentity_389 (K := FractionRing (S.R ⧸ S.I)) (k := k) a
  refine ⟨D, fun b => ?_⟩
  rw [← hD b]
  change _ = D (algebraMap (S.R ⧸ S.I) _ (algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) (X b)))
  rw [hρ, rename_X]

theorem generalPositionIdentity_2 {k : Type} [Field k] [CharZero k] (S : TwoLeIdealMvPolynomialTrdegData k) : ∃ (K : Type) (_ : Field K) (_ : Algebra k K)
    (y : S.ι → K), S.GeneralPositionImpl y ∧ ∀ a : Fin S.n, ∃ D : Derivation k K K, ∀ b, D (y (.inl b)) = if b = a then 1 else 0 := by
  letI : Algebra (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) :=
    ((Ideal.Quotient.mkₐ k S.I).comp (rename Sum.inl)).toRingHom.toAlgebra
  exact generalPositionIdentity S (fun _ => rfl)

theorem matrixNeZero_91 {k : Type} [Field k] (S : TwoLeIdealMvPolynomialTrdegData k) {K : Type} [Field K] [CharZero K] [Algebra k K]
    (y : S.ι → K) (hy : S.subringInProof_3 y) (D : Fin S.n → Derivation k K K)
    (hD : ∀ a b, D a (y (.inl b)) = if b = a then 1 else 0) :
    (Matrix.of fun a b => D a (aeval y (S.F (.inl b)))).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv0Impl, hvImpl⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  let D' : Derivation k K K := ∑ a, v a • D a
  have hD' : ∀ x, D' x = ∑ a, v a * D a x := by
    intro x
    simp only [D', _root_.sum_apply, Derivation.smul_apply, smul_eq_mul]
  have hz : ∀ b, D' (aeval y (S.F (.inl b))) = 0 := by
    intro b
    have := congrFun hvImpl b
    rw [hD']
    simpa [Matrix.vecMul, dotProduct] using this
  have hT : ∀ x ∈ Subring.closure (Set.range (fun b => aeval y (S.F (.inl b))) ∪
      Set.range (algebraMap k K)), D' x = 0 := by
    intro x hx
    induction hx using Subring.closure_induction with
    | mem x hx =>
      rcases hx with ⟨b, rfl⟩ | ⟨c, rfl⟩
      · exact hz b
      · exact D'.map_algebraMap c
    | zero => exact D'.map_zero
    | one => exact D'.map_one_eq_zero
    | add x z _ _ hx hz => rw [D'.map_add, hx, hz, add_zero]
    | neg x _ hx => rw [D'.map_neg, hx, neg_zero]
    | mul x z _ _ hx hz => rw [D'.leibniz, hx, hz, smul_zero, smul_zero, add_zero]
  apply hv0Impl
  funext a'
  have h1 := valueEqZero_1336 D' _ hT (isIntegralGtAeval_3 S y hy a')
  rw [hD'] at h1
  simpa [hD] using h1

theorem aevalIdentity_612 {k : Type} [Field k] (S : TwoLeIdealMvPolynomialTrdegData k) {K : Type} [Field K] [Algebra k K]
    (y : S.ι → K) (hy : S.subringInProof_3 y) (D : Derivation k K K) (a : Fin S.n)
    (hD : ∀ b, D (y (.inl b)) = if b = a then 1 else 0) (δ : S.R) (N : Matrix (Fin S.n) (Fin S.n) S.R) (r : ℕ)
    (g : Fin r → S.R) (c : Fin S.n → Fin r → S.R) (hg : ∀ s, g s ∈ S.I)
    (h : ∀ b i, δ * pderiv i (S.F (.inl b)) - Sum.elim (fun a => N a b) (fun _ => 0) i -
      ∑ s, c b s * pderiv i (g s) ∈ S.I) (b : Fin S.n) :
    aeval y (N a b) = aeval y δ * D (aeval y (S.F (.inl b))) := by
  have hz : ∀ P ∈ S.I, aeval y P = 0 := fun P hP => hy hP
  have hgs : ∀ s, ∑ i, aeval y (pderiv i (g s)) * D (y i) = 0 := by
    intro s
    rw [← aevalIdentity_675, hz _ (hg s), D.map_zero]
  have hi : ∀ i, aeval y δ * aeval y (pderiv i (S.F (.inl b))) =
      aeval y (Sum.elim (fun a => N a b) (fun _ => 0) i) + ∑ s, aeval y (c b s) * aeval y (pderiv i (g s)) := by
    intro i
    have := hz _ (h b i)
    simp only [map_sub, map_mul, map_sum] at this
    linear_combination this
  rw [aevalIdentity_675, Finset.mul_sum]
  have : ∑ i, aeval y δ * (aeval y (pderiv i (S.F (.inl b))) * D (y i)) =
      ∑ i, aeval y (Sum.elim (fun a => N a b) (fun _ => 0) i) * D (y i) +
        ∑ s, aeval y (c b s) * ∑ i, aeval y (pderiv i (g s)) * D (y i) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun s i => aeval y (c b s) * (aeval y (pderiv i (g s)) * D (y i))), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, hi i, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [this]
  simp only [hgs, mul_zero, Finset.sum_const_zero, add_zero, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    map_zero, zero_mul, hD, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem existsCharZeroCharZeroOfInjective_3 [CharZero k] (S : TwoLeIdealMvPolynomialTrdegData k) : ∃ δ J, MatrixDetCondition_24 S δ J := by
  obtain ⟨K, _, _, y, hy, hD⟩ := generalPositionIdentity_2 S
  choose D hD using hD
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  choose χ hOneIdentity_22 hContDiffAtIdentity_7 using evalMemPolynomial S
  let g : Fin S.M → S.R := fun j =>
    (χ j).eval₂ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom (X (Sum.inr j))
  let e : Fin S.M → S.R := fun j =>
    (Polynomial.derivative (χ j)).eval₂ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom
      (X (Sum.inr j))
  let δ : S.R := ∏ j, e j
  let c : Fin S.n → Fin S.M → S.R := fun b j =>
    (∏ j' ∈ Finset.univ.erase j, e j') * pderiv (Sum.inr j) (S.F (Sum.inl b))
  let N : Matrix (Fin S.n) (Fin S.n) S.R := Matrix.of fun a b =>
    δ * pderiv (Sum.inl a) (S.F (Sum.inl b)) - ∑ j, c b j * pderiv (Sum.inl a) (g j)
  have hprime := S.prime
  have hδ : δ ∉ S.I := by
    intro h
    obtain ⟨j, _, hj⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact hContDiffAtIdentity_7 j hj
  have hcong : ∀ b i, δ * pderiv i (S.F (.inl b)) - Sum.elim (fun a => N a b) (fun _ => 0) i -
      ∑ s, c b s * pderiv i (g s) ∈ S.I := by
    intro b i
    rcases i with a | j'
    · simp only [Sum.elim_inl, N, Matrix.of_apply, sub_sub_cancel, sub_self]
      exact S.I.zero_mem
    · have hpd : ∀ j, pderiv (Sum.inr j') (g j) = if j = j' then e j else 0 :=
        fun j => pderivEqPolynomial_7 (χ j) j j'
      simp only [Sum.elim_inr, sub_zero, hpd, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have : δ = (∏ j'' ∈ Finset.univ.erase j', e j'') * e j' := (Finset.prod_erase_mul _ _ (Finset.mem_univ j')).symm
      have h0 : δ * pderiv (Sum.inr j') (S.F (Sum.inl b)) - c b j' * e j' = 0 := by
        simp only [c]; rw [this]; ring
      rw [h0]; exact S.I.zero_mem
  have hgIImpl : ∀ s, g s ∈ S.I := hOneIdentity_22
  refine ⟨δ, N.det, hδ, ?_, N, S.M, g, c, rfl, hgIImpl, hcong⟩
  have hyI : ∀ P, P ∈ S.I ↔ aeval y P = 0 := by
    intro P
    rw [← hy]
    rfl
  rw [hyI]
  have hmapImpl : (aeval y : S.R →ₐ[k] K).toRingHom.mapMatrix N =
      aeval y δ • Matrix.of fun a b => D a (aeval y (S.F (.inl b))) := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact aevalIdentity_612 S y (le_of_eq hy.symm) (D a) a (hD a) δ N S.M g c hgIImpl hcong b
  have hdetImpl := RingHom.map_det (aeval y : S.R →ₐ[k] K).toRingHom N
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hdetImpl
  rw [hdetImpl]
  simp only [AlgHom.toRingHom_eq_coe] at hmapImpl
  rw [hmapImpl, Matrix.det_smul]
  refine mul_ne_zero (pow_ne_zero _ ?_) (matrixNeZero_91 S y (le_of_eq hy.symm) D hD)
  exact fun h => hδ ((hyI δ).mpr h)
def subgroupInProof_3 (O : ValuationSubring Ω) (E : Set Ω) (β : Ω) : Prop := β ∈ E ∧ β ≠ 0 ∧ O.valuation β < 1 ∧
  ∀ a ∈ E, a ≠ 0 → ∃ n : ℤ, O.valuation a = O.valuation β ^ n
variable {S : TwoLeIdealMvPolynomialTrdegData k} {δ J : S.R} {y y' : S.ι → Ω} {O : ValuationSubring Ω} {D D' : Ideal S.R}
theorem valuationIff_59 {K : Type} [Field K] (A : ValuationSubring K) (x : K) :
    A.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ A := by
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, false_or]
    rw [← ValuationSubring.valuation_le_one_iff, not_le, A.valuation.one_lt_val_iff (inv_ne_zero hx), inv_inv]

theorem comapIffValuation_29 {K L : Type} [Field K] [Field L] (f : K →+* L) (A : ValuationSubring L) (x : K) :
    (A.comap f).valuation x < 1 ↔ A.valuation (f x) < 1 := by
  rw [valuationIff_59, valuationIff_59, ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

theorem valuationIdentity_217 {K : Type} [Field K] (A : ValuationSubring K) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : a / b ∈ A) (h2 : b / a ∈ A) : A.valuation a = A.valuation b := by
  rw [← ValuationSubring.valuation_le_one_iff, map_div₀] at h1 h2
  have ha' : A.valuation a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  have hb' : A.valuation b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  exact le_antisymm ((div_le_one₀ (zero_lt_iff.2 hb')).1 h1) ((div_le_one₀ (zero_lt_iff.2 ha')).1 h2)

theorem adjoinEqTop_37 {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] (s : ι → Ω) :
    adjoin k (Set.range fun a => (⟨s a, subset_adjoin _ _ ⟨a, rfl⟩⟩ : adjoin k (Set.range s))) = ⊤ := by
  refine eq_top_iff.2 ?_
  rintro ⟨x, hx⟩ -
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact subset_adjoin _ _ ⟨a, rfl⟩
  | algebraMap c => exact _root_.algebraMap_mem _ c
  | add x y hx hy ihx ihy => exact add_mem ihx ihy
  | inv x hx ih => exact inv_mem ih
  | mul x y hx hy ihx ihy => exact mul_mem ihx ihy

theorem finiteDimensionalInProof_36 {k E : Type} [Field k] [Field E] [Algebra k E] (L : IntermediateField k E) (h : L = ⊤) :
    FiniteDimensional L E := by
  subst h
  exact Module.finite_of_finrank_eq_succ IntermediateField.finrank_top

open IntermediateField.algebraAdjoinAdjoin in
theorem trdegEqN_7 {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {n : ℕ} (s : Fin n → Ω)
    (hs : AlgebraicIndependent k s) : Algebra.trdeg k (adjoin k (Set.range s)) = n := by
  have h1 := trdeg_add_eq (A := adjoin k (Set.range s)) k (Algebra.adjoin k (Set.range s))
  rw [trdeg_eq_zero (R := Algebra.adjoin k (Set.range s)) (A := adjoin k (Set.range s)), add_zero] at h1
  rw [← h1, ← hs.aevalEquiv.trdeg_eq, MvPolynomial.trdeg_of_isDomain]
  simp
theorem trdegIdentity_24 {k : Type} [Field k] (S : TwoLeIdealMvPolynomialTrdegData k) (D : Ideal S.R) (hD : D.IsPrime) (hI : S.I ≤ D) :
    Algebra.trdeg k (MvPolynomial (Fin S.n) k ⧸ RingHom.ker
      (aeval (fun a => Ideal.Quotient.mk D (X (Sum.inl a) : S.R)) : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D)) =
      Algebra.trdeg k (S.R ⧸ D) := by
  set f : Fin S.n → S.R ⧸ D := fun a => Ideal.Quotient.mk D (X (Sum.inl a)) with hf
  set A := Algebra.adjoin k (Set.range f) with hA
  have e1 : Algebra.trdeg k (MvPolynomial (Fin S.n) k ⧸
      RingHom.ker (aeval f : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D)) = Algebra.trdeg k A :=
    ((Ideal.quotientKerEquivRange (aeval f : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D)).trans
      (Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval k f).symm)).trdeg_eq
  rw [e1]
  have : IsDomain (S.R ⧸ D) := Ideal.Quotient.isDomain D
  have : FaithfulSMul k A := (faithfulSMul_iff_algebraMap_injective k A).mpr (algebraMap k A).injective
  have : FaithfulSMul A (S.R ⧸ D) := (faithfulSMul_iff_algebraMap_injective A _).mpr Subtype.val_injective
  let g : MvPolynomial (Fin S.n) k →+* A :=
    (aeval fun a => (⟨f a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ : A)).toRingHom
  have hg : (algebraMap A (S.R ⧸ D)).comp g =
      (Ideal.Quotient.mk D).comp (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [g]
      rfl
    · intro a
      simp [g, f]
  have hx : ∀ i : S.ι, IsIntegral A (Ideal.Quotient.mk D (X i : S.R)) := by
    rintro (a | j)
    · show IsIntegral A (algebraMap A (S.R ⧸ D) ⟨f a, Algebra.subset_adjoin ⟨a, rfl⟩⟩)
      exact isIntegral_algebraMap
    · obtain ⟨χ, hm, hχ⟩ := S.integral j
      refine ⟨χ.map g, hm.map g, ?_⟩
      rw [Polynomial.eval₂_map, hg, ← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
      exact hI hχ
  have : Algebra.IsIntegral A (S.R ⧸ D) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction P using MvPolynomial.induction_on with
    | C c =>
      have : Ideal.Quotient.mk D (C c : S.R) = algebraMap A (S.R ⧸ D) (algebraMap k A c) := rfl
      rw [this]
      exact isIntegral_algebraMap
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp => rw [map_mul]; exact hp.mul (hx i)
  have h2 := trdeg_add_eq k A (A := S.R ⧸ D)
  rw [trdeg_eq_zero (R := A) (A := S.R ⧸ D), add_zero] at h2
  exact h2
theorem subgroupGtInl (hy : S.GeneralPositionImpl y) (hD : S.IsPrimeTrdegCondition D) (hc : OverValuationCondition O y D) :
    ∃ β, subgroupInProof_3 O (adjoin k (Set.range fun a => y (.inl a))) β := by
  set s : Fin S.n → Ω := fun a => y (.inl a) with hs
  set E := adjoin k (Set.range s) with hE
  set t : Fin S.n → E := fun a => ⟨s a, subset_adjoin _ _ ⟨a, rfl⟩⟩ with ht
  have : FiniteDimensional (adjoin k (Set.range t)) E := finiteDimensionalInProof_36 _ (adjoinEqTop_37 s)
  set O' := O.comap (algebraMap E Ω) with hO'
  set f : Fin S.n → S.R ⧸ D := fun a => Ideal.Quotient.mk D (X (Sum.inl a)) with hf
  have hkerImpl : ∀ P, P ∈ RingHom.ker (aeval f : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D) ↔
      rename Sum.inl P ∈ D := by
    intro P
    have : (aeval f : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D) = (Ideal.Quotient.mkₐ k D).comp (rename Sum.inl) :=
      MvPolynomial.algHom_ext fun a => by simp [f]
    rw [RingHom.mem_ker, this, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  have hcoe : ∀ P : MvPolynomial (Fin S.n) k, algebraMap E Ω (aeval t P) = aeval s P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, aeval_X]; rfl
  have hctr : OverValuationCondition O' t (RingHom.ker (aeval f : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D)) := by
    refine ⟨fun c => ?_, fun i => ?_, fun P => ?_⟩
    · rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
      exact hc.1 c
    · rw [ValuationSubring.mem_comap]
      exact hc.2.1 (.inl i)
    · rw [hkerImpl, hc.2.2, aeval_rename, comapIffValuation_29, hcoe]
      exact Iff.rfl
  have hind : AlgebraicIndependent k s := by
    rw [algebraicIndependent_iff]
    intro P hP
    have h1 : rename Sum.inl P ∈ colLeSpan k y := by
      rw [colLeSpan, RingHom.mem_ker, aeval_rename]
      exact hP
    rw [hy] at h1
    exact S.indep P h1
  have htrImpl : Algebra.trdeg k (MvPolynomial (Fin S.n) k ⧸
      RingHom.ker (aeval f : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D)) + 1 = Algebra.trdeg k E := by
    rw [trdegIdentity_24 S D hD.1 hD.2.1, hD.2.2, trdegEqN_7 s hind]
  obtain ⟨v, hvImpl, -⟩ := valuationSubringIdentity_8 t O' _ hctr htrImpl
  have hmem : ∀ x : E, x ∈ O' ↔ v.WithTopCondition x 0 := by
    intro x
    rw [← hvImpl, PlaceImpl.valuationIff_10]
    exact Iff.rfl
  have hu : (v.valuationIdentity_2 : E) ≠ 0 := v.valuationIdentityNeZero_2
  refine ⟨algebraMap E Ω v.valuationIdentity_2, v.valuationIdentity_2.2, (map_ne_zero _).2 hu, ?_, ?_⟩
  · rw [← comapIffValuation_29 (algebraMap E Ω) O, valuationIff_59]
    right
    rw [hmem, v.valuationIff_3 (inv_ne_zero hu), PlaceImpl.orderIdentity, PlaceImpl.valuationIdentityEqOne]
    norm_num
  · intro a ha ha0
    set a' : E := ⟨a, ha⟩
    have ha' : a' ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
    refine ⟨v.valuationIdentity a', ?_⟩
    have hz : v.valuationIdentity_2 ^ v.valuationIdentity a' ≠ 0 := zpow_ne_zero _ hu
    have key : ∀ b c : E, b ≠ 0 → c ≠ 0 → v.valuationIdentity b = v.valuationIdentity c → algebraMap E Ω b / algebraMap E Ω c ∈ O := by
      intro b c hb hc' h
      rw [← map_div₀, ← ValuationSubring.mem_comap, hmem, v.valuationIff_3 (div_ne_zero hb hc'), PlaceImpl.valuationIdentityIdentity_2 _ hb hc', h,
        sub_self]
    have hordImpl : v.valuationIdentity a' = v.valuationIdentity (v.valuationIdentity_2 ^ v.valuationIdentity a') := by rw [PlaceImpl.valuationIdentityIdentity, PlaceImpl.valuationIdentityEqOne, mul_one]
    rw [← map_zpow₀, ← map_zpow₀ (algebraMap E Ω)]
    show O.valuation (algebraMap E Ω a') = _
    exact valuationIdentity_217 O ((map_ne_zero _).2 ha') ((map_ne_zero _).2 hz) (key _ _ ha' hz hordImpl)
      (key _ _ hz ha' hordImpl.symm)
theorem isIntegralInProof_107 {A B : Subalgebra k Ω} (h : A ≤ B) {x : Ω} (hx : IsIntegral A x) : IsIntegral B x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map (Subalgebra.inclusion h).toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hpx

theorem aevalMemAdjoin_12 {n : ℕ} (t : Fin n → Ω) (P : MvPolynomial (Fin n) k) :
    aeval t P ∈ Algebra.adjoin k (Set.range t) := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨P, rfl⟩

theorem algebraicIndependentLtAdjoin (S : TwoLeIdealMvPolynomialTrdegData k) (y : S.ι → Ω) (hy : S.GeneralPositionImpl y) :
    AlgebraicIndependent k (fun a => y (.inl a)) ∧
    (∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => y (.inl a))) (y i)) ∧
    0 < (adjoin k (Set.range fun a => y (.inl a))).relfinrank (S.detIdentity_2 y) := by
  set t : Fin S.n → Ω := fun a => y (.inl a) with ht
  have hytImpl : (aeval y).comp (rename (Sum.inl : Fin S.n → S.ι)) = (aeval t : MvPolynomial (Fin S.n) k →ₐ[k] Ω) := by
    ext a; simp [ht]
  have hind : AlgebraicIndependent k t := by
    rw [algebraicIndependent_iff]
    intro P hP
    apply S.indep
    rw [← hy]
    change aeval y (rename Sum.inl P) = 0
    rw [← AlgHom.comp_apply, hytImpl]
    exact hP
  have hint : ∀ i, IsIntegral (Algebra.adjoin k (Set.range t)) (y i) := by
    rintro (a | j)
    · exact isIntegral_algebraMap (R := Algebra.adjoin k (Set.range t)) (A := Ω)
        (x := (⟨y (.inl a), Algebra.subset_adjoin ⟨a, rfl⟩⟩ : Algebra.adjoin k (Set.range t)))
    · obtain ⟨χ, hχ, hTrivSqZeroExt⟩ := S.integral j
      let φ : MvPolynomial (Fin S.n) k →ₐ[k] Algebra.adjoin k (Set.range t) :=
        (aeval t).codRestrict _ (aevalMemAdjoin_12 t)
      refine ⟨χ.map φ.toRingHom, hχ.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have h0 : aeval y (χ.eval₂ (rename Sum.inl : _ →ₐ[k] _).toRingHom (X (Sum.inr j))) = 0 := by
        rw [← hy] at hTrivSqZeroExt
        exact hTrivSqZeroExt
      have h1 := Polynomial.hom_eval₂ χ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] MvPolynomial S.ι k).toRingHom
        (aeval y : MvPolynomial S.ι k →ₐ[k] Ω).toRingHom (X (Sum.inr j))
      have e : (algebraMap (Algebra.adjoin k (Set.range t)) Ω).comp φ.toRingHom =
          (aeval y : MvPolynomial S.ι k →ₐ[k] Ω).toRingHom.comp
            (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] MvPolynomial S.ι k).toRingHom := by
        refine RingHom.ext fun P => ?_
        change aeval t P = aeval y (rename Sum.inl P)
        rw [← AlgHom.comp_apply, hytImpl]
      rw [e]
      have h2 : (aeval y : MvPolynomial S.ι k →ₐ[k] Ω).toRingHom (X (Sum.inr j)) = y (Sum.inr j) := by simp
      rw [← h2, ← h1]
      exact h0
  refine ⟨hind, hint, ?_⟩
  have hle : adjoin k (Set.range t) ≤ S.detIdentity_2 y :=
    adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; exact subset_adjoin k _ ⟨Sum.inl a, rfl⟩)
  rw [relfinrank_eq_finrank_of_le hle]
  have hE : extendScalars hle = adjoin (adjoin k (Set.range t)) (Set.range y) := extendScalars_adjoin hle
  have hfd : FiniteDimensional (adjoin k (Set.range t)) (adjoin (adjoin k (Set.range t)) (Set.range y)) := by
    apply finiteDimensional_adjoin
    rintro _ ⟨i, rfl⟩
    exact isIntegralInProof_107 (algebra_adjoin_le_adjoin k _) (hint i)
  have : FiniteDimensional (adjoin k (Set.range t)) (extendScalars hle) := by rw [hE]; exact hfd
  exact Module.finrank_pos

theorem derivationNeValuationIdentity {K : Type} [Field K] [Algebra k K] {n : ℕ} (s : Fin n → K) (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K]
    (hp : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank (adjoin k (Set.range s)) K < p) (v : PlaceImpl k K)
    (hvImpl : RangePolynomialIdentityCondition s v) (β : K) (hβ : β ∈ adjoin k (Set.range s)) (filterInProof_54 : β ≠ 0) (hAddBound_15 : v.val β < 1)
    (hgen : ∀ a ∈ adjoin k (Set.range s), a ≠ 0 → ∃ m : ℤ, v.val a = v.val β ^ m) :
    (∀ D : Fin n → Derivation k K K, DifferentiableOnIccCondition v D → v.WithTopCondition (arithmeticEqMvPolynomial D s) (v.valuationIdentity β - 1)) ∧
      ∃ D : Fin n → Derivation k K K, DifferentiableOnIccCondition v D ∧ arithmeticEqMvPolynomial D s ≠ 0 ∧ v.valuationIdentity (arithmeticEqMvPolynomial D s) = v.valuationIdentity β - 1 := by
  set E := adjoin k (Set.range s) with hE
  have hrk : 0 < finrankLeMinpoly E.val := by
    unfold finrankLeMinpoly
    rw [IntermediateField.fieldRange_val]
    exact Module.finrank_pos
  obtain ⟨⟨v₀, e⟩, hL, -⟩ := asIdealIdentity E.val hrk v
  have hft := subNeValuationIdentity hs hp hvImpl hL
  have he : 0 < e := hL.1
  have hordImpl : v.valuationIdentity β = e := by
    set a : E := v₀.valuationIdentity_2
    have ha0 : (a : K) ≠ 0 := fun h0 => v₀.valuationIdentityNeZero_2 (Subtype.ext h0)
    obtain ⟨m, hm⟩ := hgen (a : K) a.2 ha0
    have h1 : v.valuationIdentity (a : K) = m * v.valuationIdentity β := by
      rw [PlaceImpl.valuationIdentity, hm, WithZero.log_zpow, PlaceImpl.valuationIdentity, smul_eq_mul]
      ring
    have h2 : v.valuationIdentity (a : K) = e * v₀.valuationIdentity a := hL.2 a
    rw [PlaceImpl.valuationIdentityEqOne, mul_one] at h2
    set b : E := ⟨β, hβ⟩
    have h3 : v.valuationIdentity β = e * v₀.valuationIdentity b := hL.2 b
    have h4 : 1 ≤ v.valuationIdentity β := by
      have := (v.algebraMapIff_3 (u := β)).2 hAddBound_15
      exact (v.valuationIff_3 filterInProof_54).1 this
    have heImpl : (0 : ℤ) < e := by exact_mod_cast he
    have h5 : 1 ≤ v₀.valuationIdentity b := by
      by_contra hc
      push Not at hc
      have : (e : ℤ) * v₀.valuationIdentity b ≤ 0 := by nlinarith
      omega
    have h6Impl : (e : ℤ) * (m * v₀.valuationIdentity b) = e * 1 := by
      linear_combination (-1 : ℤ) * h1 + h2 - m * h3
    have h7 : m * v₀.valuationIdentity b = 1 := mul_left_cancel₀ (ne_of_gt heImpl) h6Impl
    have h8Impl : v₀.valuationIdentity b = 1 := Int.eq_one_of_mul_eq_one_left (by omega) h7
    rw [h3, h8Impl, mul_one]
  rw [hordImpl]
  exact hft

theorem polynomialIdentityEqIsLocalRing_14 {K : Type} [Field K] [Algebra k K] (v : PlaceImpl k K) {a : K} (h : a ∈ valuationSubringInProof_12 v) :
    polynomialIdentity v a = IsLocalRing.residue (valuationSubringInProof_12 v) ⟨a, h⟩ := by
  unfold polynomialIdentity; rw [dite_cond_eq_true (eq_true h)]

theorem polynomialIdentityEqAeval_4 {K ι : Type} [Field K] [Algebra k K] (v : PlaceImpl k K) (x : ι → K)
    (hx : ∀ i, x i ∈ valuationSubringInProof_12 v) (P : MvPolynomial ι k) :
    ∃ h : aeval x P ∈ valuationSubringInProof_12 v, polynomialIdentity v (aeval x P) = aeval (fun i => polynomialIdentity v (x i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h0 : aeval x (C c : MvPolynomial ι k) ∈ valuationSubringInProof_12 v := by simpa using algebraMapMembership v c
    refine ⟨h0, ?_⟩
    rw [polynomialIdentityEqIsLocalRing_14 v h0]
    simp only [aeval_C]
    rfl
  | add p q hp hq =>
    obtain ⟨h1, e1⟩ := hp
    obtain ⟨h2, e2⟩ := hq
    have h3 : aeval x (p + q) ∈ valuationSubringInProof_12 v := by rw [map_add]; exact add_mem h1 h2
    refine ⟨h3, ?_⟩
    rw [polynomialIdentityEqIsLocalRing_14 v h3, map_add (aeval fun i => polynomialIdentity v (x i)), ← e1, ← e2,
      polynomialIdentityEqIsLocalRing_14 v h1, polynomialIdentityEqIsLocalRing_14 v h2, ← map_add]
    congr 1
    ext
    simp
  | mul_X p i hp =>
    obtain ⟨h1, e1⟩ := hp
    have h3 : aeval x (p * X i) ∈ valuationSubringInProof_12 v := by rw [map_mul, aeval_X]; exact mul_mem h1 (hx i)
    refine ⟨h3, ?_⟩
    rw [polynomialIdentityEqIsLocalRing_14 v h3, map_mul (aeval fun i => polynomialIdentity v (x i)), ← e1, aeval_X,
      polynomialIdentityEqIsLocalRing_14 v h1, polynomialIdentityEqIsLocalRing_14 v (hx i), ← map_mul]
    congr 1
    ext
    simp

theorem adjoinAdjoinLeIffEq {L : Type} [Field L] [Algebra k L] (S T : Set L) (hST : S ⊆ adjoin k T)
    (hT : ∀ t ∈ T, IsAlgebraic (adjoin k S) t) : algebraicIndependentEqZero k S = algebraicIndependentEqZero k T := by
  have hAB : adjoin k S ≤ adjoin k T := adjoin_le_iff.2 hST
  have hle : adjoin k T ≤ (algebraicClosure (adjoin k S) L).restrictScalars k :=
    adjoin_le_iff.2 fun t ht => (mem_algebraicClosure_iff).2 (hT t ht)
  have halg : Algebra.IsAlgebraic (adjoin k S) (extendScalars hAB) :=
    ⟨fun x => (IntermediateField.isAlgebraic_iff).2 ((mem_algebraicClosure_iff).1 (hle x.2))⟩
  have : FaithfulSMul (adjoin k S) (extendScalars hAB) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  have haddImpl := trdeg_add_eq k (adjoin k S) (A := extendScalars hAB)
  have h0 : Algebra.trdeg (adjoin k S) (extendScalars hAB) = 0 := trdeg_eq_zero
  rw [h0, add_zero] at haddImpl
  unfold algebraicIndependentEqZero
  rw [haddImpl]
  exact AlgEquiv.trdeg_eq
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }

theorem isIntegralGtPolynomialIdentity_3 {K ι' : Type} [Field K] [Algebra k K] (v : PlaceImpl k K) (s : ι' → K)
    (hs0 : ∀ i, s i ∈ valuationSubringInProof_12 v) (x : K) (hx0 : x ∈ valuationSubringInProof_12 v) (hx : IsIntegral (Algebra.adjoin k (Set.range s)) x) :
    IsIntegral (adjoin k (Set.range fun i => polynomialIdentity v (s i))) (polynomialIdentity v x) := by
  set intermediateFieldFrame := Algebra.adjoin k (Set.range s) with rangePolynomialIdentity
  have hR0Impl : ∀ c : intermediateFieldFrame, ∃ h : (c : K) ∈ valuationSubringInProof_12 v, polynomialIdentity v c ∈ adjoin k (Set.range fun i => polynomialIdentity v (s i)) := by
    intro c
    have hc : (c : K) ∈ Algebra.adjoin k (Set.range s) := c.2
    rw [Algebra.adjoin_range_eq_range_aeval] at hc
    obtain ⟨P, hP⟩ := hc
    change aeval s P = (c : K) at hP
    obtain ⟨h1, h2⟩ := polynomialIdentityEqAeval_4 v s hs0 P
    rw [hP] at h1 h2
    refine ⟨h1, ?_⟩
    rw [h2]
    exact IntermediateField.algebra_adjoin_le_adjoin k _
      (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
  let j : intermediateFieldFrame →+* valuationSubringInProof_12 v :=
    { toFun := fun c => ⟨c, (hR0Impl c).1⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let φ : intermediateFieldFrame →+* IsLocalRing.ResidueField (valuationSubringInProof_12 v) := (IsLocalRing.residue (valuationSubringInProof_12 v)).comp j
  have hφ : ∀ c, φ c ∈ adjoin k (Set.range fun i => polynomialIdentity v (s i)) := by
    intro c
    obtain ⟨h1, h2⟩ := hR0Impl c
    rw [polynomialIdentityEqIsLocalRing_14 v h1] at h2
    exact h2
  let ψ := φ.codRestrict (adjoin k (Set.range fun i => polynomialIdentity v (s i))) hφ
  obtain ⟨p, hpmImpl, hp⟩ := hx
  refine ⟨p.map ψ, hpmImpl.map ψ, ?_⟩
  have hj : (p.eval₂ j ⟨x, hx0⟩ : valuationSubringInProof_12 v) = 0 := by
    apply Subtype.ext
    have := Polynomial.hom_eval₂ p j (valuationSubringInProof_12 v).subtype ⟨x, hx0⟩
    have e : (valuationSubringInProof_12 v).subtype.comp j = algebraMap intermediateFieldFrame K := rfl
    rw [e] at this
    exact this.trans hp
  rw [Polynomial.eval₂_map, polynomialIdentityEqIsLocalRing_14 v hx0]
  have e1 : (algebraMap (adjoin k (Set.range fun i => polynomialIdentity v (s i))) (MeasureSubgroupEquivCondition v)).comp ψ =
      (IsLocalRing.residue (valuationSubringInProof_12 v)).comp j := rfl
  rw [e1, ← Polynomial.hom_eval₂, hj, map_zero]

theorem placeValuation {K ι ι' : Type} [Field K] [Algebra k K] [Fintype ι] [Fintype ι'] (y : ι → K)
    (s : ι' → K) (v : PlaceImpl k K) (hvImpl : RangePolynomialIdentityCondition y v) (hs : ∀ i, s i ∈ Algebra.adjoin k (Set.range y))
    (hy : ∀ i, IsIntegral (Algebra.adjoin k (Set.range s)) (y i)) : RangePolynomialIdentityCondition s v := by
  obtain ⟨hyv, htrImpl⟩ := hvImpl
  have mvPolynomialEqSum : ∀ g : K, v.WithTopCondition g 0 ↔ g ∈ valuationSubringInProof_12 v := fun g =>
    (PlaceImpl.valuationIff_10 v).trans (Valuation.mem_valuationSubring_iff _ _).symm
  have hy0 : ∀ i, y i ∈ valuationSubringInProof_12 v := fun i => (mvPolynomialEqSum _).1 (hyv i)
  have hsP : ∀ i, ∃ P : MvPolynomial ι k, aeval y P = s i := fun i => by
    have := hs i
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    exact this
  choose P hP using hsP
  have hs0 : ∀ i, s i ∈ valuationSubringInProof_12 v := fun i => by
    obtain ⟨h1, _⟩ := polynomialIdentityEqAeval_4 v y hy0 (P i)
    rwa [hP i] at h1
  have hsr : ∀ i, polynomialIdentity v (s i) = aeval (fun j => polynomialIdentity v (y j)) (P i) := fun i => by
    obtain ⟨_, h2⟩ := polynomialIdentityEqAeval_4 v y hy0 (P i)
    rwa [hP i] at h2
  refine ⟨fun i => (mvPolynomialEqSum _).2 (hs0 i), ?_⟩
  rw [← htrImpl]
  congr 1
  apply adjoinAdjoinLeIffEq
  · rintro _ ⟨i, rfl⟩
    show polynomialIdentity v (s i) ∈ _
    rw [hsr i]
    exact IntermediateField.algebra_adjoin_le_adjoin k _
      (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    exact (isIntegralGtPolynomialIdentity_3 v s hs0 (y i) (hy0 i) (hy i)).isAlgebraic

theorem aevalIdentity_469 {K σ : Type} [Field K] [Algebra k K] [Fintype σ] (y : σ → K)
    (D : Derivation k K K) (P : MvPolynomial σ k) :
    D (aeval y P) = ∑ i, aeval y (pderiv i P) * D (y i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [aeval_C, Derivation.map_algebraMap]
  | add p q hp hq => simp [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp]
    simp only [Derivation.leibniz, map_add, map_mul, pderiv_X, aeval_X, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    congr 1
    · simp [Pi.single_apply]
    · exact Finset.sum_congr rfl fun x _ => by ring

theorem aevalEqInl_3 {K : Type} [Field K] [Algebra k K] (S : TwoLeIdealMvPolynomialTrdegData k) {δ J : S.R} (h : MatrixDetCondition_24 S δ J)
    (y : S.ι → K) (hy : S.GeneralPositionImpl y) (D : Fin S.n → Derivation k K K) :
    aeval y δ ^ S.n * arithmeticEqMvPolynomial D (fun b => S.eNNRealIdentity y (.inl b)) = arithmeticEqMvPolynomial D (fun a => y (.inl a)) * aeval y J := by
  classical
  obtain ⟨-, -, N, r, g, c, hJEqVolume, hg, hmem⟩ := h
  have hz : ∀ P ∈ S.I, aeval y P = 0 := fun P hP => by
    have h1 : P ∈ colLeSpan k y := by rw [hy]; exact hP
    exact (RingHom.mem_ker).1 h1
  have key : ∀ a b, aeval y δ * D a (S.eNNRealIdentity y (.inl b)) =
      ∑ c', D a (y (.inl c')) * aeval y (N c' b) := by
    intro a b
    have hb : ∀ i, aeval y δ * aeval y (pderiv i (S.F (.inl b))) =
        aeval y (Sum.elim (fun a => N a b) (fun _ => 0) i) + ∑ s, aeval y (c b s) * aeval y (pderiv i (g s)) := by
      intro i
      have e := hz _ (hmem b i)
      simp only [map_sub, map_mul, map_sum] at e
      rw [sub_sub, sub_eq_zero] at e
      rw [e]
    have hgs : ∀ s, ∑ i, aeval y (pderiv i (g s)) * D a (y i) = 0 := by
      intro s
      rw [← aevalIdentity_469, hz _ (hg s), map_zero]
    rw [TwoLeIdealMvPolynomialTrdegData.eNNRealIdentity, aevalIdentity_469, Finset.mul_sum]
    simp_rw [← mul_assoc, hb, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun i s => aeval y (c b s) * aeval y (pderiv i (g s)) * D a (y i))]
    have h0 : ∑ s, ∑ i, aeval y (c b s) * aeval y (pderiv i (g s)) * D a (y i) = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, hgs s, mul_zero]
    rw [h0, add_zero, Fintype.sum_sum_type]
    simp [mul_comm]
  have hmat : aeval y δ • (Matrix.of fun a b => D a (S.eNNRealIdentity y (.inl b))) =
      (Matrix.of fun a b => D a (y (.inl b))) * (N.map (aeval y)) := by
    ext a b
    simp [Matrix.mul_apply, key]
  have hdetImpl := congrArg Matrix.det hmat
  rw [Matrix.det_smul, Matrix.det_mul, Fintype.card_fin] at hdetImpl
  unfold arithmeticEqMvPolynomial
  rw [hdetImpl, hJEqVolume, AlgHom.map_det]
  rfl

theorem aevalIdentity_834 {σ : Type} (F : IntermediateField k Ω) (x : σ → F) (P : MvPolynomial σ k) :
    ((aeval x P : F) : Ω) = aeval (fun i => (x i : Ω)) P := by
  simp

theorem comapToRingHom_5 (F : IntermediateField k Ω) (O : ValuationSubring Ω) :
    (O.comap F.val.toRingHom).valuation.IsEquiv (O.valuation.comap F.val.toRingHom) := by
  rw [Valuation.isEquiv_iff_valuationSubring, ValuationSubring.valuationSubring_valuation]
  ext x
  rw [Valuation.mem_valuationSubring_iff, Valuation.comap_apply, ValuationSubring.valuation_le_one_iff,
    ValuationSubring.mem_comap]

theorem subgroupIdentity_8 (F : IntermediateField k Ω) (O : ValuationSubring Ω) {m : ℕ} (u : Fin m → F) {β : Ω}
    (h : subgroupInProof_3 O (adjoin k (Set.range fun a => (u a : Ω))) β) :
    ∃ b : F, (b : Ω) = β ∧ subgroupInProof_3 (O.comap F.val.toRingHom) (adjoin k (Set.range u)) b := by
  have hl : adjoin k (Set.range fun a => (u a : Ω)) = lift (adjoin k (Set.range u)) := by
    rw [lift_adjoin, ← Set.range_comp]; rfl
  have e := comapToRingHom_5 F O
  obtain ⟨hm, h0, h1, hg⟩ := h
  rw [hl] at hm hg
  have hLiftLeIdentity : β ∈ F := lift_le _ hm
  set b : F := ⟨β, hLiftLeIdentity⟩ with hb
  have hEMembership : b ∈ adjoin k (Set.range u) := (mem_lift b).1 hm
  refine ⟨b, rfl, hEMembership, fun h => h0 (by simpa [hb] using congrArg Subtype.val h), ?_, ?_⟩
  · have := (e.lt_iff_lt (x := b) (y := 1)).2 (by
      rw [Valuation.comap_apply, Valuation.comap_apply, map_one, map_one]; exact h1)
    rwa [map_one] at this
  · intro a ha ha0
    have hALeL : (a : Ω) ∈ lift (adjoin k (Set.range u)) := (mem_lift a).2 ha
    have hIdealEqHa : (a : Ω) ≠ 0 := fun h => ha0 (Subtype.ext h)
    obtain ⟨n, hn⟩ := hg _ hALeL hIdealEqHa
    refine ⟨n, ?_⟩
    rw [← map_zpow₀]
    refine (e.eq_iff (r := a) (s := b ^ n)).2 ?_
    rw [Valuation.comap_apply, Valuation.comap_apply]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_val, map_zpow₀]
    rw [hn]


theorem detIdentityEqSubgroup (hy : S.GeneralPositionImpl y') (hc : OverValuationCondition O y' D) {β β' : Ω}
    (hβ : subgroupInProof_3 O (adjoin k (Set.range fun a => y' (.inl a))) β)
    (hβ' : subgroupInProof_3 O (adjoin k (Set.range fun a => S.eNNRealIdentity y' (.inl a))) β') :
    ∃ (z : S.ι → ↥(S.detIdentity_2 y')) (InjOnSubmoduleCondition : ValuationSubring ↥(S.detIdentity_2 y')) (b b' : ↥(S.detIdentity_2 y')), S.GeneralPositionImpl z ∧ OverValuationCondition InjOnSubmoduleCondition z D ∧
      S.detIdentity_2 z = ⊤ ∧ subgroupInProof_3 InjOnSubmoduleCondition (adjoin k (Set.range fun a => z (.inl a))) b ∧
      subgroupInProof_3 InjOnSubmoduleCondition (adjoin k (Set.range fun a => S.eNNRealIdentity z (.inl a))) b' ∧
      (InjOnSubmoduleCondition.valuation (aeval z J / aeval z δ ^ S.n) * InjOnSubmoduleCondition.valuation b = InjOnSubmoduleCondition.valuation b' →
        O.valuation (aeval y' J / aeval y' δ ^ S.n) * O.valuation β = O.valuation β') := by
  set F := S.detIdentity_2 y' with hF
  let z : S.ι → F := fun i => ⟨y' i, subset_adjoin k _ ⟨i, rfl⟩⟩
  have hzPImpl : ∀ P : MvPolynomial S.ι k, ((aeval z P : F) : Ω) = aeval y' P := fun P => by
    rw [aevalIdentity_834]
  have e := comapToRingHom_5 F O
  obtain ⟨b, hb, hbG⟩ := subgroupIdentity_8 F O (fun a => z (.inl a)) (β := β) hβ
  obtain ⟨b', hb', hHbSubgroupIdentity⟩ := subgroupIdentity_8 F O (fun a => S.eNNRealIdentity z (.inl a)) (β := β') (by
    have : (fun a => ((S.eNNRealIdentity z (.inl a) : F) : Ω)) = fun a => S.eNNRealIdentity y' (.inl a) := by
      funext a; exact hzPImpl _
    rw [this]; exact hβ')
  refine ⟨z, O.comap F.val.toRingHom, b, b', ?_, ?_, ?_, hbG, hHbSubgroupIdentity, ?_⟩
  · unfold TwoLeIdealMvPolynomialTrdegData.GeneralPositionImpl at hy ⊢
    rw [← hy]
    ext P
    simp only [colLeSpan, RingHom.mem_ker]
    exact ⟨fun h => by rw [← hzPImpl, h]; rfl, fun h => Subtype.ext (by rw [hzPImpl, h]; rfl)⟩
  · obtain ⟨hO, hyO, hD⟩ := hc
    refine ⟨fun c => ?_, fun i => ?_, fun P => ?_⟩
    · rw [ValuationSubring.mem_comap]; simpa using hO c
    · rw [ValuationSubring.mem_comap]; exact hyO i
    · rw [hD P]
      have := e.lt_iff_lt (x := aeval z P) (y := 1)
      simp only [Valuation.comap_apply, map_one] at this
      rw [this, ← hzPImpl P]
      rfl
  · apply lift_injective
    rw [TwoLeIdealMvPolynomialTrdegData.detIdentity_2, lift_adjoin, lift_top, ← Set.range_comp]; rfl
  · intro H
    have H2 : (O.comap F.val.toRingHom).valuation ((aeval z J / aeval z δ ^ S.n) * b) =
        (O.comap F.val.toRingHom).valuation b' := by rw [map_mul, H]
    have H3Impl := (e.eq_iff).1 H2
    simp only [Valuation.comap_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_val, map_mul, map_div₀,
      map_pow] at H3Impl
    rw [← map_mul, ← hb, ← hb', ← hzPImpl, ← hzPImpl]
    convert H3Impl using 2
    simp

theorem valuationIdentity_218 (h : MatrixDetCondition_24 S δ J) (hS : S.lamInProof) (hy : S.GeneralPositionImpl y) (hD : S.IsPrimeTrdegCondition D) (hc : OverValuationCondition O y D)
    (htop : S.detIdentity_2 y = ⊤) {β β' : Ω}
    (hβ : subgroupInProof_3 O (adjoin k (Set.range fun a => y (.inl a))) β) (hβ' : subgroupInProof_3 O (adjoin k (Set.range fun a => S.eNNRealIdentity y (.inl a))) β') :
    O.valuation (aeval y J / aeval y δ ^ S.n) * O.valuation β = O.valuation β' := by
  have hdiscInProof_2 : S.subringInProof_3 y := by unfold TwoLeIdealMvPolynomialTrdegData.subringInProof_3; rw [hy]
  have hy' : S.GeneralPositionImpl (S.eNNRealIdentity y) := (S.generalPositionIff hdiscInProof_2).2 hy
  obtain ⟨hind, hint, hpos⟩ := algebraicIndependentLtAdjoin S y hy
  obtain ⟨linearIndependentInProof_55, hint', injectivePos_2⟩ := algebraicIndependentLtAdjoin S (S.eNNRealIdentity y) hy'
  set E := adjoin k (Set.range fun a => y (.inl a)) with hE
  set E' := adjoin k (Set.range fun a => S.eNNRealIdentity y (.inl a)) with hEImpl
  have hSubLeSelfIdentity : E' ≤ S.detIdentity_2 (S.eNNRealIdentity y) := adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; exact subset_adjoin k _ ⟨.inl a, rfl⟩)
  have happ : S.detIdentity_2 (S.eNNRealIdentity y) ≤ S.detIdentity_2 y := by rw [htop]; exact le_top
  have hmul := relfinrank_mul_relfinrank hSubLeSelfIdentity happ
  rw [S.detIdentityEqPow hy] at hmul
  have hfE : Module.finrank E Ω = E.relfinrank (S.detIdentity_2 y) := by rw [htop, relfinrank_top_right]
  have hFinrankEqRelfinrank : Module.finrank E' Ω = E'.relfinrank (S.detIdentity_2 y) := by rw [htop, relfinrank_top_right]
  have hFinrankEqBy : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank E Ω < p := by
    intro p hp hp0
    have := hS p hp hp0 Ω y hy
    rw [hfE]
    have h1 : 1 ≤ S.d ^ S.n := Nat.one_le_pow _ _ (by have := S.two_le; omega)
    calc E.relfinrank (S.detIdentity_2 y) ≤ E.relfinrank (S.detIdentity_2 y) * S.d ^ S.n := Nat.le_mul_of_pos_right _ h1
      _ < p := this
  have hPushIdentity : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank E' Ω < p := by
    intro p hp hp0
    have := hS p hp hp0 Ω (S.eNNRealIdentity y) hy'
    rw [hFinrankEqRelfinrank, ← hmul]
    exact this
  haveI : FiniteDimensional E Ω := Module.finite_of_finrank_pos (by rw [hfE]; exact hpos)
  haveI : FiniteDimensional E' Ω := Module.finite_of_finrank_pos (by rw [hFinrankEqRelfinrank, ← hmul]; exact Nat.mul_pos injectivePos_2 (by
    have := S.two_le; positivity))

  have htrImpl : Algebra.trdeg k Ω = S.n := by
    have h1 := (S.gEqZero hdiscInProof_2).1 hy
    unfold algebraicIndependentEqZero at h1
    rw [← (topEquiv (F := k) (E := Ω)).trdeg_eq, ← h1]
    show Algebra.trdeg k (⊤ : IntermediateField k Ω) = Algebra.trdeg k (S.detIdentity_2 y)
    rw [htop]
  haveI : FiniteDimensional (adjoin k (Set.range y)) Ω := by
    have h1 : adjoin k (Set.range y) = ⊤ := htop
    rw [h1]
    exact Module.finite_of_finrank_pos (by rw [IntermediateField.finrank_top]; norm_num)
  obtain ⟨v, elimInrSubfield, hvy⟩ := valuationSubringIdentity_8 y O D hc (by rw [htrImpl, ← hD.2.2])
  have hequiv : v.val.IsEquiv O.valuation := by
    have := Valuation.isEquiv_valuation_valuationSubring v.val
    rw [show v.val.valuationSubring = O from elimInrSubfield] at this
    exact this

  have hvt : RangePolynomialIdentityCondition (fun a => y (.inl a)) v :=
    placeValuation y _ v hvy (fun a => Algebra.subset_adjoin ⟨.inl a, rfl⟩) hint
  have hInlEqBy_5 : RangePolynomialIdentityCondition (fun a => S.eNNRealIdentity y (.inl a)) v := by
    refine placeValuation y _ v hvy (fun a => ?_) (fun i => ?_)
    · rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨_, rfl⟩
    · rw [ValuationHeightToolkit.D.isIntegralIffMonic]
      intro O' hO'
      have h1 : ∀ j, S.eNNRealIdentity y j ∈ O' := fun j => (ValuationHeightToolkit.D.isIntegralIffMonic _ _).1 (hint' j) O' hO'
      have h2 : ∀ a ∈ Algebra.adjoin k (Set.range (S.eNNRealIdentity y)), a ∈ O' := by
        intro a ha
        rw [Algebra.adjoin_range_eq_range_aeval] at ha
        obtain ⟨P, rfl⟩ := ha
        have hC : ∀ c : k, algebraMap k Ω c ∈ O' := fun c =>
          hO' _ (Subalgebra.algebraMap_mem _ c)
        induction P using MvPolynomial.induction_on with
        | C a => simpa using hC a
        | add p q hp hq => simpa using O'.add_mem _ _ hp hq
        | mul_X p i hp => simpa using O'.mul_mem _ _ hp (h1 i)
      exact (ValuationHeightToolkit.D.isIntegralIffMonic _ _).1 (S.isIntegralAdjoin_6 hdiscInProof_2 i) O' h2
  have hgen : ∀ {F : IntermediateField k Ω} {b : Ω}, subgroupInProof_3 O F b → v.val b < 1 ∧
      ∀ a ∈ F, a ≠ 0 → ∃ m : ℤ, v.val a = v.val b ^ m := by
    intro F b hb
    refine ⟨?_, fun a ha ha0 => ?_⟩
    · have := (hequiv.lt_iff_lt (x := b) (y := 1)).2 (by simpa using hb.2.2.1)
      simpa using this
    · obtain ⟨m, hm⟩ := hb.2.2.2 a ha ha0
      refine ⟨m, ?_⟩
      rw [← map_zpow₀]
      exact hequiv.eq_iff.2 (by rw [map_zpow₀]; exact hm)
  obtain ⟨A1, D0Impl, hK0, hj0, hONonneg_2⟩ := derivationNeValuationIdentity (fun a => y (.inl a)) hind hFinrankEqBy v hvt β hβ.1 hβ.2.1
    (hgen hβ).1 (hgen hβ).2
  obtain ⟨B1Impl, D1, hK1, hj1, hPrimrecSuccIdentity⟩ := derivationNeValuationIdentity (fun a => S.eNNRealIdentity y (.inl a)) linearIndependentInProof_55 hPushIdentity v hInlEqBy_5 β' hβ'.1
    hβ'.2.1 (hgen hβ').1 (hgen hβ').2
  have hδ : aeval y δ ≠ 0 := by
    intro h0
    apply h.1
    rw [← hy]
    exact h0
  set r := aeval y J / aeval y δ ^ S.n with hr
  have hch : ∀ D : Fin S.n → Derivation k Ω Ω, arithmeticEqMvPolynomial D (fun b => S.eNNRealIdentity y (.inl b)) = arithmeticEqMvPolynomial D (fun a => y (.inl a)) * r := by
    intro D
    have := aevalEqInl_3 S h y hy D
    rw [hr, mul_div_assoc', eq_div_iff (pow_ne_zero _ hδ), mul_comm _ (aeval y δ ^ S.n), this]
  have hCardEqMulLeMul_2 := hch D1
  have hToNatEqToNatOfNonneg := hch D0Impl
  have hr0 : r ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hCardEqMulLeMul_2; exact hj1 hCardEqMulLeMul_2
  have hInlDistinct_5 : arithmeticEqMvPolynomial D1 (fun a => y (.inl a)) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hCardEqMulLeMul_2; exact hj1 hCardEqMulLeMul_2
  have hInlDistinct_6 : arithmeticEqMvPolynomial D0Impl (fun b => S.eNNRealIdentity y (.inl b)) ≠ 0 := by
    rw [hToNatEqToNatOfNonneg]; exact mul_ne_zero hj0 hr0
  have e1 := (v.valuationIff_3 hInlDistinct_5).1 (A1 D1 hK1)
  have e2 := (v.valuationIff_3 hInlDistinct_6).1 (B1Impl D0Impl hK0)
  rw [hCardEqMulLeMul_2, v.orderIdentity_2 hInlDistinct_5 hr0] at hPrimrecSuccIdentity
  rw [hToNatEqToNatOfNonneg, v.orderIdentity_2 hj0 hr0, hONonneg_2] at e2
  have hordImpl : v.valuationIdentity (r * β) = v.valuationIdentity β' := by
    rw [v.orderIdentity_2 hr0 hβ.2.1]; omega
  have hvalImpl : v.val (r * β) = v.val β' := by
    rw [v.aevalEqC (mul_ne_zero hr0 hβ.2.1), v.aevalEqC hβ'.2.1, hordImpl]
  rw [← map_mul]
  exact hequiv.eq_iff.1 hvalImpl

theorem MatrixDetCondition_24.val (h : MatrixDetCondition_24 S δ J) (hS : S.lamInProof) (hy : S.GeneralPositionImpl y) (hD : S.IsPrimeTrdegCondition D) (hc : OverValuationCondition O y D) {β β' : Ω}
    (hβ : subgroupInProof_3 O (adjoin k (Set.range fun a => y (.inl a))) β) (hβ' : subgroupInProof_3 O (adjoin k (Set.range fun a => S.eNNRealIdentity y (.inl a))) β') :
    O.valuation (aeval y J / aeval y δ ^ S.n) * O.valuation β = O.valuation β' := by
  obtain ⟨z, InjOnSubmoduleCondition, b, b', h1, h2, h3, h4, h5, h6Impl⟩ := detIdentityEqSubgroup hy hc hβ hβ'
  exact h6Impl (valuationIdentity_218 h hS h1 hD h2 h3 h4 h5)
def mvPolynomialInProof_22 (S : TwoLeIdealMvPolynomialTrdegData k) (δ J : S.R) (l : ℕ) (y : S.ι → Ω) : Ω :=
  ∏ i ∈ Finset.range l, aeval (S.eNNRealIdentity^[i] y) J / aeval (S.eNNRealIdentity^[i] y) δ ^ S.n
theorem addLeRange_6 (p : ℕ → Prop) [DecidablePred p] (n c L l : ℕ)
    (hl : 2 * c + 2 * n * L < l) (hV : l ≤ n * ((Finset.range l).filter p).card + c) :
    ∃ m, m + L ≤ l ∧ ∀ u ≤ L, u ≤ 2 * n * ((Finset.range u).filter fun i => p (m + i)).card := by
  classical
  set g : ℕ → ℕ := fun i => if p i then 1 else 0 with hg
  have hcard : ∀ a u, ((Finset.range u).filter fun i => p (a + i)).card = ∑ i ∈ Finset.range u, g (a + i) := by
    intro a u; rw [Finset.card_filter]
  have hcard0 : ∀ u, ((Finset.range u).filter p).card = ∑ i ∈ Finset.range u, g i := by
    intro u; rw [Finset.card_filter]
  have genBound_6 : ∀ i, g i ≤ 1 := by intro i; simp only [hg]; split_ifs <;> omega
  have hSumLeN : ∀ a u, ∑ i ∈ Finset.range u, g (a + i) ≤ u := by
    intro a u
    calc ∑ i ∈ Finset.range u, g (a + i) ≤ ∑ _i ∈ Finset.range u, 1 := Finset.sum_le_sum fun i _ => genBound_6 _
      _ = u := by simp
  set V : ℕ → ℕ := fun i => ∑ t ∈ Finset.range i, g t with hVdef
  have hAddEqRange : ∀ a u, V (a + u) = V a + ∑ i ∈ Finset.range u, g (a + i) := fun a u => Finset.sum_range_add _ _ _
  set f : ℕ → ℤ := fun i => 2 * n * (V i : ℤ) - i with hfdefImpl
  obtain ⟨m, hm, hminImpl⟩ := Finset.exists_min_image (Finset.range (l + 1)) f ⟨0, by simp⟩
  have hm' : m ≤ l := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hm
  have rEqZero : f 0 = 0 := by simp [hfdefImpl, hVdef]
  have hfm : f m ≤ 0 := rEqZero ▸ hminImpl 0 (by simp)
  have hSliceEqBy : 2 * (n : ℤ) * (V m : ℤ) - m ≤ 0 := by simpa [hfdefImpl] using hfm
  have hVl : l ≤ n * V l + c := by rw [hcard0] at hV; exact hV
  refine ⟨m, ?_, ?_⟩
  · by_contra hcon
    obtain ⟨r, hr⟩ : ∃ r, l = m + r := ⟨l - m, by omega⟩
    have hAevalDistinct : r < L := by omega
    have h1 := hAddEqRange m r
    have h2 := hSumLeN m r
    rw [← hr] at h1
    set s := ∑ i ∈ Finset.range r, g (m + i)
    have h3 : n * s ≤ n * L := Nat.mul_le_mul_left n (by omega)
    have hAddEqBy_198 : (l : ℤ) ≤ n * ((V m : ℤ) + s) + c := by
      have := hVl; rw [h1] at this; exact_mod_cast this
    have h3Impl : (n : ℤ) * s ≤ n * L := by exact_mod_cast h3
    have hl' : 2 * (c : ℤ) + 2 * n * L < l := by exact_mod_cast hl
    have hr' : (l : ℤ) = m + r := by exact_mod_cast hr
    nlinarith
  · intro u hu
    have hmuImpl : m + u ∈ Finset.range (l + 1) := by
      by_contra hcon
      have : l < m + u := by simpa [Finset.mem_range] using hcon
      exact absurd this (by
        have key : m + L ≤ l := by
          by_contra hc2Impl
          obtain ⟨r, hr⟩ : ∃ r, l = m + r := ⟨l - m, by omega⟩
          have hAevalDistinct : r < L := by omega
          have h1 := hAddEqRange m r
          have h2 := hSumLeN m r
          rw [← hr] at h1
          set s := ∑ i ∈ Finset.range r, g (m + i)
          have h3 : n * s ≤ n * L := Nat.mul_le_mul_left n (by omega)
          have hAddEqBy_198 : (l : ℤ) ≤ n * ((V m : ℤ) + s) + c := by
            have := hVl; rw [h1] at this; exact_mod_cast this
          have h3Impl : (n : ℤ) * s ≤ n * L := by exact_mod_cast h3
          have hl' : 2 * (c : ℤ) + 2 * n * L < l := by exact_mod_cast hl
          have hr' : (l : ℤ) = m + r := by exact_mod_cast hr
          nlinarith
        omega)
    have hle := hminImpl _ hmuImpl
    have h1 := hAddEqRange m u
    rw [hcard]
    set s := ∑ i ∈ Finset.range u, g (m + i)
    have : f m ≤ 2 * n * ((V m : ℤ) + s) - (m + u : ℕ) := by
      have := hle; simp only [hfdefImpl] at this ⊢; rw [h1] at this; push_cast at this ⊢; linarith
    simp only [hfdefImpl] at this
    have : (u : ℤ) ≤ 2 * n * s := by push_cast at this; linarith
    exact_mod_cast this


open Classical in
theorem powEqMvPolynomial_2 (S : TwoLeIdealMvPolynomialTrdegData k) (Δ : S.R) (z : S.ι → k) (C : ℕ)
    (hbig : ∀ l, ∃ y, S.subringInProof_3 y ∧ S.eNNRealIdentity^[l] y = z ∧ S.d ^ l ≤
      C * S.d ^ (S.n * ((Finset.range l).filter fun i => MvPolynomial.eval (S.eNNRealIdentity^[i] y) Δ = 0).card)) (L : ℕ) :
    ∃ (w : ℕ → S.ι → k) (j : ℕ), S.eNNRealIdentity^[j] (w 0) = z ∧ ∀ u ≤ L, S.eNNRealIdentity (w (u + 1)) = w u ∧
      u ≤ 2 * S.n * {i | i < u ∧ MvPolynomial.eval (w i) Δ = 0}.ncard := by
  obtain ⟨y, hy, hyz, distInProof_13⟩ := hbig (2 * C + 2 * S.n * (L + 2) + 1)
  set l := 2 * C + 2 * S.n * (L + 2) + 1 with hl
  set V := ((Finset.range l).filter fun i => MvPolynomial.eval (S.eNNRealIdentity^[i] y) Δ = 0).card with hVdef
  have hDepEqAlgebraMap : l ≤ S.n * V + C := by
    by_contra hcon
    have h2 : 1 < S.d := by have := S.two_le; omega
    have h3 : C + 1 < S.d ^ (C + 1) := Nat.lt_pow_self h2
    have h4 : S.d ^ (S.n * V) * S.d ^ (C + 1) ≤ S.d ^ l := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have hX : 0 < S.d ^ (S.n * V) := by positivity
    nlinarith
  have hrefl : ((Finset.range l).filter fun i => MvPolynomial.eval (S.eNNRealIdentity^[l - 1 - i] y) Δ = 0).card = V := by
    rw [hVdef, Finset.card_filter, Finset.card_filter]
    exact Finset.sum_range_reflect (fun j => if MvPolynomial.eval (S.eNNRealIdentity^[j] y) Δ = 0 then 1 else 0) l
  obtain ⟨m, hm, hCutEqMin⟩ := addLeRange_6 (fun i => MvPolynomial.eval (S.eNNRealIdentity^[l - 1 - i] y) Δ = 0) S.n C (L + 2) l
    (by omega) (by rw [hrefl]; exact hDepEqAlgebraMap)
  refine ⟨fun i => S.eNNRealIdentity^[l - 1 - (m + i)] y, m + 1, ?_, ?_⟩
  · show S.eNNRealIdentity^[m + 1] (S.eNNRealIdentity^[l - 1 - (m + 0)] y) = z
    rw [← Function.iterate_add_apply, ← hyz]
    congr 1
    omega
  · intro u hu
    refine ⟨?_, ?_⟩
    · show S.eNNRealIdentity (S.eNNRealIdentity^[l - 1 - (m + (u + 1))] y) = S.eNNRealIdentity^[l - 1 - (m + u)] y
      rw [← Function.iterate_succ_apply' S.eNNRealIdentity]
      congr 1
      omega
    · have hc := hCutEqMin u (by omega)
      have hs : {i | i < u ∧ MvPolynomial.eval (S.eNNRealIdentity^[l - 1 - (m + i)] y) Δ = 0} =
          ↑((Finset.range u).filter fun i => MvPolynomial.eval (S.eNNRealIdentity^[l - 1 - (m + i)] y) Δ = 0) := by
        ext i; simp
      rw [hs, Set.ncard_coe_finset]
      exact hc

open Classical in
theorem locLeRange (S : TwoLeIdealMvPolynomialTrdegData k) (hS : S.lamInProof) (Δ : S.R) (hΔ : ∀ D : Ideal S.R, Δ ∉ D → S.Loc 1 D 1) :
    ∀ (l : ℕ) (y : S.ι → k), S.subringInProof_3 y → ∃ e, S.Loc l (colLeSpan k y) e ∧
      e ≤ S.d ^ (S.n * ((Finset.range l).filter fun i => MvPolynomial.eval (S.eNNRealIdentity^[i] y) Δ = 0).card) := by
  have hprime : ∀ y : S.ι → k, (colLeSpan k y).IsPrime := fun y => by unfold colLeSpan; exact RingHom.ker_isPrime _
  intro l
  induction l with
  | zero =>
    intro y hy
    obtain ⟨e, -, he, hl, -⟩ := S.algebraMapMemPolynomial hS 0 (hprime y) hy
    exact ⟨e, hl, by simpa using he⟩
  | succ l ih =>
    intro y hy
    obtain ⟨e', heImpl, hb'⟩ := ih (S.eNNRealIdentity y) hy.eNNRealIdentity
    have hpushImpl : S.push^[1] (colLeSpan k y) = colLeSpan k (S.eNNRealIdentity y) := by rw [Function.iterate_one, S.pushIdentity_2]
    have he'' : S.Loc l (S.push^[1] (colLeSpan k y)) e' := by rw [hpushImpl]; exact heImpl
    have hc : ((Finset.range (l + 1)).filter fun i => MvPolynomial.eval (S.eNNRealIdentity^[i] y) Δ = 0).card =
        (if MvPolynomial.eval y Δ = 0 then 1 else 0) +
          ((Finset.range l).filter fun i => MvPolynomial.eval (S.eNNRealIdentity^[i] (S.eNNRealIdentity y)) Δ = 0).card := by
      rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ', add_comm]
      congr 1
    by_cases hz : MvPolynomial.eval y Δ = 0
    · obtain ⟨e1, -, he1, hl1Impl, -⟩ := S.algebraMapMemPolynomial hS 1 (hprime y) hy
      refine ⟨e1 * e', ?_, ?_⟩
      · have := S.locInProof_29 hS hl1Impl he''
        rwa [add_comm] at this
      · rw [hc, if_pos hz, mul_add, pow_add, mul_one]
        exact Nat.mul_le_mul (by simpa using he1) hb'
    · have h1 : S.Loc 1 (colLeSpan k y) 1 := hΔ _ (by
        simp only [colLeSpan, RingHom.mem_ker, MvPolynomial.coe_aeval_eq_eval]; exact hz)
      refine ⟨1 * e', ?_, ?_⟩
      · have := S.locInProof_29 hS h1 he''
        rwa [add_comm] at this
      · rw [hc, if_neg hz]
        simpa using hb'

theorem powEqEval_4 (hS : S.lamInProof) {Δ : S.R} (hΔ : ∀ D : Ideal S.R, Δ ∉ D → S.Loc 1 D 1) {z : S.ι → k} (hz : S.subringInProof_3 z)
    (h : ¬ S.SubringEvalCondition_3 z) (L : ℕ) : ∃ (w : ℕ → S.ι → k) (j : ℕ), S.eNNRealIdentity^[j] (w 0) = z ∧ ∀ u ≤ L, S.eNNRealIdentity (w (u + 1)) = w u ∧
      u ≤ 2 * S.n * {i | i < u ∧ eval (w i) Δ = 0}.ncard := by
  obtain ⟨P, hP, hPz⟩ : ∃ P ∉ S.I, ∀ (j : ℕ) (z' : S.ι → k), S.subringInProof_3 z' → S.eNNRealIdentity^[j] z' = z → eval z' P = 0 := by
    by_contra hc
    apply h
    intro P hP
    by_contra hc2Impl
    apply hc
    refine ⟨P, hP, fun j z' h1 h2 => ?_⟩
    by_contra h3
    exact hc2Impl ⟨j, z', h1, h2, h3⟩
  obtain ⟨C, hC⟩ := S.subringLePow_3 hP
  refine powEqMvPolynomial_2 S Δ z C ?_ L
  intro l
  obtain ⟨y, e, hy, hyz, hloc, hbl⟩ := S.subringEqLoc (Ω := k) hS l hz
  obtain ⟨e', hLogGt, hb'⟩ := locLeRange S hS Δ hΔ l y hy
  obtain ⟨e0, -, -, -, huniq⟩ := S.algebraMapMemPolynomial hS l (D := colLeSpan k y) (by unfold colLeSpan; exact RingHom.ker_isPrime _) hy
  have hee : e = e' := (huniq e hloc).trans (huniq e' hLogGt).symm
  have hSLeUniv : {y' | S.subringInProof_3 y' ∧ S.eNNRealIdentity^[l] y' = z ∧ aeval y' P = 0} = {y' | S.subringInProof_3 y' ∧ S.eNNRealIdentity^[l] y' = z} := by
    ext y'
    simp only [Set.mem_setOf_eq]
    constructor
    · exact fun h => ⟨h.1, h.2.1⟩
    · intro h
      exact ⟨h.1, h.2, by simpa [MvPolynomial.coe_aeval_eq_eval] using hPz l y' h.1 h.2⟩
  have hClosureMembership := hC k l z
  rw [hSLeUniv] at hClosureMembership
  refine ⟨y, hy, hyz, ?_⟩
  have hpos : 0 < S.d ^ (l * S.n) := by have := S.two_le; positivity
  have hm : S.d ^ (l * S.n) * S.d ^ l ≤ S.d ^ (l * S.n) * (C * e) := by
    calc S.d ^ (l * S.n) * S.d ^ l ≤ e * {y' | S.subringInProof_3 y' ∧ S.eNNRealIdentity^[l] y' = z}.ncard * S.d ^ l :=
          Nat.mul_le_mul_right _ hbl
      _ = e * ({y' | S.subringInProof_3 y' ∧ S.eNNRealIdentity^[l] y' = z}.ncard * S.d ^ l) := by ring
      _ ≤ e * (C * S.d ^ (l * S.n)) := Nat.mul_le_mul_left _ hClosureMembership
      _ = S.d ^ (l * S.n) * (C * e) := by ring
  calc S.d ^ l ≤ C * e := Nat.le_of_mul_le_mul_left hm hpos
    _ ≤ _ := Nat.mul_le_mul_left _ (hee ▸ hb')
end

theorem powMemAdd_8 {R : Type} [CommRing R] (φ : R →+* R) (p : ℕ → Ideal R)
    (hφ : ∀ u, (p (u + 1)).comap φ = p u) (b : ℕ) : ∀ (n : ℕ) (a : R), a ∈ p n → φ^[b] a ∈ p (n + b) := by
  induction b with
  | zero => intro n a ha; simpa using ha
  | succ b ih =>
    intro n a ha
    have h1 : φ a ∈ p (n + 1) := by
      have : a ∈ (p (n + 1)).comap φ := by rw [hφ n]; exact ha
      exact this
    have h2 := ih (n + 1) (φ a) h1
    rw [Function.iterate_succ_apply]
    have e : n + 1 + b = n + (b + 1) := by omega
    rw [e] at h2
    exact h2

theorem powPos_30 {R : Type} [CommRing R] [IsNoetherianRing R] (φ : R →+* R) (p : ℕ → Ideal R) (hp : ∀ u, (p u).IsPrime)
    (hφ : ∀ u, (p (u + 1)).comap φ = p u) {g : R} (h : ¬ CompletionCondition {u | g ∈ p u}) : ∃ (Y : Ideal R) (b u : ℕ), 0 < b ∧ g ∈ Y ∧
      (∀ a ∈ Y, φ^[b] a ∈ Y) ∧ Y ≤ p u := by
  obtain ⟨Y, hMvPolynomialOptionEquivPolynomialAdjoin_7, hL, hmax⟩ := isPrimeNotMem p hp {u | g ∈ p u} h
  have hMulMemDep : g ∈ Y := by
    by_contra hg
    apply hL
    refine CompletionCondition.mono (hmax g hg) ?_
    intro u hu
    exact ⟨hu.1, hu.2, hu.1⟩
  obtain ⟨b, hb, hT⟩ := tendstoStrictBound hL
  have hNeInProof : ({u | u ∈ {u | g ∈ p u} ∧ Y ≤ p u} : Set ℕ).Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty] at he
    apply hL
    rw [he]
    exact CompletionCondition.ncardUnfold Set.finite_empty
  obtain ⟨u, hMvPolynomialOptionEquivPolynomialAdjoin_8, hu2⟩ := hNeInProof
  refine ⟨Y, b, u, hb, hMulMemDep, ?_, hu2⟩
  intro a ha
  by_contra hab
  apply hT
  have hA := (addIff_8 {u | u ∈ {u | g ∈ p u} ∧ Y ≤ p u ∧ φ^[b] a ∈ p u} b).2 (hmax _ hab)
  refine CompletionCondition.mono hA ?_
  intro n hn
  obtain ⟨hn1, hn2⟩ := hn
  exact ⟨hn2.1, hn2.2, powMemAdd_8 φ p hφ b n a (hn1.2 ha)⟩
def MvPolynomialCardCondition_27 {Ω ι : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (V : ValuationSubring AlgebraicClosureCarrier) (W : ValuationSubring Ω) (t : ι → Ω) : Prop :=
  ∀ P : MvPolynomial ι AlgebraicClosureCarrier, CoeffValuationSubringCondition V P → aeval t P ∈ W ∧ (W.valuation (aeval t P) < 1 ↔ mvPolynomialInProof_256 V P = 0)
theorem aevalMemSubring_6 {Ω ι : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] [Fintype ι] (V : ValuationSubring AlgebraicClosureCarrier)
    (t : ι → Ω) (P : MvPolynomial ι AlgebraicClosureCarrier) (hP : CoeffValuationSubringCondition V P) :
    aeval t P ∈ Subring.closure (algebraMap AlgebraicClosureCarrier Ω '' V ∪ Set.range t) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Subring.sum_mem _ fun d _ => Subring.mul_mem _ ?_ (Subring.prod_mem _ fun i _ => Subring.pow_mem _ ?_ _)
  · exact Subring.subset_closure (Or.inl ⟨_, hP d, rfl⟩)
  · exact Subring.subset_closure (Or.inr ⟨i, rfl⟩)

theorem valueEqZero_1399 (V : ValuationSubring AlgebraicClosureCarrier) : isLocalRingResidue V 0 = 0 := by
  rw [isLocalRingResidue, dite_cond_eq_true (eq_true V.zero_mem)]
  exact map_zero (IsLocalRing.residue V)

theorem coeffIdentity_263 {ι : Type} (V : ValuationSubring AlgebraicClosureCarrier) (P : MvPolynomial ι AlgebraicClosureCarrier)
    (m : ι →₀ ℕ) : (mvPolynomialInProof_256 V P).coeff m = isLocalRingResidue V (P.coeff m) := by
  classical
  unfold mvPolynomialInProof_256
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h]
    exact (valueEqZero_1399 V).symm

theorem valuationIff_61 {c : AlgebraicClosureCarrier} (V : ValuationSubring AlgebraicClosureCarrier) (hc : c ∈ V) :
    isLocalRingResidue V c = 0 ↔ V.valuation c < 1 := by
  simp only [isLocalRingResidue, hc, dite_true]
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]

theorem valuationIff_89 {K : Type} [Field K] (O : ValuationSubring K) {y : K} (hy : y ≠ 0) :
    O.valuation y < 1 ↔ y⁻¹ ∉ O := by
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
  simp [hy]

theorem valuationIff_110 {Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (V : ValuationSubring AlgebraicClosureCarrier)
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap AlgebraicClosureCarrier Ω) = V) (c : AlgebraicClosureCarrier) :
    O.valuation (algebraMap AlgebraicClosureCarrier Ω c) < 1 ↔ V.valuation c < 1 := by
  by_cases h0 : c = 0
  · subst h0; simp
  have h1 : algebraMap AlgebraicClosureCarrier Ω c ≠ 0 := (map_ne_zero _).2 h0
  rw [valuationIff_89 O h1, valuationIff_89 V h0, ← map_inv₀, ← hO,
    ValuationSubring.mem_comap]

theorem valuationIff_83 {Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (V : ValuationSubring AlgebraicClosureCarrier)
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap AlgebraicClosureCarrier Ω) = V) (c : AlgebraicClosureCarrier) :
    O.valuation (algebraMap AlgebraicClosureCarrier Ω c) ≤ 1 ↔ c ∈ V := by
  rw [ValuationSubring.valuation_le_one_iff, ← hO, ValuationSubring.mem_comap]

theorem valuationIff_100 {Ω ι : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (V : ValuationSubring AlgebraicClosureCarrier)
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap AlgebraicClosureCarrier Ω) = V) (t : ι → Ω)
    (hvalImpl : ∀ P : MvPolynomial ι AlgebraicClosureCarrier,
      O.valuation (aeval t P) = P.support.sup fun α => O.valuation (algebraMap AlgebraicClosureCarrier Ω (P.coeff α)))
    (P : MvPolynomial ι AlgebraicClosureCarrier) : O.valuation (aeval t P) ≤ 1 ↔ CoeffValuationSubringCondition V P := by
  rw [hvalImpl, Finset.sup_le_iff]
  constructor
  · intro h m
    by_cases hm : m ∈ P.support
    · exact (valuationIff_83 V O hO _).1 (h m hm)
    · rw [MvPolynomial.notMem_support_iff.mp hm]; exact V.zero_mem
  · intro h m _
    exact (valuationIff_83 V O hO _).2 (h m)

theorem valuationIff_87 {Ω ι : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (V : ValuationSubring AlgebraicClosureCarrier)
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap AlgebraicClosureCarrier Ω) = V) (t : ι → Ω)
    (hvalImpl : ∀ P : MvPolynomial ι AlgebraicClosureCarrier,
      O.valuation (aeval t P) = P.support.sup fun α => O.valuation (algebraMap AlgebraicClosureCarrier Ω (P.coeff α)))
    (P : MvPolynomial ι AlgebraicClosureCarrier) (hP : CoeffValuationSubringCondition V P) : O.valuation (aeval t P) < 1 ↔ mvPolynomialInProof_256 V P = 0 := by
  rw [hvalImpl, Finset.sup_lt_iff (by rw [bot_eq_zero'']; exact zero_lt_iff.2 one_ne_zero)]
  rw [MvPolynomial.ext_iff]
  simp only [coeffIdentity_263, AddMonoidAlgebra.coeff_zero]
  constructor
  · intro h m
    by_cases hm : m ∈ P.support
    · exact (valuationIff_61 V (hP m)).2 ((valuationIff_110 V O hO _).1 (h m hm))
    · rw [MvPolynomial.notMem_support_iff.mp hm]; exact valueEqZero_1399 V
  · intro h m _
    exact (valuationIff_110 V O hO _).2 ((valuationIff_61 V (hP m)).1 (h m))

theorem toMvPolynomialEqCoeff {K : Type} [Field K] (p : Polynomial K) (n : ℕ) :
    (p.toMvPolynomial ()).coeff (Finsupp.single () n) = p.coeff n := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, MvPolynomial.coeff_add, hp, hq, Polynomial.coeff_add]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.toMvPolynomial_C,
      Polynomial.toMvPolynomial_X, MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.coeff_monomial,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
    simp only [(Finsupp.single_injective ()).eq_iff]

theorem coeffMemO_7 {K : Type} [Field K] (O : ValuationSubring K) (F Q G : Polynomial K)
    (hF : F.Monic) (hG : G = F * Q) (hCoeffMemSubring : ∀ n, G.coeff n ∈ O) (hAlgebraMapNeZero : G.leadingCoeff ≠ 0)
    (hl : G.leadingCoeff⁻¹ ∈ O) (n : ℕ) : F.coeff n ∈ O := by
  classical
  let L := FractionRing (MvPolynomial Unit K)
  let x : Unit → L := fun s => algebraMap (MvPolynomial Unit K) L (MvPolynomial.X s)
  have hx : AlgebraicIndependent K x :=
    (MvPolynomial.algebraicIndependent_X _ _ :
      AlgebraicIndependent K (MvPolynomial.X : Unit → MvPolynomial Unit K)).map'
      (f := IsScalarTower.toAlgHom K (MvPolynomial Unit K) L) (IsFractionRing.injective _ _)
  obtain ⟨O', hcomap, hO'⟩ := comapEqMvPolynomial O x hx
  have hmem : ∀ c : K, algebraMap K L c ∈ O' ↔ c ∈ O := fun c => by
    rw [← ValuationSubring.mem_comap, hcomap]
  let ν : Polynomial K → O'.ValueGroup := fun p => O'.valuation (Polynomial.aeval (x ()) p)
  have hν : ∀ p : Polynomial K, ν p = (p.toMvPolynomial ()).support.sup
      fun α => O'.valuation (algebraMap K L ((p.toMvPolynomial ()).coeff α)) := fun p => by
    show O'.valuation (Polynomial.aeval (x ()) p) = _
    rw [← MvPolynomial.aeval_toMvPolynomial x () p, hO']
  have hcoefImpl : ∀ (p : Polynomial K) (k : ℕ), O'.valuation (algebraMap K L (p.coeff k)) ≤ ν p := fun p k => by
    rw [hν]
    by_cases hk : p.coeff k = 0
    · rw [hk, map_zero, map_zero]; exact zero_le'
    · have hα : Finsupp.single () k ∈ (p.toMvPolynomial ()).support := by
        rw [MvPolynomial.mem_support_iff, toMvPolynomialEqCoeff]; exact hk
      have := Finset.le_sup (f := fun α => O'.valuation (algebraMap K L ((p.toMvPolynomial ()).coeff α))) hα
      rwa [toMvPolynomialEqCoeff] at this
  have hG1Impl : ν G ≤ 1 := by
    rw [hν]
    refine Finset.sup_le fun α _ => ?_
    rw [ValuationSubring.valuation_le_one_iff, hmem,
      show α = Finsupp.single () (α ()) from Finsupp.unique_single α, toMvPolynomialEqCoeff]
    exact hCoeffMemSubring _
  have hlc : G.leadingCoeff = Q.leadingCoeff := by
    rw [hG, Polynomial.leadingCoeff_mul, hF.leadingCoeff, one_mul]
  have hQ1Impl : 1 ≤ ν Q := by
    refine le_trans ?_ (hcoefImpl Q Q.natDegree)
    have e1 : Q.coeff Q.natDegree = G.leadingCoeff := hlc.symm
    rw [e1]
    have h2 : (algebraMap K L G.leadingCoeff)⁻¹ ∈ O' := by rw [← map_inv₀, hmem]; exact hl
    have h3 := O'.valuation.map_mul (algebraMap K L G.leadingCoeff) (algebraMap K L G.leadingCoeff)⁻¹
    rw [mul_inv_cancel₀ ((map_ne_zero _).2 hAlgebraMapNeZero), map_one] at h3
    calc (1 : O'.ValueGroup) = _ := h3
      _ ≤ _ := mul_le_of_le_one_right' ((ValuationSubring.valuation_le_one_iff _ _).2 h2)
  have hF1Impl : ν F ≤ 1 := by
    have hm : ν G = ν F * ν Q := by
      show O'.valuation (Polynomial.aeval (x ()) G) =
        O'.valuation (Polynomial.aeval (x ()) F) * O'.valuation (Polynomial.aeval (x ()) Q)
      rw [hG, map_mul, map_mul]
    calc ν F ≤ ν F * ν Q := le_mul_of_one_le_right' hQ1Impl
      _ = ν G := hm.symm
      _ ≤ 1 := hG1Impl
  rw [← hmem, ← ValuationSubring.valuation_le_one_iff]
  exact (hcoefImpl F n).trans hF1Impl

theorem yMemO_6 {Ω ι : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (V : ValuationSubring AlgebraicClosureCarrier)
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap AlgebraicClosureCarrier Ω) = V) (t : ι → Ω)
    (hvalImpl : ∀ P : MvPolynomial ι AlgebraicClosureCarrier,
      O.valuation (aeval t P) = P.support.sup fun α => O.valuation (algebraMap AlgebraicClosureCarrier Ω (P.coeff α))) :
    ∀ y ∈ Subring.closure (algebraMap AlgebraicClosureCarrier Ω '' V ∪ Set.range t), y ∈ O := by
  classical
  have : Subring.closure (algebraMap AlgebraicClosureCarrier Ω '' V ∪ Set.range t) ≤ O.toSubring := by
    rw [Subring.closure_le]
    rintro _ (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
    · show _ ∈ O
      rw [← ValuationSubring.valuation_le_one_iff, valuationIff_83 V O hO]
      exact hc
    · show _ ∈ O
      rw [← MvPolynomial.aeval_X (R := AlgebraicClosureCarrier) t i, ← ValuationSubring.valuation_le_one_iff,
        valuationIff_100 V O hO t hvalImpl]
      intro m
      rw [MvPolynomial.coeff_X']
      split_ifs
      exacts [V.one_mem, V.zero_mem]
  exact fun y hy => this hy

theorem isIntegralSubring_2 {Ω ι : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] [Fintype ι] (V : ValuationSubring AlgebraicClosureCarrier)
    {t : ι → Ω} (ht : AlgebraicIndependent AlgebraicClosureCarrier t) {a : Ω} (ha : IsIntegral (Algebra.adjoin AlgebraicClosureCarrier (Set.range t)) a)
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap AlgebraicClosureCarrier Ω) = V)
    (hvalImpl : ∀ P : MvPolynomial ι AlgebraicClosureCarrier,
      O.valuation (aeval t P) = P.support.sup fun α => O.valuation (algebraMap AlgebraicClosureCarrier Ω (P.coeff α)))
    (G : Polynomial Ω) (hCoeffMemSubring : ∀ n, G.coeff n ∈ Subring.closure (algebraMap AlgebraicClosureCarrier Ω '' V ∪ Set.range t))
    (hPolynomialEqZero_2 : Polynomial.eval a G = 0) (hAlgebraMapNeZero : G.leadingCoeff ≠ 0) (hl : G.leadingCoeff⁻¹ ∈ O) :
    IsIntegral (Subring.closure (algebraMap AlgebraicClosureCarrier Ω '' V ∪ Set.range t)) a := by
  classical
  set B := Subring.closure (algebraMap AlgebraicClosureCarrier Ω '' V ∪ Set.range t) with hB
  let _ : Algebra (MvPolynomial ι AlgebraicClosureCarrier) Ω := (aeval t : MvPolynomial ι AlgebraicClosureCarrier →ₐ[AlgebraicClosureCarrier] Ω).toRingHom.toAlgebra
  have ham : ∀ P : MvPolynomial ι AlgebraicClosureCarrier, algebraMap (MvPolynomial ι AlgebraicClosureCarrier) Ω P = aeval t P := fun _ => rfl
  have hinj : Function.Injective (algebraMap (MvPolynomial ι AlgebraicClosureCarrier) Ω) :=
    algebraicIndependent_iff_injective_aeval.1 ht
  have : Module.IsTorsionFree (MvPolynomial ι AlgebraicClosureCarrier) Ω :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have haR : IsIntegral (MvPolynomial ι AlgebraicClosureCarrier) a := by
    obtain ⟨p, hpmImpl, hp⟩ := ha
    refine ⟨p.map (ht.aevalEquiv.symm : Algebra.adjoin AlgebraicClosureCarrier (Set.range t) ≃ₐ[AlgebraicClosureCarrier] MvPolynomial ι AlgebraicClosureCarrier).toRingEquiv.toRingHom,
      hpmImpl.map _, ?_⟩
    have e : (algebraMap (MvPolynomial ι AlgebraicClosureCarrier) Ω).comp
        (ht.aevalEquiv.symm : Algebra.adjoin AlgebraicClosureCarrier (Set.range t) ≃ₐ[AlgebraicClosureCarrier] MvPolynomial ι AlgebraicClosureCarrier).toRingEquiv.toRingHom =
        algebraMap (Algebra.adjoin AlgebraicClosureCarrier (Set.range t)) Ω := RingHom.ext fun y => ht.aeval_repr y
    rw [Polynomial.eval₂_map, e]
    exact hp
  have integerInProof_17 : ∀ y ∈ B, y ∈ Set.range (algebraMap (MvPolynomial ι AlgebraicClosureCarrier) Ω) := by
    have : B ≤ (algebraMap (MvPolynomial ι AlgebraicClosureCarrier) Ω).range := by
      rw [hB, Subring.closure_le]
      rintro _ (⟨c, -, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨MvPolynomial.C c, by rw [ham, MvPolynomial.aeval_C]⟩
      · exact ⟨MvPolynomial.X i, by rw [ham, MvPolynomial.aeval_X]⟩
    intro y hy
    exact RingHom.mem_range.1 (this hy)
  obtain ⟨subalgebraInProof_2, emptyInProof_10⟩ := (Polynomial.mem_lifts G).1 ((Polynomial.lifts_iff_coeff_lifts G).2 fun n => integerInProof_17 _ (hCoeffMemSubring n))
  have hPolynomialIdentity_30 : Polynomial.aeval a subalgebraInProof_2 = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, emptyInProof_10]
    exact hPolynomialEqZero_2
  obtain ⟨Q, hQ⟩ := minpoly.isIntegrallyClosed_dvd haR hPolynomialIdentity_30
  have hBSubsetO := yMemO_6 V O hO t hvalImpl
  have hFc : ∀ n, ((minpoly (MvPolynomial ι AlgebraicClosureCarrier) a).map (algebraMap (MvPolynomial ι AlgebraicClosureCarrier) Ω)).coeff n ∈ O :=
    fun n => coeffMemO_7 O _ (Q.map (algebraMap (MvPolynomial ι AlgebraicClosureCarrier) Ω)) G
      ((minpoly.monic haR).map _) (by rw [← emptyInProof_10, hQ, Polynomial.map_mul]) (fun n => hBSubsetO _ (hCoeffMemSubring n)) hAlgebraMapNeZero hl n
  have distCone : ∀ n, ((minpoly (MvPolynomial ι AlgebraicClosureCarrier) a).map (algebraMap (MvPolynomial ι AlgebraicClosureCarrier) Ω)).coeff n ∈ B := by
    intro n
    have h1 := hFc n
    rw [Polynomial.coeff_map, ham] at h1 ⊢
    exact aevalMemSubring_6 V t _ ((valuationIff_100 V O hO t hvalImpl _).1
      ((ValuationSubring.valuation_le_one_iff _ _).2 h1))
  set F' := (minpoly (MvPolynomial ι AlgebraicClosureCarrier) a).map (algebraMap (MvPolynomial ι AlgebraicClosureCarrier) Ω) with hF'
  have hsub : (↑F'.coeffs : Set Ω) ⊆ B := by
    intro c hc
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hc
    exact distCone n
  refine ⟨F'.toSubring B hsub, (Polynomial.monic_toSubring _ _ _).2 ((minpoly.monic haR).map _), ?_⟩
  have e2 : (algebraMap B Ω) = B.subtype := rfl
  rw [e2, ← Polynomial.eval_map, Polynomial.map_toSubring, hF', Polynomial.eval_map, ← Polynomial.aeval_def,
    minpoly.aeval]

theorem isIntegralSubring_3 {Ω ι : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] [IsAlgClosed Ω] [Fintype ι] (V : ValuationSubring AlgebraicClosureCarrier)
    {t : ι → Ω} (ht : AlgebraicIndependent AlgebraicClosureCarrier t) {a : Ω} (ha : IsIntegral (Algebra.adjoin AlgebraicClosureCarrier (Set.range t)) a)
    (h : ∀ W : ValuationSubring Ω, MvPolynomialCardCondition_27 V W t → a ∈ W) :
    IsIntegral (Subring.closure (algebraMap AlgebraicClosureCarrier Ω '' V ∪ Set.range t)) a := by
  classical
  obtain ⟨O, hO, hvalImpl⟩ := comapEqMvPolynomial V t ht
  set B := Subring.closure (algebraMap AlgebraicClosureCarrier Ω '' V ∪ Set.range t) with hB
  have hBSubsetO := yMemO_6 V O hO t hvalImpl
  by_contra hni
  have ha0 : a ≠ 0 := by rintro rfl; exact hni isIntegral_zero
  let dualNumber_37 : B →+* O := B.subtype.codRestrict O (fun y => hBSubsetO y y.2)
  let P0 : Ideal B := (IsLocalRing.maximalIdeal O).comap dualNumber_37
  have hP0 : ∀ y : B, y ∈ P0 ↔ O.valuation (y : Ω) < 1 := fun y => by
    show dualNumber_37 y ∈ IsLocalRing.maximalIdeal O ↔ _
    rw [ValuationSubring.valuation_lt_one_iff]
    rfl
  let intermediateFieldFrame := LocalSubring.ofPrime B P0
  have hToSubringEqLocalSubring : B ≤ intermediateFieldFrame.toSubring := LocalSubring.le_ofPrime B P0
  have hS1 : ∀ y : B, y ∉ P0 → O.valuation (y : Ω) = 1 := fun y hy =>
    le_antisymm ((ValuationSubring.valuation_le_one_iff _ _).2 (hBSubsetO _ y.2))
      (not_lt.1 fun h' => hy ((hP0 y).2 h'))
  have hByIdentity_469 : ∀ r : intermediateFieldFrame.toSubring, (r : Ω) ∈ O := by
    intro r
    obtain ⟨⟨y, s⟩, hysImpl⟩ := IsLocalization.surj P0.primeCompl r
    have e : (r : Ω) * ((s : B) : Ω) = (y : Ω) := congrArg Subtype.val hysImpl
    rw [← ValuationSubring.valuation_le_one_iff]
    have h1 := congrArg O.valuation e
    rw [map_mul, hS1 s s.2, mul_one] at h1
    rw [h1]
    exact (ValuationSubring.valuation_le_one_iff _ _).2 (hBSubsetO _ y.2)
  have hinv : ∀ r : intermediateFieldFrame.toSubring, IsUnit r → ∃ s : intermediateFieldFrame.toSubring, (r : Ω) * (s : Ω) = 1 := by
    rintro r ⟨u, rfl⟩
    exact ⟨((u⁻¹ : intermediateFieldFrame.toSubringˣ) : intermediateFieldFrame.toSubring), congrArg Subtype.val u.mul_inv⟩
  have hByIdentity_498 : ∀ r : intermediateFieldFrame.toSubring, IsUnit r → (r : Ω)⁻¹ ∈ O := by
    intro r hr
    obtain ⟨s, hs⟩ := hinv r hr
    rw [inv_eq_of_mul_eq_one_right hs]
    exact hByIdentity_469 s
  let _ : Invertible a⁻¹ := invertibleOfNonzero (inv_ne_zero ha0)
  let B' := Algebra.adjoin intermediateFieldFrame.toSubring {a⁻¹}
  let xinv : B' := ⟨a⁻¹, Algebra.subset_adjoin rfl⟩
  by_cases htop : (IsLocalRing.maximalIdeal intermediateFieldFrame.toSubring).map (algebraMap intermediateFieldFrame.toSubring B') ⊔
      Ideal.span {xinv} = ⊤
  · obtain ⟨p, hp, hpx⟩ := Algebra.exists_aeval_invOf_eq_zero_of_idealMap_adjoin_sup_span_eq_top (a⁻¹) _
      (IsLocalRing.maximalIdeal.isMaximal intermediateFieldFrame.toSubring).ne_top htop
    have H : IsUnit p.leadingCoeff := of_not_not fun h ↦ by simpa using sub_mem h hp
    have hpa : Polynomial.aeval a p = 0 := by simpa [invOf_eq_inv] using hpx
    obtain ⟨b, hb, hGLeMul_2⟩ := IsLocalization.integerNormalization_spec P0.primeCompl p
    set SubringAlgebraMapCondition := IsLocalization.integerNormalization P0.primeCompl p
    let G : Polynomial Ω := SubringAlgebraMapCondition.map B.subtype
    have logSc : G = Polynomial.C (b : Ω) * p.map intermediateFieldFrame.toSubring.subtype := by
      ext n
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_map]
      have := congrArg (fun q => q.coeff n) hGLeMul_2
      simp only [Polynomial.coeff_map, Polynomial.coeff_smul] at this
      have := congrArg Subtype.val this
      rw [Algebra.smul_def] at this
      exact this
    have hCoeffMemSubring : ∀ n, G.coeff n ∈ B := fun n => by
      rw [Polynomial.coeff_map]
      exact (SubringAlgebraMapCondition.coeff n).2
    have hpe : Polynomial.eval a (p.map intermediateFieldFrame.toSubring.subtype) = Polynomial.aeval a p := by
      rw [Polynomial.eval_map, Polynomial.aeval_def]
      rfl
    have hPolynomialEqZero_2 : Polynomial.eval a G = 0 := by
      rw [logSc, Polynomial.eval_mul, Polynomial.eval_C, hpe, hpa, mul_zero]
    have hlc : G.leadingCoeff = (b : Ω) * (p.leadingCoeff : Ω) := by
      rw [logSc, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        Polynomial.leadingCoeff_map_of_injective intermediateFieldFrame.toSubring.subtype_injective]
      rfl
    have hbu : IsUnit (algebraMap B intermediateFieldFrame.toSubring b) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff intermediateFieldFrame.toSubring P0 b).2 hb
    obtain ⟨constantCoeffEqAdd, hsbImpl⟩ := hinv _ hbu
    obtain ⟨sp, hspImpl⟩ := hinv _ H
    have hb0Impl : (b : Ω) ≠ 0 := left_ne_zero_of_mul_eq_one hsbImpl
    have hp0 : (p.leadingCoeff : Ω) ≠ 0 := left_ne_zero_of_mul_eq_one hspImpl
    refine hni (isIntegralSubring_2 V ht ha O hO hvalImpl G hCoeffMemSubring hPolynomialEqZero_2 ?_ ?_)
    · rw [hlc]; exact mul_ne_zero hb0Impl hp0
    · rw [hlc, mul_inv]
      exact O.mul_mem _ _ (hByIdentity_498 _ hbu) (hByIdentity_498 _ H)
  · obtain ⟨W, hW⟩ := Ideal.image_subset_nonunits_valuationSubring (A := B'.toSubring) _ htop
    have haW : a ∉ W := (W.inv_mem_nonunits_iff.mp
      (hW.2 ⟨_, le_sup_right (a := (IsLocalRing.maximalIdeal intermediateFieldFrame.toSubring).map (algebraMap intermediateFieldFrame.toSubring B'))
        (Ideal.subset_span rfl), rfl⟩)).resolve_left ha0
    apply haW
    apply h W
    intro P hP
    have hmem : aeval t P ∈ B := aevalMemSubring_6 V t P hP
    have hAlgebraMapMemIdentity_2 : ∀ y ∈ intermediateFieldFrame.toSubring, y ∈ W := fun y hy => hW.1 (B'.algebraMap_mem ⟨y, hy⟩)
    refine ⟨hAlgebraMapMemIdentity_2 _ (hToSubringEqLocalSubring hmem), ?_⟩
    rw [← valuationIff_87 V O hO t hvalImpl P hP]
    let y : B := ⟨aeval t P, hmem⟩
    change W.valuation (y : Ω) < 1 ↔ O.valuation (y : Ω) < 1
    rw [← hP0 y]
    constructor
    · intro hWyImpl
      by_contra hy
      have hu : IsUnit (algebraMap B intermediateFieldFrame.toSubring y) :=
        (IsLocalization.AtPrime.isUnit_to_map_iff intermediateFieldFrame.toSubring P0 y).2 hy
      obtain ⟨s, hs⟩ := hinv _ hu
      have h3 := congrArg W.valuation hs
      rw [map_mul, map_one] at h3
      have h4 : W.valuation (s : Ω) ≤ 1 := (W.valuation_le_one_iff _).2 (hAlgebraMapMemIdentity_2 _ s.2)
      have h5 : (1 : W.ValueGroup) ≤ W.valuation (y : Ω) := h3 ▸ mul_le_of_le_one_right' h4
      exact absurd hWyImpl (not_lt.2 h5)
    · intro hy
      have h1 : algebraMap B intermediateFieldFrame.toSubring y ∈ IsLocalRing.maximalIdeal intermediateFieldFrame.toSubring := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        exact ((IsLocalization.AtPrime.isUnit_to_map_iff intermediateFieldFrame.toSubring P0 y).1 hu) hy
      have h2 := hW.2 ⟨_, le_sup_left (b := Ideal.span {xinv}) (Ideal.mem_map_of_mem _ h1), rfl⟩
      exact (W.mem_nonunits_iff).1 h2

variable (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier)
theorem isPrimeGt : PrimeValuationSubringCondition_3 fun V => (idealMvPolynomial_8 S V).IsPrime := by
  obtain ⟨θ, Δ, N, e, hc, -⟩ := exists_etaleChart S 0
  have hr : ∀ a, Δ * a ∈ S.I → a ∈ S.I := fun a ha =>
    (S.prime.mem_or_mem ha).resolve_left hc.ne
  obtain ⟨m, hm, h⟩ := PrimeValuationSubringCondition_3.depGt (EtaleCoordinates.polynomialIdentity hc) (aMembership_58 hr)
  refine ⟨m, hm, fun p hp hpmImpl V hV => ?_⟩
  obtain ⟨h1, h2⟩ := h p hp hpmImpl V hV
  rw [maxSynthPendingDepthEq]
  exact EtaleCoordinates.isPrimeIffEval h1 h2
theorem mvPolynomialIdentity_686 {σ : Type} (V : ValuationSubring AlgebraicClosureCarrier) (Q : MvPolynomial σ V) :
    mvPolynomialInProof_256 V (MvPolynomial.map V.subtype Q) = MvPolynomial.map (IsLocalRing.residue V) Q := by
  classical
  ext m
  have h1 : (mvPolynomialInProof_256 V (MvPolynomial.map V.subtype Q)).coeff m = isLocalRingResidue V ((MvPolynomial.map V.subtype Q).coeff m) := by
    unfold mvPolynomialInProof_256
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      simp only [isLocalRingResidue, ZeroMemClass.zero_mem, ↓reduceDIte]
      exact (map_zero (IsLocalRing.residue V)).symm
  rw [h1, MvPolynomial.coeff_map, MvPolynomial.coeff_map]
  simp [isLocalRingResidue]

theorem mvPolynomialEqP_9 {σ : Type} (V : ValuationSubring AlgebraicClosureCarrier) {P : MvPolynomial σ AlgebraicClosureCarrier} (h : CoeffValuationSubringCondition V P) :
    ∃ Q : MvPolynomial σ V, MvPolynomial.map V.subtype Q = P := by
  have : P ∈ Set.range (MvPolynomial.map (σ := σ) V.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    exact ⟨⟨P.coeff m, h m⟩, rfl⟩
  exact this

theorem mvPolynomialSubtype_3 {σ : Type} (V : ValuationSubring AlgebraicClosureCarrier) (Q : MvPolynomial σ V) :
    CoeffValuationSubringCondition V (MvPolynomial.map V.subtype Q) := by
  intro m
  rw [MvPolynomial.coeff_map]
  exact (Q.coeff m).2

theorem sumIdentity_837 {σ ι : Type} (V : ValuationSubring AlgebraicClosureCarrier) (s : Finset ι)
    (a b : ι → MvPolynomial σ AlgebraicClosureCarrier) (ha : ∀ i ∈ s, CoeffValuationSubringCondition V (a i)) (hb : ∀ i ∈ s, CoeffValuationSubringCondition V (b i)) :
    mvPolynomialInProof_256 V (∑ i ∈ s, a i * b i) = ∑ i ∈ s, mvPolynomialInProof_256 V (a i) * mvPolynomialInProof_256 V (b i) := by
  classical
  have key : ∀ i ∈ s, ∃ A B : MvPolynomial σ V, MvPolynomial.map V.subtype A = a i ∧
      MvPolynomial.map V.subtype B = b i := fun i hi =>
    let ⟨A, hA⟩ := mvPolynomialEqP_9 V (ha i hi)
    let ⟨B, hB⟩ := mvPolynomialEqP_9 V (hb i hi)
    ⟨A, B, hA, hB⟩
  choose! A B hA hB using key
  have e1 : ∑ i ∈ s, a i * b i = MvPolynomial.map V.subtype (∑ i ∈ s, A i * B i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul, hA i hi, hB i hi]
  rw [e1, mvPolynomialIdentity_686, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_mul, ← hA i hi, ← hB i hi, mvPolynomialIdentity_686, mvPolynomialIdentity_686]

theorem trdegStrictBound_3 {k A : Type} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    (hA : Algebra.trdeg k A < Cardinal.aleph0) (Q : Ideal A) [Q.IsPrime] (hQ : Q ≠ ⊥) :
    Algebra.trdeg k (A ⧸ Q) < Algebra.trdeg k A := by
  have hle : Algebra.trdeg k (A ⧸ Q) ≤ Algebra.trdeg k A :=
    trdeg_le_of_surjective (Ideal.Quotient.mkₐ k Q) Ideal.Quotient.mk_surjective
  refine lt_of_le_of_ne hle fun heq => ?_
  have : FaithfulSMul k (A ⧸ Q) :=
    (faithfulSMul_iff_algebraMap_injective k (A ⧸ Q)).mpr (algebraMap k (A ⧸ Q)).injective
  obtain ⟨ι, submoduleInProof_41, hxb⟩ := exists_isTranscendenceBasis' k (A ⧸ Q)
  have hcard : Cardinal.mk ι = Algebra.trdeg k (A ⧸ Q) := hxb.cardinalMk_eq_trdeg
  have hfin : Finite ι := Cardinal.lt_aleph0_iff_finite.mp (hcard ▸ heq ▸ hA)
  choose x hx using fun i => Ideal.Quotient.mk_surjective (I := Q) (submoduleInProof_41 i)
  have hcomp : (Ideal.Quotient.mkₐ k Q) ∘ x = submoduleInProof_41 := funext fun i => hx i
  have hxi : AlgebraicIndependent k x :=
    AlgebraicIndependent.of_comp (Ideal.Quotient.mkₐ k Q) (by rw [hcomp]; exact hxb.1)
  have hbasis : IsTranscendenceBasis k x :=
    hxi.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [← heq, hcard])
  have halg := hbasis.isAlgebraic
  obtain ⟨a, fixInProof_2, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ
  obtain ⟨p, hp0, hpa⟩ := halg.isAlgebraic a
  obtain ⟨q, hpq, hq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  simp only [map_zero, sub_zero] at hpq hq
  have hq0Impl : q.coeff 0 ≠ 0 := fun h => hq (Polynomial.X_dvd_iff.mpr h)
  have hqa : Polynomial.aeval a q = 0 := by
    rw [hpq, map_mul, map_pow, Polynomial.aeval_X] at hpa
    exact (mul_eq_zero.mp hpa).resolve_left (pow_ne_zero _ ha0)
  have hBoundedDegreeIdentity_3 : ((q.coeff 0 : Algebra.adjoin k (Set.range x)) : A) ∈ Q := by
    have h2 := congrArg (Polynomial.aeval a) (Polynomial.X_mul_divX_add q)
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, hqa] at h2
    have h3 : algebraMap (Algebra.adjoin k (Set.range x)) A (q.coeff 0) = -(a * Polynomial.aeval a q.divX) :=
      eq_neg_of_add_eq_zero_right h2
    have h4 : ((q.coeff 0 : Algebra.adjoin k (Set.range x)) : A) =
        algebraMap (Algebra.adjoin k (Set.range x)) A (q.coeff 0) := rfl
    rw [h4, h3]
    exact Q.neg_mem (Q.mul_mem_right _ fixInProof_2)
  have h6Impl : ∀ z ∈ Algebra.adjoin k (Set.range x), ∃ P : MvPolynomial ι k, MvPolynomial.aeval x P = z := by
    intro z hz
    rw [Algebra.adjoin_range_eq_range_aeval] at hz
    exact hz
  obtain ⟨P, hP⟩ := h6Impl _ (q.coeff 0).2
  have hP0 : P ≠ 0 := by
    rintro rfl
    apply hq0Impl
    apply Subtype.ext
    rw [← hP, map_zero]
    rfl
  apply hP0
  have h5 : MvPolynomial.aeval submoduleInProof_41 P = 0 := by
    have h7 : (Ideal.Quotient.mkₐ k Q).comp (MvPolynomial.aeval x) = MvPolynomial.aeval submoduleInProof_41 :=
      MvPolynomial.algHom_ext fun i => by simp [← hx i]
    rw [← h7, AlgHom.comp_apply, hP, Ideal.Quotient.mkₐ_eq_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hBoundedDegreeIdentity_3
  exact hxb.1 (h5.trans (map_zero _).symm)

theorem trdegStrictBound_4 {k σ : Type} [Field k] [Fintype σ] {P D : Ideal (MvPolynomial σ k)}
    [P.IsPrime] [D.IsPrime] (hle : P ≤ D) (hNeInProof : P ≠ D) :
    Algebra.trdeg k (MvPolynomial σ k ⧸ D) < Algebra.trdeg k (MvPolynomial σ k ⧸ P) := by
  have hA : Algebra.trdeg k (MvPolynomial σ k ⧸ P) < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  have hQ : (D.map (Ideal.Quotient.mkₐ k P)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
      intro z hz
      rw [RingHom.mem_ker] at hz
      exact hle (Ideal.Quotient.eq_zero_iff_mem.mp hz))
  have hAevalGtElim : D.map (Ideal.Quotient.mkₐ k P) ≠ ⊥ := by
    obtain ⟨d, hDBound, hdP⟩ : ∃ d ∈ D, d ∉ P := by
      by_contra hc
      push Not at hc
      exact hNeInProof (le_antisymm hle hc)
    intro hb
    have : Ideal.Quotient.mkₐ k P d ∈ D.map (Ideal.Quotient.mkₐ k P) := Ideal.mem_map_of_mem _ hDBound
    rw [hb, Ideal.mem_bot, Ideal.Quotient.mkₐ_eq_mk] at this
    exact hdP (Ideal.Quotient.eq_zero_iff_mem.mp this)
  have h := trdegStrictBound_3 hA _ hAevalGtElim
  rwa [(DoubleQuot.quotQuotEquivQuotOfLEₐ k hle).trdeg_eq] at h

theorem trdegBound_16 {k : Type} [Field k] (genSubgroupEquiv : TwoLeIdealMvPolynomialTrdegData k) :
    Algebra.trdeg k (genSubgroupEquiv.R ⧸ genSubgroupEquiv.I) ≤ genSubgroupEquiv.n := by
  have hprime := genSubgroupEquiv.prime
  let s : Set (genSubgroupEquiv.R ⧸ genSubgroupEquiv.I) := Set.range fun a : Fin genSubgroupEquiv.n => Ideal.Quotient.mk genSubgroupEquiv.I (X (Sum.inl a))
  let AdImpl := Algebra.adjoin k s
  have hgen : ∀ i : genSubgroupEquiv.ι, IsIntegral AdImpl (Ideal.Quotient.mk genSubgroupEquiv.I (X i)) := by
    rintro (a | j)
    · exact isIntegral_algebraMap (R := AdImpl) (x := ⟨_, Algebra.subset_adjoin ⟨a, rfl⟩⟩)
    · obtain ⟨χ, hmonImpl, hχ⟩ := genSubgroupEquiv.integral j
      let φ : MvPolynomial (Fin genSubgroupEquiv.n) k →+* AdImpl :=
        (MvPolynomial.aeval fun a : Fin genSubgroupEquiv.n => (⟨_, Algebra.subset_adjoin ⟨a, rfl⟩⟩ : AdImpl)).toRingHom
      have hφ : (algebraMap AdImpl (genSubgroupEquiv.R ⧸ genSubgroupEquiv.I)).comp φ =
          (Ideal.Quotient.mk genSubgroupEquiv.I).comp (rename Sum.inl : MvPolynomial (Fin genSubgroupEquiv.n) k →ₐ[k] genSubgroupEquiv.R).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp [φ]
          rfl
        · intro a
          simp [φ]
      refine ⟨χ.map φ, hmonImpl.map φ, ?_⟩
      rw [Polynomial.eval₂_map, hφ, ← Polynomial.hom_eval₂]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hχ
  have hint : Algebra.IsIntegral AdImpl (genSubgroupEquiv.R ⧸ genSubgroupEquiv.I) := by
    constructor
    intro z
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective z
    induction P using MvPolynomial.induction_on with
    | C c =>
      have : Ideal.Quotient.mk genSubgroupEquiv.I (C c) = algebraMap AdImpl (genSubgroupEquiv.R ⧸ genSubgroupEquiv.I) (algebraMap k AdImpl c) := rfl
      rw [this]
      exact isIntegral_algebraMap
    | add P Q hP hQ => rw [map_add]; exact hP.add hQ
    | mul_X P i hP => rw [map_mul]; exact hP.mul (hgen i)
  have : Algebra.IsAlgebraic AdImpl (genSubgroupEquiv.R ⧸ genSubgroupEquiv.I) := inferInstance
  calc Algebra.trdeg k (genSubgroupEquiv.R ⧸ genSubgroupEquiv.I) ≤ Cardinal.mk s := Algebra.IsAlgebraic.trdeg_le_cardinalMk k s
    _ ≤ Cardinal.mk (Fin genSubgroupEquiv.n) := Cardinal.mk_range_le
    _ = genSubgroupEquiv.n := Cardinal.mk_fin _

theorem dMemIdeal {k : Type} [Field k] (genSubgroupEquiv : TwoLeIdealMvPolynomialTrdegData k) {f : genSubgroupEquiv.R} (hf : f ∉ genSubgroupEquiv.I) {D : Ideal genSubgroupEquiv.R}
    (hD : genSubgroupEquiv.IsPrimeTrdegCondition D) (hfDImpl : f ∈ D) : D ∈ (genSubgroupEquiv.I ⊔ Ideal.span {f}).minimalPrimes := by
  obtain ⟨hAdjoinMembership, hID, htrImpl⟩ := hD
  refine ⟨⟨hAdjoinMembership, sup_le hID ((Ideal.span_singleton_le_iff_mem D).mpr hfDImpl)⟩, ?_⟩
  rintro P ⟨hPp, hIP⟩ hdInProof
  by_contra polynomialInProof_117
  have hNeInProof : P ≠ D := fun h => polynomialInProof_117 (h ▸ le_refl P)
  have hLeTransIdentity_187 : genSubgroupEquiv.I ≤ P := le_trans le_sup_left hIP
  have hfP : f ∈ P := hIP (Ideal.mem_sup_right (Ideal.mem_span_singleton_self f))
  have hne' : genSubgroupEquiv.I ≠ P := fun h => hf (h ▸ hfP)
  have hp := genSubgroupEquiv.prime
  have h1 := trdegStrictBound_4 hdInProof hNeInProof
  have h2 := trdegStrictBound_4 hLeTransIdentity_187 hne'
  have h3 := trdegBound_16 genSubgroupEquiv
  have hc : Algebra.trdeg k (genSubgroupEquiv.R ⧸ P) < Cardinal.aleph0 := lt_of_lt_of_le h2 (le_trans h3 (Cardinal.natCast_lt_aleph0).le)
  obtain ⟨b, hb⟩ := Cardinal.lt_aleph0.mp hc
  have hc' : Algebra.trdeg k (genSubgroupEquiv.R ⧸ D) < Cardinal.aleph0 := lt_trans h1 hc
  obtain ⟨a, ha⟩ := Cardinal.lt_aleph0.mp hc'
  have hcImpl : Algebra.trdeg k (genSubgroupEquiv.R ⧸ genSubgroupEquiv.I) < Cardinal.aleph0 := lt_of_le_of_lt h3 (Cardinal.natCast_lt_aleph0)
  obtain ⟨c, hcc⟩ := Cardinal.lt_aleph0.mp hcImpl
  rw [ha, hb] at h1
  rw [hb, hcc] at h2
  rw [hcc] at h3
  rw [ha] at htrImpl
  norm_cast at h1 h2 h3 htrImpl
  omega

theorem gNotMemD {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (genSubgroupEquiv : TwoLeIdealMvPolynomialTrdegData k) {f : genSubgroupEquiv.R}
    (hf : f ∉ genSubgroupEquiv.I) : ∃ g ∈ Ideal.span {Δ : genSubgroupEquiv.R | ∃ (u : Fin genSubgroupEquiv.n → genSubgroupEquiv.R) (θ : genSubgroupEquiv.R) (N : ℕ), EtaleCoordinates genSubgroupEquiv.I u θ Δ N},
      ∀ D, genSubgroupEquiv.IsPrimeTrdegCondition D → f ∈ D → g ∉ D := by
  classical
  set T : Set genSubgroupEquiv.R := {Δ : genSubgroupEquiv.R | ∃ (u : Fin genSubgroupEquiv.n → genSubgroupEquiv.R) (θ : genSubgroupEquiv.R) (N : ℕ), EtaleCoordinates genSubgroupEquiv.I u θ Δ N}
  set Qs : Set (Ideal genSubgroupEquiv.R) := {D | D ∈ (genSubgroupEquiv.I ⊔ Ideal.span {f}).minimalPrimes ∧ genSubgroupEquiv.IsPrimeTrdegCondition D}
  have hQs : Qs.Finite :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing _ (genSubgroupEquiv.I ⊔ Ideal.span {f})).subset fun D hD => hD.1
  have hnot : ∀ D ∈ Qs, ¬ Ideal.span T ≤ D := by
    intro D hD hle
    obtain ⟨u, θ, Δ, N, hch, hΔ⟩ := pIdentity_12 genSubgroupEquiv hD.2
    exact hΔ (hle (Ideal.subset_span ⟨u, θ, N, hch⟩))
  have hav : ∃ g ∈ Ideal.span T, ∀ D ∈ Qs, g ∉ D := by
    by_contra hc
    push Not at hc
    have hsub : (Ideal.span T : Set genSubgroupEquiv.R) ⊆ ⋃ D ∈ (hQs.toFinset : Set (Ideal genSubgroupEquiv.R)), (id D : Set genSubgroupEquiv.R) := by
      intro z hz
      obtain ⟨D, hD, hzDImpl⟩ := hc z hz
      exact Set.mem_biUnion (by simpa using hD) hzDImpl
    obtain ⟨D, hD, hle⟩ := (Ideal.subset_union_prime (f := id) ⊥ ⊥
      (fun D hD _ _ => (by simpa using hD : D ∈ Qs).2.1)).mp hsub
    exact hnot D (by simpa using hD) hle
  obtain ⟨g, hg, hDiscrEqOne⟩ := hav
  exact ⟨g, hg, fun D hD hfDImpl => hDiscrEqOne D ⟨dMemIdeal genSubgroupEquiv hf hD hfDImpl, hD⟩⟩

theorem idealMemAlgebraMap {κ σ : Type} [Field κ] [Fintype σ] (J : Ideal (MvPolynomial σ κ)) [J.IsPrime]
    {Δ : MvPolynomial σ κ}
    (h : ∃ (n : ℕ) (u : Fin n → MvPolynomial σ κ) (θ : MvPolynomial σ κ) (N : ℕ), EtaleCoordinates J u θ Δ N)
    (c : FractionRing (MvPolynomial σ κ ⧸ J)) (hc : IsIntegral (MvPolynomial σ κ ⧸ J) c) :
    Ideal.Quotient.mk J Δ • c ∈ (algebraMap (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J))).range := by
  let y : σ → (FractionRing (MvPolynomial σ κ ⧸ J)) := fun i => algebraMap (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J)) (Ideal.Quotient.mk J (X i))
  have hyP : ∀ P, MvPolynomial.aeval y P = algebraMap (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J)) (Ideal.Quotient.mk J P) := by
    intro P
    have e : (IsScalarTower.toAlgHom κ (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J))).comp (Ideal.Quotient.mkₐ κ J) = MvPolynomial.aeval y :=
      MvPolynomial.algHom_ext fun i => by rw [MvPolynomial.aeval_X]; rfl
    rw [← e]
    rfl
  have hidl : colLeSpan κ y = J := by
    ext P
    rw [colLeSpan, RingHom.mem_ker, hyP,
      IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hadj : ∀ z, z ∈ Algebra.adjoin κ (Set.range y) ↔ z ∈ (algebraMap (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J))).range := by
    intro z
    rw [Algebra.adjoin_range_eq_range_aeval]
    constructor
    · rintro ⟨P, rfl⟩
      exact ⟨Ideal.Quotient.mk J P, (hyP P).symm⟩
    · rintro ⟨b, rfl⟩
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact ⟨P, hyP P⟩
  have hcF : c ∈ IntermediateField.adjoin κ (Set.range y) := by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := (MvPolynomial σ κ ⧸ J)) c
    have hs : ∀ x : (MvPolynomial σ κ ⧸ J), algebraMap (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J)) x ∈ IntermediateField.adjoin κ (Set.range y) := fun x =>
      IntermediateField.algebra_adjoin_le_adjoin κ _ ((hadj _).mpr ⟨x, rfl⟩)
    exact div_mem (hs a) (hs b)
  have hCIdentity_3 : IsIntegral (Algebra.adjoin κ (Set.range y)) c := by
    let φ : (MvPolynomial σ κ ⧸ J) →+* Algebra.adjoin κ (Set.range y) :=
      (algebraMap (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J))).codRestrict (Algebra.adjoin κ (Set.range y)) (fun b => (hadj _).mpr ⟨b, rfl⟩)
    exact IsIntegral.map_of_comp_eq φ (RingHom.id (FractionRing (MvPolynomial σ κ ⧸ J))) (RingHom.ext fun b => rfl) hc
  obtain ⟨n, u, θ, N, hC⟩ := h
  have key := (hC.condImpl hidl).2 c hcF hCIdentity_3
  rw [hyP] at key
  obtain ⟨b, hb⟩ := (hadj _).mp key
  exact ⟨b, by rw [hb, Algebra.smul_def]⟩

theorem isIntegrallyClosedMvPolynomial_5 {κ σ ι : Type} [Field κ] [Fintype σ] (J : Ideal (MvPolynomial σ κ)) [J.IsPrime]
    {f g : MvPolynomial σ κ} (hf : f ∉ J)
    (hfC : ∃ (n : ℕ) (u : Fin n → MvPolynomial σ κ) (θ : MvPolynomial σ κ) (N : ℕ), EtaleCoordinates J u θ f N)
    (s : Finset ι) (a Δ : ι → MvPolynomial σ κ)
    (hΔ : ∀ i ∈ s, ∃ (n : ℕ) (u : Fin n → MvPolynomial σ κ) (θ : MvPolynomial σ κ) (N : ℕ), EtaleCoordinates J u θ (Δ i) N)
    (hg : g = ∑ i ∈ s, a i * Δ i)
    (hreg : ∀ b, g * b ∈ J ⊔ Ideal.span {f} → b ∈ J ⊔ Ideal.span {f}) :
    IsIntegrallyClosed (MvPolynomial σ κ ⧸ J) := by
  refine isIntegrallyClosedInProof_12 (K := FractionRing (MvPolynomial σ κ ⧸ J)) (f := Ideal.Quotient.mk J f) (g := Ideal.Quotient.mk J g)
    (fun h => hf (Ideal.Quotient.eq_zero_iff_mem.mp h)) (fun c hc => ⟨idealMemAlgebraMap J hfC c hc, ?_⟩) ?_
  · rw [hg, map_sum, Finset.sum_smul]
    refine Subring.sum_mem _ fun i hi => ?_
    obtain ⟨b, hb⟩ := idealMemAlgebraMap J (hΔ i hi) c hc
    refine ⟨Ideal.Quotient.mk J (a i) * b, ?_⟩
    rw [map_mul, map_mul, mul_smul, ← hb, Algebra.smul_def]
  · intro x hx
    obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, hy⟩ := hx
    obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq] at hy
    have h1 : g * x' ∈ J ⊔ Ideal.span {f} := by
      have : g * x' = (g * x' - f * y') + f * y' := by ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.mem_sup_left hy)
        (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self f)))
    obtain ⟨j, hj, z, hz, iooCarrier_5⟩ := Submodule.mem_sup.mp (hreg x' h1)
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    refine ⟨Ideal.Quotient.mk J r, ?_⟩
    rw [← iooCarrier_5, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hj, zero_add, map_mul, mul_comm]

theorem isIntegrallyClosedGt : PrimeValuationSubringCondition_3 fun V => IsIntegrallyClosed (MvPolynomial S.ι (ratFuncAlgebraicClosure V) ⧸ idealMvPolynomial_8 S V) := by
  classical
  obtain ⟨θ, f, N, e, hch, -⟩ := exists_etaleChart S 0
  have hf : f ∉ S.I := hch.ne
  obtain ⟨g, hgT, hg⟩ := gNotMemD S.toTwoLeIdealMvPolynomialTrdegData hf
  have hcol := aMemIdeal_4 S.toTwoLeIdealMvPolynomialTrdegData hf hg
  obtain ⟨powerSeries, hT0Impl, hPowerSeriesSubmodule⟩ := Submodule.mem_span_finite_of_mem_span hgT
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp hPowerSeriesSubmodule
  have hAlgebraMapNeMapNeZero_2 : ∀ t : powerSeries, ∃ (u : Fin S.n → S.R) (θ : S.R) (N : ℕ), EtaleCoordinates S.I u θ (t : S.R) N := fun t => hT0Impl t.2
  choose u θ' N' hch' using hAlgebraMapNeMapNeZero_2
  obtain ⟨m, hm, H⟩ := ((((((isPrimeGt S).depGt (isNoetherianNoetherianNotMem hf)).depGt (EtaleCoordinates.polynomialIdentity hch)).depGt
    (PrimeValuationSubringCondition_3.all fun t : powerSeries => EtaleCoordinates.polynomialIdentity (hch' t))).depGt (PrimeValuationSubringCondition_3.all fun t : powerSeries => PrimeValuationSubringCondition_3.idealInProof_6 (c t))).depGt
    (PrimeValuationSubringCondition_3.all fun t : powerSeries => PrimeValuationSubringCondition_3.idealInProof_6 (t : S.R))).depGt
    ((aMembership_58 (J := S.I ⊔ Ideal.span {f}) (g := g) fun a ha => hcol a ha).depGt (idealIdentity_64 S.I f))
  refine ⟨m, hm, fun p hp hpmImpl V hV => ?_⟩
  obtain ⟨⟨⟨⟨⟨⟨hprime, -, hfVImpl⟩, hHprime⟩, hSumNonnegIdentity_15⟩, hvc⟩, hvt⟩, hreg, hsup⟩ := H p hp hpmImpl V hV
  rw [maxSynthPendingDepthEq] at hprime ⊢
  have hLogEqBy_10 : mvPolynomialInProof_256 V g = ∑ t ∈ powerSeries, mvPolynomialInProof_256 V (c t) * mvPolynomialInProof_256 V t := by
    rw [← hc]
    simp only [smul_eq_mul]
    exact sumIdentity_837 V powerSeries c id (fun t ht => hvc ⟨t, ht⟩) (fun t ht => hvt ⟨t, ht⟩)
  refine isIntegrallyClosedMvPolynomial_5 (idealMvPolynomial_37 V S.I) hfVImpl ⟨_, _, _, _, hHprime⟩ powerSeries (fun t => mvPolynomialInProof_256 V (c t)) (fun t => mvPolynomialInProof_256 V t)
    (fun t ht => ⟨_, _, _, _, hSumNonnegIdentity_15 ⟨t, ht⟩⟩) hLogEqBy_10 ?_
  rw [← hsup]
  exact hreg
theorem mvPolynomialIdentity_402 {ι : Type} (V : ValuationSubring AlgebraicClosureCarrier) (i : ι) :
    mvPolynomialInProof_256 V (X i : MvPolynomial ι AlgebraicClosureCarrier) = X i := by
  classical
  have h1 : isLocalRingResidue V 1 = 1 := by
    unfold isLocalRingResidue
    split_ifs with h
    exacts [map_one (IsLocalRing.residue V), absurd V.one_mem h]
  unfold mvPolynomialInProof_256
  simp only [support_X, Finset.sum_singleton, coeff_X, ↓reduceIte, h1]
  rfl
theorem lamGt_31 : PrimeValuationSubringCondition_3 fun V => ∀ h : ValuationSubringCoefCoeffCoefData S V, (twoLePrime S V h).lamInProof := by
  obtain ⟨θ, Δ, N, e, hc, -⟩ := exists_etaleChart (k := AlgebraicClosureCarrier) S 0
  obtain ⟨m, hm, hallImpl⟩ := (EtaleCoordinates.polynomialIdentity hc).depGt (PrimeValuationSubringCondition_3.factorialBound (N * S.d ^ S.n))
  refine ⟨m, hm, fun p hp hpmImpl V hV hg => ?_⟩
  obtain ⟨hC, hB⟩ := hallImpl p hp hpmImpl V hV
  intro q hq hq0Impl Ω _ _ (y : S.ι → Ω) hy
  have hcondImpl := (hC.condImpl (Ω := Ω) (y := y) hy).1
  have hfunImpl : (fun a : Fin S.n => aeval y (mvPolynomialInProof_256 V ((bind₁ S.F)^[0] (X (Sum.inl a) : MvPolynomial S.ι AlgebraicClosureCarrier)))) =
      fun a => y (Sum.inl a) := by
    funext a
    rw [Function.iterate_zero, id, mvPolynomialIdentity_402, aeval_X]
  rw [hfunImpl] at hcondImpl
  change (IntermediateField.adjoin (ratFuncAlgebraicClosure V) (Set.range fun i => y (Sum.inl i))).relfinrank
    (IntermediateField.adjoin (ratFuncAlgebraicClosure V) (Set.range y)) * S.d ^ S.n < q
  rw [hcondImpl]
  exact hB q hq hq0Impl
theorem coeffIdentity_320 {σ : Type} (V : ValuationSubring AlgebraicClosureCarrier) (P : MvPolynomial σ AlgebraicClosureCarrier) (m : σ →₀ ℕ) :
    (mvPolynomialInProof_256 V P).coeff m = isLocalRingResidue V (P.coeff m) := by
  classical
  unfold mvPolynomialInProof_256
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [mem_support_iff, not_not] at hm
    rw [hm]
    unfold isLocalRingResidue
    simp only [zero_mem, dite_true]
    exact (map_zero (IsLocalRing.residue V)).symm

theorem algebraMapEqIsLocalRing_5 {σ : Type} (V : ValuationSubring AlgebraicClosureCarrier) (P : MvPolynomial σ V) :
    mvPolynomialInProof_256 V (map (algebraMap V AlgebraicClosureCarrier) P) = map (IsLocalRing.residue V) P := by
  ext m
  rw [coeffIdentity_320, coeff_map, coeff_map]
  have hm : algebraMap V AlgebraicClosureCarrier (P.coeff m) ∈ V := (P.coeff m).2
  simp only [isLocalRingResidue, hm, dite_true]
  rfl

theorem algebraMapEqP_5 {σ : Type} (V : ValuationSubring AlgebraicClosureCarrier) (P : MvPolynomial σ AlgebraicClosureCarrier) (h : CoeffValuationSubringCondition V P) :
    ∃ P' : MvPolynomial σ V, map (algebraMap V AlgebraicClosureCarrier) P' = P := by
  have : P ∈ Set.range (map (σ := σ) (algebraMap V AlgebraicClosureCarrier)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    rw [Finset.mem_coe, mem_coeffs_iff] at hc
    obtain ⟨n, -, rfl⟩ := hc
    exact ⟨⟨_, h n⟩, rfl⟩
  exact this

theorem MatrixDetCondition_24.polynomialIdentity {δ J} (h : MatrixDetCondition_24 S.toTwoLeIdealMvPolynomialTrdegData δ J) : PrimeValuationSubringCondition_3 fun V => CoeffValuationSubringCondition V δ ∧ CoeffValuationSubringCondition V J ∧
    ∀ h' : ValuationSubringCoefCoeffCoefData S V, MatrixDetCondition_24 (twoLePrime S V h') (mvPolynomialInProof_256 V δ) (mvPolynomialInProof_256 V J) := by
  obtain ⟨hδ, hJImpl, N, r, g, c, hJEqVolume, hg, hc⟩ := h
  have h1 := isNoetherianNoetherianNotMem (J := S.I) hδ
  have h2 := isNoetherianNoetherianNotMem (J := S.I) hJImpl
  have h3 := PrimeValuationSubringCondition_3.all fun a => PrimeValuationSubringCondition_3.all fun b => PrimeValuationSubringCondition_3.idealInProof_6 (N a b)
  have h4 := PrimeValuationSubringCondition_3.all fun s => PrimeValuationSubringCondition_3.idealInProof_6 (g s)
  have h5 := PrimeValuationSubringCondition_3.all fun b => PrimeValuationSubringCondition_3.all fun s => PrimeValuationSubringCondition_3.idealInProof_6 (c b s)
  have h6Impl := PrimeValuationSubringCondition_3.all fun i => PrimeValuationSubringCondition_3.idealInProof_6 (S.F i)
  obtain ⟨m, hm, hq⟩ := ((((h1.depGt h2).depGt h3).depGt h4).depGt h5).depGt h6Impl
  refine ⟨m, hm, fun p hp hpmImpl V hV => ?_⟩
  obtain ⟨⟨⟨⟨⟨⟨hValIdentity, hAddEqSuccLeSucc⟩, matrixIdentity_263, boundRangeBound⟩, nIdentity_3⟩, matrixVandermondeEq⟩, comapIffValuation_3⟩, zMod_25⟩ := hq p hp hpmImpl V hV
  refine ⟨hValIdentity, matrixIdentity_263, fun h' => ⟨hAddEqSuccLeSucc, boundRangeBound, ?_⟩⟩
  obtain ⟨δ', rfl⟩ := algebraMapEqP_5 V _ hValIdentity
  choose N' hN' using fun a b => algebraMapEqP_5 V (N a b) (nIdentity_3 a b)
  choose g' hg' using fun s => algebraMapEqP_5 V (g s) (matrixVandermondeEq s)
  choose c' hc' using fun b s => algebraMapEqP_5 V (c b s) (comapIffValuation_3 b s)
  choose F' hF' using fun i => algebraMapEqP_5 V (S.F i) (zMod_25 i)
  have matrixInProof_52 : N = (Matrix.of N').map (map (algebraMap V AlgebraicClosureCarrier)) := by
    funext a b
    exact (hN' a b).symm
  have eg : g = fun s => map (algebraMap V AlgebraicClosureCarrier) (g' s) := funext fun s => (hg' s).symm
  have polynomialEqMvPolynomial : c = fun b s => map (algebraMap V AlgebraicClosureCarrier) (c' b s) := funext fun b => funext fun s => (hc' b s).symm
  subst matrixInProof_52 eg polynomialEqMvPolynomial hJEqVolume
  refine ⟨(Matrix.of N').map (map (IsLocalRing.residue V)), r, fun s => map (IsLocalRing.residue V) (g' s),
    fun b s => map (IsLocalRing.residue V) (c' b s), ?_, ?_, ?_⟩
  · rw [show ((Matrix.of N').map (map (algebraMap V AlgebraicClosureCarrier))).det = map (algebraMap V AlgebraicClosureCarrier) (Matrix.of N').det from
      (RingHom.map_det _ _).symm]
    exact (algebraMapEqIsLocalRing_5 V _).trans (RingHom.map_det _ _)
  · intro s
    have hx : mvPolynomialInProof_256 V (map (algebraMap V AlgebraicClosureCarrier) (g' s)) ∈ idealMvPolynomial_8 S V := Ideal.subset_span ⟨_, ⟨hg s, matrixVandermondeEq s⟩, rfl⟩
    rw [algebraMapEqIsLocalRing_5] at hx
    exact hx
  · intro b₀ i₀
    obtain ⟨b, rfl⟩ : ∃ b : Fin S.n, b = b₀ := ⟨b₀, rfl⟩
    obtain ⟨i, rfl⟩ : ∃ i : S.ι, i = i₀ := ⟨i₀, rfl⟩
    have key := hc b i
    set E' : MvPolynomial S.ι V := δ' * pderiv i (F' (.inl b)) - Sum.elim (fun a => N' a b) (fun _ => 0) i -
      ∑ s, c' b s * pderiv i (g' s) with hEImpl
    have hmem : map (algebraMap V AlgebraicClosureCarrier) E' ∈ S.I := by
      convert key using 1
      rcases i with a | j <;> simp [E', pderiv_map, ← hF']
    have hmem2Impl : mvPolynomialInProof_256 V (map (algebraMap V AlgebraicClosureCarrier) E') ∈ idealMvPolynomial_8 S V :=
      Ideal.subset_span ⟨_, ⟨hmem, fun m => by rw [coeff_map]; exact SetLike.coe_mem _⟩, rfl⟩
    rw [algebraMapEqIsLocalRing_5] at hmem2Impl
    have e1 : mvPolynomialInProof_256 V (map (algebraMap V AlgebraicClosureCarrier) δ') = map (IsLocalRing.residue V) δ' := algebraMapEqIsLocalRing_5 V δ'
    have e2 : mvPolynomialInProof_96 S V (.inl b) = map (IsLocalRing.residue V) (F' (.inl b)) := by
      rw [mvPolynomialInProof_96, ← hF' (.inl b)]
      exact algebraMapEqIsLocalRing_5 V _
    show mvPolynomialInProof_256 V (map (algebraMap V AlgebraicClosureCarrier) δ') * pderiv i (mvPolynomialInProof_96 S V (.inl b)) -
      Sum.elim (fun a => ((Matrix.of N').map (map (IsLocalRing.residue V))) a b) (fun _ => 0) i -
      ∑ s, map (IsLocalRing.residue V) (c' b s) * pderiv i (map (IsLocalRing.residue V) (g' s)) ∈ idealMvPolynomial_8 S V
    rw [e1, e2]
    convert hmem2Impl using 1
    rcases i with a | j <;> simp [E', pderiv_map]
theorem valuationLeTotalDegree_2 {σ Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (V : ValuationSubring AlgebraicClosureCarrier) (W : ValuationSubring Ω)
    (hVW : ∀ c ∈ V, algebraMap AlgebraicClosureCarrier Ω c ∈ W) (P : MvPolynomial σ AlgebraicClosureCarrier) (hP : CoeffValuationSubringCondition V P) (y : σ → Ω) (μ : W.ValueGroup)
    (hμ : 1 ≤ μ) (hy : ∀ i, W.valuation (y i) ≤ μ) : W.valuation (aeval y P) ≤ μ ^ P.totalDegree := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine Valuation.map_sum_le _ fun s hs => ?_
  rw [Valuation.map_mul]
  have h1 : W.valuation (algebraMap AlgebraicClosureCarrier Ω (P.coeff s)) ≤ 1 :=
    (W.valuation_le_one_iff _).2 (hVW _ (hP s))
  have h2 : W.valuation (∏ i ∈ s.support, y i ^ s i) ≤ μ ^ P.totalDegree := by
    rw [map_prod]
    calc ∏ i ∈ s.support, W.valuation (y i ^ s i) ≤ ∏ i ∈ s.support, μ ^ s i := by
          refine Finset.prod_le_prod fun i _ => ?_
          rw [map_pow]
          exact pow_le_pow_left₀ zero_le (hy i) _
      _ = μ ^ (∑ i ∈ s.support, s i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ μ ^ P.totalDegree := pow_le_pow_right₀ hμ (MvPolynomial.le_totalDegree hs)
  calc W.valuation (algebraMap AlgebraicClosureCarrier Ω (P.coeff s)) * W.valuation (∏ i ∈ s.support, y i ^ s i)
      ≤ 1 * μ ^ P.totalDegree := mul_le_mul' h1 h2
    _ = μ ^ P.totalDegree := one_mul _

theorem aevalMemW_2 {σ Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (V : ValuationSubring AlgebraicClosureCarrier) (W : ValuationSubring Ω)
    (hVW : ∀ c ∈ V, algebraMap AlgebraicClosureCarrier Ω c ∈ W) (P : MvPolynomial σ AlgebraicClosureCarrier) (hP : CoeffValuationSubringCondition V P) (y : σ → Ω) (hy : ∀ i, y i ∈ W) :
    aeval y P ∈ W := by
  rw [← W.valuation_le_one_iff]
  have := valuationLeTotalDegree_2 V W hVW P hP y 1 le_rfl (fun i => (W.valuation_le_one_iff _).2 (hy i))
  simpa using this

theorem valuationBound_91 {Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (V : ValuationSubring AlgebraicClosureCarrier) (W : ValuationSubring Ω)
    (hVW : ∀ c ∈ V, algebraMap AlgebraicClosureCarrier Ω c ∈ W) (y : S.ι → Ω) (hy : S.subringInProof_3 y) (j : Fin S.M) (e : ℕ)
    (a : ℕ → MvPolynomial (Fin S.n) AlgebraicClosureCarrier) (ha : ∀ k, (a k).IsHomogeneous k) (hav : ∀ k ≤ e, CoeffValuationSubringCondition V (a k))
    (hrel : (X (Sum.inr j) : MvPolynomial S.ι AlgebraicClosureCarrier) ^ e +
      ∑ l ∈ Finset.range e, rename Sum.inl (a (e - l)) * (X (Sum.inr j) : MvPolynomial S.ι AlgebraicClosureCarrier) ^ l ∈ S.I)
    (μ : W.ValueGroup) (hμ : 1 ≤ μ) (hb : ∀ i, W.valuation (y (Sum.inl i)) ≤ μ) : W.valuation (y (Sum.inr j)) ≤ μ := by
  by_contra hlt'
  have hlt := not_le.1 hlt'
  set x := y (Sum.inr j) with hx
  have hz : aeval y ((X (Sum.inr j) : MvPolynomial S.ι AlgebraicClosureCarrier) ^ e +
      ∑ l ∈ Finset.range e, rename Sum.inl (a (e - l)) * (X (Sum.inr j) : MvPolynomial S.ι AlgebraicClosureCarrier) ^ l) = 0 := hy hrel
  simp only [map_add, map_sum, map_mul, map_pow, aeval_X, aeval_rename] at hz
  have hvx : 0 < W.valuation x := lt_of_le_of_lt zero_le hlt
  have hsum : W.valuation (∑ l ∈ Finset.range e, aeval (y ∘ Sum.inl) (a (e - l)) * x ^ l) < W.valuation (x ^ e) := by
    refine Valuation.map_sum_lt _ ?_ fun l hl => ?_
    · rw [map_pow]; exact pow_ne_zero _ hvx.ne'
    have hl' : l < e := Finset.mem_range.1 hl
    rw [map_mul, map_pow, map_pow]
    have hA : W.valuation (aeval (y ∘ Sum.inl) (a (e - l))) ≤ μ ^ (e - l) :=
      (valuationLeTotalDegree_2 V W hVW (a (e - l)) (hav _ (Nat.sub_le _ _)) _ μ hμ fun i => hb i).trans
        (pow_le_pow_right₀ hμ (ha (e - l)).totalDegree_le)
    have hB : μ ^ (e - l) < W.valuation x ^ (e - l) := pow_lt_pow_left₀ hlt zero_le (by omega)
    calc W.valuation (aeval (y ∘ Sum.inl) (a (e - l))) * W.valuation x ^ l
        ≤ μ ^ (e - l) * W.valuation x ^ l := by gcongr
      _ < W.valuation x ^ (e - l) * W.valuation x ^ l := mul_lt_mul_of_pos_right hB (pow_pos hvx _)
      _ = W.valuation x ^ e := by rw [← pow_add, Nat.sub_add_cancel hl'.le]
  have := Valuation.map_add_eq_of_lt_left W.valuation hsum
  rw [hz, map_zero, map_pow] at this
  exact (pow_ne_zero _ hvx.ne') this.symm

theorem oneLtValuation_7 {Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (V : ValuationSubring AlgebraicClosureCarrier) (W : ValuationSubring Ω)
    (hVW : ∀ c ∈ V, algebraMap AlgebraicClosureCarrier Ω c ∈ W)
    (hint : ∀ j : Fin S.M, ∃ (e : ℕ) (a : ℕ → MvPolynomial (Fin S.n) AlgebraicClosureCarrier), (∀ k, (a k).IsHomogeneous k) ∧
      (∀ k ≤ e, CoeffValuationSubringCondition V (a k)) ∧ (X (Sum.inr j) : MvPolynomial S.ι AlgebraicClosureCarrier) ^ e +
        ∑ l ∈ Finset.range e, rename Sum.inl (a (e - l)) * (X (Sum.inr j) : MvPolynomial S.ι AlgebraicClosureCarrier) ^ l ∈ S.I)
    (mvPolynomialInProof_1019 : ∃ N : ℕ, S.d ≤ N ∧ ∀ i : Fin S.n, ∃ c : Fin S.n → MvPolynomial S.ι AlgebraicClosureCarrier,
      (∀ j, (c j).IsHomogeneous (N - S.d)) ∧ (∀ j, CoeffValuationSubringCondition V (c j)) ∧
        (X (Sum.inl i) : MvPolynomial S.ι AlgebraicClosureCarrier) ^ N - ∑ j, c j * S.F (Sum.inl j) ∈ S.I)
    (y : S.ι → Ω) (hy : S.subringInProof_3 y) (h1 : ∃ a, 1 < W.valuation (y (Sum.inl a))) :
    ∃ b, 1 < W.valuation (S.eNNRealIdentity y (Sum.inl b)) := by
  obtain ⟨a0, ha0⟩ := h1
  have : Nonempty (Fin S.n) := ⟨a0⟩
  obtain ⟨a1, ha1Impl⟩ := Finite.exists_max fun a => W.valuation (y (Sum.inl a))
  set μ := W.valuation (y (Sum.inl a1)) with fractionalIdeal_5
  have hμ1 : 1 < μ := lt_of_lt_of_le ha0 (ha1Impl a0)
  have hallImpl : ∀ i : S.ι, W.valuation (y i) ≤ μ := by
    intro i
    rcases i with i | j
    · exact ha1Impl i
    · obtain ⟨e, a, ha, hav, hrel⟩ := hint j
      exact valuationBound_91 S V W hVW y hy j e a ha hav hrel μ hμ1.le ha1Impl
  obtain ⟨N, hDLeN, hc⟩ := mvPolynomialInProof_1019
  obtain ⟨c, hch, hcvImpl, hrel⟩ := hc a1
  by_contra hno
  have hValuationEqNotLt : ∀ b, W.valuation (S.eNNRealIdentity y (Sum.inl b)) ≤ 1 := fun b => not_lt.1 fun hb => hno ⟨b, hb⟩
  have hz : aeval y ((X (Sum.inl a1) : MvPolynomial S.ι AlgebraicClosureCarrier) ^ N - ∑ j, c j * S.F (Sum.inl j)) = 0 := hy hrel
  simp only [map_sub, map_sum, map_mul, map_pow, aeval_X] at hz
  have heq : y (Sum.inl a1) ^ N = ∑ j, aeval y (c j) * aeval y (S.F (Sum.inl j)) := sub_eq_zero.1 hz
  have hle : W.valuation (∑ j, aeval y (c j) * aeval y (S.F (Sum.inl j))) ≤ μ ^ (N - S.d) := by
    refine Valuation.map_sum_le _ fun j _ => ?_
    rw [map_mul]
    have hA : W.valuation (aeval y (c j)) ≤ μ ^ (N - S.d) :=
      (valuationLeTotalDegree_2 V W hVW (c j) (hcvImpl j) y μ hμ1.le hallImpl).trans
        (pow_le_pow_right₀ hμ1.le (hch j).totalDegree_le)
    have hB : W.valuation (aeval y (S.F (Sum.inl j))) ≤ 1 := hValuationEqNotLt j
    calc W.valuation (aeval y (c j)) * W.valuation (aeval y (S.F (Sum.inl j))) ≤ μ ^ (N - S.d) * 1 := by gcongr
      _ = μ ^ (N - S.d) := mul_one _
  rw [← heq, map_pow] at hle
  have h2 := S.two_le
  have hlt : μ ^ (N - S.d) < μ ^ N := pow_lt_pow_right₀ hμ1 (by omega)
  exact absurd hle (not_le.2 hlt)

theorem wMembership_25 {Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (V : ValuationSubring AlgebraicClosureCarrier) (W : ValuationSubring Ω)
    (hVW : ∀ c ∈ V, algebraMap AlgebraicClosureCarrier Ω c ∈ W)
    (hint : ∀ j : Fin S.M, ∃ (e : ℕ) (a : ℕ → MvPolynomial (Fin S.n) AlgebraicClosureCarrier), (∀ k, (a k).IsHomogeneous k) ∧
      (∀ k ≤ e, CoeffValuationSubringCondition V (a k)) ∧ (X (Sum.inr j) : MvPolynomial S.ι AlgebraicClosureCarrier) ^ e +
        ∑ l ∈ Finset.range e, rename Sum.inl (a (e - l)) * (X (Sum.inr j) : MvPolynomial S.ι AlgebraicClosureCarrier) ^ l ∈ S.I)
    (mvPolynomialInProof_1019 : ∃ N : ℕ, S.d ≤ N ∧ ∀ i : Fin S.n, ∃ c : Fin S.n → MvPolynomial S.ι AlgebraicClosureCarrier,
      (∀ j, (c j).IsHomogeneous (N - S.d)) ∧ (∀ j, CoeffValuationSubringCondition V (c j)) ∧
        (X (Sum.inl i) : MvPolynomial S.ι AlgebraicClosureCarrier) ^ N - ∑ j, c j * S.F (Sum.inl j) ∈ S.I)
    (w : S.ι → Ω) (hw : S.subringInProof_3 w) (l : ℕ) (ht : ∀ a, S.eNNRealIdentity^[l] w (Sum.inl a) ∈ W) : ∀ i, w i ∈ W := by
  have key : ∀ (m : ℕ) (y : S.ι → Ω), S.subringInProof_3 y → (∃ a, 1 < W.valuation (y (Sum.inl a))) →
      ∃ b, 1 < W.valuation (S.eNNRealIdentity^[m] y (Sum.inl b)) := by
    intro m
    induction m with
    | zero => intro y _ h; simpa using h
    | succ m ih =>
      intro y hy h
      rw [Function.iterate_succ_apply]
      exact ih _ (TwoLeIdealMvPolynomialTrdegData.subringInProof_3.eNNRealIdentity hy) (oneLtValuation_7 S V W hVW hint mvPolynomialInProof_1019 y hy h)
  have hinl : ∀ a, W.valuation (w (Sum.inl a)) ≤ 1 := by
    intro a
    by_contra ha
    obtain ⟨b, hb⟩ := key l w hw ⟨a, not_le.1 ha⟩
    exact absurd ((W.valuation_le_one_iff _).2 (ht b)) (not_le.2 hb)
  intro i
  rw [← W.valuation_le_one_iff]
  rcases i with i | j
  · exact hinl i
  · obtain ⟨e, a, ha, hav, hrel⟩ := hint j
    exact valuationBound_91 S V W hVW w hw j e a ha hav hrel 1 le_rfl hinl


theorem generalPosition_16 {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (T : TwoLeIdealMvPolynomialTrdegData k) (z : T.ι → Ω) (hz : T.subringInProof_3 z)
    (hi : ∀ Q : MvPolynomial (Fin T.n) k, aeval (fun a => z (Sum.inl a)) Q = 0 → Q = 0) : T.GeneralPositionImpl z := by
  have := T.prime
  let _ : Algebra (MvPolynomial (Fin T.n) k) (MvPolynomial T.ι k ⧸ T.I) :=
    ((Ideal.Quotient.mk T.I).comp (rename Sum.inl : MvPolynomial (Fin T.n) k →ₐ[k] MvPolynomial T.ι k).toRingHom).toAlgebra
  have hA : ∀ Q : MvPolynomial (Fin T.n) k, algebraMap (MvPolynomial (Fin T.n) k) (MvPolynomial T.ι k ⧸ T.I) Q =
      Ideal.Quotient.mk T.I (rename Sum.inl Q) := fun Q => by
    rw [RingHom.algebraMap_toAlgebra]; rfl
  have : Algebra.IsIntegral (MvPolynomial (Fin T.n) k) (MvPolynomial T.ι k ⧸ T.I) := by
    constructor
    intro x
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction P using MvPolynomial.induction_on with
    | C c =>
      have h : Ideal.Quotient.mk T.I (C c) = algebraMap (MvPolynomial (Fin T.n) k) _ (C c) := by
        rw [hA, rename_C]
      rw [h]; exact isIntegral_algebraMap
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]; refine hp.mul ?_
      rcases i with a | j
      · have h : Ideal.Quotient.mk T.I (X (Sum.inl a)) = algebraMap (MvPolynomial (Fin T.n) k) _ (X a) := by
          rw [hA, rename_X]
        rw [h]; exact isIntegral_algebraMap
      · obtain ⟨χ, hm, hχ⟩ := T.integral j
        refine ⟨χ, hm, ?_⟩
        have h := Polynomial.hom_eval₂ χ (rename Sum.inl : MvPolynomial (Fin T.n) k →ₐ[k] MvPolynomial T.ι k).toRingHom
          (Ideal.Quotient.mk T.I) (X (Sum.inr j))
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hχ] at h
        rw [RingHom.algebraMap_toAlgebra]
        exact h.symm
  let f : (MvPolynomial T.ι k ⧸ T.I) →+* Ω := Ideal.Quotient.lift T.I (aeval z : MvPolynomial T.ι k →ₐ[k] Ω).toRingHom
    (fun a ha => (RingHom.mem_ker).1 (hz ha))
  have hf : ∀ P, f (Ideal.Quotient.mk T.I P) = aeval z P := fun P => by
    simp only [f, Ideal.Quotient.lift_mk]; rfl
  have hJImpl : RingHom.ker f = ⊥ := by
    apply Ideal.eq_bot_of_under_eq_bot (R := MvPolynomial (Fin T.n) k)
    rw [eq_bot_iff]
    intro Q hQ
    have hQ' : f (algebraMap (MvPolynomial (Fin T.n) k) _ Q) = 0 := (RingHom.mem_ker).1 hQ
    rw [hA, hf, aeval_rename] at hQ'
    exact (Ideal.mem_bot).2 (hi Q hQ')
  refine le_antisymm (fun P hP => ?_) hz
  have h0 : f (Ideal.Quotient.mk T.I P) = 0 := by rw [hf]; exact (RingHom.mem_ker).1 hP
  have h1 : Ideal.Quotient.mk T.I P ∈ RingHom.ker f := (RingHom.mem_ker).2 h0
  rw [hJImpl, Ideal.mem_bot] at h1
  exact Ideal.Quotient.eq_zero_iff_mem.mp h1


theorem valueEqZero_1417 (V : ValuationSubring AlgebraicClosureCarrier) : isLocalRingResidue V 0 = 0 := by
  unfold isLocalRingResidue
  split_ifs with h
  · exact map_zero _
  · rfl

theorem isLocalRingIdentity_17 (V : ValuationSubring AlgebraicClosureCarrier) (c : V) : isLocalRingResidue V (c : AlgebraicClosureCarrier) = IsLocalRing.residue V c := by
  unfold isLocalRingResidue
  split_ifs with h
  · rfl
  · exact absurd c.2 h

theorem isLocalRingIdentity_10 {Ω : Type} [Field Ω] (W : ValuationSubring Ω) (x : W) :
    isLocalRingResidueField_4 W (x : Ω) = IsLocalRing.residue W x := by
  unfold isLocalRingResidueField_4
  split_ifs with h
  · rfl
  · exact absurd x.2 h

theorem valuationIff_105 {Ω : Type} [Field Ω] (W : ValuationSubring Ω) (x : Ω) (hx : x ∈ W) :
    isLocalRingResidueField_4 W x = 0 ↔ W.valuation x < 1 := by
  rw [show x = ((⟨x, hx⟩ : W) : Ω) from rfl, isLocalRingIdentity_10, IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff]

theorem coeffIdentity_240 {σ : Type} (V : ValuationSubring AlgebraicClosureCarrier) (P : MvPolynomial σ AlgebraicClosureCarrier) (m : σ →₀ ℕ) :
    (mvPolynomialInProof_256 V P).coeff m = isLocalRingResidue V (P.coeff m) := by
  classical
  unfold mvPolynomialInProof_256
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, valueEqZero_1417]

theorem qIdentity_45 {σ : Type} (V : ValuationSubring AlgebraicClosureCarrier) (Q : MvPolynomial σ (ratFuncAlgebraicClosure V)) :
    ∃ P : MvPolynomial σ AlgebraicClosureCarrier, CoeffValuationSubringCondition V P ∧ mvPolynomialInProof_256 V P = Q := by
  classical
  have hs : ∀ r : ratFuncAlgebraicClosure V, ∃ c : V, IsLocalRing.residue V c = r := fun r => IsLocalRing.residue_surjective r
  choose L hL using hs
  refine ⟨∑ m ∈ Q.support, monomial m ((L (Q.coeff m) : V) : AlgebraicClosureCarrier), ?_, ?_⟩
  · intro m
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs
    · exact (L _).2
    · exact V.zero_mem
  · ext m
    rw [coeffIdentity_240, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rw [isLocalRingIdentity_17, hL]
    · rw [valueEqZero_1417]
      exact (MvPolynomial.notMem_support_iff.mp h).symm

theorem evalEqAeval_46 {σ Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (V : ValuationSubring AlgebraicClosureCarrier) (W : ValuationSubring Ω)
    (φ : ratFuncAlgebraicClosure V →+* IsLocalRing.ResidueField W)
    (hφ : ∀ c ∈ V, algebraMap AlgebraicClosureCarrier Ω c ∈ W ∧ φ (isLocalRingResidue V c) = isLocalRingResidueField_4 W (algebraMap AlgebraicClosureCarrier Ω c))
    (P : MvPolynomial σ AlgebraicClosureCarrier) (hP : CoeffValuationSubringCondition V P) (y : σ → Ω) (hy : ∀ i, y i ∈ W) :
    eval₂ φ (fun i => isLocalRingResidueField_4 W (y i)) (mvPolynomialInProof_256 V P) = isLocalRingResidueField_4 W (aeval y P) := by
  classical
  have hx : aeval y P = ((∑ m ∈ P.support, (⟨algebraMap AlgebraicClosureCarrier Ω (P.coeff m), (hφ _ (hP m)).1⟩ : W) *
      ∏ i ∈ m.support, (⟨y i, hy i⟩ : W) ^ m i : W) : Ω) := by
    rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
    push_cast
    rfl
  rw [hx, isLocalRingIdentity_10]
  unfold mvPolynomialInProof_256
  rw [map_sum, MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.eval₂_monomial, map_mul, map_prod]
  congr 1
  · exact (hφ _ (hP m)).2.trans (isLocalRingIdentity_10 W ⟨_, (hφ _ (hP m)).1⟩)
  · unfold Finsupp.prod
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow]
    exact congrArg (· ^ m i) (isLocalRingIdentity_10 W ⟨y i, hy i⟩)
theorem algebraMapValuation_2 (V : ValuationSubring AlgebraicClosureCarrier) (h : ValuationSubringCoefCoeffCoefData S V) {Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω]
    (W : ValuationSubring Ω) (w : S.ι → Ω) (l : ℕ) (hw : S.subringInProof_3 w)
    (hG : MvPolynomialCardCondition_27 V W (fun a => S.eNNRealIdentity^[l] w (.inl a)))
    (hint : ∀ j : Fin S.M, ∃ (e : ℕ) (a : ℕ → MvPolynomial (Fin S.n) AlgebraicClosureCarrier), (∀ k, (a k).IsHomogeneous k) ∧
      (∀ k ≤ e, CoeffValuationSubringCondition V (a k)) ∧ (X (Sum.inr j) : MvPolynomial S.ι AlgebraicClosureCarrier) ^ e +
        ∑ l ∈ Finset.range e, rename Sum.inl (a (e - l)) * (X (Sum.inr j) : MvPolynomial S.ι AlgebraicClosureCarrier) ^ l ∈ S.I)
    (mvPolynomialInProof_1019 : ∃ N : ℕ, S.d ≤ N ∧ ∀ i : Fin S.n, ∃ c : Fin S.n → MvPolynomial S.ι AlgebraicClosureCarrier,
      (∀ j, (c j).IsHomogeneous (N - S.d)) ∧ (∀ j, CoeffValuationSubringCondition V (c j)) ∧
        (X (Sum.inl i) : MvPolynomial S.ι AlgebraicClosureCarrier) ^ N - ∑ j, c j * S.F (Sum.inl j) ∈ S.I) :
    MvPolynomialCoeffCondition_6 S V W w := by
  classical
  have := isAlgClosedInProof_6 V
  have hC : ∀ c ∈ V, algebraMap AlgebraicClosureCarrier Ω c ∈ W ∧ (W.valuation (algebraMap AlgebraicClosureCarrier Ω c) < 1 ↔ isLocalRingResidue V c = 0) := by
    intro c hc
    have hviImpl : CoeffValuationSubringCondition V (C c : MvPolynomial (Fin S.n) AlgebraicClosureCarrier) := by
      intro m
      rw [coeff_C]
      split_ifs
      · exact hc
      · exact V.zero_mem
    obtain ⟨h1, h2⟩ := hG _ hviImpl
    rw [aeval_C] at h1 h2
    refine ⟨h1, h2.trans ⟨fun h0 => ?_, fun h0 => ?_⟩⟩
    · have := congrArg (fun Q => Q.coeff 0) h0
      simpa [coeffIdentity_240] using this
    · ext m
      rw [coeffIdentity_240, coeff_C]
      split_ifs
      · simp [h0]
      · simp [valueEqZero_1417]
  have hVW : ∀ c ∈ V, algebraMap AlgebraicClosureCarrier Ω c ∈ W := fun c hc => (hC c hc).1
  have hWBound : ∀ i, w i ∈ W := by
    refine wMembership_25 S V W hVW hint mvPolynomialInProof_1019 w hw l fun a => ?_
    have hviImpl : CoeffValuationSubringCondition V (X a : MvPolynomial (Fin S.n) AlgebraicClosureCarrier) := by
      intro m
      rw [show (X a : MvPolynomial (Fin S.n) AlgebraicClosureCarrier) = monomial (Finsupp.single a 1) 1 from rfl, coeff_monomial]
      split_ifs
      · exact V.one_mem
      · exact V.zero_mem
    simpa using (hG _ hviImpl).1
  let eW : V →+* W := ((algebraMap AlgebraicClosureCarrier Ω).comp V.subtype).codRestrict W fun c => hVW c c.2
  let φ : ratFuncAlgebraicClosure V →+* IsLocalRing.ResidueField W :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal V) ((IsLocalRing.residue W).comp eW) fun c hc => by
      rw [RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
      refine ((hC c c.2).2).2 ?_
      rw [isLocalRingIdentity_17, IsLocalRing.residue_eq_zero_iff]
      exact hc
  have hφ : ∀ c ∈ V, algebraMap AlgebraicClosureCarrier Ω c ∈ W ∧ φ (isLocalRingResidue V c) = isLocalRingResidueField_4 W (algebraMap AlgebraicClosureCarrier Ω c) := by
    intro c hc
    refine ⟨hVW c hc, ?_⟩
    rw [show c = ((⟨c, hc⟩ : V) : AlgebraicClosureCarrier) from rfl, isLocalRingIdentity_17]
    rw [show algebraMap AlgebraicClosureCarrier Ω ((⟨c, hc⟩ : V) : AlgebraicClosureCarrier) = ((eW ⟨c, hc⟩ : W) : Ω) from rfl, isLocalRingIdentity_10]
    rfl
  let _ : Algebra (ratFuncAlgebraicClosure V) (IsLocalRing.ResidueField W) := φ.toAlgebra
  have SubmoduleCardCondition_3 : ∀ {σ : Type} (P : MvPolynomial σ AlgebraicClosureCarrier), CoeffValuationSubringCondition V P → ∀ y : σ → Ω, (∀ i, y i ∈ W) →
      aeval (fun i => isLocalRingResidueField_4 W (y i)) (mvPolynomialInProof_256 V P) = isLocalRingResidueField_4 W (aeval y P) := by
    intro σ P hP y hy
    rw [aeval_def, RingHom.algebraMap_toAlgebra]
    exact evalEqAeval_46 V W φ hφ P hP y hy
  have hPowEqBy_611 : ∀ j i, S.eNNRealIdentity^[j] w i ∈ W := by
    intro j
    induction j with
    | zero => simpa using hWBound
    | succ j ih =>
      intro i
      rw [Function.iterate_succ_apply']
      exact aevalMemW_2 V W hVW _ (h.coef i) _ ih
  let T := twoLePrime S V h
  let wbImpl : T.ι → IsLocalRing.ResidueField W := fun i => isLocalRingResidueField_4 W (w i)
  have hiterImpl : ∀ j, T.eNNRealIdentity^[j] wbImpl = fun i => isLocalRingResidueField_4 W (S.eNNRealIdentity^[j] w i) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      funext i
      exact SubmoduleCardCondition_3 (S.F i) (h.coef i) _ (hPowEqBy_611 j)
  have hdiscInProof_2 : T.subringInProof_3 wbImpl := by
    show idealMvPolynomial_8 S V ≤ colLeSpan (ratFuncAlgebraicClosure V) wbImpl
    refine Ideal.span_le.2 ?_
    rintro _ ⟨Q, ⟨hMvPolynomialIdentity_15, hQV⟩, rfl⟩
    show aeval (fun i => isLocalRingResidueField_4 W (w i)) (mvPolynomialInProof_256 V Q) = 0
    rw [SubmoduleCardCondition_3 Q hQV w hWBound, (RingHom.mem_ker).1 (hw hMvPolynomialIdentity_15)]
    exact (valuationIff_105 W 0 W.zero_mem).2 (by simp)
  have hSubringEqBy_13 : ∀ j, T.subringInProof_3 (T.eNNRealIdentity^[j] wbImpl) := by
    intro j
    induction j with
    | zero => exact hdiscInProof_2
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact TwoLeIdealMvPolynomialTrdegData.subringInProof_3.eNNRealIdentity ih
  have mvPolynomialEval_42 : T.GeneralPositionImpl (T.eNNRealIdentity^[l] wbImpl) := by
    refine generalPosition_16 T _ (hSubringEqBy_13 l) fun Q hQ => ?_
    obtain ⟨P, hIntermediateFieldIdentity, rfl⟩ := qIdentity_45 V Q
    refine ((hG P hIntermediateFieldIdentity).2).1 ?_
    have hz := SubmoduleCardCondition_3 P hIntermediateFieldIdentity (fun a => S.eNNRealIdentity^[l] w (.inl a)) fun a => hPowEqBy_611 l _
    rw [hiterImpl l] at hQ
    exact (valuationIff_105 W _ (aevalMemW_2 V W hVW P hIntermediateFieldIdentity _ fun a => hPowEqBy_611 l _)).1 (hz.symm.trans hQ)
  have leMaxRight : T.GeneralPositionImpl wbImpl := by
    have key : ∀ j (y : T.ι → IsLocalRing.ResidueField W), T.subringInProof_3 y → T.GeneralPositionImpl (T.eNNRealIdentity^[j] y) → T.GeneralPositionImpl y := by
      intro j
      induction j with
      | zero => intro y _ hy; exact hy
      | succ j ih =>
        intro y hy hg
        rw [Function.iterate_succ_apply] at hg
        exact (TwoLeIdealMvPolynomialTrdegData.generalPositionIff T hy).1 (ih _ (TwoLeIdealMvPolynomialTrdegData.subringInProof_3.eNNRealIdentity hy) hg)
    exact key l wbImpl hdiscInProof_2 mvPolynomialEval_42
  refine ⟨hWBound, fun P hP => ⟨fun hlt => ?_, fun hmem => ?_⟩⟩
  · have h0 : aeval (fun i => isLocalRingResidueField_4 W (w i)) (mvPolynomialInProof_256 V P) = 0 := by
      rw [SubmoduleCardCondition_3 P hP w hWBound]
      exact (valuationIff_105 W _ (aevalMemW_2 V W hVW P hP w hWBound)).2 hlt
    have h1 : mvPolynomialInProof_256 V P ∈ colLeSpan (ratFuncAlgebraicClosure V) wbImpl := (RingHom.mem_ker).2 h0
    rw [leMaxRight] at h1
    exact h1
  · have h1 : aeval (fun i => isLocalRingResidueField_4 W (w i)) (mvPolynomialInProof_256 V P) = 0 := (RingHom.mem_ker).1 (hdiscInProof_2 hmem)
    rw [SubmoduleCardCondition_3 P hP w hWBound] at h1
    exact (valuationIff_105 W _ (aevalMemW_2 V W hVW P hP w hWBound)).1 h1

theorem valuationSubringSubring_2 : PrimeValuationSubringCondition_3 fun V => ValuationSubringCoefCoeffCoefData S V → ∀ (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (W : ValuationSubring Ω) (w : S.ι → Ω) (l : ℕ),
    S.subringInProof_3 w → MvPolynomialCardCondition_27 V W (fun a => S.eNNRealIdentity^[l] w (.inl a)) → MvPolynomialCoeffCondition_6 S V W w := by
  obtain ⟨_, hIsIntegralEqIsAlgebraic, hMvPolynomialOptionEquivPolynomialAdjoin_5⟩ := isHomogeneousInrMembership S
  choose e a ha hrel using hIsIntegralEqIsAlgebraic
  obtain ⟨N, hN, hc⟩ := hMvPolynomialOptionEquivPolynomialAdjoin_5
  choose c hch mvPolynomialOptionEquivPolynomialAdjoinInProof using hc
  have h1 : PrimeValuationSubringCondition_3 fun V => ∀ j : Fin S.M, ∀ k : Fin (e j + 1), CoeffValuationSubringCondition V (a j k) :=
    PrimeValuationSubringCondition_3.all (q := fun j V => ∀ k : Fin (e j + 1), CoeffValuationSubringCondition V (a j k)) fun j =>
      PrimeValuationSubringCondition_3.all (q := fun (k : Fin (e j + 1)) V => CoeffValuationSubringCondition V (a j k)) fun k => PrimeValuationSubringCondition_3.idealInProof_6 _
  have h2 : PrimeValuationSubringCondition_3 fun V => ∀ i : Fin S.n, ∀ j : Fin S.n, CoeffValuationSubringCondition V (c i j) :=
    PrimeValuationSubringCondition_3.all (q := fun i V => ∀ j : Fin S.n, CoeffValuationSubringCondition V (c i j)) fun i =>
      PrimeValuationSubringCondition_3.all (q := fun j V => CoeffValuationSubringCondition V (c i j)) fun j => PrimeValuationSubringCondition_3.idealInProof_6 _
  obtain ⟨m, hm, hq⟩ := PrimeValuationSubringCondition_3.depGt h1 h2
  refine ⟨m, hm, fun p hp hpmImpl V hV hgood Ω _ _ W w l hw hG => ?_⟩
  obtain ⟨hv1, hv2Impl⟩ := hq p hp hpmImpl V hV
  exact algebraMapValuation_2 S V hgood W w l hw hG
    (fun j => ⟨e j, a j, ha j, fun k hk => hv1 j ⟨k, by omega⟩, hrel j⟩)
    ⟨N, hN, fun i => ⟨c i, hch i, hv2Impl i, mvPolynomialOptionEquivPolynomialAdjoinInProof i⟩⟩
theorem valueEqZero_1046 (V : ValuationSubring AlgebraicClosureCarrier) : isLocalRingResidue V 0 = 0 := by
  unfold isLocalRingResidue
  rw [dif_pos V.zero_mem]
  exact map_zero _

theorem coeffIdentity_343 {ι : Type} (V : ValuationSubring AlgebraicClosureCarrier) (P : MvPolynomial ι AlgebraicClosureCarrier) (m : ι →₀ ℕ) :
    (mvPolynomialInProof_256 V P).coeff m = isLocalRingResidue V (P.coeff m) := by
  classical
  unfold mvPolynomialInProof_256
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, valueEqZero_1046]

theorem renameInProof_7 {σ τ : Type} (V : ValuationSubring AlgebraicClosureCarrier) (f : σ → τ) (hf : Function.Injective f)
    (P : MvPolynomial σ AlgebraicClosureCarrier) : mvPolynomialInProof_256 V (rename f P) = rename f (mvPolynomialInProof_256 V P) ∧ (CoeffValuationSubringCondition V P → CoeffValuationSubringCondition V (rename f P)) := by
  have key : ∀ d : τ →₀ ℕ, (∃ u : σ →₀ ℕ, u.mapDomain f = d ∧ (rename f P).coeff d = P.coeff u ∧
      (rename f (mvPolynomialInProof_256 V P)).coeff d = (mvPolynomialInProof_256 V P).coeff u) ∨
      ((rename f P).coeff d = 0 ∧ (rename f (mvPolynomialInProof_256 V P)).coeff d = 0) := by
    intro d
    by_cases h : ∃ u : σ →₀ ℕ, u.mapDomain f = d
    · obtain ⟨u, rfl⟩ := h
      exact Or.inl ⟨u, rfl, coeff_rename_mapDomain f hf P u, coeff_rename_mapDomain f hf _ u⟩
    · push Not at h
      exact Or.inr ⟨coeff_rename_eq_zero f P d (fun u hu => absurd hu (h u)),
        coeff_rename_eq_zero f _ d (fun u hu => absurd hu (h u))⟩
  refine ⟨?_, ?_⟩
  · ext d
    rw [coeffIdentity_343]
    rcases key d with ⟨u, -, h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, coeffIdentity_343]
    · rw [h1, h2, valueEqZero_1046]
  · intro hP d
    rcases key d with ⟨u, -, h1, -⟩ | ⟨h1, -⟩
    · rw [h1]; exact hP u
    · rw [h1]; exact V.zero_mem

theorem MvPolynomialCoeffCondition_6.inlGt_17 {S : EvenAevalIdentityValuationData AlgebraicClosureCarrier} {V} (h : ValuationSubringCoefCoeffCoefData S V) {Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] {W : ValuationSubring Ω}
    (hW : ∀ c ∈ V, algebraMap AlgebraicClosureCarrier Ω c ∈ W) {w : S.ι → Ω} (hw : MvPolynomialCoeffCondition_6 S V W w) : MvPolynomialCardCondition_27 V W fun a => w (.inl a) := by
  intro P hP
  have he : aeval (fun a => w (.inl a)) P = aeval w (rename Sum.inl P) := by
    rw [aeval_rename]; rfl
  obtain ⟨hr, hvImpl⟩ := renameInProof_7 V Sum.inl Sum.inl_injective P
  refine ⟨?_, ?_⟩
  · rw [aeval_def, eval₂_eq]
    exact sum_mem fun d _ => mul_mem (hW _ (hP d)) (prod_mem fun i _ => pow_mem (hw.1 _) _)
  · rw [he, hw.2 _ (hvImpl hP), hr]
    constructor
    · exact h.indep _
    · intro h0; rw [h0, map_zero]; exact (idealMvPolynomial_8 S V).zero_mem
end
end ValuationHeightToolkit
