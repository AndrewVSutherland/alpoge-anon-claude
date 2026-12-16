module

public import P.DiophantineApplications.PowerSeriesAtPoints.ResidualByPow

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Finset

private def mvPolynomialInProof_409 {M A B : Type} [CommSemiring A] [CommSemiring B] (F : A → B) (q : MvPolynomial M A) :
    MvPolynomial M B :=
  ∑ β ∈ q.support, MvPolynomial.monomial β (F (q.coeff β))

private lemma mvPolynomialEqCoeff_21 {M A B : Type} [CommSemiring A] [CommSemiring B] {F : A → B} (hF : F 0 = 0)
    (q : MvPolynomial M A) (β : M →₀ ℕ) : (mvPolynomialInProof_409 F q).coeff β = F (q.coeff β) := by
  classical
  rw [mvPolynomialInProof_409, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, hF]

private lemma mvPolynomialEqFinsupp_2 {M A : Type} [CommSemiring A] (q : MvPolynomial M A) (i : M) (e : ℕ)
    (β : M →₀ ℕ) : (MvPolynomial.X i ^ e * q).coeff β =
      if Finsupp.single i e ≤ β then q.coeff (β - Finsupp.single i e) else 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul', one_mul]

private lemma mvPolynomialIdentity_673 {M A B : Type} [CommSemiring A] [CommSemiring B] {F : A → B}
    (hF : F 0 = 0) (q : MvPolynomial M A) (i : M) (e : ℕ) (β : M →₀ ℕ) :
    (MvPolynomial.X i ^ e * mvPolynomialInProof_409 F q).coeff β = F ((MvPolynomial.X i ^ e * q).coeff β) := by
  rw [mvPolynomialEqFinsupp_2, mvPolynomialEqFinsupp_2]
  split_ifs
  · exact mvPolynomialEqCoeff_21 hF _ _
  · exact hF.symm

section primeAlgebraicNumbers
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : MatrixIsSymmHermiteHermiteData k K} {ι : Type} [DecidableEq ι]
  {P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)} {Y : EtaleCoordinatesCoordConstPrimesData P} (𝒪 : primeAlgebraicNumbers Y)

private def CorollariesCurvesCondition_28 (q : 𝓑.CardCarrier ⊕ ι) (f : Y.E) (s : PowerSeries P.L) : Prop :=
  ∃ h : f ∈ 𝒪.O (𝒪.pt q), 𝒪.powerSeriesEqTeichmuller q ⟨f, h⟩ = s

private def aevalIdentity_10 (q : 𝓑.CardCarrier ⊕ ι) (f : Y.E) : PowerSeries P.L := PowerSeries.mk fun t => 𝒪.coeff q t f

variable {𝒪} {q : 𝓑.CardCarrier ⊕ ι} {f g : Y.E} {s u : PowerSeries P.L}

private lemma aevalIdentity_626 (h : f ∈ 𝒪.O (𝒪.pt q)) : CorollariesCurvesCondition_28 𝒪 q f (aevalIdentity_10 𝒪 q f) := by
  refine ⟨h, PowerSeries.ext fun t => ?_⟩
  simp [aevalIdentity_10, primeAlgebraicNumbers.coeff, h]

private lemma CorollariesCurvesCondition_28.zModIff (h : CorollariesCurvesCondition_28 𝒪 q f s) : f ∈ 𝒪.O (𝒪.pt q) := h.1

private lemma CorollariesCurvesCondition_28.coeff (h : CorollariesCurvesCondition_28 𝒪 q f s) (t : ℕ) : 𝒪.coeff q t f = PowerSeries.coeff t s := by
  obtain ⟨hf, rfl⟩ := h
  simp [primeAlgebraicNumbers.coeff, hf]

private lemma CorollariesCurvesCondition_28.isomorphicImpl (h : CorollariesCurvesCondition_28 𝒪 q f s) (h' : CorollariesCurvesCondition_28 𝒪 q f u) : s = u := by
  obtain ⟨hf, rfl⟩ := h
  obtain ⟨hf', rfl⟩ := h'
  rfl

private lemma CorollariesCurvesCondition_28.add (h : CorollariesCurvesCondition_28 𝒪 q f s) (h' : CorollariesCurvesCondition_28 𝒪 q g u) : CorollariesCurvesCondition_28 𝒪 q (f + g) (s + u) := by
  obtain ⟨hf, rfl⟩ := h
  obtain ⟨hg, rfl⟩ := h'
  exact ⟨add_mem hf hg, by rw [← map_add]; rfl⟩

private lemma CorollariesCurvesCondition_28.intermediateFieldGt (h : CorollariesCurvesCondition_28 𝒪 q f s) (h' : CorollariesCurvesCondition_28 𝒪 q g u) : CorollariesCurvesCondition_28 𝒪 q (f - g) (s - u) := by
  obtain ⟨hf, rfl⟩ := h
  obtain ⟨hg, rfl⟩ := h'
  exact ⟨sub_mem hf hg, by rw [← map_sub]; rfl⟩

private lemma CorollariesCurvesCondition_28.mul (h : CorollariesCurvesCondition_28 𝒪 q f s) (h' : CorollariesCurvesCondition_28 𝒪 q g u) : CorollariesCurvesCondition_28 𝒪 q (f * g) (s * u) := by
  obtain ⟨hf, rfl⟩ := h
  obtain ⟨hg, rfl⟩ := h'
  exact ⟨mul_mem hf hg, by rw [← map_mul]; rfl⟩

private lemma CorollariesCurvesCondition_28.smul (c : P.L) (h : CorollariesCurvesCondition_28 𝒪 q f s) : CorollariesCurvesCondition_28 𝒪 q (c • f) (c • s) := by
  obtain ⟨hf, rfl⟩ := h
  exact ⟨Subalgebra.smul_mem _ hf c, by rw [← map_smul]; rfl⟩

private lemma CorollariesCurvesCondition_28.pow (h : CorollariesCurvesCondition_28 𝒪 q f s) (n : ℕ) : CorollariesCurvesCondition_28 𝒪 q (f ^ n) (s ^ n) := by
  obtain ⟨hf, rfl⟩ := h
  exact ⟨pow_mem hf n, by rw [← map_pow]; rfl⟩

private lemma algebraMapPowerSeries_2 (c : P.L) : CorollariesCurvesCondition_28 𝒪 q (algebraMap P.L Y.E c) (PowerSeries.C c) :=
  ⟨Subalgebra.algebraMap_mem _ c, by
    rw [show (⟨algebraMap P.L Y.E c, _⟩ : 𝒪.O (𝒪.pt q)) = algebraMap P.L _ c from rfl, AlgHom.commutes]; rfl⟩

private lemma corollariesCurves_22 : CorollariesCurvesCondition_28 𝒪 q 0 0 := by
  simpa using algebraMapPowerSeries_2 (𝒪 := 𝒪) (q := q) 0

private lemma sumMembership_98 {A : Type} (S : Finset A) (F : A → Y.E) (G : A → PowerSeries P.L)
    (h : ∀ a ∈ S, CorollariesCurvesCondition_28 𝒪 q (F a) (G a)) : CorollariesCurvesCondition_28 𝒪 q (∑ a ∈ S, F a) (∑ a ∈ S, G a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using corollariesCurves_22
  | insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a S)).add (ih fun b hb => h b (mem_insert_of_mem hb))

private lemma aevalIffPowerSeries : CorollariesCurvesCondition_28 𝒪 q (Y.aevalIff_4 q) PowerSeries.X := ⟨𝒪.localRingMembership_2 q, 𝒪.hPowerSeriesIdentity q⟩

private lemma coeffEqZero_97 (t : ℕ) : 𝒪.coeff q t 0 = 0 := by
  rw [corollariesCurves_22.coeff, map_zero]

private lemma algebraMapIdentity_199 (c : ℚ) (y : Y.E) : c • y = (c : P.L) • y := by
  rw [Rat.smul_def, Algebra.smul_def, map_ratCast]

end primeAlgebraicNumbers

private lemma infinitePlaceIdentity {A : Type} [AddCommMonoid A] (G : ℕ → A) (k m n : ℕ) (hn : m < n) :
    ∑ j ∈ range n, (if k + 1 + j ≤ m then G (k + 1 + j) else 0) =
      ∑ a ∈ range (m + 1), if k + 1 ≤ a then G a else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have h1 : (range n).filter (fun j => k + 1 + j ≤ m) = range (m + 1 - (k + 1)) := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  have h2 : (range (m + 1)).filter (fun a => k + 1 ≤ a) = Ico (k + 1) (m + 1) := by
    ext a
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [h1, h2, Finset.sum_Ico_eq_sum_range]

private lemma powerSeriesEqRange_3 {L : Type} [Field L] (T : ℕ → PowerSeries L) (m t : ℕ) :
    PowerSeries.coeff t (∑ a ∈ range (m + 1), ((a.factorial : L)⁻¹) • (PowerSeries.X ^ (m - a) * T a)) =
      ∑ a ∈ range (m + 1),
        (a.factorial : L)⁻¹ * if m - a ≤ t then PowerSeries.coeff (t - (m - a)) (T a) else 0 := by
  simp only [map_sum, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow_mul', smul_eq_mul]

private lemma mvPolynomialEqCoeff_26 {M L : Type} [CommSemiring L] (q : MvPolynomial M L) (a : L) (β : M →₀ ℕ) :
    (q * MvPolynomial.C a).coeff β = q.coeff β * a := by
  rw [mul_comm, MvPolynomial.coeff_C_mul, mul_comm]

private lemma powerSeriesEqFactorial_2 {M L : Type} [Field L] [CharZero L] (Φ : PowerSeries (MvPolynomial M L)) (i : M)
    (e m : ℕ) (β : M →₀ ℕ) : (PowerSeries.coeff m (Φ * powerSeries_19 (MvPolynomial.X i) e)).coeff β =
      if e ≤ m then (e.factorial : L)⁻¹ * (MvPolynomial.X i ^ e * PowerSeries.coeff (m - e) Φ).coeff β else 0 := by
  rw [powerSeries_19, PowerSeries.monomial_eq_C_mul_X_pow, ← mul_assoc, mul_comm, PowerSeries.coeff_X_pow_mul']
  split_ifs
  · rw [PowerSeries.coeff_mul_C, mul_comm, smul_mul_assoc, MvPolynomial.coeff_smul, Rat.smul_def]
    push_cast
    rfl
  · simp

section Expansion
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : MatrixIsSymmHermiteHermiteData k K} {ι M : Type} [DecidableEq ι]
  {P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)} {Y : EtaleCoordinatesCoordConstPrimesData P} {𝒪 : primeAlgebraicNumbers Y}

private lemma powerSeriesEqRange_5 (ψ Ξ : PowerSeries (MvPolynomial M Y.E)) (i : M) (w : Y.E)
    (h : ψ = powerSeries_9 (MvPolynomial.X i * MvPolynomial.C w) * Ξ) (m : ℕ) (β : M →₀ ℕ) :
    (PowerSeries.coeff m ψ).coeff β = ∑ a ∈ range (m + 1),
      ((a.factorial : ℚ)⁻¹) • (w ^ a * (MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) Ξ).coeff β) := by
  rw [h, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [powerSeries_9, PowerSeries.coeff_mk, smul_mul_assoc, MvPolynomial.coeff_smul, mul_pow, ← MvPolynomial.C_pow,
    mul_comm (MvPolynomial.X i ^ a), mul_assoc, MvPolynomial.coeff_C_mul]

private lemma aevalIffMemRange (ψ Ξ : PowerSeries (MvPolynomial M Y.E)) (q : 𝓑.CardCarrier ⊕ ι) (i : M)
    (powerSeriesCoeff_13 : ∀ m β, (PowerSeries.coeff m Ξ).coeff β ∈ 𝒪.O (𝒪.pt q))
    (h : ψ = powerSeries_9 (MvPolynomial.X i * MvPolynomial.C (Y.aevalIff_4 q)⁻¹) * Ξ) (m : ℕ) (β : M →₀ ℕ) :
    CorollariesCurvesCondition_28 𝒪 q (Y.aevalIff_4 q ^ m * (PowerSeries.coeff m ψ).coeff β)
      (∑ a ∈ range (m + 1), ((a.factorial : P.L)⁻¹) • (PowerSeries.X ^ (m - a) *
        aevalIdentity_10 𝒪 q ((MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) Ξ).coeff β))) := by
  rw [powerSeriesEqRange_5 ψ Ξ i _ h, Finset.mul_sum]
  refine sumMembership_98 _ _ _ fun a ha => ?_
  have ha' : a ≤ m := Nat.lt_succ_iff.mp (mem_range.mp ha)
  have hmem : (MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) Ξ).coeff β ∈ 𝒪.O (𝒪.pt q) := by
    rw [mvPolynomialEqFinsupp_2]
    split_ifs
    exacts [powerSeriesCoeff_13 _ _, zero_mem _]
  have e : Y.aevalIff_4 q ^ m * (((a.factorial : ℚ)⁻¹) • ((Y.aevalIff_4 q)⁻¹ ^ a *
      (MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) Ξ).coeff β)) = ((a.factorial : P.L)⁻¹) •
        (Y.aevalIff_4 q ^ (m - a) * (MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) Ξ).coeff β) := by
    rw [algebraMapIdentity_199, mul_smul_comm, pow_sub₀ _ (𝒪.hAevalIffNeZero q) ha', inv_pow, mul_assoc]
    push_cast
    rfl
  rw [e]
  exact ((aevalIffPowerSeries.pow _).mul (aevalIdentity_626 hmem)).smul _

end Expansion

section ClsPrimesCondition
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : MatrixIsSymmHermiteHermiteData k K} {ι : Type} [DecidableEq ι]
  {P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)} {Y : EtaleCoordinatesCoordConstPrimesData P}

private def coeffInr (𝒪 : primeAlgebraicNumbers Y) (l : ι) (m n : ℕ) (f : Y.E) : P.L :=
  if n < m then 𝒪.coeff (.inr l) (m - 1 - n) (Y.aevalIff_4 (.inr l) ^ m * f) else 0

open Classical in
private def algebraMapRange_3 (𝒪 : primeAlgebraicNumbers Y) (I : Finset ι) (m : ℕ) (f : Y.E) : P.L :=
  if h : f ≠ 0 ∧ ∃ c, f = algebraMap P.L Y.E c + ∑ l ∈ I, ∑ n ∈ range m, coeffInr 𝒪 l m n f • Y.valuationEqOne_2 l n
  then h.2.choose else 0

variable {𝒪 : primeAlgebraicNumbers Y}

private lemma coeffInrEqZero (l : ι) (m n : ℕ) : coeffInr 𝒪 l m n 0 = 0 := by
  simp [coeffInr, coeffEqZero_97]

private lemma valueEqZero_1364 (I : Finset ι) (m : ℕ) : algebraMapRange_3 𝒪 I m 0 = 0 := by
  simp [algebraMapRange_3]

private lemma fEqAlgebraMap_6 (I : Finset ι) (m : ℕ) (f : Y.E)
    (h : ∃ c, f = algebraMap P.L Y.E c + ∑ l ∈ I, ∑ n ∈ range m, coeffInr 𝒪 l m n f • Y.valuationEqOne_2 l n) :
    f = algebraMap P.L Y.E (algebraMapRange_3 𝒪 I m f) +
      ∑ l ∈ I, ∑ n ∈ range m, coeffInr 𝒪 l m n f • Y.valuationEqOne_2 l n := by
  by_cases hf : f = 0
  · subst hf
    simp [valueEqZero_1364, coeffInrEqZero]
  · rw [algebraMapRange_3, dif_pos ⟨hf, h⟩]
    exact h.choose_spec

end ClsPrimesCondition


theorem matrixCondition_47 : MatrixCondition_55 := by
  intro logHeightInProof_11 castInProof_95 k K _ _ _ _ 𝓑 ι M _ _ P Y 𝒪 p
  classical
  obtain ⟨hoff, hq, hx⟩ := castInProof_95 k K 𝓑 ι M P Y 𝒪 p
  obtain ⟨hrp, -, -, hspanImpl⟩ := logHeightInProof_11 k K 𝓑 ι P Y 𝒪
  choose Ξ hValueDistinct_2 powerSeriesCoeff_13 using hx
  have hS : ∀ i m β, CorollariesCurvesCondition_28 𝒪 (.inr (p i)) (Y.aevalIff_4 (.inr (p i)) ^ m * (PowerSeries.coeff m (Y.powerSeriesMvPolynomial_3 p)).coeff β)
      (∑ a ∈ range (m + 1), ((a.factorial : P.L)⁻¹) • (PowerSeries.X ^ (m - a) *
        aevalIdentity_10 𝒪 (.inr (p i)) ((MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) (Ξ i)).coeff β))) :=
    fun i m β => aevalIffMemRange _ _ _ i (hValueDistinct_2 i) (powerSeriesCoeff_13 i) m β
  have hexpImpl : ∀ m β, (PowerSeries.coeff m (Y.powerSeriesMvPolynomial_3 p)).coeff β =
      algebraMap P.L Y.E (algebraMapRange_3 𝒪 (univ.map p) m ((PowerSeries.coeff m (Y.powerSeriesMvPolynomial_3 p)).coeff β)) +
        ∑ l, ∑ n ∈ range m, coeffInr 𝒪 (p l) m n ((PowerSeries.coeff m (Y.powerSeriesMvPolynomial_3 p)).coeff β) •
          Y.valuationEqOne_2 (p l) n := by
    intro m β
    have := fEqAlgebraMap_6 (𝒪 := 𝒪) (univ.map p) m ((PowerSeries.coeff m (Y.powerSeriesMvPolynomial_3 p)).coeff β) ?_
    · rwa [sum_map] at this
    obtain ⟨c, hc⟩ := hspanImpl (univ.map p) m _
      (fun v hvImpl => hoff m β v (fun j h => hvImpl ⟨_, h.symm⟩) (fun i h => hvImpl ⟨_, h.symm⟩)) (hq m β)
      (fun i hi => hoff m β _ (fun j h => by simpa using 𝒪.pt.injective h)
        (fun i' h => hi (by rw [Sum.inr.inj (𝒪.pt.injective h)]; exact mem_map_of_mem _ (mem_univ _))))
      (fun i hi => by obtain ⟨i', -, rfl⟩ := mem_map.mp hi; exact (hS i' m β).zModIff)
    refine ⟨c, hc.trans ?_⟩
    congr 1
    refine sum_congr rfl fun l _ => sum_congr rfl fun n hn => ?_
    simp [coeffInr, mem_range.mp hn]
  obtain ⟨κ, hκ⟩ : ∃ κ : PowerSeries (MvPolynomial M P.L), ∀ m β, (PowerSeries.coeff m κ).coeff β =
      algebraMapRange_3 𝒪 (univ.map p) m ((PowerSeries.coeff m (Y.powerSeriesMvPolynomial_3 p)).coeff β) :=
    ⟨PowerSeries.mk fun m => mvPolynomialInProof_409 (algebraMapRange_3 𝒪 (univ.map p) m) (PowerSeries.coeff m (Y.powerSeriesMvPolynomial_3 p)),
      fun m β => by rw [PowerSeries.coeff_mk, mvPolynomialEqCoeff_21 (valueEqZero_1364 _ _)]⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : M → ℕ → PowerSeries (MvPolynomial M P.L), ∀ l n m β,
      (PowerSeries.coeff m (γ l n)).coeff β = coeffInr 𝒪 (p l) m n ((PowerSeries.coeff m (Y.powerSeriesMvPolynomial_3 p)).coeff β) :=
    ⟨fun l n => PowerSeries.mk fun m => mvPolynomialInProof_409 (coeffInr 𝒪 (p l) m n) (PowerSeries.coeff m (Y.powerSeriesMvPolynomial_3 p)),
      fun l n m β => by rw [PowerSeries.coeff_mk, mvPolynomialEqCoeff_21 (coeffInrEqZero _ _ _)]⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : M → ℕ → PowerSeries (MvPolynomial M P.L), ∀ i j m e β,
      (MvPolynomial.X i ^ e * PowerSeries.coeff m (χ i j)).coeff β =
        𝒪.coeff (.inr (p i)) j ((MvPolynomial.X i ^ e * PowerSeries.coeff m (Ξ i)).coeff β) :=
    ⟨fun i j => PowerSeries.mk fun m => mvPolynomialInProof_409 (𝒪.coeff (.inr (p i)) j) (PowerSeries.coeff m (Ξ i)),
      fun i j m e β => by rw [PowerSeries.coeff_mk, mvPolynomialIdentity_673 (coeffEqZero_97 _)]⟩
  refine ⟨κ, γ, χ, ⟨fun l n => ?_, fun m β => ?_⟩, ⟨?_, fun n i k => ?_, fun n i j => ?_⟩⟩
  · rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    ext β
    rw [hγ, coeffInr, if_neg (by omega)]
    simp
  · simp only [hκ, hγ]
    exact hexpImpl m β
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have h0 : PowerSeries.coeff 0 (Y.powerSeriesMvPolynomial_3 p) = 1 := by simp [EtaleCoordinatesCoordConstPrimesData.powerSeriesMvPolynomial_3, residualByPow]
    have hc : algebraMapRange_3 𝒪 (univ.map p) 0 1 = 1 := by
      have h1 := fEqAlgebraMap_6 (𝒪 := 𝒪) (univ.map p) 0 1 ⟨1, by simp⟩
      simp only [range_zero, sum_empty, sum_const_zero, add_zero] at h1
      exact (algebraMap P.L Y.E).injective (by rw [← h1, map_one])
    ext β
    rw [hκ, h0, MvPolynomial.coeff_one, MvPolynomial.coeff_one]
    split_ifs
    · exact hc
    · exact valueEqZero_1364 _ _
  · rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, sub_eq_zero]
    ext β
    rw [hγ, map_sum, MvPolynomial.coeff_sum]
    simp only [powerSeriesEqFactorial_2, hχ]
    refine Eq.trans ?_ ((infinitePlaceIdentity (fun a => ((a.factorial : P.L)⁻¹) * 𝒪.coeff (.inr (p i)) (a - (k + 1))
      ((MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) (Ξ i)).coeff β)) k m n hm).symm.trans
        (sum_congr rfl fun j _ => by simp only [Nat.add_sub_cancel_left]))
    unfold coeffInr
    split_ifs with injRingHom
    · rw [(hS i m β).coeff, powerSeriesEqRange_3]
      refine sum_congr rfl fun a ha => ?_
      have ha' := mem_range.mp ha
      split_ifs with h1 h2 h2
      · rw [aevalIdentity_10, PowerSeries.coeff_mk, show m - 1 - k - (m - a) = a - (k + 1) by omega]
      · omega
      · omega
      · simp
    · exact (sum_eq_zero fun a ha => if_neg (by have := mem_range.mp ha; omega)).symm
  · rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, sub_eq_zero]
    ext β
    have hPowerSeriesIdentity_7 : ((PowerSeries.coeff m) (if j = 0 then κ else 0)).coeff β =
        if j = 0 then algebraMapRange_3 𝒪 (univ.map p) m ((PowerSeries.coeff m (Y.powerSeriesMvPolynomial_3 p)).coeff β) else 0 := by
      split_ifs
      · exact hκ m β
      · simp
    rw [map_add, MvPolynomial.coeff_add, hPowerSeriesIdentity_7, map_sum, MvPolynomial.coeff_sum, map_sum, MvPolynomial.coeff_sum]
    simp only [map_sum, MvPolynomial.coeff_sum, PowerSeries.coeff_mul_C, mvPolynomialEqCoeff_26, hγ, powerSeriesEqFactorial_2, hχ]
    set f := (PowerSeries.coeff m (Y.powerSeriesMvPolynomial_3 p)).coeff β with hfdefImpl
    set c := algebraMapRange_3 𝒪 (univ.map p) m f with hCEqAdd
    set z := Y.aevalIff_4 (.inr (p i)) with ratFunc_83
    have hG : ∀ l k, k ∉ range m → coeffInr 𝒪 (p l) m k f = 0 := fun l k hk => by
      rw [coeffInr, if_neg (by simpa using hk)]
    have hsub : range m ⊆ range n := fun x hx => mem_range.2 (lt_of_lt_of_le (mem_range.1 hx) hm.le)
    have hsum : ∀ l, ∑ k ∈ range n, coeffInr 𝒪 (p l) m k f * 𝒪.coeff (.inr (p i)) j
        (Y.aevalIffInr (p l) k (p i)) = ∑ k ∈ range m, coeffInr 𝒪 (p l) m k f * 𝒪.coeff (.inr (p i)) j
          (Y.aevalIffInr (p l) k (p i)) := fun l =>
      (sum_subset hsub fun k _ hk => by rw [hG l k hk, zero_mul]).symm
    simp only [hsum]
    rw [← sum_filter, show (range n).filter (fun e => e ≤ m) = range (m + 1) by
      ext e; simp only [mem_filter, mem_range]; omega]
    have hg := (algebraMapPowerSeries_2 (𝒪 := 𝒪) (q := .inr (p i)) c).add (sumMembership_98 univ
      (fun l => ∑ k ∈ range m, coeffInr 𝒪 (p l) m k f • Y.aevalIffInr (p l) k (p i)) _
      fun l _ => sumMembership_98 _ _ _ fun k _ => (aevalIdentity_626 (hrp _ _ _)).smul (coeffInr 𝒪 (p l) m k f))
    have hgf : algebraMap P.L Y.E c + ∑ l, ∑ k ∈ range m, coeffInr 𝒪 (p l) m k f •
        Y.aevalIffInr (p l) k (p i) = f - ∑ k ∈ range m, coeffInr 𝒪 (p i) m k f • z⁻¹ ^ (k + 1) := by
      have hf := hexpImpl m β
      rw [← hfdefImpl] at hf
      simp only [EtaleCoordinatesCoordConstPrimesData.aevalIffInr, smul_sub, sum_sub_distrib, smul_ite, smul_zero, p.injective.eq_iff]
      simp only [Finset.sum_ite_irrel, sum_const_zero, Finset.sum_ite_eq', mem_univ, ite_true, ← ratFunc_83]
      linear_combination -hf
    have hMulIdentity_13 : CorollariesCurvesCondition_28 𝒪 (.inr (p i)) (z ^ m * (f - ∑ k ∈ range m, coeffInr 𝒪 (p i) m k f • z⁻¹ ^ (k + 1)))
        ((∑ a ∈ range (m + 1), ((a.factorial : P.L)⁻¹) • (PowerSeries.X ^ (m - a) *
          aevalIdentity_10 𝒪 (.inr (p i)) ((MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) (Ξ i)).coeff β))) -
          ∑ k ∈ range m, coeffInr 𝒪 (p i) m k f • PowerSeries.X ^ (m - 1 - k)) := by
      have e : z ^ m * (f - ∑ k ∈ range m, coeffInr 𝒪 (p i) m k f • z⁻¹ ^ (k + 1)) =
          z ^ m * f - ∑ k ∈ range m, coeffInr 𝒪 (p i) m k f • z ^ (m - 1 - k) := by
        rw [mul_sub, mul_sum]
        congr 1
        refine sum_congr rfl fun k hk => ?_
        have hk' := mem_range.mp hk
        rw [mul_smul_comm, inv_pow, ← pow_sub₀ _ (𝒪.hAevalIffNeZero _) (by omega : k + 1 ≤ m),
          show m - (k + 1) = m - 1 - k by omega]
      rw [e]
      exact (hS i m β).intermediateFieldGt (sumMembership_98 _ _ _ fun k _ => (aevalIffPowerSeries.pow _).smul _)
    rw [← hgf] at hMulIdentity_13
    have key := congrArg (PowerSeries.coeff (j + m)) (((aevalIffPowerSeries.pow m).mul hg).isomorphicImpl hMulIdentity_13)
    have hz0Impl : PowerSeries.coeff (j + m) (∑ k ∈ range m, coeffInr 𝒪 (p i) m k f •
        (PowerSeries.X : PowerSeries P.L) ^ (m - 1 - k)) = 0 := by
      rw [map_sum]
      exact sum_eq_zero fun k hk => by
        rw [PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, if_neg (by have := mem_range.mp hk; omega), smul_zero]
    rw [PowerSeries.coeff_X_pow_mul, map_sub, hz0Impl, sub_zero, powerSeriesEqRange_3, map_add, PowerSeries.coeff_C] at key
    simp only [map_sum, PowerSeries.coeff_smul, aevalIdentity_10, PowerSeries.coeff_mk, smul_eq_mul] at key
    rw [key]
    refine sum_congr rfl fun a ha => ?_
    have ha' := mem_range.mp ha
    rw [if_pos (by omega), show j + m - (m - a) = j + a by omega]

end Corollaries.Curves
