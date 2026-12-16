module
public import P.EffectiveFunctionFields.DivisorialForms.Subfield

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SizedThetaPresentations
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Arithmetic.CharZeroOpensCondition Fintype
open scoped Nat

variable {g M : ℕ}
private theorem denDvdLeadingCoeff {p : Polynomial ℤ} {r : ℚ} (hr : Polynomial.aeval r p = 0) :
    (r.den : ℤ) ∣ p.leadingCoeff := by
  refine dvd_trans ?_ (den_dvd_of_is_root (A := ℤ) (K := ℚ) hr)
  have e := IsFractionRing.mk'_num_den' ℤ r
  have hr' : Rat.divInt (IsFractionRing.num ℤ r) (IsFractionRing.den ℤ r : ℤ) = r := by
    rw [Rat.divInt_eq_div]; simpa using e
  have key := Rat.den_dvd (IsFractionRing.num ℤ r) (IsFractionRing.den ℤ r : ℤ)
  rwa [hr'] at key

private theorem numDvdTrailingCoeff {p : Polynomial ℤ} {r : ℚ} (hr : Polynomial.aeval r p = 0)
    (h0 : r ≠ 0) : (r.num.natAbs : ℤ) ∣ p.trailingCoeff := by
  have := invertibleOfNonzero h0
  have h : Polynomial.aeval r⁻¹ p.reverse = 0 := by
    rw [Polynomial.aeval_def] at hr ⊢
    rw [← invOf_eq_inv]
    exact (Polynomial.eval₂_reverse_eq_zero_iff _ _ _).2 hr
  have := denDvdLeadingCoeff h
  rwa [Rat.den_inv_of_ne_zero h0, Polynomial.reverse_leadingCoeff] at this

theorem aevalEqOptionEquivLeft_7 {τ K : Type} [CommRing K] (y : τ → K) (t : K) (H : MvPolynomial (Option τ) ℤ) :
    aeval (fun o : Option τ => o.elim t y) H = (optionEquivLeft ℤ τ H).eval₂ (aeval y).toRingHom t := by
  induction H using MvPolynomial.induction_on with
  | C a => rw [aeval_C, optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq, Polynomial.eval₂_add]
  | mul_X p i hp =>
    cases i <;> simp [hp, Polynomial.eval₂_mul, optionEquivLeft_apply]

private theorem numLeDen_2 {τ K : Type} [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {b : ℕ} {r : ℚ} (h : AlgOfSize b y (r : K)) :
    r.num.natAbs ≤ 2 ^ b ∧ r.den ≤ 2 ^ b := by
  classical
  obtain ⟨H, hH0, boundedDegree_138, hH⟩ := h
  set Q := optionEquivLeft ℤ τ H with hQ
  have hcoefImpl : ∀ a, (H.coeff a).natAbs ≤ 2 ^ b := by
    intro a
    by_cases ha : a ∈ H.support
    · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) ha).trans boundedDegree_138.2
    · rw [MvPolynomial.notMem_support_iff.1 ha]; simp
  have heval : ∀ d : τ →₀ ℕ,
      ∑ i ∈ Finset.range (Q.natDegree + 1), (((Q.coeff i).coeff d : ℤ) : ℚ) * r ^ i = 0 := by
    intro d
    let T : MvPolynomial τ ℚ := ∑ i ∈ Finset.range (Q.natDegree + 1),
      C (r ^ i) * MvPolynomial.map (Int.castRingHom ℚ) (Q.coeff i)
    have hT : aeval y T = 0 := by
      rw [aevalEqOptionEquivLeft_7, Polynomial.eval₂_eq_sum_range] at hH
      rw [← hH]
      simp only [T, map_sum, map_mul, aeval_C, map_pow, eq_ratCast]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm]
      congr 1
      rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap]
      rfl
    have hT0Impl : T = 0 := hy.eq_zero_of_aeval_eq_zero T hT
    have := congrArg (fun P : MvPolynomial τ ℚ => P.coeff d) hT0Impl
    simp only [T, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] at this
    refine Eq.trans ?_ (this.trans (by simp))
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  obtain ⟨a, ha⟩ := MvPolynomial.ne_zero_iff.1 hH0
  let d : τ →₀ ℕ := a.some
  let p : Polynomial ℤ := ∑ i ∈ Finset.range (Q.natDegree + 1), Polynomial.C ((Q.coeff i).coeff d) * Polynomial.X ^ i
  have hpc : ∀ j, p.coeff j = (Q.coeff j).coeff d := by
    intro j
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hj
    · rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  have hpb : ∀ j, (p.coeff j).natAbs ≤ 2 ^ b := by
    intro j
    rw [hpc, hQ, optionEquivLeft_coeff_coeff]
    exact hcoefImpl _
  have hp0 : p ≠ 0 := by
    intro hp
    have := hpc (a none)
    rw [hp, Polynomial.coeff_zero, hQ, optionEquivLeft_coeff_some_coeff_none] at this
    exact ha this.symm
  have hpr : Polynomial.aeval r p = 0 := by
    rw [← heval d]
    simp [p, map_sum, mul_comm]
  refine ⟨?_, ?_⟩
  · by_cases hr0 : r = 0
    · simp [hr0]
    · have hdvd := numDvdTrailingCoeff hpr hr0
      have hNeInProof : p.trailingCoeff ≠ 0 := mt Polynomial.trailingCoeff_eq_zero.1 hp0
      have := Nat.le_of_dvd (Int.natAbs_pos.2 hNeInProof) (Int.ofNat_dvd_left.1 hdvd)
      exact this.trans (hpb _)
  · have hdvd := denDvdLeadingCoeff hpr
    have hNeInProof : p.leadingCoeff ≠ 0 := mt Polynomial.leadingCoeff_eq_zero.1 hp0
    have := Nat.le_of_dvd (Int.natAbs_pos.2 hNeInProof) (Int.ofNat_dvd_left.1 hdvd)
    exact this.trans (hpb _)

private theorem supportLeCard_2 {ι R : Type} [Fintype ι] [CommSemiring R] {p : MvPolynomial ι R} {D : ℕ}
    (hp : p.totalDegree ≤ D) : p.support.card ≤ (D + 1) ^ Fintype.card ι := by
  classical
  have hsub : p.support.image (fun a : ι →₀ ℕ => (a : ι → ℕ)) ⊆
      Fintype.piFinset fun _ : ι => Finset.range (D + 1) := by
    intro f hf
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hf
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le ?_)
    refine le_trans ?_ ((MvPolynomial.le_totalDegree ha).trans hp)
    by_cases hi : i ∈ a.support
    · exact Finset.single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) hi
    · simp [Finsupp.notMem_support_iff.1 hi]
  calc p.support.card = (p.support.image (fun a : ι →₀ ℕ => (a : ι → ℕ))).card :=
        (Finset.card_image_of_injective _ DFunLike.coe_injective).symm
    _ ≤ (Fintype.piFinset fun _ : ι => Finset.range (D + 1)).card := Finset.card_le_card hsub
    _ = (D + 1) ^ Fintype.card ι := by simp [Fintype.card_piFinset]

private theorem powBoundInProof_1476 {s B C D : ℕ} (hsB : s ≤ B) (hC : (B + 2) ^ (B + 2) ≤ C)
    (hD : (C + 2) ^ (C + 2) ≤ D) :
    B * (B + 1) ^ (s + 1) ≤ C ∧ 2 ^ C ≤ D ∧ (B + 1) ^ s * (2 ^ B * (2 ^ C) ^ B) ≤ 2 ^ D ∧ B ≤ D := by
  have hBC : B + 2 ≤ C :=
    calc B + 2 = (B + 2) ^ 1 := (pow_one _).symm
      _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ C := hC
  have hCD : C + 2 ≤ D :=
    calc C + 2 = (C + 2) ^ 1 := (pow_one _).symm
      _ ≤ (C + 2) ^ (C + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ D := hD
  refine ⟨?_, ?_, ?_, by omega⟩
  · calc B * (B + 1) ^ (s + 1) ≤ (B + 2) * (B + 2) ^ (s + 1) :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
      _ = (B + 2) ^ (s + 2) := by ring
      _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ C := hC
  · calc 2 ^ C ≤ (C + 2) ^ C := Nat.pow_le_pow_left (by omega) C
      _ ≤ (C + 2) ^ (C + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ D := hD
  · have h1 : (B + 1) ^ s ≤ 2 ^ (B * s) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self s
    have hs : B * s ≤ C * C := Nat.mul_le_mul (by omega) (by omega)
    have hcb : C * B ≤ C * C := Nat.mul_le_mul_left _ (by omega)
    have toIntegerInProof : 2 * (C * C) + C ≤ (C + 2) ^ 3 := by ring_nf; nlinarith
    have h3 : (C + 2) ^ 3 ≤ (C + 2) ^ (C + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : B * s + B + C * B ≤ D := by omega
    calc (B + 1) ^ s * (2 ^ B * (2 ^ C) ^ B) ≤ 2 ^ (B * s) * (2 ^ B * (2 ^ C) ^ B) := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (B * s + B + C * B) := by rw [← pow_mul, ← pow_add, ← pow_add, add_assoc]
      _ ≤ 2 ^ D := Nat.pow_le_pow_right (by norm_num) h2

theorem polynomialMvPolynomial_51 {G : ℕ → ℕ} (hS : PairFilterLogUpdateCommData G) (hG : ValuationCondition G) (E : FieldCharZeroCharZeroQuotData) (ψ : FractionRingSubalgebraOpensCarrier g →+* E.K) {s : ℕ}
    (hθ : E.FamImpl s fun a => ψ (algebraMapExp M a)) {x : FractionRingSubalgebraOpensCarrier g} (hxs : AlgOfSize s E.y (ψ x))
    (hint : IsIntegral (Algebra.adjoin ℚ (Set.range (algebraMapExp (g := g) M))) x) :
    ∃ n : ℕ, 0 < n ∧ n ≤ G^[3] s ∧ ∃ q : Polynomial (MvPolynomial (CharZeroDerivationRankGermData g M) ℤ), q.Monic ∧
      NatDegreeBoundedDegreeCondition (G^[3] s) q ∧ q.eval₂ (eval₂Hom (Int.castRingHom (FractionRingSubalgebraOpensCarrier g)) (algebraMapExp M)) ((n : FractionRingSubalgebraOpensCarrier g) * x) = 0 := by
  classical
  have hInt := hS.1.2.2.2.2.2.2.2.2.2.2.1
  set B := G s with hBdefImpl
  set z : CharZeroDerivationRankGermData g M → E.K := fun a => ψ (algebraMapExp M a) with hz
  let c : Empty → E.K := Empty.elim
  have hc : E.FamImpl s c := ⟨hθ.1, by simp, fun l => l.elim⟩
  have hint' : IsIntegral (Algebra.adjoin (gen c) (Set.range z)) (ψ x) := by
    set A := Algebra.adjoin ℚ (Set.range (algebraMapExp (g := g) M))
    set S := Algebra.adjoin (gen c) (Set.range z)
    have hle : A ≤ (S.restrictScalars ℚ).comap ψ.toRatAlgHom :=
      Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact Algebra.subset_adjoin ⟨a, rfl⟩)
    let incl : A →+* S :=
      { toFun := fun t => ⟨ψ t, hle t.2⟩
        map_one' := by ext; simp
        map_mul' := fun a b => by ext; simp
        map_zero' := by ext; simp
        map_add' := fun a b => by ext; simp }
    exact hint.map_of_comp_eq incl ψ (by ext t; rfl)
  obtain ⟨W, maximalIdealValuation_2, hNatDegreeIdentity, hEmptyHint_2, hEmptyHint⟩ := hInt E s Empty (CharZeroDerivationRankGermData g M) c z (ψ x) hc hθ hxs hint'
  have hbot : gen c = ⊥ := by
    simp [gen, c, Set.range_eq_empty, IntermediateField.adjoin_empty]
  let e : gen c ≃ₐ[ℚ] ℚ := (IntermediateField.equivOfEq hbot).trans (IntermediateField.botEquiv ℚ E.K)
  have he : ∀ t : gen c, (t : E.K) = ((e t : ℚ) : E.K) := by
    intro t
    conv_lhs => rw [← e.symm_apply_apply t]
    have := e.symm.commutes (e t)
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at this
    rw [this]
    simp
  set ρ : ℕ → (CharZeroDerivationRankGermData g M →₀ ℕ) → ℚ := fun k a => e ((W.coeff k).coeff a) with hρ
  have boundedDegree_142 : ∀ k a, (ρ k a).num.natAbs ≤ 2 ^ B ∧ (ρ k a).den ≤ 2 ^ B := fun k a =>
    numLeDen_2 E.indep (by rw [← he]; exact (hEmptyHint_2 k).2 a)
  set d := W.natDegree with hd
  set n : ℕ := ∏ k ∈ Finset.range (d + 1), ∏ a ∈ (W.coeff k).support, (ρ k a).den with hn
  have hn0Impl : 0 < n := Finset.prod_pos fun k _ => Finset.prod_pos fun a _ => (ρ k a).den_pos
  have kInProof : ∀ k a, (W.coeff k).coeff a = 0 → ρ k a = 0 := fun k a h => by simp [ρ, h]
  have hdvd : ∀ k a, (ρ k a).den ∣ n := by
    intro k a
    by_cases hk : k ∈ Finset.range (d + 1)
    · by_cases ha : a ∈ (W.coeff k).support
      · exact (Finset.dvd_prod_of_mem _ ha).trans
          (Finset.dvd_prod_of_mem (fun k => ∏ a ∈ (W.coeff k).support, (ρ k a).den) hk)
      · rw [kInProof k a (MvPolynomial.notMem_support_iff.1 ha)]; simp
    · have hk' : d < k := by simp at hk; omega
      rw [kInProof k a (by rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk']; simp)]; simp
  set W' : Polynomial (MvPolynomial (CharZeroDerivationRankGermData g M) ℚ) := W.map (MvPolynomial.map (e : gen c →+* ℚ)) with hW'
  have hInjectiveIdentity_23 : Function.Injective (MvPolynomial.map (σ := CharZeroDerivationRankGermData g M) (e : gen c →+* ℚ)) :=
    MvPolynomial.map_injective _ e.injective
  have hNatDegreeEqPolynomial_2 : W'.natDegree = d := Polynomial.natDegree_map_eq_of_injective hInjectiveIdentity_23 _
  have hMonicIdentity_12 : W'.Monic := maximalIdealValuation_2.map _
  have isClosedComap : ∀ k a, (W'.coeff k).coeff a = ρ k a := by
    intro k a; simp [W', ρ, Polynomial.coeff_map, MvPolynomial.coeff_map]
  set V := W'.scaleRoots (C (n : ℚ)) with hV
  have hVc : ∀ k a, (V.coeff k).coeff a = ρ k a * (n : ℚ) ^ (d - k) := by
    intro k a
    rw [hV, Polynomial.coeff_scaleRoots, hNatDegreeEqPolynomial_2, ← map_pow, mul_comm, MvPolynomial.coeff_C_mul, isClosedComap, mul_comm]
  have hlift : V ∈ Polynomial.lifts
      (MvPolynomial.map (Int.castRingHom ℚ) : MvPolynomial (CharZeroDerivationRankGermData g M) ℤ →+* _) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    rcases lt_trichotomy k d with hk | hk | hk
    · rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
      intro u hu
      obtain ⟨a, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hu
      rw [hVc]
      obtain ⟨t, ht⟩ := hdvd k a
      have key : ρ k a * (n : ℚ) = (ρ k a).num * t := by
        rw [ht]; push_cast; rw [← mul_assoc, Rat.mul_den_eq_num]
      refine ⟨(ρ k a).num * t * n ^ (d - k - 1), ?_⟩
      have hdk : d - k = (d - k - 1) + 1 := by omega
      rw [hdk, pow_succ', ← mul_assoc, key, eq_intCast]
      push_cast; ring
    · have h1 : V.coeff k = 1 := by
        rw [hV, Polynomial.coeff_scaleRoots, hNatDegreeEqPolynomial_2, hk, Nat.sub_self, pow_zero, mul_one, ← hNatDegreeEqPolynomial_2]
        exact hMonicIdentity_12.coeff_natDegree
      rw [h1]; exact ⟨1, map_one _⟩
    · rw [hV, Polynomial.coeff_scaleRoots, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
      exact ⟨0, map_zero _⟩
  obtain ⟨q, hqV, hPolynomialIntegral, hqm⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic hlift ((Polynomial.monic_scaleRoots_iff _).2 hMonicIdentity_12)
  have hqc : ∀ k a, (((q.coeff k).coeff a : ℤ) : ℚ) = ρ k a * (n : ℚ) ^ (d - k) := by
    intro k a
    rw [← hVc, ← hqV, Polynomial.coeff_map, MvPolynomial.coeff_map]; rfl
  have hsupp : ∀ k, (q.coeff k).support ⊆ (W.coeff k).support := by
    intro k a ha
    rw [MvPolynomial.mem_support_iff] at ha ⊢
    intro hW
    apply ha
    have := hqc k a
    rw [kInProof k a hW, zero_mul] at this
    exact_mod_cast this
  have hsB : s ≤ B :=
    calc s ≤ (s + 2) ^ 1 := by rw [pow_one]; omega
      _ ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ B := hG.2 s
  obtain ⟨hb1, hb2, coeffInProof_53, realInProof_35⟩ := powBoundInProof_1476 hsB (hG.2 B) (hG.2 (G B))
  have h3 : G^[3] s = G (G B) := rfl
  have hdB : d ≤ B := hNatDegreeIdentity
  have hcard : ∀ k, (W.coeff k).support.card ≤ (B + 1) ^ s := fun k =>
    (supportLeCard_2 (hEmptyHint_2 k).1).trans (Nat.pow_le_pow_right (by omega) hθ.2.1)
  have hnle : n ≤ 2 ^ G B := by
    calc n ≤ ∏ k ∈ Finset.range (d + 1), ∏ a ∈ (W.coeff k).support, 2 ^ B :=
          Finset.prod_le_prod fun k _ => Finset.prod_le_prod fun a _ => (boundedDegree_142 k a).2
      _ = 2 ^ (B * ∑ k ∈ Finset.range (d + 1), (W.coeff k).support.card) := by
          simp only [Finset.prod_const, ← pow_mul, Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
      _ ≤ 2 ^ (B * (B + 1) ^ (s + 1)) := by
          refine Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ ?_)
          calc ∑ k ∈ Finset.range (d + 1), (W.coeff k).support.card
              ≤ ∑ k ∈ Finset.range (d + 1), (B + 1) ^ s := Finset.sum_le_sum fun k _ => hcard k
            _ = (d + 1) * (B + 1) ^ s := by simp
            _ ≤ (B + 1) * (B + 1) ^ s := Nat.mul_le_mul_right _ (by omega)
            _ = (B + 1) ^ (s + 1) := by ring
      _ ≤ 2 ^ G B := Nat.pow_le_pow_right (by norm_num) hb1
  have hCoeffEqBy_14 : ∀ k a, ((q.coeff k).coeff a).natAbs ≤ 2 ^ B * (2 ^ G B) ^ B := by
    intro k a
    have hq : (((q.coeff k).coeff a).natAbs : ℚ) = |ρ k a| * (n : ℚ) ^ (d - k) := by
      rw [Nat.cast_natAbs, Int.cast_abs, hqc, abs_mul, abs_pow, Nat.abs_cast]
    have hNumEqBy_4 : |ρ k a| ≤ ((ρ k a).num.natAbs : ℚ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul, Nat.abs_cast]
      exact le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast (ρ k a).den_pos)
    have hNormIdentity_13 : (n : ℚ) ^ (d - k) ≤ (((2 ^ G B) ^ B : ℕ) : ℚ) := by
      exact_mod_cast (Nat.pow_le_pow_right hn0Impl (by omega : d - k ≤ B)).trans (Nat.pow_le_pow_left hnle B)
    have : (((q.coeff k).coeff a).natAbs : ℚ) ≤ ((2 ^ B * (2 ^ G B) ^ B : ℕ) : ℚ) := by
      rw [hq, Nat.cast_mul]
      exact mul_le_mul (hNumEqBy_4.trans (by exact_mod_cast (boundedDegree_142 k a).1)) hNormIdentity_13 (by positivity) (by positivity)
    exact_mod_cast this
  refine ⟨n, hn0Impl, h3 ▸ hnle.trans hb2, q, hqm, ⟨?_, fun k => ⟨?_, ?_⟩⟩, ?_⟩
  · rw [h3, hPolynomialIntegral, hV, Polynomial.natDegree_scaleRoots, hNatDegreeEqPolynomial_2]; omega
  · rw [h3]
    have htd : (q.coeff k).totalDegree ≤ (W.coeff k).totalDegree := by
      unfold MvPolynomial.totalDegree; exact Finset.sup_mono (hsupp k)
    exact htd.trans ((hEmptyHint_2 k).1.trans realInProof_35)
  · rw [h3]
    calc ∑ a ∈ (q.coeff k).support, ((q.coeff k).coeff a).natAbs
        ≤ ∑ a ∈ (q.coeff k).support, 2 ^ B * (2 ^ G B) ^ B := Finset.sum_le_sum fun a _ => hCoeffEqBy_14 k a
      _ = (q.coeff k).support.card * (2 ^ B * (2 ^ G B) ^ B) := by simp
      _ ≤ (B + 1) ^ s * (2 ^ B * (2 ^ G B) ^ B) :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card (hsupp k)).trans (hcard k))
      _ ≤ 2 ^ G (G B) := coeffInProof_53
  · apply ψ.injective
    rw [map_zero, Polynomial.hom_eval₂]
    have hcomp : ψ.comp (eval₂Hom (Int.castRingHom (FractionRingSubalgebraOpensCarrier g)) (algebraMapExp M)) =
        (aeval (R := ℚ) z).toRingHom.comp (MvPolynomial.map (Int.castRingHom ℚ)) := by
      apply MvPolynomial.ringHom_ext <;> intro <;> simp [z]
    have hcompImpl : (aeval (R := ℚ) z).toRingHom.comp (MvPolynomial.map (e : gen c →+* ℚ)) =
        (aeval (R := gen c) z).toRingHom := by
      apply MvPolynomial.ringHom_ext <;> intro t
      · simp [he]
      · simp
    have hn' : ψ ((n : FractionRingSubalgebraOpensCarrier g) * x) = (aeval (R := ℚ) z).toRingHom (C (n : ℚ)) * ψ x := by simp
    rw [hcomp, ← Polynomial.eval₂_map, hqV, hn', Polynomial.scaleRoots_eval₂_mul, hW',
      Polynomial.eval₂_map, hcompImpl, hEmptyHint, mul_zero]

end Arithmetic.AbelianHeights.SizedThetaPresentations
